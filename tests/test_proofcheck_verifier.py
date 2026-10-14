"""The experiment runner must not mistake tool failures for proof coverage."""

import json
import os
import sys
import tempfile
import time
import unittest
from pathlib import Path

from tools.proofcheck.verifier import classify, execute


class VerifierTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.process = {"returncode": 0, "timed_out": False, "cwd": str(self.root)}
        self.report = {
            "verus": {"version": "test-version"},
            "func-details": {"probe::client": {}},
            "verification-results": {
                "success": True,
                "verified": 1,
                "errors": 0,
                "encountered-error": False,
                "encountered-vir-error": False,
                "is-verifying-entire-crate": True,
            },
        }
        self.expected = {
            "message": "assertion failed",
            "file": "probe.rs",
            "text": "assert(result == input)",
        }
        self.errors = []

    def status(self):
        (self.root / "stdout.log").write_text(json.dumps(self.report))
        (self.root / "stderr.log").write_text(
            "\n".join(json.dumps(error) for error in self.errors)
        )
        return classify(
            self.process, self.root, "test-version", ["client"], self.expected
        )["status"]

    def reject(self, message="assertion failed", code=None):
        self.process["returncode"] = 1
        self.report["verification-results"].update(
            success=False, errors=1, **{"encountered-error": True}
        )
        self.errors = [
            {
                "level": "error",
                "message": message,
                "code": code,
                "spans": [
                    {
                        "file_name": "probe.rs",
                        "is_primary": True,
                        "text": [
                            {
                                "text": "    assert(result == input);",
                                "highlight_start": 12,
                                "highlight_end": 27,
                            }
                        ],
                    }
                ],
            }
        ]

    def test_success_requires_matching_version_scope_and_functions(self):
        self.assertEqual(self.status(), "verified")
        self.report["verus"]["version"] = "other-version"
        self.assertEqual(self.status(), "inconclusive")
        self.report["verus"]["version"] = "test-version"
        self.report["func-details"] = {"probe::unrelated": {}}
        self.assertEqual(self.status(), "inconclusive")
        self.report["func-details"] = {"probe::client": {}}
        self.report["verification-results"]["is-verifying-entire-crate"] = False
        self.assertEqual(self.status(), "inconclusive")

    def test_zero_obligations_and_inconsistent_exit_are_not_success(self):
        self.report["verification-results"]["verified"] = 0
        self.assertEqual(self.status(), "inconclusive")
        self.report["verification-results"]["verified"] = 1
        self.process["returncode"] = 1
        self.assertEqual(self.status(), "inconclusive")

    def test_expected_obligation_is_matched_by_primary_span(self):
        self.reject()
        self.assertEqual(self.status(), "proof_rejected")
        self.errors[0]["spans"][0]["file_name"] = "unrelated.rs"
        self.assertEqual(self.status(), "inconclusive")
        self.errors[0]["spans"][0]["file_name"] = "probe.rs"
        self.expected["text"] = "different obligation"
        self.assertEqual(self.status(), "inconclusive")
        self.expected["text"] = "assert(result == input)"
        self.errors[0]["spans"][0]["is_primary"] = False
        self.assertEqual(self.status(), "inconclusive")

    def test_type_errors_do_not_count_as_proof_rejection(self):
        self.reject("mismatched types", {"code": "E0308"})
        self.assertEqual(self.status(), "invalid")
        self.reject()
        self.errors.append({"level": "error", "message": "unknown name"})
        self.assertEqual(self.status(), "invalid")

    def test_expected_text_must_overlap_the_primary_highlight(self):
        self.reject()
        line = self.errors[0]["spans"][0]["text"][0]
        line.update(
            text="assert(true); assert(false); // assert(true)",
            highlight_start=22,
            highlight_end=27,
        )
        self.expected["text"] = "assert(true)"
        self.assertEqual(self.status(), "inconclusive")
        self.expected["text"] = "assert(false)"
        self.assertEqual(self.status(), "proof_rejected")

        # The first occurrence can be outside the highlight.
        line.update(
            text="assert(false); assert(false);",
            highlight_start=23,
            highlight_end=28,
        )
        self.assertEqual(self.status(), "proof_rejected")
        line["highlight_end"] = line["highlight_start"]
        self.assertEqual(self.status(), "inconclusive")
        del line["highlight_start"]
        self.assertEqual(self.status(), "inconclusive")

    def test_intended_ownership_failure_is_separate(self):
        message = "use of moved value: `token`"
        self.reject(message, {"code": "E0382"})
        self.expected["message"] = message
        self.assertEqual(self.status(), "ownership_rejected")

    def test_timeout_crash_and_unknown_schema_are_inconclusive(self):
        self.process["timed_out"] = True
        self.assertEqual(self.status(), "inconclusive")
        self.process.update(timed_out=False, returncode=-9)
        self.assertEqual(self.status(), "inconclusive")
        self.process["returncode"] = 0
        self.report = {}
        self.assertEqual(self.status(), "inconclusive")

    def test_crash_after_a_diagnostic_and_inconsistent_summary_are_inconclusive(self):
        self.reject()
        self.process["returncode"] = 101
        self.assertEqual(self.status(), "inconclusive")
        self.process["returncode"] = 1
        self.report["verification-results"]["success"] = True
        self.assertEqual(self.status(), "inconclusive")
        self.report["verification-results"].update(success=False, errors=0)
        self.assertEqual(self.status(), "inconclusive")

    def test_solver_limit_is_not_proof_rejection(self):
        self.reject("exceeded resource limit")
        self.assertEqual(self.status(), "inconclusive")

    def test_execute_preserves_output_and_spawn_errors(self):
        result = execute(
            [sys.executable, "-c", "print('hello')"], self.root, self.root, 5
        )
        self.assertEqual(result["returncode"], 0)
        self.assertEqual((self.root / "stdout.log").read_text(), "hello\n")
        self.assertTrue((self.root / "process.json").exists())
        result = execute([str(self.root / "missing")], self.root, self.root, 5)
        self.assertIn("launch_error", result)

    def test_timeout_stops_descendants(self):
        marker = self.root / "leaked"
        child = f"import time; from pathlib import Path; time.sleep(1); Path({str(marker)!r}).touch()"
        parent = (
            "import subprocess, sys, time; "
            f"subprocess.Popen([sys.executable, '-c', {child!r}]); time.sleep(20)"
        )
        result = execute([sys.executable, "-c", parent], self.root, self.root, 0.2)
        self.assertTrue(result["timed_out"])
        time.sleep(1.1)
        self.assertFalse(marker.exists(), "timed-out verifier left a child running")

    @unittest.skipUnless(
        os.environ.get("VERUS"), "set VERUS for the real verifier probe"
    )
    def test_real_verus_diagnostics(self):
        version = "0.2026.10.04.426d8b0"
        source = self.root / "probe.rs"
        source.write_text(
            "use vstd::prelude::*;\nverus! {\n"
            "fn client() -> (r: u64) ensures r == 1, { 1 }\n}\n"
        )
        command = [
            os.environ["VERUS"],
            "--crate-type",
            "lib",
            "--edition=2021",
            "--error-format=json",
            "--output-json",
            "probe.rs",
        ]
        result = execute(command, self.root, self.root / "positive", 30)
        self.assertEqual(
            classify(result, self.root / "positive", version, ["client"])["status"],
            "verified",
        )
        source.write_text(source.read_text().replace("{ 1 }", "{ 0 }"))
        expected = {
            "message": "postcondition not satisfied",
            "file": "probe.rs",
            "text": "ensures r == 1",
        }
        result = execute(command, self.root, self.root / "negative", 30)
        self.assertEqual(
            classify(result, self.root / "negative", version, ["client"], expected)[
                "status"
            ],
            "proof_rejected",
        )
        source.write_text(
            "use vstd::prelude::*;\nverus! {\n"
            "fn client(x: Vec<u64>) { let y = x; let z = x; }\n}\n"
        )
        expected.update(message="use of moved value: `x`", text="let z = x")
        result = execute(command, self.root, self.root / "ownership", 30)
        self.assertEqual(
            classify(result, self.root / "ownership", version, ["client"], expected)[
                "status"
            ],
            "ownership_rejected",
        )
        source.write_text(
            "use vstd::prelude::*;\nverus! {\n"
            "fn client() { assert(true); assert(false); }\n}\n"
        )
        result = execute(command, self.root, self.root / "adjacent", 30)
        expected.update(message="assertion failed", text="assert(true)")
        self.assertEqual(
            classify(result, self.root / "adjacent", version, ["client"], expected)[
                "status"
            ],
            "inconclusive",
        )
        expected["text"] = "assert(false)"
        self.assertEqual(
            classify(result, self.root / "adjacent", version, ["client"], expected)[
                "status"
            ],
            "proof_rejected",
        )


if __name__ == "__main__":
    unittest.main()
