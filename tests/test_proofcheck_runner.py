"""Exercise isolation and failure handling without requiring Verus installation."""

import argparse
import contextlib
import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from tools.proofcheck.__main__ import edit_source, load_suite, run, source_path


class RunnerTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.repo = self.root / "repo"
        self.repo.mkdir()
        subprocess.run(["git", "init", "-q", str(self.repo)], check=True)
        (self.repo / "implementation.rs").write_text("correct\n")
        (self.repo / "property.rs").write_text("required property\n")
        subprocess.run(["git", "-C", str(self.repo), "add", "."], check=True)
        subprocess.run(
            [
                "git",
                "-C",
                str(self.repo),
                "-c",
                "user.name=Test",
                "-c",
                "user.email=test@example.invalid",
                "-c",
                "core.hooksPath=/dev/null",
                "commit",
                "-qm",
                "baseline",
            ],
            check=True,
        )
        (self.root / "verifier.py").write_text("""
import json, sys
from pathlib import Path
bad = Path("implementation.rs").read_text() == "incorrect\\n"
print(json.dumps({
    "verus": {"version": "fixture"}, "func-details": {"probe::client": {}},
    "verification-results": {"success": not bad, "verified": 1, "errors": int(bad),
        "encountered-error": bad, "encountered-vir-error": False,
        "is-verifying-entire-crate": True}}))
if bad:
    print(json.dumps({"level": "error", "message": "assertion failed", "spans": [
        {"file_name": "property.rs", "is_primary": True,
         "text": [{"text": "required property", "highlight_start": 1,
                   "highlight_end": 18}]}]}), file=sys.stderr)
sys.exit(int(bad))
""")
        self.suite = self.root / "cases.toml"
        self.suite.write_text("""
command = ["{verus}", "{support}/verifier.py"]
version = "fixture"
functions = ["client"]
protected = ["property.rs"]
support = ["verifier.py"]

[[case]]
id = "changed"
campaign = "implementation"
property = "result"
expect = "proof_rejected"
diagnostic = { message = "assertion failed", file = "property.rs", text = "required property" }
edit = [{ file = "implementation.rs", before = "correct", after = "incorrect" }]

[[case]]
id = "equivalent"
campaign = "implementation"
property = "result"
expect = "survived"
edit = [{ file = "implementation.rs", before = "correct", after = "equivalent" }]
""")
        self.args = argparse.Namespace(
            suite=self.suite,
            repo=self.repo,
            revision="HEAD",
            output=self.root / "run",
            verus=sys.executable,
            case=None,
            timeout=10,
        )

    def execute(self):
        with contextlib.redirect_stdout(io.StringIO()):
            code = run(self.args)
        return code, json.loads((self.args.output / "report.json").read_text())

    def test_isolated_cases_use_committed_sources_and_keep_artifacts(self):
        (self.repo / "implementation.rs").write_text("uncommitted work\n")
        code, report = self.execute()
        self.assertEqual(code, 0)
        self.assertEqual(
            [c["status"] for c in report["cases"]], ["proof_rejected", "survived"]
        )
        self.assertEqual(
            (self.repo / "implementation.rs").read_text(), "uncommitted work\n"
        )
        for name in (
            "source.tar",
            "cases.toml",
            "changed/mutation.patch",
            "changed/process.json",
            "support/verifier.py",
        ):
            self.assertTrue((self.args.output / name).is_file(), name)
        with self.assertRaises(FileExistsError):
            self.execute()

    def test_missing_edit_is_invalid_and_fails_the_gate(self):
        self.suite.write_text(
            self.suite.read_text().replace('before = "correct"', 'before = "missing"')
        )
        code, report = self.execute()
        self.assertEqual(code, 1)
        self.assertEqual(report["cases"][0]["status"], "invalid")

    def test_failed_baseline_stops_mutations(self):
        self.suite.write_text(
            self.suite.read_text().replace('version = "fixture"', 'version = "wrong"')
        )
        code, report = self.execute()
        self.assertEqual(code, 1)
        self.assertNotEqual(report["baseline"]["status"], "verified")
        self.assertEqual(report["cases"], [])

    def test_unknown_case_is_not_an_empty_success(self):
        self.args.case = ["misspelled"]
        with self.assertRaisesRegex(ValueError, "unknown case"):
            self.execute()

    def test_paths_and_protected_properties_cannot_be_changed(self):
        with self.assertRaises(ValueError):
            source_path(self.repo, "../outside")
        (self.repo / "escape").symlink_to(self.root)
        with self.assertRaises(ValueError):
            source_path(self.repo, "escape/outside")
        with self.assertRaisesRegex(ValueError, "protected"):
            edit_source(
                self.repo,
                [{"file": "property.rs", "before": "required", "after": "optional"}],
                ["property.rs"],
            )

    def test_reserved_names_and_unknown_fields_are_rejected(self):
        original = self.suite.read_text()
        for replacement in (
            original.replace('id = "changed"', 'id = "baseline"'),
            original.replace('id = "changed"', 'id = "equivalent"'),
            original.replace(
                'property = "result"', 'property = "result"\nignored_option = true'
            ),
        ):
            self.suite.write_text(replacement)
            with self.assertRaises(ValueError):
                load_suite(self.suite)

    def test_path_alias_cannot_bypass_property_protection(self):
        with self.assertRaisesRegex(ValueError, "protected"):
            edit_source(
                self.repo,
                [{"file": "./property.rs", "before": "required", "after": "optional"}],
                ["property.rs"],
            )

    def test_ambiguous_or_noop_edits_are_invalid(self):
        (self.repo / "implementation.rs").write_text("same same")
        for before, after in (
            ("same", "different"),
            ("same same", "same same"),
            ("", "new"),
        ):
            with self.assertRaises(ValueError):
                edit_source(
                    self.repo,
                    [{"file": "implementation.rs", "before": before, "after": after}],
                    [],
                )


if __name__ == "__main__":
    unittest.main()
