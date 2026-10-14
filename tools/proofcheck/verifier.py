"""Run Verus commands and classify structured diagnostics conservatively."""

import json
import os
import re
import signal
import subprocess
import time
from pathlib import Path

PROOF_ERRORS = {
    "assertion failed",
    "postcondition not satisfied",
    "precondition not satisfied",
    "invariant not satisfied at end of loop body",
    "invariant not satisfied before loop",
}
OWNERSHIP_ERRORS = {"E0382", "E0499", "E0502", "E0505", "E0507"}


def stop_group(process):
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def execute(command, cwd, artifact, timeout):
    """Retain both streams and stop descendants when a command times out."""
    artifact.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    result = {"command": command, "cwd": str(cwd), "timed_out": False}
    with (
        (artifact / "stdout.log").open("w") as stdout,
        (artifact / "stderr.log").open("w") as stderr,
    ):
        try:
            process = subprocess.Popen(
                command,
                cwd=cwd,
                stdout=stdout,
                stderr=stderr,
                start_new_session=True,
            )
            try:
                result["returncode"] = process.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                result["timed_out"] = True
                stop_group(process)
                result["returncode"] = process.wait()
            except KeyboardInterrupt:
                stop_group(process)
                process.wait()
                raise
        except OSError as error:
            result["launch_error"] = str(error)
    result["seconds"] = time.monotonic() - started
    (artifact / "process.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def matches(diagnostic, expected, cwd):
    """Match the actual primary span, not an arbitrary word in the log."""
    if diagnostic["message"] != expected["message"]:
        return False
    expected_path = (cwd / expected["file"]).resolve()
    for span in diagnostic.get("spans", []):
        if not span.get("is_primary"):
            continue
        path = Path(span["file_name"])
        if not path.is_absolute():
            path = cwd / path
        if path.resolve() != expected_path:
            continue
        for line in span.get("text", []):
            # Columns are one-based; the end is exclusive.
            start = line["highlight_start"] - 1
            end = line["highlight_end"] - 1
            for match in re.finditer(re.escape(expected["text"]), line["text"]):
                # Allow context such as assert(...), but require span overlap.
                if start < end and match.start() < end and start < match.end():
                    return True
    return False


def read_errors(artifact):
    """Read error diagnostics, excluding the compiler's final error count."""
    errors = []
    for line in (artifact / "stderr.log").read_text().splitlines():
        if not line.startswith("{"):
            continue
        diagnostic = json.loads(line)
        if diagnostic.get("level") != "error":
            continue
        if diagnostic["message"].startswith("aborting due to "):
            continue
        errors.append(diagnostic)
    return errors


def classify(process, artifact, version, functions, expected=None):
    """A verified baseline is required separately before judging a mutant."""

    def outcome(status, reason):
        return {"status": status, "reason": reason}

    if process.get("launch_error") or process["timed_out"]:
        return outcome("inconclusive", "command did not complete")
    if process["returncode"] not in (0, 1):
        return outcome("inconclusive", "unexpected verifier exit status")
    try:
        report = json.loads((artifact / "stdout.log").read_text())
        summary = report["verification-results"]
        if report["verus"]["version"] != version:
            return outcome("inconclusive", "Verus version does not match the case")
        errors = read_errors(artifact)
        success = (
            process["returncode"] == 0
            and summary["success"] is True
            and summary["errors"] == 0
            and summary["verified"] > 0
            and not summary["encountered-error"]
            and not summary["encountered-vir-error"]
            and not errors
        )
        if success:
            if not summary["is-verifying-entire-crate"]:
                return outcome(
                    "inconclusive", "verification filters excluded part of the crate"
                )
            reported_functions = report["func-details"]
            if not functions:
                return outcome(
                    "inconclusive", "required function is absent from the report"
                )
            for function in functions:
                found = any(
                    name.endswith("::" + function) for name in reported_functions
                )
                if not found:
                    return outcome(
                        "inconclusive", "required function is absent from the report"
                    )
            return outcome("verified", "selected crate and required functions verified")
        if process["returncode"] == 0 or not errors:
            return outcome("inconclusive", "no consistent verification result")
        if summary["success"] is not False or not summary["encountered-error"]:
            return outcome(
                "inconclusive", "failure contradicts the verification summary"
            )
        kinds = []
        for error in errors:
            code = (error.get("code") or {}).get("code")
            if error["message"] in PROOF_ERRORS:
                kinds.append("proof_rejected")
            elif code in OWNERSHIP_ERRORS:
                kinds.append("ownership_rejected")
            elif (
                "resource limit" in error["message"] or "timed out" in error["message"]
            ):
                return outcome("inconclusive", "solver did not finish")
            else:
                return outcome("invalid", "unrecognized or unrelated compiler error")
        if len(set(kinds)) != 1:
            return outcome("invalid", "mixed proof and compiler failures")
        if kinds[0] == "proof_rejected" and summary["errors"] < 1:
            return outcome(
                "inconclusive", "summary contains no failed proof obligations"
            )
        cwd = Path(process["cwd"])
        if not expected or not any(matches(d, expected, cwd) for d in errors):
            return outcome(
                "inconclusive", "failure does not match the expected obligation"
            )
        return outcome(kinds[0], "expected diagnostic and primary source span matched")
    except (ValueError, KeyError, TypeError, AttributeError, OSError):
        return outcome("inconclusive", "missing or unsupported structured diagnostics")
