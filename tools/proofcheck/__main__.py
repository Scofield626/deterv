"""Run declared proof experiments on isolated, immutable Git snapshots."""

import argparse
import difflib
import hashlib
import io
import json
import math
import os
import re
import shutil
import subprocess
import tarfile
import tomllib
from pathlib import Path

from .verifier import classify, execute


def source_path(root, name):
    path = Path(name)
    if path.is_absolute() or ".." in path.parts or not path.parts:
        raise ValueError(f"source path must be relative: {name}")
    resolved = (root / path).resolve()
    if not resolved.is_relative_to(root.resolve()):
        raise ValueError(f"source path escapes snapshot: {name}")
    return resolved


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def edit_source(root, edits, protected):
    patches = []
    for edit in edits:
        name = edit["file"]
        before = edit["before"]
        after = edit["after"]
        path = source_path(root, name)
        protected_paths = {source_path(root, entry) for entry in protected}
        if path in protected_paths:
            raise ValueError(f"cannot edit protected property: {name}")
        source = path.read_text()
        changes_source = bool(before) and before != after
        if not changes_source or source.count(before) != 1:
            raise ValueError(f"edit must change exactly one match in {name}")
        replacement = source.replace(before, after, 1)
        patches.extend(
            difflib.unified_diff(
                source.splitlines(True),
                replacement.splitlines(True),
                fromfile=f"a/{name}",
                tofile=f"b/{name}",
            )
        )
        path.write_text(replacement)
    if not patches:
        raise ValueError("case has no source edits")
    return "".join(patches)


def snapshot(repo, revision, output):
    commit = subprocess.check_output(
        ["git", "-C", str(repo), "rev-parse", "--verify", revision + "^{commit}"],
        text=True,
    ).strip()
    archive = subprocess.check_output(["git", "-C", str(repo), "archive", commit])
    (output / "source.tar").write_bytes(archive)
    root = output / "baseline" / "source"
    root.mkdir(parents=True)
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        for member in tar.getmembers():
            source_path(root, member.name)
            if not member.isfile() and not member.isdir():
                raise ValueError(f"unsupported archive entry: {member.name}")
        tar.extractall(root, filter="data")
    return commit, root


def load_suite(path):
    suite = tomllib.loads(path.read_text())
    required = {"command", "version", "functions", "protected", "case"}
    if not required <= suite.keys() or not suite["functions"] or not suite["case"]:
        raise ValueError(
            "suite needs command, version, functions, protected, and cases"
        )
    if not suite["command"] or not all(
        isinstance(arg, str) for arg in suite["command"]
    ):
        raise ValueError("command must be a nonempty argument array")
    for key in ("functions", "protected", "support"):
        values = suite.get(key, [])
        if not isinstance(values, list) or not all(
            isinstance(v, str) and v for v in values
        ):
            raise ValueError(f"{key} must be an array of nonempty strings")
    allowed_suite_fields = required | {"support"}
    if suite.keys() - allowed_suite_fields:
        raise ValueError("unknown suite field")
    ids = {"baseline", "support", "cache"}
    allowed_case_fields = {"id", "campaign", "property", "expect", "diagnostic", "edit"}
    for case in suite["case"]:
        if case.keys() - allowed_case_fields:
            raise ValueError("unknown case field")
        name = case["id"]
        if not re.fullmatch(r"[a-z0-9][a-z0-9_-]*", name) or name in ids:
            raise ValueError(f"invalid or duplicate case id: {name}")
        ids.add(name)
        if case["expect"] not in {"survived", "proof_rejected", "ownership_rejected"}:
            raise ValueError(f"unsupported expected outcome: {case['expect']}")
        if not case["property"] or not case["campaign"]:
            raise ValueError("each case must name its property and campaign")
        if case["expect"] != "survived":
            diagnostic = case["diagnostic"]
            if not all(diagnostic.get(key) for key in ("file", "message", "text")):
                raise ValueError(
                    "rejection requires diagnostic file, message, and source text"
                )
    return suite


def run(args):
    suite = load_suite(args.suite)
    case_ids = [case["id"] for case in suite["case"]]
    selected = args.case or case_ids
    if set(selected) - set(case_ids):
        raise ValueError("unknown case selected")
    verus = shutil.which(args.verus)
    if not verus:
        raise ValueError(f"Verus executable not found: {args.verus}")
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    (output / "cases.toml").write_bytes(args.suite.read_bytes())
    report = {
        "schema": 1,
        "cases": [],
        "verus": verus,
        "verus_sha256": digest(Path(verus)),
    }
    try:
        commit, baseline = snapshot(args.repo, args.revision, output)
        report["revision"] = commit
        support = output / "support"
        support.mkdir()
        for name in suite.get("support", []):
            original = source_path(args.suite.parent, name)
            target = source_path(support, name)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original, target)
        report["support_sha256"] = {
            name: digest(source_path(support, name))
            for name in suite.get("support", [])
        }
        protected = {
            name: digest(source_path(baseline, name)) for name in suite["protected"]
        }
        report["protected_sha256"] = protected
        replacements = {
            "verus": verus,
            "support": str(support),
            "cache": str(output / "cache"),
        }
        command = [arg.format_map(replacements) for arg in suite["command"]]

        def verify(root, artifact, expected=None):
            process = execute(command, root, artifact, args.timeout)
            result = classify(
                process, artifact, suite["version"], suite["functions"], expected
            )
            for name, original_digest in protected.items():
                current_digest = digest(source_path(root, name))
                if current_digest != original_digest:
                    return {
                        "status": "invalid",
                        "reason": "protected source changed during verification",
                    }
            return result

        report["baseline"] = verify(baseline, output / "baseline")
        if report["baseline"]["status"] != "verified":
            reason = report["baseline"]["reason"]
            print(f"baseline_failed: {reason}; see {output / 'baseline'}")
            return 1
        for case in suite["case"]:
            if case["id"] not in selected:
                continue
            artifact = output / case["id"]
            root = artifact / "source"
            shutil.copytree(
                baseline, root, ignore=shutil.ignore_patterns("target", ".verus-log")
            )
            try:
                patch = edit_source(root, case["edit"], protected)
                (artifact / "mutation.patch").write_text(patch)
                result = verify(root, artifact, case.get("diagnostic"))
            except (OSError, ValueError, KeyError) as error:
                result = {"status": "invalid", "reason": str(error)}
            if result["status"] == "verified":
                result["status"] = "survived"
            result.update(
                id=case["id"],
                property=case["property"],
                campaign=case["campaign"],
                expected=case["expect"],
            )
            result["matched"] = result["status"] == case["expect"]
            report["cases"].append(result)
            print(f"{case['id']}: {result['status']} ({result['reason']})")
        return int(any(not case["matched"] for case in report["cases"]))
    except Exception as error:
        report["error"] = str(error)
        raise
    finally:
        (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", type=Path, help="TOML experiment definitions")
    parser.add_argument(
        "--repo", type=Path, default=Path.cwd(), help="source Git repository"
    )
    parser.add_argument(
        "--revision", default="HEAD", help="immutable source revision (default: HEAD)"
    )
    parser.add_argument(
        "--output",
        type=Path,
        required=True,
        help="new directory for source and results",
    )
    parser.add_argument("--verus", default=os.environ.get("VERUS", "verus"))
    parser.add_argument(
        "--case", action="append", help="run only this case; may be repeated"
    )
    parser.add_argument(
        "--timeout", type=float, default=120, help="seconds per verifier command"
    )
    args = parser.parse_args()
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("timeout must be positive")
    try:
        return run(args)
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        subprocess.CalledProcessError,
    ) as error:
        parser.exit(2, f"proofcheck: {error}\n")


if __name__ == "__main__":
    raise SystemExit(main())
