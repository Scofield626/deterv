#!/usr/bin/env python3
"""Compare the local uniform workload with an explicitly saved baseline."""

import argparse
import csv
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WORKLOAD = {
    "requests": 200_000,
    "objs-per-req": 5,
    "obj-store-size": 10_000_000,
    "work-us": 50,
    "seed": 7,
    "dists": "uniform",
    "lat-stride": 100,
    "warmups": 1,
    "rounds": 6,
}


def command(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def environment(cpus):
    # Harness changes require a new baseline; runtime changes are what we measure.
    files = [
        "benches/compare.rs", "benches/support/runner.rs",
        "benches/support/workload.rs", "tests/support/runtime.rs",
        "scripts/verus-common.sh", "Cargo.toml", "Cargo.lock",
    ]
    digest = hashlib.sha256()
    for name in files:
        digest.update((ROOT / name).read_bytes())
    cpu = next(line.split(":", 1)[1].strip()
               for line in Path("/proc/cpuinfo").read_text().splitlines()
               if line.startswith("model name"))
    return {
        "host": platform.node(),
        "machine_id": Path("/etc/machine-id").read_text().strip(),
        "cpu": cpu,
        "cpus": cpus,
        "kernel": platform.release(),
        "verus": command(os.environ.get("VERUS", "verus"), "--version"),
        "rust": command("rustc", "+1.98.1", "--version"),
        "harness": digest.hexdigest(),
    }


def summarize(rows, workload, max_noise):
    pairs = {}
    for row in rows:
        runtime = row["runtime"]
        trial = int(row["round"])
        key = (trial, runtime)
        if (runtime not in ("verified", "unverified")
                or not 1 <= trial <= workload["rounds"] or key in pairs):
            raise ValueError("duplicate or unexpected benchmark round")
        if row["distribution"] != "uniform" or float(row["rate"]) != workload["rates"]:
            raise ValueError("unexpected benchmark workload")
        for field in ("throughput", "measured_work_us", "p99_us"):
            value = float(row[field])
            if not math.isfinite(value) or value <= 0:
                raise ValueError(f"invalid {field}")
        work = float(row["measured_work_us"])
        if abs(work / workload["work-us"] - 1) > 0.05:
            raise ValueError(f"work calibration drifted: {work:.2f} us (expected 50 ±5%)")
        if float(row["throughput"]) >= workload["rates"] * 0.9:
            raise ValueError("offered rate may be limiting throughput; create a baseline with a higher --rate")
        pairs[key] = row
    if len(pairs) != 2 * workload["rounds"]:
        raise ValueError("missing benchmark rounds")
    verified = [float(pairs[i, "verified"]["throughput"])
                for i in range(1, workload["rounds"] + 1)]
    unverified = [float(pairs[i, "unverified"]["throughput"])
                  for i in range(1, workload["rounds"] + 1)]
    ratios = [v / u for v, u in zip(verified, unverified)]
    result = {}
    for name, samples in (("verified", verified), ("unverified", unverified), ("ratio", ratios)):
        median = statistics.median(samples)
        noise = max(abs(value / median - 1) for value in samples) * 100
        if noise > max_noise:
            raise ValueError(f"{name} varies by {noise:.1f}% from its median; rerun on an idle machine")
        result[name] = median
    return result


def compare(baseline, current, threshold):
    changes = {name: (current[name] / baseline[name] - 1) * 100
               for name in ("verified", "ratio")}
    failed = any(current[name] < baseline[name] * (1 - threshold / 100)
                 for name in changes)
    return changes, failed


def load_baseline(path):
    baseline = json.loads(path.read_text())
    if baseline["schema"] != 1:
        raise ValueError("unsupported baseline schema")
    iterations = baseline["spin_iters"]
    if (type(iterations) is not int or iterations <= 0
            or any(int(row["spin_iters"]) != iterations for row in baseline["rounds"])):
        raise ValueError("invalid baseline spin calibration")
    return baseline


def select_workload(args, cpus, baseline):
    if not cpus:
        raise ValueError("select at least one available CPU")
    if baseline:
        workload = baseline["workload"].copy()
        if set(workload) != set(DEFAULT_WORKLOAD) | {"workers", "rates"}:
            raise ValueError("invalid baseline workload")
        for key, value in DEFAULT_WORKLOAD.items():
            if key != "requests" and workload[key] != value:
                raise ValueError("baseline workload differs; create a new baseline explicitly")
    else:
        workload = {**DEFAULT_WORKLOAD, "workers": max(1, len(cpus) - 1)}
    for option, key in (("workers", "workers"), ("requests", "requests"), ("rate", "rates")):
        value = getattr(args, option)
        if value is not None:
            if baseline and value != workload[key]:
                raise ValueError(f"--{option} differs from the baseline; create a new baseline explicitly")
            workload[key] = value
    # Offer more work than the workers can execute at the calibrated duration.
    workload.setdefault("rates", 4 * workload["workers"] * 1_000_000 // workload["work-us"])
    for key in ("workers", "requests", "rates"):
        if type(workload[key]) is not int or workload[key] <= 0:
            raise ValueError(f"{key} must be a positive integer")
    if workload["workers"] > len(cpus):
        raise ValueError("--workers exceeds the selected CPU count")
    return workload


def write_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    # Replacing the baseline is explicit and leaves the old file intact on failure.
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        json.dump(data, stream, indent=2, allow_nan=False)
        stream.write("\n")
    temporary.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("baseline", "check"))
    parser.add_argument("--baseline", type=Path, default=ROOT / "target/perf/baseline.json")
    parser.add_argument("--cpus", help="comma-separated CPU IDs; checks reuse the baseline CPU set")
    parser.add_argument("--workers", type=int, help="worker count (baseline default: selected CPUs minus one, minimum one)")
    parser.add_argument("--requests", type=int, help="requests per round (baseline default: 200000)")
    parser.add_argument("--rate", type=int, help="offered requests/s (baseline default: four times estimated worker capacity)")
    parser.add_argument("--timeout", type=float, default=300, help="benchmark timeout in seconds (default: 300)")
    parser.add_argument("--threshold", type=float, default=5.0, help="allowed regression in percent (default: 5)")
    parser.add_argument("--max-noise", type=float, default=5.0, help="allowed deviation from the median in percent (default: 5)")
    args = parser.parse_args()
    for value in (args.threshold, args.max_noise):
        if not math.isfinite(value) or not 0 < value < 100:
            parser.error("threshold and max-noise must be between 0 and 100")
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("timeout must be positive and finite")
    baseline = load_baseline(args.baseline) if args.action == "check" else None
    allowed = os.sched_getaffinity(0)
    if args.cpus is not None:
        cpus = sorted(set(map(int, args.cpus.split(","))))
    else:
        cpus = baseline["environment"]["cpus"] if baseline else sorted(allowed)
    if not set(cpus) <= allowed:
        raise ValueError("selected CPUs are unavailable; select another set and create a new baseline")
    workload = select_workload(args, cpus, baseline)
    os.sched_setaffinity(0, cpus)
    metadata = environment(cpus)
    if baseline:
        if baseline["environment"] != metadata:
            raise ValueError("baseline environment differs; create a new baseline on this machine or CPU set")
        old_stats = summarize(baseline["rounds"], workload, args.max_noise)

    # Always rebuild, so a stale executable cannot produce a passing check.
    subprocess.run([str(ROOT / "scripts/verus-compare.sh"), "--help"],
                   cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    output = ROOT / "target/perf" / stamp
    output.mkdir(parents=True)
    csv_path = output / "rounds.csv"
    cli = [str(ROOT / "target/verus-bin/compare"), "--csv", str(csv_path)]
    for name, value in workload.items():
        cli.extend((f"--{name}", str(value)))
    if baseline:
        cli.extend(("--spin-iters", str(baseline["spin_iters"])))
    print(f"Results: {output}", flush=True)
    print("Running one warm-up pair and six measured pairs...", flush=True)
    with (output / "run.log").open("w") as log:
        subprocess.run(cli, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT,
                       check=True, timeout=args.timeout)
    with csv_path.open() as stream:
        rows = list(csv.DictReader(stream))
    iterations = {int(row["spin_iters"]) for row in rows}
    if len(iterations) != 1 or next(iter(iterations)) <= 0:
        raise ValueError("missing or inconsistent spin calibration")
    data = {
        "schema": 1,
        "commit": command("git", "rev-parse", "HEAD"),
        "dirty": bool(command("git", "status", "--porcelain", "--untracked-files=no")),
        "created": stamp,
        "environment": metadata,
        "workload": workload,
        "spin_iters": iterations.pop(),
        "rounds": rows,
    }
    write_json(output / "result.json", data)
    stats = summarize(rows, workload, args.max_noise)
    print(f"Verified: {stats['verified']:,.0f} req/s; "
          f"unverified: {stats['unverified']:,.0f} req/s; ratio: {stats['ratio']:.4f}")
    if args.action == "baseline":
        write_json(args.baseline, data)
        print(f"Baseline saved: {args.baseline}")
        return 0
    changes, failed = compare(old_stats, stats, args.threshold)
    for name, change in changes.items():
        print(f"{name}: {change:+.2f}% against baseline")
    print("FAIL: performance regression" if failed else "PASS")
    return 1 if failed else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, TypeError, StopIteration,
            subprocess.SubprocessError) as error:
        print(f"INCONCLUSIVE: {error}", file=sys.stderr)
        sys.exit(2)
