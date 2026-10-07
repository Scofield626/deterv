#!/usr/bin/env python3
"""Save or check a local uniform-workload performance baseline."""

import argparse
import csv
import json
import math
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def summarize(rows, rate, max_noise):
    pairs = {(int(row["round"]), row["runtime"]): row for row in rows}
    expected = {(i, rt) for i in range(1, 7) for rt in ("verified", "unverified")}
    if len(rows) != 12 or set(pairs) != expected:
        raise ValueError("expected six complete runtime pairs")
    iterations = {int(row["spin_iters"]) for row in rows}
    if len(iterations) != 1 or min(iterations) <= 0:
        raise ValueError("inconsistent spin calibration")
    for row in rows:
        if row["distribution"] != "uniform" or float(row["rate"]) != rate:
            raise ValueError("unexpected workload")
        if not 47.5 <= float(row["measured_work_us"]) <= 52.5:
            raise ValueError("work calibration drifted beyond 50 us ±5%; rerun")
        if not 0 < float(row["throughput"]) < 0.9 * rate:
            raise ValueError("invalid or rate-limited throughput; increase --rate if needed")
    verified = [float(pairs[i, "verified"]["throughput"]) for i in range(1, 7)]
    unverified = [float(pairs[i, "unverified"]["throughput"]) for i in range(1, 7)]
    samples = {"verified": verified, "unverified": unverified,
               "ratio": [v / u for v, u in zip(verified, unverified)]}
    stats = {name: median(values) for name, values in samples.items()}
    for name, values in samples.items():
        if max(abs(v / stats[name] - 1) for v in values) * 100 > max_noise:
            raise ValueError(f"{name} is too noisy; rerun on an idle machine")
    return stats


def compare(before, after, threshold):
    failed = False
    for name in ("verified", "ratio"):
        print(f"{name}: {(after[name] / before[name] - 1) * 100:+.2f}%")
        failed |= after[name] < before[name] * (1 - threshold / 100)
    return failed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("baseline", "check"))
    parser.add_argument("--baseline", type=Path, default=ROOT / "target/perf/baseline.json")
    parser.add_argument("--cpus", help="comma-separated CPU IDs; default: current affinity or saved set")
    parser.add_argument("--workers", type=int, help="default: selected CPUs minus one, minimum one")
    parser.add_argument("--requests", type=int, help="default: 200000 per round")
    parser.add_argument("--rate", type=int, help="default: 80000 requests/s per worker")
    parser.add_argument("--timeout", type=float, default=300, help="run timeout in seconds (default: 300)")
    parser.add_argument("--threshold", type=float, default=5, help="allowed regression %% (default: 5)")
    parser.add_argument("--max-noise", type=float, default=5, help="allowed deviation from median %% (default: 5)")
    args = parser.parse_args()
    if not (0 < args.threshold < 100 and 0 < args.max_noise < 100
            and math.isfinite(args.timeout) and args.timeout > 0):
        parser.error("limits must be positive and finite; percentages must be below 100")
    saved = json.loads(args.baseline.read_text()) if args.action == "check" else None
    if saved is not None and "config" not in saved:
        raise ValueError("old baseline format; create a new baseline")
    allowed = os.sched_getaffinity(0)
    cpus = saved["config"]["cpus"] if saved else sorted(allowed)
    if args.cpus is not None:
        cpus = sorted(set(map(int, args.cpus.split(","))))
    if not cpus or not set(cpus) <= allowed:
        raise ValueError("select available CPUs and create a new baseline")
    settings = (saved["config"]["settings"].copy() if saved else
                {"workers": max(1, len(cpus) - 1), "requests": 200_000})
    for name in ("workers", "requests", "rate"):
        if getattr(args, name) is not None:
            settings[name] = getattr(args, name)
    settings.setdefault("rate", 80_000 * settings["workers"])
    if any(v <= 0 for v in settings.values()) or settings["workers"] > len(cpus):
        parser.error("settings must be positive; workers must fit the CPU set")
    config = {"host": platform.node(), "cpus": cpus, "settings": settings}
    if saved and saved["config"] != config:
        raise ValueError("machine or settings changed; create a new baseline")
    before = summarize(saved["rows"], settings["rate"], args.max_noise) if saved else None
    os.sched_setaffinity(0, cpus)

    output = ROOT / "target/perf"
    output.mkdir(parents=True, exist_ok=True)
    output = Path(tempfile.mkdtemp(prefix="run-", dir=output))
    print(f"Results: {output}", flush=True)
    with (output / "run.log").open("w") as log:
        subprocess.run([str(ROOT / "scripts/verus-compare.sh"), "--help"], cwd=ROOT,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
        options = {"workers": settings["workers"], "requests": settings["requests"],
                   "rates": settings["rate"], "objs-per-req": 5, "obj-store-size": 10_000_000,
                   "work-us": 50, "seed": 7, "dists": "uniform", "lat-stride": 100,
                   "warmups": 1, "rounds": 6, "csv": output / "rounds.csv"}
        if saved:
            options["spin-iters"] = saved["rows"][0]["spin_iters"]
        cli = [str(ROOT / "target/verus-bin/compare")]
        for key, value in options.items():
            cli.extend((f"--{key}", str(value)))
        subprocess.run(cli, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT,
                       check=True, timeout=args.timeout)
    with (output / "rounds.csv").open() as stream:
        rows = list(csv.DictReader(stream))
    result = json.dumps({"config": config, "rows": rows}, indent=2) + "\n"
    (output / "result.json").write_text(result)
    after = summarize(rows, settings["rate"], args.max_noise)
    print(f"Verified: {after['verified']:,.0f} req/s; ratio: {after['ratio']:.4f}")
    if saved:
        failed = compare(before, after, args.threshold)
        print("FAIL: performance regression" if failed else "PASS")
        return int(failed)
    args.baseline.parent.mkdir(parents=True, exist_ok=True)
    temporary = args.baseline.with_suffix(".tmp")
    temporary.write_text(result)
    temporary.replace(args.baseline)
    print(f"Baseline saved: {args.baseline}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        print(f"INCONCLUSIVE: {error}", file=sys.stderr)
        sys.exit(2)
