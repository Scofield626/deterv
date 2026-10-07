"""Tests for regression decisions; these do not benchmark the machine."""

import importlib.util
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
from unittest.mock import patch
import unittest


spec = importlib.util.spec_from_file_location(
    "perf_check", Path(__file__).resolve().parents[1] / "scripts/perf-check.py"
)
perf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(perf)


WORKLOAD = {**perf.DEFAULT_WORKLOAD, "workers": 16, "rates": 1_000_000}


def options(**kwargs):
    return SimpleNamespace(**{"workers": None, "requests": None, "rate": None, **kwargs})


def rounds():
    return [
        {"runtime": runtime, "round": str(trial), "distribution": "uniform",
         "rate": "1000000", "throughput": str(throughput),
         "measured_work_us": "50", "p99_us": "1000", "spin_iters": "1100"}
        for trial in range(1, 7)
        for runtime, throughput in (("verified", 200_000), ("unverified", 250_000))
    ]


class PerfCheckTests(unittest.TestCase):
    def test_unchanged_run_passes(self):
        stats = perf.summarize(rounds(), WORKLOAD, 5)
        changes, failed = perf.compare(stats, stats, 5)
        self.assertEqual(changes, {"verified": 0, "ratio": 0})
        self.assertFalse(failed)

    def test_absolute_regression_even_when_ratio_is_unchanged(self):
        baseline = {"verified": 200_000, "ratio": 0.8}
        current = {"verified": 180_000, "ratio": 0.8}
        self.assertTrue(perf.compare(baseline, current, 5)[1])

    def test_ratio_regression_even_when_verified_is_unchanged(self):
        baseline = {"verified": 200_000, "ratio": 0.8}
        current = {"verified": 200_000, "ratio": 0.7}
        self.assertTrue(perf.compare(baseline, current, 5)[1])

    def test_small_change_passes(self):
        self.assertFalse(perf.compare(
            {"verified": 200_000, "ratio": 0.8},
            {"verified": 194_000, "ratio": 0.78}, 5)[1])

    def test_exact_threshold_passes(self):
        self.assertFalse(perf.compare(
            {"verified": 200_000, "ratio": 0.8},
            {"verified": 190_000, "ratio": 0.76}, 5)[1])

    def test_invalid_samples_are_inconclusive(self):
        for field, value in (("throughput", "nan"), ("throughput", "0"),
                             ("throughput", "950000"), ("throughput", "100000"),
                             ("measured_work_us", "43"), ("p99_us", "inf"),
                             ("distribution", "zipf-0.9"), ("rate", "50000")):
            with self.subTest(field=field, value=value):
                rows = rounds()
                rows[0][field] = value
                with self.assertRaises(ValueError):
                    perf.summarize(rows, WORKLOAD, 5)

    def test_missing_or_duplicate_rounds_are_inconclusive(self):
        for rows in ([], rounds()[:-1], rounds() + [rounds()[0]]):
            with self.assertRaises(ValueError):
                perf.summarize(rows, WORKLOAD, 5)

    def test_baseline_compatibility(self):
        metadata = {"cpus": [0, 1], "harness": "abc"}
        baseline = {"schema": 1, "workload": WORKLOAD,
                    "environment": metadata, "spin_iters": 1100, "rounds": rounds()}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "baseline.json"
            with self.assertRaises(FileNotFoundError):
                perf.load_baseline(path)
            perf.write_json(path, baseline)
            loaded = perf.load_baseline(path)
            stats = perf.summarize(loaded["rounds"], loaded["workload"], 5)
            self.assertEqual(loaded, baseline)
            self.assertEqual(stats["ratio"], 0.8)
            for field, value in (("schema", 2), ("spin_iters", 1200)):
                with self.subTest(field=field):
                    perf.write_json(path, {**baseline, field: value})
                    with self.assertRaises(ValueError):
                        perf.load_baseline(path)
            path.write_text("unfinished JSON")
            with self.assertRaises(json.JSONDecodeError):
                perf.load_baseline(path)

    def test_defaults_follow_selected_cpus(self):
        for count, workers in ((1, 1), (4, 3), (32, 31)):
            with self.subTest(cpus=count):
                workload = perf.select_workload(options(), list(range(count)), None)
                self.assertEqual(workload["workers"], workers)
                self.assertEqual(workload["rates"], 4 * workers * 1_000_000 // 50)

    def test_custom_settings_are_reused(self):
        workload = perf.select_workload(
            options(workers=2, requests=1000, rate=200_000), [0, 1, 2, 3], None)
        baseline = {"workload": workload}
        self.assertEqual(perf.select_workload(options(), [0, 1, 2, 3], baseline), workload)
        rows = rounds()
        for row in rows:
            row["rate"] = "200000"
            row["throughput"] = str(float(row["throughput"]) / 10)
        self.assertEqual(perf.summarize(rows, workload, 5)["ratio"], 0.8)
        for args in (options(workers=3), options(requests=2000), options(rate=300_000)):
            with self.assertRaises(ValueError):
                perf.select_workload(args, [0, 1, 2, 3], baseline)

    def test_invalid_machine_settings_are_rejected(self):
        for args, cpus in ((options(), []), (options(workers=0), [0]),
                           (options(workers=2), [0]), (options(requests=-1), [0]),
                           (options(rate=0), [0])):
            with self.assertRaises(ValueError):
                perf.select_workload(args, cpus, None)
        for workload in ({}, {**WORKLOAD, "dists": "zipf-0.9"}):
            with self.assertRaises(ValueError):
                perf.select_workload(options(), list(range(16)), {"workload": workload})

    def test_changed_machine_is_rejected_before_build(self):
        baseline = {"schema": 1, "workload": WORKLOAD, "spin_iters": 1100,
                    "rounds": rounds(), "environment": {"cpus": list(range(16)), "host": "old"}}
        with patch.object(perf, "load_baseline", return_value=baseline), \
                patch.object(perf.os, "sched_getaffinity", return_value=set(range(32))), \
                patch.object(perf.os, "sched_setaffinity") as affinity, \
                patch.object(perf, "environment", return_value={"host": "new"}), \
                patch.object(perf.subprocess, "run") as run, \
                patch.object(perf.sys, "argv", ["perf-check.py", "check"]):
            with self.assertRaisesRegex(ValueError, "environment differs"):
                perf.main()
            affinity.assert_called_once_with(0, list(range(16)))
            run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
