"""Check regression decisions and the baseline/check workflow without benchmarking."""

import contextlib
import csv
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location(
    "perf_check", Path(__file__).resolve().parents[1] / "scripts/perf-check.py"
)
perf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(perf)


def rounds(verified=200_000):
    return [
        {"runtime": runtime, "round": str(trial), "distribution": "uniform",
         "rate": "320000", "throughput": str(throughput),
         "measured_work_us": "50", "spin_iters": "1100"}
        for trial in range(1, 7)
        for runtime, throughput in (("verified", verified), ("unverified", 250_000))
    ]


class PerfCheckTests(unittest.TestCase):
    def test_regression_limits(self):
        before = perf.summarize(rounds(), 320_000, 5)
        for verified, ratio, failed in ((200_000, 0.8, False), (190_000, 0.76, False),
                                        (180_000, 0.8, True), (200_000, 0.7, True)):
            with self.subTest(verified=verified, ratio=ratio), contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(perf.compare(before, {"verified": verified, "ratio": ratio}, 5), failed)

    def test_invalid_or_noisy_samples(self):
        for field, value in (("throughput", "nan"), ("throughput", "0"),
                             ("throughput", "310000"), ("throughput", "100000"),
                             ("measured_work_us", "43"), ("measured_work_us", "inf"),
                             ("spin_iters", "1200"), ("distribution", "zipf-0.9")):
            with self.subTest(field=field, value=value):
                rows = rounds()
                rows[0][field] = value
                with self.assertRaises(ValueError):
                    perf.summarize(rows, 320_000, 5)
        for rows in ([], rounds()[:-1], rounds() + [rounds()[0]]):
            with self.assertRaises(ValueError):
                perf.summarize(rows, 320_000, 5)

    def test_baseline_and_check_reuse_settings(self):
        samples = rounds()

        def run(cli, **kwargs):
            if "--csv" in cli:
                with Path(cli[cli.index("--csv") + 1]).open("w") as stream:
                    writer = csv.DictWriter(stream, fieldnames=samples[0].keys())
                    writer.writeheader()
                    writer.writerows(samples)

        with tempfile.TemporaryDirectory() as directory, \
                patch.object(perf, "ROOT", Path(directory)), \
                patch.object(perf.os, "sched_getaffinity", return_value=set(range(8))), \
                patch.object(perf.os, "sched_setaffinity") as affinity, \
                patch.object(perf.subprocess, "run", side_effect=run) as process, \
                contextlib.redirect_stdout(io.StringIO()):
            with patch.object(perf.sys, "argv", ["perf-check", "baseline", "--cpus", "0,1,2,3,4", "--requests", "40000"]):
                self.assertEqual(perf.main(), 0)
            path = Path(directory) / "target/perf/baseline.json"
            baseline = path.read_text()
            self.assertEqual(json.loads(baseline)["config"]["settings"],
                             {"workers": 4, "requests": 40000, "rate": 320000})
            with patch.object(perf.sys, "argv", ["perf-check", "check"]):
                self.assertEqual(perf.main(), 0)
                affinity.assert_called_with(0, [0, 1, 2, 3, 4])
                cli = process.call_args.args[0]
                self.assertEqual(cli[cli.index("--spin-iters") + 1], "1100")
                samples = rounds(180_000)
                self.assertEqual(perf.main(), 1)
                with patch.object(perf.platform, "node", return_value="different-machine"):
                    with self.assertRaisesRegex(ValueError, "machine or settings changed"):
                        perf.main()
            with patch.object(perf.sys, "argv", ["perf-check", "check", "--workers", "2"]):
                with self.assertRaisesRegex(ValueError, "machine or settings changed"):
                    perf.main()
            self.assertEqual(path.read_text(), baseline)


if __name__ == "__main__":
    unittest.main()
