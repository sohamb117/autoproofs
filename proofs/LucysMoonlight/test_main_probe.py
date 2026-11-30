"""Cross-check the GMP recursive evaluator against the Python block map.

Requires GCC and GMP development headers. These finite tests do not certify
this native evaluator in Lean or establish blank-tape reachability.
"""

import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from blocks import BlockTable, explore_main


class RecursiveProbeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        compiler = shutil.which("gcc")
        if compiler is None:
            raise unittest.SkipTest("GCC is required for the GMP probe")
        cls.workspace = tempfile.TemporaryDirectory(prefix="moonlight-probe-")
        cls.binary = Path(cls.workspace.name) / "probe"
        source = Path(__file__).with_name("main_recursive.c")
        subprocess.run([compiler, "-O3", "-Wall", "-Wextra", "-Werror", "-std=c11",
                        "-D_POSIX_C_SOURCE=200809L", str(source), "-lgmp", "-o", str(cls.binary)],
                       check=True, capture_output=True, text=True)
        cls.table = BlockTable(3)

    @classmethod
    def tearDownClass(cls):
        cls.workspace.cleanup()

    def probe(self, target, budget):
        path = Path(self.workspace.name) / "state.bin"
        run = subprocess.run([str(self.binary), str(target), str(budget), str(path)],
                             check=True, capture_output=True, text=True)
        return json.loads(run.stdout), int.from_bytes(path.read_bytes(), "big")

    def assert_matches_python(self, target, budget):
        actual, n = self.probe(target, budget)
        expected = explore_main(target_cost=target, max_steps=budget,
                                max_bits=30000, table=self.table)
        self.assertEqual(n, expected.n)
        self.assertEqual(actual["main_steps"], expected.steps)
        self.assertEqual(actual["cost_consumed"], expected.cost)
        self.assertEqual(actual["remaining"], expected.remaining)
        self.assertEqual(actual["n_mod_3"], n % 3)
        self.assertEqual(actual["n_bits"], n.bit_length())
        self.assertEqual(actual["whole_machine_status"], "unresolved")
        if expected.stop == "main_phase_boundary":
            self.assertEqual(actual["stop"], "boundary")
            self.assertEqual(actual["action"], expected.boundary_action)
        else:
            self.assertEqual(actual["stop"], "step_limit")
            self.assertEqual(actual["action"], "unresolved")

    def test_small_boundaries_and_all_actions(self):
        for target in range(81):
            with self.subTest(target=target):
                self.assert_matches_python(target, 1000)

    def test_recursive_queries_and_budget_boundaries(self):
        for budget in (0, 1, 6, 7, 10, 100, 1000, 6807, 10000):
            with self.subTest(budget=budget):
                self.assert_matches_python(11292, budget)
        self.assert_matches_python(1000000, 10000)

    def test_rejects_bad_or_unbounded_parameters(self):
        path = Path(self.workspace.name) / "unused.bin"
        for target, budget in (("-1", "100"), ("bad", "10"),
                               ("400000001", "10"), ("1", "200000001")):
            run = subprocess.run([str(self.binary), target, budget, str(path)],
                                 capture_output=True, text=True)
            self.assertEqual(run.returncode, 2)
        for seconds in ("0", "601"):
            run = subprocess.run([str(self.binary), "1", "10", str(path), seconds],
                                 capture_output=True, text=True)
            self.assertEqual(run.returncode, 2)


if __name__ == "__main__":
    unittest.main()
