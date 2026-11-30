"""Check inverse edges against the independently implemented macro step.

The exhaustive output-universe test includes non-images, not just positive
round trips. It uses a proven finite parent bound, so an omitted large parent
cannot hide outside the tested forward inputs.
"""

import json
from pathlib import Path
import subprocess
import sys
import unittest

from reset_inverse import reset_predecessors, trace_ancestry
from search import step


def first_return(parent, output_bound=None):
    """Independent forward oracle; a size cutoff excludes small outputs.

    Main and zero-loop second counters increase. Every subsequent reset
    has A >= 2*b/3. Thus 2*b > 3*output_bound excludes a small output even
    if the zero phase would never terminate. The small fixtures below also
    have a conservative step guard, whose exhaustion is an error.
    """
    state, main_steps, zero_steps = (parent, 8), 0, 0
    for _ in range(10000):
        a, b = state
        if a >= 2 or (a == 1 and b % 3 == 0):
            main_steps += 1
        elif a == 0 and b % 3 != 0:
            zero_steps += 1
        state = step(state)
        if state is None:
            return None
        if state[1] == 8:
            return state[0], main_steps, zero_steps
        if output_bound is not None and 2 * state[1] > 3 * output_bound:
            return None
    raise AssertionError("forward oracle exhausted its guard")


class ResetInverseTests(unittest.TestCase):
    def test_every_output_up_to_one_million(self):
        bound = 1000000
        # At least floor(a/2) main steps precede a reset, F(n)>=2*n,
        # n starts at4, and a reset output A>=n. Therefore
        # A>=4*2**floor(a/2), bounding every possible small-output parent.
        parent_bound = 2 * ((bound // 4).bit_length() - 1) + 1
        expected = {}
        for parent in range(parent_bound + 1):
            result = first_return(parent, output_bound=bound)
            if result is not None and result[0] <= bound:
                expected.setdefault(result[0], set()).add(parent)
        self.assertEqual(parent_bound, 35)
        self.assertEqual(len(expected), 15)
        for output in range(bound + 1):
            actual = reset_predecessors(output)
            self.assertTrue(actual.complete)
            self.assertEqual({p.parent for p in actual.parents}, expected.get(output, set()), output)

    def test_positive_edges_and_phase_metadata(self):
        for parent in range(301):
            result = first_return(parent)
            if result is None:
                continue
            output, main_steps, zero_steps = result
            actual = reset_predecessors(output)
            self.assertTrue(actual.complete)
            matching = [p for p in actual.parents if p.parent == parent]
            self.assertEqual(len(matching), 1)
            self.assertEqual((matching[0].main_steps, matching[0].zero_steps),
                             (main_steps, zero_steps))
            self.assertEqual(matching[0].kind,
                             "zero_reset" if zero_steps else "immediate_reset")

    def test_zero_initial_checkpoint_and_even_filter(self):
        self.assertEqual(reset_predecessors(0).parents, ())
        self.assertTrue(trace_ancestry(0).reaches_initial_checkpoint)
        self.assertEqual(reset_predecessors(14).parents[0].parent, 0)
        self.assertEqual(reset_predecessors(8).parents[0].parent, 1)
        self.assertEqual(reset_predecessors(8, even_only=True).parents, ())
        self.assertFalse(trace_ancestry(8).reaches_initial_checkpoint)
        # Immediate includes the a=0 boundary, not just the a=1 reset.
        boundary = reset_predecessors(592).parents[0]
        self.assertEqual((boundary.parent, boundary.kind, boundary.zero_steps),
                         (8, "immediate_reset", 0))
        for output in (1, 2, 4, 6, 7, 10, 12, 15, 30):
            self.assertEqual(reset_predecessors(output).parents, ())

    def test_budget_exhaustion_does_not_mean_no_parent(self):
        result = reset_predecessors(11292, max_work=0)
        self.assertFalse(result.complete)
        self.assertEqual(result.parents, ())
        trace = trace_ancestry(11292, max_work=0)
        self.assertFalse(trace.complete)
        self.assertIsNone(trace.reaches_initial_checkpoint)
        self.assertTrue(reset_predecessors(0, max_work=0).complete)

    def test_invalid_inputs(self):
        for function in (reset_predecessors, trace_ancestry):
            with self.assertRaises(ValueError):
                function(-1)
            with self.assertRaises(ValueError):
                function(14, max_work=-1)
            with self.assertRaises(ValueError):
                function(14.0)
            with self.assertRaises(ValueError):
                function(14, max_work=1.5)

    def test_known_giant_checkpoint_ancestry_and_cli(self):
        directory = Path(__file__).parent
        certificate = directory / "checkpoints.json"
        data = json.loads(certificate.read_text())
        giant = int(data["final_state"][0])
        trace = trace_ancestry(giant)
        self.assertTrue(trace.complete)
        self.assertTrue(trace.reaches_initial_checkpoint)
        self.assertEqual([n.output for n in trace.nodes], [giant, 11292, 14, 0])
        process = subprocess.run([sys.executable, str(directory / "reset_inverse.py"),
                                  "--checkpoint-file", str(certificate), "--ancestry"],
                                 check=True, capture_output=True, text=True)
        output = json.loads(process.stdout)
        self.assertEqual(output["whole_machine_status"], "unresolved")
        self.assertTrue(output["result"]["reaches_initial_checkpoint"])
        self.assertEqual([n["output"] for n in output["result"]["nodes"]],
                         [giant, 11292, 14, 0])


if __name__ == "__main__":
    unittest.main()
