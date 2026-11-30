"""Independent raw-machine spot checks and exact macro-prefix regressions.

Run: python -m unittest discover -s proofs/LucysMoonlight -p 'test_*.py'
The finite checks do not prove the macro rules for all counters or decide the
blank-tape machine. The universal macro correspondence is external work.
"""

from pathlib import Path
import unittest

from search import decimal_sha256, explore, main_run, step, verify_certificate


# Independent interpreter of the actual six-state transition table.
# F/0 is the undefined, halting instruction (---), not an artificial loop.
TABLE = {
    "A": ((1, 1, "B"), (0, 1, "D")),
    "B": ((0, 1, "C"), (1, 1, "E")),
    "C": ((1, 1, "D"), (0, -1, "A")),
    "D": ((1, -1, "E"), (1, -1, "C")),
    "E": ((1, 1, "F"), (0, -1, "D")),
    "F": (None, (0, 1, "A")),
}


def canonical_ones(a, b):
    word = "1011" * a + "1" * b + "10"
    return {i - len(word) for i, bit in enumerate(word) if bit == "1"}


def reaches_macro_target(a, b, target, budget=10000):
    ones = canonical_ones(a, b)
    target_ones = None if target is None else canonical_ones(*target)
    state, head = "C", 0
    for _ in range(budget):
        instruction = TABLE[state][head in ones]
        if instruction is None:
            return target is None
        symbol, direction, state = instruction
        if symbol:
            ones.add(head)
        else:
            ones.discard(head)
        head += direction
        if state == "C" and {p - head for p in ones} == target_ones:
            return True
    return False


class MoonlightSearchTests(unittest.TestCase):
    def test_macro_rules_against_raw_machine(self):
        # Covers every macro-rule branch, multiple quotients, and untouched
        # (1011) blocks. This checks more than a duplicate implementation.
        for a in range(5):
            for b in range(10):
                with self.subTest(a=a, b=b):
                    self.assertTrue(reaches_macro_target(a, b, step((a, b))))

    def test_blank_tape_enters_c_zero_zero(self):
        ones, state, head = set(), "A", 0
        for _ in range(2):
            symbol, direction, state = TABLE[state][head in ones]
            if symbol:
                ones.add(head)
            else:
                ones.discard(head)
            head += direction
        self.assertEqual((state, {p - head for p in ones}), ("C", canonical_ones(0, 0)))

    def test_exact_big_checkpoint(self):
        run = explore()
        self.assertEqual(run.stop, "step_limit")
        self.assertEqual([n for n, _ in run.checkpoints], [1, 3, 11, 6822])
        self.assertEqual([a for _, a in run.checkpoints[:3]], [0, 14, 11292])
        a, b = run.state
        self.assertEqual(b, 8)
        self.assertEqual(len(str(a)), 2902)
        self.assertEqual(decimal_sha256(a),
                         "d67acfaca1cad74beb1e9039010e0a03521911bcd2b513cf0061180728829806")
        self.assertEqual(a % 2, 0)
        self.assertGreater(a // 2, 10 ** 2901)
        verify_certificate(Path(__file__).with_name("checkpoints.json"))

    def test_limits_are_unresolved(self):
        run = explore(max_steps=0)
        self.assertEqual((run.state, run.steps, run.stop), ((0, 0), 0, "step_limit"))
        run = explore(max_bits=3)
        self.assertEqual((run.state, run.steps, run.stop), ((0, 0), 0, "bit_limit"))
        run = explore(max_steps=11)
        self.assertEqual((run.state, run.steps, run.stop), ((11292, 8), 11, "step_limit"))

    def test_explicit_halting_branch(self):
        run = explore((1, 1), max_steps=1)
        self.assertEqual((run.state, run.steps, run.stop), (None, 1, "halted"))

    def test_exact_acceleration(self):
        for a in range(12):
            for b in range(100):
                for budget in (0, 1, 10):
                    count, target = main_run((a, b), budget)
                    state = (a, b)
                    for _ in range(count):
                        state = step(state)
                        self.assertIsNotNone(state)
                    self.assertEqual(state, target)
                    self.assertLessEqual(count, budget)
        self.assertEqual(explore(accelerate=True), explore())
        self.assertEqual(explore(max_steps=7000, accelerate=True), explore(max_steps=7000))
        self.assertEqual(explore(max_bits=100, accelerate=True), explore(max_bits=100))

    def test_invalid_input(self):
        for options in ({"max_steps": -1}, {"max_bits": 0}):
            with self.assertRaises(ValueError):
                explore(**options)
        with self.assertRaises(ValueError):
            step((-1, 0))
        with self.assertRaises(ValueError):
            explore((8, 0), max_bits=3)


if __name__ == "__main__":
    unittest.main()
