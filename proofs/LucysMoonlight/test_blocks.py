"""Independent rule comparisons for the optional main-phase block evaluator."""

import unittest

from blocks import BlockTable, MainRun, explore_main, main_step


def ordinary(n, steps):
    cost = 0
    for _ in range(steps):
        if n % 3 == 0:
            n, cost = 8 * (n // 3) + 3, cost + 1
        elif n % 3 == 1:
            n, cost = 8 * (n // 3) + 11, cost + 2
        else:
            n, cost = 8 * (n // 3) + 12, cost + 2
    return n, cost


def ordinary_boundary(n, a, budget, bits):
    steps, cost = 0, 0
    while True:
        if a == 0:
            return MainRun(n, steps, cost, "main_phase_boundary", a, "zero_counter")
        if a == 1 and n % 3 != 0:
            return MainRun(n, steps, cost, "main_phase_boundary", a,
                           "reset" if n % 3 == 1 else "halt")
        if steps == budget:
            return MainRun(n, steps, cost, "step_limit", a, None)
        following, decrement = ordinary(n, 1)
        if following.bit_length() > bits:
            return MainRun(n, steps, cost, "bit_limit", a, None)
        n, a, steps, cost = following, a - decrement, steps + 1, cost + decrement


class BlockTests(unittest.TestCase):
    def test_exhaustive_small_blocks_and_quotients(self):
        for size in range(1, 6):
            table = BlockTable(size)
            for residue in range(3 ** size):
                for quotient in (0, 1, 7, 1001):
                    n = quotient * 3 ** size + residue
                    self.assertEqual(table.advance(n), ordinary(n, size))

    def test_counter_boundaries_and_budgets(self):
        for size in (1, 3, 5):
            table = BlockTable(size)
            for n in range(30):
                for a in range(35):
                    for budget in (0, 1, 2, 4, 5, 13, 25):
                        expected = ordinary_boundary(n, a, budget, 100)
                        actual = explore_main(start_n=n, target_cost=a, max_steps=budget,
                                              max_bits=100, table=table)
                        self.assertEqual(actual, expected)

    def test_bit_guard_falls_back_inside_block(self):
        table = BlockTable(5)
        for n in range(1, 20):
            for bits in range(n.bit_length(), 30):
                expected = ordinary_boundary(n, 1000, 100, bits)
                actual = explore_main(start_n=n, target_cost=1000, max_steps=100,
                                      max_bits=bits, table=table)
                self.assertEqual(actual, expected)

    def test_reference_main_orbit(self):
        table = BlockTable(8)
        expected_n, expected_cost = ordinary(4, 10000)
        result = explore_main(max_steps=10000, max_bits=20000, table=table)
        self.assertEqual(result, MainRun(expected_n, 10000, expected_cost,
                                         "step_limit", None, None))

    def test_known_reset_and_halt_boundaries(self):
        table = BlockTable(4)
        reset = explore_main(target_cost=14, max_steps=100, table=table)
        self.assertEqual(reset, MainRun(8467, 7, 13, "main_phase_boundary", 1, "reset"))
        halt = explore_main(target_cost=10, max_steps=100, table=table)
        self.assertEqual(halt, MainRun(1187, 5, 9, "main_phase_boundary", 1, "halt"))

    def test_validation(self):
        for size in (0, -1, 15):
            with self.assertRaises(ValueError):
                BlockTable(size)
        table = BlockTable(1)
        with self.assertRaises(ValueError):
            table.advance(-1)
        with self.assertRaises(ValueError):
            main_step(-1)
        for args in ({"start_n": -1}, {"max_steps": -1}, {"max_bits": 0},
                     {"target_cost": -1}, {"start_n": 8, "max_bits": 3}):
            with self.assertRaises(ValueError):
                explore_main(table=table, **args)


if __name__ == "__main__":
    unittest.main()
