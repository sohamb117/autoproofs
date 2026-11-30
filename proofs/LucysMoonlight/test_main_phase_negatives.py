"""Regression checks for necessary checkpoint exclusions, with optional Z3."""
import json
from pathlib import Path
import tempfile
import time
import unittest

from main_phase_negatives import build_corpus, load_corpus, PUMPING_FUELS
from main_phase_synth import (MainLearner, is_main, validate_pumping_assumptions,
                              validate_sample_labels)
from main_phase_checker import finite_set_dfa, test as check
from search import step

try:
    import z3
except ImportError:
    z3 = None


def phase_endpoint(fuel):
    state = (fuel, 8)
    points = [state]
    while is_main(state):
        state = step(state)
        points.append(state)
    a, b = state
    kind = 'zero' if a == 0 else 'reset' if b % 3 == 2 else 'halt'
    return kind, points


class NegativeCorpusTests(unittest.TestCase):
    def test_shared_orbit_labels_match_independent_first_phases(self):
        corpus = build_corpus(128)
        labels = {row['fuel']: row['boundary'] for row in corpus['negative_samples']}
        for fuel in range(129):
            kind, _ = phase_endpoint(fuel)
            self.assertEqual(labels.get(fuel), None if kind == 'halt' else kind)
        self.assertEqual(corpus['positive_samples_generated'], 0)
        self.assertNotIn(30, labels)

    def test_small_limits_and_crossing_record(self):
        self.assertEqual(build_corpus(0)['negative_samples'],
                         [{'fuel': 0, 'main_updates': 0, 'boundary': 'zero'}])
        self.assertEqual(build_corpus(1)['counts'], {'zero': 1, 'reset': 1})
        for limit in (0, 1, 2, 30):
            corpus = build_corpus(limit)
            self.assertGreater(corpus['prefix']['first_weight_above_limit'], limit)

    def test_loader_rejects_tampered_labels_even_with_updated_digest(self):
        from main_phase_negatives import sample_digest
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'corpus.json'
            data = build_corpus(30)
            path.write_text(json.dumps(data))
            negatives, _ = load_corpus(path)
            self.assertNotIn((30, 8), negatives)
            data['negative_samples'][0]['boundary'] = 'reset'
            data['negative_samples_sha256'] = sample_digest(data['negative_samples'])
            path.write_text(json.dumps(data))
            with self.assertRaises(ValueError):
                load_corpus(path)

    def test_labels_preserve_known_phase_certificate_and_reject_bad_model(self):
        negatives = [(row['fuel'], 8) for row in build_corpus(30)['negative_samples']]
        kind, points = phase_endpoint(30)
        self.assertEqual(kind, 'halt')
        self.assertEqual(len(points) - 1, 16)
        dfa = finite_set_dfa(points)
        validate_sample_labels(dfa, [(30, 8)], negatives)
        self.assertTrue(check(dfa, 30)['ok'])
        invalid = finite_set_dfa(points + [(12, 8)])
        with self.assertRaisesRegex(ValueError, 'negative checkpoint'):
            validate_sample_labels(invalid, [(30, 8)], negatives)

    def test_pumping_guard_rejects_missing_or_inapplicable_premises(self):
        points = {(a, 8) for a in PUMPING_FUELS}
        target = 3906 + 6561 * 27
        validate_pumping_assumptions(target, 8, True, points)
        invalid = [(target + 1, 8, True, points), (target, 7, True, points),
                   (target, 8, False, points), (3906, 8, True, points),
                   (target, 8, True, points - {(PUMPING_FUELS[-1], 8)})]
        for args in invalid:
            with self.assertRaises(ValueError):
                validate_pumping_assumptions(*args)


@unittest.skipIf(z3 is None, 'optional z3-solver is not installed')
class NegativeSolverTests(unittest.TestCase):
    def test_negative_clause_does_not_create_positive_samples(self):
        learner = MainLearner(z3, 3, time.monotonic() + 10)
        learner.add_positive((1, 1))
        learner.add_negative((2, 8))
        self.assertEqual(learner.positive, {(1, 1)})
        self.assertEqual(learner.negative, {(2, 8)})
        status, model = learner.solve()
        self.assertEqual(status, 'sat')
        validate_sample_labels(model, learner.positive, learner.negative)
        learner.solver.add(learner.expression((2, 8)))
        self.assertEqual(learner.solve()[0], 'unsat')

    def test_accepting_bound_keeps_exactly_the_permitted_counts(self):
        for states in (5, 6):
            learner = MainLearner(z3, states, time.monotonic() + 10)
            learner.restrict_accepting_bound()
            if states == 6:
                learner.solver.add(learner.accepting[2])
            self.assertEqual(learner.solve()[0], 'sat')
            learner.solver.add(learner.accepting[states - 3])
            self.assertEqual(learner.solve()[0], 'unsat')
        with self.assertRaises(ValueError):
            MainLearner(z3, 4, time.monotonic() + 10).restrict_accepting_bound()


if __name__ == '__main__':
    unittest.main()
