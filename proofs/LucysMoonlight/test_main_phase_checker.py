import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from main_phase_checker import finite_set_dfa, load_checkpoint, test as check, test_batch
from positional_checker import accepts
from search import step


def first_phase_points(a):
    state = (a,8)
    points = []
    for _ in range(a+1):
        points.append(state)
        x,b = state
        if x == 0 or (x == 1 and b%3 in (1,2)):
            return points
        state = step(state)
    raise AssertionError('First phase did not consume its fuel')


class MainPhaseCheckerTests(unittest.TestCase):
    def test_known_first_phase_halter(self):
        points = first_phase_points(30)
        self.assertEqual(len(points)-1,16)
        self.assertEqual(points[-1],(1,115528696))
        self.assertIsNone(step(points[-1]))
        result = check(finite_set_dfa(points),30)
        self.assertTrue(result['ok'])
        self.assertEqual(result['kind'],'verified_main_phase')

    def test_known_reset_and_zero_boundaries(self):
        for a,boundary,kind in [(12,(1,6344),'forbidden_reset'),
                                (14,(1,16934),'forbidden_reset'),
                                (2,(0,38),'forbidden_zero')]:
            points = first_phase_points(a)
            self.assertEqual(points[-1],boundary)
            result = check(finite_set_dfa(points),a)
            self.assertFalse(result['ok'])
            self.assertEqual(result['kind'],kind)
            self.assertEqual(tuple(result['state']),boundary)

    def test_counter_one_residue_zero_must_have_successor(self):
        result = check(finite_set_dfa([(1,0)]),1,0)
        self.assertEqual(result['kind'],'closure')
        self.assertEqual(tuple(result['state']),(1,0))
        self.assertEqual(tuple(result['successor']),(0,6))

    def test_terminal_halt_is_allowed(self):
        result = check(finite_set_dfa([(1,1)]),1,1)
        self.assertTrue(result['ok'])

    def test_target_and_resource_failures_are_not_certificates(self):
        self.assertEqual(check(finite_set_dfa([(1,1)]),30)['kind'],'initial')
        result = check(finite_set_dfa(first_phase_points(30)),30,max_states=1)
        self.assertIsNone(result['ok'])
        self.assertEqual(result['kind'],'limit')

    def test_batch_collects_each_main_branch_and_validates_witnesses(self):
        dfa = finite_set_dfa([(2,0),(3,0),(4,0),(2,1),(4,2)])
        result = test_batch(dfa,2,0)
        self.assertEqual(result['kind'],'closure_batch')
        self.assertTrue(result['complete'])
        self.assertFalse(result['capped'])
        self.assertEqual({w['branch'] for w in result['witnesses']},
                         {'main0','main1','main2'})
        ids = [(w['branch'],tuple(w['product_state'])) for w in result['witnesses']]
        self.assertEqual(len(ids),len(set(ids)))
        for witness in result['witnesses']:
            source,target = witness['state'],witness['successor']
            self.assertEqual(step(tuple(source)),tuple(target))
            self.assertTrue(accepts(dfa,*source))
            self.assertFalse(accepts(dfa,*target))
        capped = test_batch(dfa,2,0,per_branch_limit=1)
        self.assertEqual(capped['kind'],'closure_batch')
        self.assertFalse(capped['complete'])
        self.assertTrue(capped['capped'])
        self.assertEqual(len(capped['witnesses']),3)

    def test_batch_verification_requires_exhaustion(self):
        dfa = finite_set_dfa(first_phase_points(30))
        result = test_batch(dfa,30)
        self.assertTrue(result['ok'])
        self.assertEqual(result['kind'],'verified_main_phase')
        self.assertTrue(result['complete'])
        limited = test_batch(dfa,30,max_states=1)
        self.assertIsNone(limited['ok'])
        self.assertFalse(limited['complete'])
        self.assertEqual(limited['kind'],'limit')
        with self.assertRaises(ValueError):
            test_batch(dfa,30,per_branch_limit=0)

    def test_checkpoint_digest(self):
        record = {'macro_step':0,'a':'30','b':8,
                  'a_decimal_sha256':hashlib.sha256(b'30').hexdigest()}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'checkpoints.json'
            path.write_text(json.dumps({'checkpoints':[record]}))
            a,b,metadata = load_checkpoint(path)
            self.assertEqual((a,b),(30,8))
            self.assertEqual(metadata['a_decimal_digits'],2)
            record['a_decimal_sha256'] = 'incorrect'
            path.write_text(json.dumps({'checkpoints':[record]}))
            with self.assertRaises(ValueError):
                load_checkpoint(path)


if __name__ == '__main__':
    unittest.main()
