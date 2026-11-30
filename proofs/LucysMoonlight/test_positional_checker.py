"""Native finite-automata checker tests against the independent macro step.

These tests validate implementation; they do not establish an invariant or
replace a future kernel-checked soundness theorem for the checker.
"""

import json
import random
import unittest

from positional_checker import (
    accepts, concrete_step, relation_accepts, test as check_certificate,
    relations, _closure_witness,
)
from search import step


class PositionalCheckerTests(unittest.TestCase):
    def test_correct_outputs_and_nearby_wrong_outputs(self):
        for a in range(101):
            for b in range(101):
                actual = step((a,b))
                self.assertEqual(concrete_step(a,b), actual)
                if actual is None:
                    continue
                c,d = actual
                self.assertEqual(len(relation_accepts(a,b,c,d)), 1)
                for dc,dd in [(-1,0),(1,0),(0,-1),(0,1),(0,3),(3,0)]:
                    if c+dc >= 0 and d+dd >= 0:
                        self.assertFalse(relation_accepts(a,b,c+dc,d+dd))

    def test_complete_small_tuple_cube(self):
        for a in range(12):
            for b in range(12):
                actual = step((a,b))
                for c in range(12):
                    for d in range(12):
                        self.assertEqual(bool(relation_accepts(a,b,c,d)), actual == (c,d))

    def test_carries_near_large_ternary_boundaries(self):
        for k in range(1,41):
            for b in [3**k-2,3**k-1,3**k,3**k+1,3**k+2]:
                for a in [0,1,2,3,3**k-1,3**k,3**k+1]:
                    actual = step((a,b))
                    if actual is not None:
                        c,d = actual
                        self.assertEqual(len(relation_accepts(a,b,c,d)),1)
                        self.assertFalse(relation_accepts(a,b,c,d+1))

    def test_vacuous_branch_closure_and_initial_halt_checks(self):
        all_false = {'transitions': [[0]*9], 'accepting': [False]}
        all_true = {'transitions': [[0]*9], 'accepting': [True]}
        self.assertEqual(check_certificate(all_false)['kind'],'initial')
        self.assertEqual(check_certificate(all_true)['kind'],'halt')
        for rel in relations():
            self.assertTrue(_closure_witness(all_false,rel,None)['ok'])
            self.assertTrue(_closure_witness(all_true,rel,None)['ok'])

    def test_format_padding_and_resource_limits(self):
        with self.assertRaises(ValueError):
            check_certificate({'transitions':[[0]*9],'accepting':[True],'start':1})
        with self.assertRaises(ValueError):
            check_certificate({'transitions':[[0]*8],'accepting':[True]})
        bad_padding = {'transitions':[[1]+[0]*8,[1]*9],'accepting':[True,False]}
        self.assertEqual(check_certificate(bad_padding)['kind'],'padding')
        # Exactly a=0: well-padded and halting-free, but not reset-closed.
        zero_first = {'transitions':[[0]*3+[1]*6,[1]*9],'accepting':[True,False]}
        result = check_certificate(zero_first,max_states=1)
        self.assertIsNone(result['ok'])
        self.assertEqual(result['kind'],'limit')
        result = check_certificate(zero_first)
        self.assertEqual(result['kind'],'closure')
        self.assertEqual(step(tuple(result['state'])),tuple(result['successor']))

    def test_random_candidate_witnesses(self):
        rng = random.Random(6822)
        for _ in range(300):
            n = rng.randrange(2,9)
            dfa = {'transitions':[[rng.randrange(n) for _ in range(9)] for q in range(n)],
                   'accepting':[bool(rng.randrange(2)) for q in range(n)]}
            dfa['accepting'][0] = True
            for q in range(n):
                dfa['transitions'][q][0] = q
            result = check_certificate(dfa)
            if result['kind'] == 'halt':
                a,b = result['state']
                self.assertEqual(a,1)
                self.assertEqual(b%3,1)
                self.assertTrue(accepts(dfa,a,b))
            elif result['kind'] == 'closure':
                state,succ = result['state'],result['successor']
                self.assertEqual(step(tuple(state)),tuple(succ))
                self.assertTrue(accepts(dfa,*state))
                self.assertFalse(accepts(dfa,*succ))
            else:
                self.fail('Unexpected result; preserve candidate: '+json.dumps({'dfa':dfa,'result':result}))


if __name__ == '__main__':
    unittest.main()
