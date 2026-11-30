"""Exact finite-automata checker for positional ternary Moonlight invariants.

A DFA reads paired digits least significant first, alphabet 3*a_digit+b_digit.
The empty word represents (0,0); arbitrary common zero padding is permitted.
This module checks padding, blank inclusion, exclusion of the exact halting
branch, and closure under every exact live macro step. It does not assume a
certificate exists, and never identifies a search limit with verification.

All step branches are conjunctions of integer linear equalities. A relation
automaton state is their tuple of carries; it starts at (-constant_i), updates
by (carry_i + sum(coefficient_ij * digit_j))/3 if each numerator is divisible
by 3, and accepts exactly the zero tuple. Carries stay in the finite intervals
[-M_i,M_i], M_i=max(abs(constant_i),sum(abs(coefficient_ij))).
"""

from collections import deque
from itertools import product
import json
import sys


# Variables are (a,b,a_next,b_next). Each equation is (coefficients, constant).
BRANCHES = (
    ("main0", (((1, 0, -1, 0), 1), ((0, -8, 0, 3), 18))),
    ("main1", (((1, 0, -1, 0), 2), ((0, -8, 0, 3), 40))),
    ("main2", (((1, 0, -1, 0), 2), ((0, -8, 0, 3), 50))),
    ("zero1", (((1, 0, 0, 0), 0), ((0, 0, 1, 0), 0), ((0, -8, 0, 3), 7))),
    ("zero2", (((1, 0, 0, 0), 0), ((0, 0, 1, 0), 0), ((0, -8, 0, 3), -1))),
    ("reset0", (((1, 0, 0, 0), 0), ((0, -2, 3, 0), 0), ((0, 0, 0, 1), 8))),
    ("reset1", (((1, 0, 0, 0), 1), ((0, -2, 3, 0), 8), ((0, 0, 0, 1), 8))),
)


def concrete_step(a, b):
    """Separate direct evaluator, used only to validate returned witnesses."""
    q, r = divmod(b, 3)
    if a == 0:
        return (2*q, 8) if r == 0 else (0, 8*q+5)
    if r == 0:
        return a-1, 8*q+6
    if a == 1:
        return None if r == 1 else (2*q+4, 8)
    return a-2, 8*q+(16 if r == 1 else 22)


def paired_digits(a, b):
    """Canonical shared-length word; (0,0) is the empty word."""
    word = []
    while a or b:
        a, da = divmod(a, 3)
        b, db = divmod(b, 3)
        word.append(3*da+db)
    return word


def decode(word):
    a = b = 0
    power = 1
    for digit in word:
        da, db = divmod(digit, 3)
        a += power*da
        b += power*db
        power *= 3
    return a, b


def run_dfa(dfa, word):
    q = 0
    for letter in word:
        q = dfa["transitions"][q][letter]
    return q


def accepts(dfa, a, b):
    return dfa["accepting"][run_dfa(dfa, paired_digits(a, b))]


def _build_relation(name, equations):
    bounds = tuple(max(abs(k), sum(map(abs, coeff))) for coeff, k in equations)
    start = tuple(-k for _, k in equations)
    symbols = []
    for digits in product(range(3), repeat=4):
        sums = tuple(sum(c*d for c, d in zip(coeff, digits)) for coeff, _ in equations)
        symbols.append((3*digits[0]+digits[1], 3*digits[2]+digits[3], sums))
    states = [start]
    ids = {start: 0}
    edges = []
    cursor = 0
    while cursor < len(states):
        carry = states[cursor]
        outgoing = []
        for x, y, sums in symbols:
            nums = tuple(c+s for c, s in zip(carry, sums))
            if any(c % 3 for c in nums):
                continue
            nxt = tuple(c//3 for c in nums)
            assert all(abs(c) <= bound for c, bound in zip(nxt, bounds))
            if nxt not in ids:
                ids[nxt] = len(states)
                states.append(nxt)
            outgoing.append((x, y, ids[nxt]))
        edges.append(outgoing)
        cursor += 1
    final = {i for i, carry in enumerate(states) if all(c == 0 for c in carry)}

    # Only states with an accepting continuation can witness a real transition.
    backwards = [[] for _ in states]
    for i, outgoing in enumerate(edges):
        for _, _, j in outgoing:
            backwards[j].append(i)
    live = set(final)
    todo = deque(final)
    while todo:
        for i in backwards[todo.popleft()]:
            if i not in live:
                live.add(i)
                todo.append(i)
    assert 0 in live
    order = sorted(live)
    remap = {old: new for new, old in enumerate(order)}
    return {
        "name": name,
        "equations": equations,
        "bounds": bounds,
        "states": [states[i] for i in order],
        "edges": [[(x, y, remap[j]) for x, y, j in edges[i] if j in live] for i in order],
        "final": {remap[i] for i in final},
        "initial": remap[0],
        "untrimmed_states": len(states),
    }


_RELATIONS = None


def relations():
    global _RELATIONS
    if _RELATIONS is None:
        _RELATIONS = [_build_relation(name, eqs) for name, eqs in BRANCHES]
    return _RELATIONS


def relation_accepts(a, b, c, d):
    """Exercise the constructed automata on one concrete tuple (for audits)."""
    left, right = paired_digits(a, b), paired_digits(c, d)
    length = max(len(left), len(right))
    left += [0]*(length-len(left))
    right += [0]*(length-len(right))
    names = []
    for rel in relations():
        q = rel["initial"]
        for x, y in zip(left, right):
            found = [j for xx, yy, j in rel["edges"][q] if x == xx and y == yy]
            if not found:
                q = None
                break
            assert len(found) == 1
            q = found[0]
        if q in rel["final"]:
            names.append(rel["name"])
    return names


def _validate(dfa):
    if "start" in dfa and dfa["start"] != 0:
        raise ValueError("This certificate format fixes the initial state at zero")
    transitions = dfa["transitions"]
    accepting = dfa["accepting"]
    n = len(transitions)
    if n == 0 or len(accepting) != n:
        raise ValueError("DFA needs at least one state and one acceptance flag per state")
    for row in transitions:
        if len(row) != 9 or any(type(q) is not int or not 0 <= q < n for q in row):
            raise ValueError("Each DFA row needs nine integer destinations in range")
    if any(type(x) is not bool for x in accepting):
        raise ValueError("Acceptance flags must be booleans")
    return transitions, accepting, n


def _halt_witness(transitions, accepting):
    # Exactly a=1, b=1 mod 3: initial symbol (1,1), then symbols (0,db).
    start = transitions[0][4]
    parents = {start: None}
    todo = deque([start])
    while todo:
        q = todo.popleft()
        if accepting[q]:
            suffix = []
            while parents[q] is not None:
                q, symbol = parents[q]
                suffix.append(symbol)
            word = [4]+list(reversed(suffix))
            return {"ok": False, "kind": "halt", "state": decode(word), "word": word}
        for symbol in range(3):
            nxt = transitions[q][symbol]
            if nxt not in parents:
                parents[nxt] = q, symbol
                todo.append(nxt)
    return None


def _closure_witness(dfa, rel, budget):
    transitions, accepting, n = _validate(dfa)
    start = rel["initial"]*n*n
    parents = {start: None}
    todo = deque([start])
    while todo:
        key = todo.popleft()
        ri, pair = divmod(key, n*n)
        qi, qo = divmod(pair, n)
        if ri in rel["final"] and accepting[qi] and not accepting[qo]:
            source_word, target_word = [], []
            cursor = key
            while parents[cursor] is not None:
                cursor, source, target = parents[cursor]
                source_word.append(source)
                target_word.append(target)
            source_word.reverse()
            target_word.reverse()
            a, b = decode(source_word)
            c, d = decode(target_word)
            assert concrete_step(a, b) == (c, d)
            assert accepts(dfa, a, b) and not accepts(dfa, c, d)
            return {
                "ok": False, "kind": "closure", "branch": rel["name"],
                "state": (a, b), "successor": (c, d),
                "source_word": source_word, "target_word": target_word,
                "product_states": len(parents),
            }
        for source, target, rj in rel["edges"][ri]:
            qj, qk = transitions[qi][source], transitions[qo][target]
            nxt = (rj*n+qj)*n+qk
            if nxt not in parents:
                if budget is not None and len(parents) >= budget:
                    return {"ok": None, "kind": "limit", "branch": rel["name"],
                            "product_states": len(parents)}
                parents[nxt] = key, source, target
                todo.append(nxt)
    return {"ok": True, "kind": "branch_verified", "branch": rel["name"],
            "product_states": len(parents)}


def test(dfa, max_states=None):
    """Return an exact violation, full verification, or explicit resource limit.

    `max_states` optionally caps reachable product states *per branch*. `ok`
    is None on a cap, False for a violation, True only after exhaustive checks.
    Padding is checked on all states, including unreachable states. A padding
    failure is thus a rejected certificate, not necessarily a numeric witness.
    """
    transitions, accepting, n = _validate(dfa)
    if not accepting[0]:
        return {"ok": False, "kind": "initial", "state": (0, 0), "word": []}
    for q in range(n):
        q0 = transitions[q][0]
        if accepting[q] != accepting[q0]:
            return {"ok": False, "kind": "padding", "q": q, "q0": q0}
    bad = _halt_witness(transitions, accepting)
    if bad is not None:
        return bad
    counts = {}
    for rel in relations():
        result = _closure_witness(dfa, rel, max_states)
        if result["ok"] is not True:
            return result
        counts[rel["name"]] = result["product_states"]
    return {"ok": True, "kind": "verified", "dfa_states": n,
            "product_states_by_branch": counts}


def stats():
    return [{"name": rel["name"], "states": len(rel["states"]),
             "untrimmed_states": rel["untrimmed_states"],
             "edges": sum(map(len, rel["edges"])), "bounds": rel["bounds"]}
            for rel in relations()]


if __name__ == "__main__":
    if len(sys.argv) == 2 and sys.argv[1] == "--stats":
        print(json.dumps(stats(), indent=2))
    elif len(sys.argv) == 2:
        with open(sys.argv[1]) as handle:
            print(json.dumps(test(json.load(handle)), indent=2))
    else:
        raise SystemExit("usage: checker.py --stats | DFA.json")
