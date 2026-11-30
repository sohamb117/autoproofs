"""Native certificate checker for halting within one Moonlight main phase.

Unlike a safety invariant, this DFA may accept halting states. It must contain
the supplied checkpoint, exclude a=0 and (a=1,b%3=2), and be closed under the
three exact main transitions. The strictly decreasing natural first counter
then proves halting in at most its initial value. No outcome of a supplied
checkpoint, including the large committed checkpoint, is presumed.
"""

from collections import deque
from hashlib import sha256
from pathlib import Path
import argparse
import json

from positional_checker import (
    _validate, _closure_witness, accepts, concrete_step, decode, relations,
)


def load_checkpoint(path, index=-1):
    """Load existing exact data without copying its giant numeral elsewhere."""
    path = Path(path)
    record = json.loads(path.read_text())["checkpoints"][index]
    decimal = str(record["a"])
    digest = sha256(decimal.encode("ascii")).hexdigest()
    if digest != record["a_decimal_sha256"]:
        raise ValueError("Checkpoint decimal hash mismatch")
    a, b = int(decimal), int(record["b"])
    if a < 0 or b < 0:
        raise ValueError("Checkpoint counters must be natural numbers")
    return a, b, {"source": str(path), "macro_step": record["macro_step"],
                  "a_decimal_sha256": digest, "a_decimal_digits": len(decimal), "b": b}


def _forbidden_witness(transitions, accepting, prefix, kind):
    q = 0
    for symbol in prefix:
        q = transitions[q][symbol]
    parents = {q: None}
    todo = deque([q])
    while todo:
        q = todo.popleft()
        if accepting[q]:
            suffix = []
            while parents[q] is not None:
                q, symbol = parents[q]
                suffix.append(symbol)
            word = prefix+list(reversed(suffix))
            return {"ok": False, "kind": kind, "state": decode(word), "word": word}
        for symbol in range(3):
            nxt = transitions[q][symbol]
            if nxt not in parents:
                parents[nxt] = q, symbol
                todo.append(nxt)
    return None


def test(dfa, target_a, target_b=8, max_states=None):
    """Exact finite checks; `ok=None` denotes an explicit resource limit."""
    if type(target_a) is not int or type(target_b) is not int or target_a < 0 or target_b < 0:
        raise ValueError("Target counters must be natural numbers")
    transitions, accepting, n = _validate(dfa)
    for q in range(n):
        q0 = transitions[q][0]
        if accepting[q] != accepting[q0]:
            return {"ok": False, "kind": "padding", "q": q, "q0": q0}
    if not accepts(dfa, target_a, target_b):
        return {"ok": False, "kind": "initial", "state": (target_a, target_b)}
    # All a=0 words have only symbols (0,db), including the empty word.
    result = _forbidden_witness(transitions, accepting, [], "forbidden_zero")
    if result is not None:
        return result
    # a=1,b%3=2: initial symbol (1,2), then only symbols (0,db).
    result = _forbidden_witness(transitions, accepting, [5], "forbidden_reset")
    if result is not None:
        return result
    counts = {}
    for rel in relations():
        if rel["name"] not in ("main0", "main1", "main2"):
            continue
        result = _closure_witness(dfa, rel, max_states)
        if result["ok"] is not True:
            return result
        counts[rel["name"]] = result["product_states"]
    return {"ok": True, "kind": "verified_main_phase", "dfa_states": n,
            "product_states_by_branch": counts, "rank": "first counter a",
            "macro_step_bound": "at most the supplied first counter"}


def _branch_batch(dfa, rel, per_branch_limit, max_states):
    """One parent-path witness per distinct bad final product state."""
    transitions, accepting, n = _validate(dfa)
    start = rel['initial']*n*n
    parents = {start:None}
    todo = deque([start])
    witnesses = []
    reason = None
    while todo:
        key = todo.popleft()
        ri,pair = divmod(key,n*n)
        qi,qo = divmod(pair,n)
        if ri in rel['final'] and accepting[qi] and not accepting[qo]:
            left,right = [],[]
            cursor = key
            while parents[cursor] is not None:
                cursor,x,y = parents[cursor]
                left.append(x)
                right.append(y)
            left.reverse()
            right.reverse()
            source,target = decode(left),decode(right)
            assert concrete_step(*source) == target
            assert accepts(dfa,*source) and not accepts(dfa,*target)
            witnesses.append({'kind':'closure','branch':rel['name'],
                              'state':source,'successor':target,
                              'source_word':left,'target_word':right,
                              'product_state':[ri,qi,qo]})
            if len(witnesses) >= per_branch_limit:
                reason = 'witness_limit'
                break
        for x,y,rj in rel['edges'][ri]:
            nxt = (rj*n+transitions[qi][x])*n+transitions[qo][y]
            if nxt not in parents:
                if max_states is not None and len(parents) >= max_states:
                    reason = 'max_states'
                    break
                parents[nxt] = key,x,y
                todo.append(nxt)
        if reason is not None:
            break
    return witnesses, {'branch':rel['name'],'complete':reason is None,
                       'capped':reason is not None,'stop_reason':reason,
                       'product_states':len(parents),'witnesses':len(witnesses)}


def test_batch(dfa, target_a, target_b=8, per_branch_limit=32, max_states=None):
    """Collect bounded exact closure witnesses across all three main branches.

    A witness cap is conservative: even if it happens to be reached at the last
    bad state, that branch is reported incomplete. Verification requires all
    three searches to exhaust with zero bad final products. The original
    single-witness `test` API is unchanged.
    """
    if type(target_a) is not int or type(target_b) is not int or target_a < 0 or target_b < 0:
        raise ValueError('Target counters must be natural numbers')
    if type(per_branch_limit) is not int or per_branch_limit < 1:
        raise ValueError('per_branch_limit must be a positive integer')
    if max_states is not None and (type(max_states) is not int or max_states < 1):
        raise ValueError('max_states must be a positive integer or None')
    transitions,accepting,n = _validate(dfa)
    for q in range(n):
        q0 = transitions[q][0]
        if accepting[q] != accepting[q0]:
            return {'ok':False,'kind':'padding','q':q,'q0':q0}
    if not accepts(dfa,target_a,target_b):
        return {'ok':False,'kind':'initial','state':(target_a,target_b)}
    for prefix,kind in [([], 'forbidden_zero'),([5], 'forbidden_reset')]:
        result = _forbidden_witness(transitions,accepting,prefix,kind)
        if result is not None:
            return result
    witnesses,diagnostics = [],[]
    for rel in relations():
        if rel['name'] not in ('main0','main1','main2'):
            continue
        found,diagnostic = _branch_batch(dfa,rel,per_branch_limit,max_states)
        witnesses.extend(found)
        diagnostics.append(diagnostic)
    complete = all(d['complete'] for d in diagnostics)
    common = {'complete':complete,'capped':not complete,
              'branch_diagnostics':diagnostics}
    if witnesses:
        return {'ok':False,'kind':'closure_batch','witnesses':witnesses,**common}
    if not complete:
        return {'ok':None,'kind':'limit','witnesses':[],**common}
    return {'ok':True,'kind':'verified_main_phase','dfa_states':n,
            'product_states_by_branch':{d['branch']:d['product_states'] for d in diagnostics},
            'rank':'first counter a',
            'macro_step_bound':'at most the supplied first counter',**common}


def finite_set_dfa(points):
    """Exact padded finite-set DFA, used to test known short phase fixtures.

    A state holds possible residual pairs after the digits already read.
    It accepts iff (0,0) is among those residuals. This construction does not
    extrapolate a finite trace to any other configuration.
    """
    start = tuple(sorted(set(points)))
    if any(a < 0 or b < 0 for a,b in start):
        raise ValueError("Finite-set points must be natural pairs")
    states = [start]
    ids = {start: 0}
    transitions = []
    cursor = 0
    while cursor < len(states):
        row = []
        for symbol in range(9):
            da,db = divmod(symbol,3)
            nxt = tuple(sorted({(a//3,b//3) for a,b in states[cursor]
                                if a%3 == da and b%3 == db}))
            if nxt not in ids:
                ids[nxt] = len(states)
                states.append(nxt)
            row.append(ids[nxt])
        transitions.append(row)
        cursor += 1
    return {"transitions": transitions,
            "accepting": [(0,0) in residuals for residuals in states], "start": 0}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--target", type=int)
    group.add_argument("--checkpoint-file")
    parser.add_argument("--checkpoint-index", type=int, default=-1)
    parser.add_argument("--max-states", type=int)
    args = parser.parse_args()
    if args.checkpoint_file:
        a,b,metadata = load_checkpoint(args.checkpoint_file,args.checkpoint_index)
    else:
        a,b,metadata = args.target,8,{"a":args.target,"b":8}
    result = test(json.loads(Path(args.certificate).read_text()),a,b,args.max_states)
    result["target"] = metadata
    print(json.dumps(result,indent=2))
