#!/usr/bin/env python3
"""Bounded ICE synthesis of padded paired-LSD-ternary DFA safety candidates.

Optional dependency: z3-solver==5.4.1.0. The independent product checker lives
in sibling positional_checker.py. No result here is a Lean certificate.
Native UNSAT excludes only the requested finite state class under necessary
constraints; timeouts remain unresolved. A checker-verified candidate still
requires independent review and formalization before deciding the machine.

Examples from the repository root (use new output directories):
  python proofs/LucysMoonlight/positional_synth.py --check-results proofs/LucysMoonlight/positional_results.json
  python proofs/LucysMoonlight/positional_synth.py --states 4 --encoding boolean --seconds 110 --external-seconds 120 --seed-implications proofs/LucysMoonlight/positional_results.json --seed-trial array_four --output /tmp/lucy-positional-four

For a shared bounded sweep, add --max-states (at most8). Each size reuses exact
live edges and explicit halt negatives from the last size; the sweep stops on anything other than UNSAT.
The internal budget and parent-enforced wall budget are shared across sizes.
Linux/POSIX RLIMIT_AS caps each worker at2GiB. No query runs on import.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

PINNED_Z3_VERSION = '5.4.1.0'

def digits(a: int, b: int) -> tuple[int, ...]:
    if a < 0 or b < 0:
        raise ValueError('natural counters required')
    out = []
    while a or b:
        a, ar = divmod(a, 3)
        b, br = divmod(b, 3)
        out.append(3*ar+br)
    return tuple(out)


def member(dfa: dict, point) -> bool:
    q = 0
    for symbol in digits(*point):
        q = dfa['transitions'][q][symbol]
    return dfa['accepting'][q]


class ArrayLearner:
    def __init__(self, z3, states):
        self.z3, self.states = z3, states
        self.solver = z3.Solver()
        self.transition = z3.Array('transition', z3.IntSort(), z3.IntSort())
        self.accepting = z3.Array('accepting', z3.IntSort(), z3.BoolSort())
        for q in range(states):
            for symbol in range(9):
                nxt = z3.Select(self.transition, 9*q+symbol)
                self.solver.add(nxt >= 0, nxt < states)
            self.solver.add(z3.Select(self.accepting, q) ==
                            z3.Select(self.accepting, z3.Select(self.transition, 9*q)))
        self.prefixes = {(): z3.IntVal(0)}
        self.positive = set()
        self.negative = set()
        self.implications = set()
        self.add_positive((0, 0))

    def expression(self, point):
        word = digits(*point)
        prefix = ()
        current = self.prefixes[prefix]
        for symbol in word:
            prefix += (symbol,)
            if prefix not in self.prefixes:
                self.prefixes[prefix] = self.z3.Select(self.transition, 9*current+symbol)
            current = self.prefixes[prefix]
        return self.z3.Select(self.accepting, current)

    def add_positive(self, point):
        point = tuple(point)
        if point not in self.positive:
            self.positive.add(point)
            self.solver.add(self.expression(point))

    def add_negative(self, point):
        point = tuple(point)
        if point not in self.negative:
            self.negative.add(point)
            self.solver.add(self.z3.Not(self.expression(point)))

    def add_implication(self, source, target):
        source, target = tuple(source), tuple(target)
        edge = (source, target)
        if edge in self.implications:
            raise AssertionError('checker repeated a supposedly excluded implication')
        self.implications.add(edge)
        self.solver.add(self.z3.Implies(self.expression(source), self.expression(target)))

    def solve(self, seconds):
        self.solver.set(timeout=max(1, int(seconds*1000)))
        result = self.solver.check()
        if result != self.z3.sat:
            return str(result), None
        model = self.solver.model()
        dfa = {
            'start': 0,
            'transitions': [[model.eval(self.z3.Select(self.transition, 9*q+s),
                                       model_completion=True).as_long()
                             for s in range(9)] for q in range(self.states)],
            'accepting': [self.z3.is_true(model.eval(self.z3.Select(self.accepting, q),
                                                    model_completion=True))
                          for q in range(self.states)],
        }
        return 'sat', dfa

    def stats(self):
        return {'positive_points': len(self.positive), 'negative_points': len(self.negative),
                'implications': len(self.implications), 'word_prefixes': len(self.prefixes)}



class BooleanLearner(ArrayLearner):
    def __init__(self, z3, states):
        self.z3, self.states = z3, states
        self.solver = z3.Solver()
        self.transition = [[[z3.Bool(f't_{q}_{s}_{r}') for r in range(states)]
                            for s in range(9)] for q in range(states)]
        self.accepting = [z3.Bool(f'accept_{q}') for q in range(states)]
        for q in range(states):
            for symbol in range(9):
                self.solver.add(z3.PbEq([(x, 1) for x in self.transition[q][symbol]], 1))
            for r in range(states):
                self.solver.add(z3.Implies(self.transition[q][0][r],
                                           self.accepting[q] == self.accepting[r]))
        self.prefixes = {(): tuple(z3.BoolVal(q == 0) for q in range(states))}
        self.positive, self.negative, self.implications = set(), set(), set()
        self.add_positive((0, 0))
        self.add_negative((1, 1))
        if states >= 2:
            self.solver.add(self.transition[0][4][1], z3.Not(self.accepting[1]))

    def expression(self, point):
        prefix = ()
        current = self.prefixes[prefix]
        for symbol in digits(*point):
            prefix += (symbol,)
            if prefix not in self.prefixes:
                index = len(self.prefixes)
                child = tuple(self.z3.Bool(f'prefix_{index}_{r}') for r in range(self.states))
                self.solver.add(self.z3.PbEq([(x, 1) for x in child], 1))
                for q in range(self.states):
                    for r in range(self.states):
                        self.solver.add(self.z3.Or(self.z3.Not(current[q]),
                                                  self.z3.Not(self.transition[q][symbol][r]),
                                                  child[r]))
                self.prefixes[prefix] = child
            current = self.prefixes[prefix]
        return self.z3.Or([self.z3.And(current[q], self.accepting[q])
                           for q in range(self.states)])

    def solve(self, seconds):
        self.solver.set(timeout=max(1, int(seconds*1000)))
        result = self.solver.check()
        if result != self.z3.sat:
            return str(result), None
        model = self.solver.model()
        transition = []
        for q in range(self.states):
            row = []
            for symbol in range(9):
                choices = [r for r in range(self.states)
                           if self.z3.is_true(model.eval(self.transition[q][symbol][r],
                                                        model_completion=True))]
                assert len(choices) == 1
                row.append(choices[0])
            transition.append(row)
        return 'sat', {'start': 0, 'transitions': transition,
                       'accepting': [self.z3.is_true(model.eval(x, model_completion=True))
                                     for x in self.accepting]}


def load_seed_samples(path: Path | None, trial: str | None, step):
    if path is None:
        return [], []
    data = json.loads(path.read_text())
    if trial is not None:
        data = data['trials'][trial]
    negative = []
    for a, b in data['constraints']['negative']:
        if not (a == 1 and b >= 0 and b % 3 == 1):
            raise ValueError('seed negative is not an explicit natural halting state')
        negative.append((a, b))
    edges = []
    for source, target in data['constraints']['implications']:
        source, target = tuple(source), tuple(target)
        if step(source) != target:
            raise ValueError('seed implication is not an exact live transition')
        edges.append((source, target))
    return negative, edges


def seed_points(step):
    positive, point = [], (0, 0)
    for _ in range(32):
        positive.append(point)
        point = step(point)
        if point is None:
            raise AssertionError('unexpected halt in the small reached prefix')
    return positive, [(1, 3*q+1) for q in range(32)]


def check_recorded_results(path: Path):
    """Check all recorded concrete facts without importing Z3.

    This validates necessary sample constraints and counterexamples, not the
    historical solver's UNSAT judgments. It cannot establish finite-class
    impossibility or blank-tape safety by itself.
    """
    from search import step
    import positional_checker as checker
    data = json.loads(path.read_text())
    reached, _ = seed_points(step)
    counts = {}
    for name, trial in data['trials'].items():
        constraints = trial['constraints']
        for point in constraints['positive']:
            if tuple(point) not in reached:
                raise ValueError(f'{name}: unverified positive point')
        for a, b in constraints['negative']:
            if not (a == 1 and b >= 0 and b % 3 == 1):
                raise ValueError(f'{name}: negative point is not explicitly halting')
        for source, target in constraints['implications']:
            if step(tuple(source)) != tuple(target):
                raise ValueError(f'{name}: incorrect live edge')
        counts[name] = len(constraints['implications'])
        if 'last_candidate' in trial:
            result = checker.test(trial['last_candidate'])
            if result['ok'] is True:
                raise ValueError(f'{name}: unexpectedly verified historical rejected candidate')
    print(json.dumps({'scope': 'concrete sample facts and rejected candidates only; not UNSAT certificates',
                      'checked_implications_by_trial': counts}, indent=2))


def worker(args):
    import resource
    resource.setrlimit(resource.RLIMIT_AS, (2*1024**3, 2*1024**3))
    if args.solver_path:
        sys.path.insert(0, str(args.solver_path.resolve()))
    try:
        import z3
    except ImportError as error:
        raise SystemExit(f'Install optional z3-solver=={PINNED_Z3_VERSION}') from error
    if z3.get_full_version() != PINNED_Z3_VERSION:
        raise SystemExit(f'Expected Z3 {PINNED_Z3_VERSION}, got {z3.get_full_version()}')
    import positional_checker as checker
    from search import step
    began = time.monotonic()
    deadline = began + args.seconds
    learner = (BooleanLearner if args.encoding == 'boolean' else ArrayLearner)(z3, args.states)
    positive, negative = seed_points(step)
    for point in positive:
        learner.add_positive(point)
    for point in negative:
        learner.add_negative(point)
    retained_negative, retained_edges = load_seed_samples(args.seed_implications, args.seed_trial, step)
    for point in retained_negative:
        learner.add_negative(point)
    for source, target in retained_edges:
        learner.add_implication(source, target)
    args.output.mkdir(parents=True, exist_ok=True)
    summary = {
        'status': 'unresolved', 'states': args.states, 'encoding': args.encoding,
        'iteration_cap': args.iterations, 'time_budget_seconds': args.seconds,
        'address_limit_bytes': 2*1024**3, 'solver_version': z3.get_full_version(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'checker_sha256': hashlib.sha256(Path(checker.__file__).read_bytes()).hexdigest(),
        'iterations': [],
    }
    with (args.output/'iterations.jsonl').open('w') as log:
        for iteration in range(args.iterations):
            remaining = deadline-time.monotonic()
            if remaining <= 0:
                summary['stop'] = 'time_limit'
                break
            solve_started = time.monotonic()
            status, dfa = learner.solve(remaining)
            record = {'iteration': iteration, 'solver_status': status,
                      'solve_seconds': time.monotonic()-solve_started, **learner.stats()}
            if status != 'sat':
                summary['stop'] = ('no_dfa_of_this_size_satisfies_samples' if status == 'unsat'
                                   else 'solver_unknown')
                if status == 'unknown':
                    record['reason'] = learner.solver.reason_unknown()
            else:
                # Independently evaluate the extracted table on every learned fact.
                accepts = lambda point: checker.accepts(dfa, *point)
                if not all(accepts(p) for p in learner.positive):
                    raise AssertionError('extracted model violates a positive sample')
                if any(accepts(p) for p in learner.negative):
                    raise AssertionError('extracted model violates a negative sample')
                if any(accepts(p) and not accepts(q) for p, q in learner.implications):
                    raise AssertionError('extracted model violates an implication')
                (args.output/'last_candidate.json').write_text(json.dumps(dfa, indent=2)+'\n')
                check_started = time.monotonic()
                result = checker.test(dfa)
                record.update(check_seconds=time.monotonic()-check_started, check=result)
                kind = result['kind']
                if kind == 'verified':
                    summary['stop'] = 'native_checked_candidate'
                    summary['candidate_status'] = 'requires independent review and a formal certificate'
                elif kind == 'halt':
                    point = tuple(result['state'])
                    if not (point[0] == 1 and point[1] % 3 == 1 and accepts(point)):
                        raise AssertionError('incorrect halting counterexample')
                    learner.add_negative(point)
                elif kind == 'closure':
                    source, target = tuple(result['state']), tuple(result['successor'])
                    if step(source) != target or not accepts(source) or accepts(target):
                        raise AssertionError('incorrect live counterexample')
                    learner.add_implication(source, target)
                elif kind in ('initial', 'padding'):
                    raise AssertionError('extracted model violates learner constraints')
                else:
                    summary['stop'] = 'checker_unresolved'
            summary['iterations'].append(record)
            log.write(json.dumps(record)+'\n'); log.flush()
            print(json.dumps(record), flush=True)
            if 'stop' in summary:
                break
        else:
            summary['stop'] = 'iteration_limit'
    summary['total_seconds'] = time.monotonic()-began
    summary['final_samples'] = learner.stats()
    summary['constraints'] = {
        'positive': sorted(learner.positive), 'negative': sorted(learner.negative),
        'implications': sorted(learner.implications),
    }
    (args.output/'results.json').write_text(json.dumps(summary, indent=2)+'\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--states', type=int, default=4)
    parser.add_argument('--max-states', type=int)
    parser.add_argument('--encoding', choices=('array', 'boolean'), default='boolean')
    parser.add_argument('--seconds', type=float, default=110)
    parser.add_argument('--external-seconds', type=float, default=120)
    parser.add_argument('--iterations', type=int, default=2000)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--solver-path', type=Path)
    parser.add_argument('--seed-implications', type=Path,
                        help='seed results JSON; imports checked live implications AND explicit halt negatives')
    parser.add_argument('--seed-trial')
    parser.add_argument('--check-results', type=Path)
    parser.add_argument('--worker', action='store_true', help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.check_results:
        check_recorded_results(args.check_results)
        return
    upper = args.max_states if args.max_states is not None else args.states
    if not 1 <= args.states <= upper <= 8:
        parser.error('require 1 <= states <= max-states <= 8')
    if not 0 < args.seconds < args.external_seconds <= 120 or args.seconds > 110:
        parser.error('require 0 < seconds <= 110 and seconds < external-seconds <= 120')
    if args.iterations <= 0 or args.output is None:
        parser.error('positive iterations and --output are required')
    if args.seed_trial is not None and args.seed_implications is None:
        parser.error('--seed-trial requires --seed-implications')
    if sys.platform == 'win32':
        parser.error('this bounded runner requires POSIX resource limits')
    if args.worker:
        worker(args)
        return
    if args.output.exists() and any(args.output.iterdir()):
        parser.error('output directory must be new or empty')
    args.output.mkdir(parents=True, exist_ok=True)
    began = time.monotonic()
    deadline = began + args.seconds
    external = began + args.external_seconds
    seed, seed_trial = args.seed_implications, args.seed_trial
    summary = {'status': 'unresolved', 'states_requested': list(range(args.states, upper+1)),
               'internal_budget_seconds': args.seconds, 'external_budget_seconds': args.external_seconds,
               'address_limit_bytes': 2*1024**3, 'trials': []}
    for states in range(args.states, upper+1):
        remaining = deadline-time.monotonic()-0.5
        if remaining <= 0:
            summary['stop'] = 'shared_internal_budget'
            break
        output = args.output/f'states{states}'
        output.mkdir()
        command = [sys.executable, str(Path(__file__).resolve()), '--worker',
                   '--states', str(states), '--encoding', args.encoding,
                   '--seconds', str(remaining), '--external-seconds', str(args.external_seconds),
                   '--iterations', str(args.iterations), '--output', str(output/'worker')]
        if seed:
            command.extend(['--seed-implications', str(seed.resolve())])
        if seed_trial:
            command.extend(['--seed-trial', seed_trial])
        if args.solver_path:
            command.extend(['--solver-path', str(args.solver_path.resolve())])
        trial_began = time.monotonic()
        expired = False
        with (output/'stdout.log').open('w') as stdout, (output/'stderr.log').open('w') as stderr:
            process = subprocess.Popen(command, stdout=stdout, stderr=stderr)
            try:
                process.wait(timeout=max(0.001, external-time.monotonic()))
            except subprocess.TimeoutExpired:
                expired = True
                process.kill()
                process.wait()
        record = {'states': states, 'exit_code': process.returncode, 'external_timeout': expired,
                  'seconds': time.monotonic()-trial_began}
        result_path = output/'worker/results.json'
        if result_path.exists():
            result = json.loads(result_path.read_text())
            record.update(stop=result['stop'], final_samples=result['final_samples'])
        else:
            record['stop'] = 'worker_without_final_result'
        summary['trials'].append(record)
        (output/'exit.json').write_text(json.dumps(record, indent=2)+'\n')
        print(json.dumps(record), flush=True)
        if expired or process.returncode != 0 or record['stop'] != 'no_dfa_of_this_size_satisfies_samples':
            summary['stop'] = record['stop']
            break
        seed, seed_trial = result_path, None
    else:
        summary['stop'] = 'all_requested_sizes_unsat'
    summary['total_seconds'] = time.monotonic()-began
    (args.output/'results.json').write_text(json.dumps(summary, indent=2)+'\n')
    print(json.dumps(summary), flush=True)


if __name__ == '__main__':
    main()
