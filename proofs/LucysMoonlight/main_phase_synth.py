#!/usr/bin/env python3
"""Bounded positional-DFA synthesis for halting within one main phase.

The supplied target is the sole required positive seed; a candidate may contain
other states. It must exclude every zero/reset boundary and be closed under
all three main branches. Halting states are allowed. A checked candidate plus
the decreasing first-counter rank would establish phase halting; this native
tool alone is not a Lean proof.
Timeouts and small-class UNSAT results do not decide the actual target.

Optional solver dependency: z3-solver==5.4.1.0. Construction and solving share
the internal deadline; a parent process enforces the external wall deadline.
Each worker has a 2 GiB POSIX address-space cap. The compact prefix trie uses
(parent-node,symbol) keys, avoiding quadratic storage of the 6,083-digit seed.

Examples from the repository root, using new output directories:
  python proofs/LucysMoonlight/main_phase_synth.py --check-results proofs/LucysMoonlight/main_phase_results.json
  python proofs/LucysMoonlight/main_phase_synth.py --first-state 2 --last-state 6 --seconds 110 --external-seconds 120 --seed-edges proofs/LucysMoonlight/positional_results.json --seed-trial boolean_six_resume --output /tmp/lucy-main-phase
  python proofs/LucysMoonlight/main_phase_synth.py --first-state 4 --last-state 5 --batch-per-branch 32 --target-state-one --seed-edges proofs/LucysMoonlight/main_phase_results.json --seed-trial batched_four_five --output /tmp/lucy-main-phase-continue
  python proofs/LucysMoonlight/main_phase_synth.py --first-state 5 --last-state 6 --batch-per-branch 32 --target-state-one --pumping-accepting-bound --negative-corpus proofs/LucysMoonlight/main_phase_negative_samples.json --seed-edges proofs/LucysMoonlight/main_phase_results.json --seed-trial batched_four_five --output /tmp/lucy-main-phase-negative-corpus

The seed loader reuses only independently checked main-branch implications.
It never imports positive or negative samples from the nonhalting search.
The optional --negative-corpus independently regenerates proven checkpoint
rejections inside the shared deadline. It adds no positive samples and does
not duplicate the corpus rows in each trial record.
With all 27 verified completions of the target's first eight ternary digits,
--pumping-accepting-bound adds the necessary bound of at most s-4 accepting
states in an s-state DFA. The flag checks its numerical premises before use.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import sys
import time

class BuildTimeout(Exception):
    pass

def digits(a, b):
    if a < 0 or b < 0:
        raise ValueError('natural counters required')
    while a or b:
        a, ad = divmod(a, 3)
        b, bd = divmod(b, 3)
        yield (3 * ad + bd)

def is_main(point):
    a, b = point
    return a >= 2 or (a == 1 and b % 3 == 0)

def validate_pumping_assumptions(a, b, target_state_one, negative_points):
    """Require all numerical premises of the optional accepting-state bound."""
    required = {(3906 + 6561*q, 8) for q in range(27)}
    if not (target_state_one and b == 8 and a >= 6561 and a % 6561 == 3906
            and required.issubset(negative_points)):
        raise ValueError('Pumping optimization requires the verified target prefix, endpoint pin, and all 27 negative completions')

def validate_sample_labels(dfa, positive_points, negative_points):
    """Independently replay required labels on an extracted finite model."""
    from positional_checker import accepts
    if any(not accepts(dfa, *point) for point in positive_points):
        raise ValueError('Candidate rejects a required positive seed')
    if any(accepts(dfa, *point) for point in negative_points):
        raise ValueError('Candidate accepts a negative checkpoint sample')

class MainLearner:
    """One-hot finite DFA with exact regular reset-boundary exclusion.

    The zero mask contains start0; the reset mask contains delta(0,5).
    Both masks close under symbols0/1/2 and contain only rejecting states.
    Hence all a=0 and all a=1,b mod3=2 words reject. No halt word is banned.
    Because start0 rejects and the target accepts, naming an accepting state1
    loses no candidate; it does not force every accepted word to end there.
    """

    def __init__(self, z3, states, deadline):
        self.z3, self.states, self.deadline = (z3, states, deadline)
        self.solver = z3.Solver()
        self.transition = [[[z3.Bool(f't_{q}_{s}_{r}') for r in range(states)] for s in range(9)] for q in range(states)]
        self.accepting = [z3.Bool(f'a_{q}') for q in range(states)]
        zero = [z3.Bool(f'z_{q}') for q in range(states)]
        reset = [z3.Bool(f'r_{q}') for q in range(states)]
        self.solver.add(zero[0])
        for q in range(states):
            for symbol in range(9):
                self.solver.add(z3.PbEq([(x, 1) for x in self.transition[q][symbol]], 1))
            self.solver.add(z3.Implies(zero[q], z3.Not(self.accepting[q])))
            self.solver.add(z3.Implies(reset[q], z3.Not(self.accepting[q])))
            self.solver.add(z3.Implies(self.transition[0][5][q], reset[q]))
            for r in range(states):
                self.solver.add(z3.Implies(self.transition[q][0][r], self.accepting[q] == self.accepting[r]))
                for symbol in range(3):
                    self.solver.add(z3.Or(z3.Not(zero[q]), z3.Not(self.transition[q][symbol][r]), zero[r]))
                    self.solver.add(z3.Or(z3.Not(reset[q]), z3.Not(self.transition[q][symbol][r]), reset[r]))
        if states >= 2:
            self.solver.add(self.accepting[1])
        self.nodes = [tuple((z3.BoolVal(q == 0) for q in range(states)))]
        self.children = {}
        self.expressions = {}
        self.word_nodes = {}
        self.positive = set()
        self.negative = set()
        self.implications = set()
        self.build_checks = 0

    def expression(self, point):
        point = tuple(point)
        if point in self.expressions:
            return self.expressions[point]
        node = 0
        for symbol in digits(*point):
            self.build_checks += 1
            if self.build_checks % 32 == 0 and time.monotonic() >= self.deadline:
                raise BuildTimeout('shared deadline while constructing word constraints')
            edge = (node, symbol)
            if edge not in self.children:
                index = len(self.nodes)
                child = tuple((self.z3.Bool(f'p_{index}_{r}') for r in range(self.states)))
                self.solver.add(self.z3.PbEq([(x, 1) for x in child], 1))
                current = self.nodes[node]
                for q in range(self.states):
                    for r in range(self.states):
                        self.solver.add(self.z3.Or(self.z3.Not(current[q]), self.z3.Not(self.transition[q][symbol][r]), child[r]))
                self.children[edge] = index
                self.nodes.append(child)
            node = self.children[edge]
        result = self.z3.Or([self.z3.And(self.nodes[node][q], self.accepting[q]) for q in range(self.states)])
        self.expressions[point] = result
        self.word_nodes[point] = node
        return result

    def add_positive(self, point):
        point = tuple(point)
        if point not in self.positive:
            expression = self.expression(point)
            self.solver.add(expression)
            self.positive.add(point)

    def pin_target_state_one(self, point):
        """Rename the one supplied target's accepting endpoint to state1.

        Start0 rejects and the target accepts, so its endpoint differs from0.
        This fixes only that endpoint, not the endpoints of every positive word.
        """
        self.add_positive(point)
        self.solver.add(self.nodes[self.word_nodes[tuple(point)]][1])

    def add_negative(self, point):
        """Reject one independently validated main-phase checkpoint sample."""
        point = tuple(point)
        if point not in self.negative:
            expression = self.expression(point)
            self.solver.add(self.z3.Not(expression))
            self.negative.add(point)

    def restrict_accepting_bound(self):
        """The 27 negative completions force at least four rejecting states."""
        if self.states < 5:
            raise ValueError('The pumping exclusion already rules out fewer than five states')
        self.solver.add(self.z3.PbLe([(flag, 1) for flag in self.accepting], self.states - 4))

    def add_implication(self, source, target):
        source, target = (tuple(source), tuple(target))
        if (source, target) in self.implications:
            return
        expression = self.z3.Implies(self.expression(source), self.expression(target))
        self.solver.add(expression)
        self.implications.add((source, target))

    def solve(self):
        remaining = self.deadline - time.monotonic()
        if remaining <= 0:
            return ('unknown', None)
        self.solver.set(timeout=max(1, int(remaining * 1000)))
        status = self.solver.check()
        if status != self.z3.sat:
            return (str(status), None)
        model = self.solver.model()
        transitions = []
        for q in range(self.states):
            row = []
            for symbol in range(9):
                destinations = [r for r in range(self.states) if self.z3.is_true(model.eval(self.transition[q][symbol][r], model_completion=True))]
                assert len(destinations) == 1
                row.append(destinations[0])
            transitions.append(row)
        return ('sat', {'start': 0, 'transitions': transitions, 'accepting': [self.z3.is_true(model.eval(a, model_completion=True)) for a in self.accepting]})

    def stats(self):
        return {'positive_points': len(self.positive), 'negative_points': len(self.negative),
                'main_implications': len(self.implications), 'trie_nodes': len(self.nodes)}

def load_main_edges(path, trial, step):
    """Read only exact main edges; ignore the other task's labeled samples."""
    if path is None:
        return set()
    data = json.loads(path.read_text())
    if trial is not None:
        if trial in data.get('additional_checkpoint_trials', {}):
            data = data['additional_checkpoint_trials'][trial]['trials'][-1]
        else:
            data = data['trials'][trial]
    elif 'actual_checkpoint_trial' in data:
        data = data['actual_checkpoint_trial']['trials'][-1]
    constraints = data['constraints']
    edges = constraints.get('main_implications', constraints.get('implications', []))
    retained = set()
    for source, target in edges:
        source, target = (tuple(source), tuple(target))
        if is_main(source):
            if step(source) != target:
                raise ValueError('Seed main implication differs from the exact transition')
            retained.add((source, target))
    return retained

def validated_counterexample_edges(dfa, witnesses, step):
    """Validate every returned witness before adding any batch constraint."""
    def accepts(point):
        state = 0
        for symbol in digits(*point):
            state = dfa['transitions'][state][symbol]
        return dfa['accepting'][state]

    edges = []
    seen = set()
    for witness in witnesses:
        source, target = tuple(witness['state']), tuple(witness['successor'])
        if not is_main(source) or step(source) != target:
            raise AssertionError('Batch contains a non-main or incorrect live edge')
        if not accepts(source) or accepts(target):
            raise AssertionError('Batch edge does not refute the supplied candidate')
        edge = (source, target)
        if edge not in seen:
            seen.add(edge)
            edges.append(edge)
    if not edges:
        raise AssertionError('Closure counterexample batch must not be empty')
    return edges

def check_results(path, checkpoint):
    """Replay facts and saved candidates; do not certify solver judgments."""
    import main_phase_checker as checker
    from search import step
    data = json.loads(path.read_text())
    a, b, metadata = checker.load_checkpoint(checkpoint)
    runs = {'original': data['actual_checkpoint_trial']}
    runs.update(data.get('additional_checkpoint_trials', {}))
    reports = []
    for name, trial in runs.items():
        if metadata['a_decimal_sha256'] != trial['target']['a_decimal_sha256']:
            raise ValueError('Artifact target differs from the supplied checkpoint')
        negative_points = ()
        if trial.get('negative_corpus') is not None:
            from main_phase_negatives import load_corpus
            reference = trial['negative_corpus']
            negative_points, regenerated = load_corpus(path.parent / reference['file'])
            if regenerated != reference:
                raise ValueError('Negative corpus reference disagrees with its exact regeneration')
        for record in trial['trials']:
            facts = record['constraints']
            if facts['positive'] != [[a, b]]:
                raise ValueError('Expected the actual checkpoint as the sole positive seed')
            for x, y in facts['main_implications']:
                if not is_main(x) or step(tuple(x)) != tuple(y):
                    raise ValueError('Invalid recorded main implication')
            if 'last_candidate' in record:
                validate_sample_labels(record['last_candidate'], [(a, b)], negative_points)
                outcome = checker.test(record['last_candidate'], a, b)
                expected_verified = record['stop'] == 'native_verified_main_phase_candidate'
                if (outcome['ok'] is True) != expected_verified:
                    raise ValueError('Saved candidate disagrees with its recorded checker result')
            reports.append({'run': name, 'states': record['states'],
                            'main_edges': len(facts['main_implications'])})
    for name, snapshot in data['historical_source_snapshots'].items():
        if hashlib.sha256(snapshot['text'].encode()).hexdigest() != snapshot['sha256']:
            raise ValueError('Historical source snapshot hash mismatch: ' + name)
    print(json.dumps({'scope': 'concrete replay only; not UNSAT/UNKNOWN certificates', 'checked': reports}, indent=2))

def worker(args):
    assert not args.output.exists()
    args.output.mkdir(parents=True)
    began = time.monotonic()
    deadline = began + args.seconds
    resource.setrlimit(resource.RLIMIT_AS, (2 * 1024 ** 3, 2 * 1024 ** 3))
    if args.solver_path:
        sys.path.insert(0, str(args.solver_path.resolve()))
    try:
        import z3
    except ImportError as error:
        raise SystemExit('Install optional z3-solver==5.4.1.0') from error
    if z3.get_full_version() != '5.4.1.0':
        raise SystemExit('Expected pinned Z3 5.4.1.0')
    import main_phase_checker as checker
    from search import step
    if args.target_a is None:
        a, b, metadata = checker.load_checkpoint(args.checkpoint)
    else:
        a, b, metadata = (args.target_a, args.target_b, {'a': args.target_a, 'b': args.target_b})
    positive = [(a, b)]
    retained = load_main_edges(args.seed_edges, args.seed_trial, step)
    negative_points, negative_reference = (), None
    corpus_started = time.monotonic()
    if args.negative_corpus is not None:
        from main_phase_negatives import load_corpus
        negative_points, negative_reference = load_corpus(args.negative_corpus)
        if (a, b) in negative_points:
            raise ValueError('The supplied positive target is a proven negative checkpoint')
    corpus_seconds = time.monotonic() - corpus_started
    if args.pumping_accepting_bound:
        validate_pumping_assumptions(a, b, args.target_state_one, negative_points)
    result = {'status': 'unresolved', 'certificate_kind': 'main-phase halting by decreasing first counter', 'target': metadata, 'target_ternary_digits': sum((1 for _ in digits(a, b))), 'positive_seed_policy': 'target only; no blank-prefix or earlier-phase positives', 'negative_policy': 'exact regular exclusion of all a=0 and all a=1,b%3=2; halting states allowed', 'internal_seconds': args.seconds, 'address_limit_bytes': 2 * 1024 ** 3, 'solver_version': z3.get_full_version(), 'seed_main_edges': len(retained), 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'checker_sha256': hashlib.sha256(Path(checker.__file__).read_bytes()).hexdigest(), 'trials': []}
    result['batch_per_branch'] = args.batch_per_branch
    result['target_state_one'] = args.target_state_one
    result['negative_corpus'] = negative_reference
    result['negative_corpus_regeneration_seconds'] = corpus_seconds
    result['pumping_accepting_bound'] = args.pumping_accepting_bound
    for states in range(args.first_state, args.last_state + 1):
        folder = args.output / f'states{states}'
        folder.mkdir()
        trial = {'states': states, 'status': 'unresolved', 'iterations': []}
        start = time.monotonic()
        learner = None
        try:
            learner = MainLearner(z3, states, deadline)
            for point in positive:
                learner.add_positive(point)
            if args.target_state_one:
                learner.pin_target_state_one((a, b))
            if args.pumping_accepting_bound:
                learner.restrict_accepting_bound()
                trial['accepting_state_upper_bound'] = states - 4
            for source, target in sorted(retained):
                learner.add_implication(source, target)
            for point in negative_points:
                learner.add_negative(point)
            trial['build_seconds'] = time.monotonic() - start
            for iteration in range(2000):
                solve_started = time.monotonic()
                status, dfa = learner.solve()
                record = {'iteration': iteration, 'solver_status': status, 'solve_seconds': time.monotonic() - solve_started, **learner.stats()}
                if status != 'sat':
                    trial['stop'] = 'class_unsat' if status == 'unsat' else 'solver_unknown'
                    if status == 'unknown':
                        record['reason'] = learner.solver.reason_unknown()
                else:
                    (folder / 'last_candidate.json').write_text(json.dumps(dfa, indent=2) + '\n')
                    accepts = lambda p: checker.accepts(dfa, *p)
                    validate_sample_labels(dfa, learner.positive, learner.negative)
                    assert all((not accepts(x) or accepts(y) for x, y in learner.implications))
                    if args.pumping_accepting_bound:
                        assert sum(dfa['accepting']) <= states - 4
                    if args.target_state_one:
                        target_state = 0
                        for symbol in digits(a, b):
                            target_state = dfa['transitions'][target_state][symbol]
                        assert target_state == 1
                    check_started = time.monotonic()
                    if args.batch_per_branch:
                        outcome = checker.test_batch(dfa, a, b,
                                                     per_branch_limit=args.batch_per_branch)
                    else:
                        outcome = checker.test(dfa, a, b)
                    record.update(check=outcome, check_seconds=time.monotonic() - check_started)
                    if outcome['kind'] == 'verified_main_phase':
                        trial['stop'] = 'native_verified_main_phase_candidate'
                        result['candidate_scope'] = 'requires independent audit and formal automata certificate'
                    elif outcome['kind'] in ('closure', 'closure_batch'):
                        witnesses = ([outcome] if outcome['kind'] == 'closure'
                                     else outcome['witnesses'])
                        edges = validated_counterexample_edges(dfa, witnesses, step)
                        record['validated_batch_edges'] = len(edges)
                        before = len(learner.implications)
                        try:
                            for x, y in edges:
                                learner.add_implication(x, y)
                        except BuildTimeout as error:
                            trial['stop'] = 'construction_time_limit'
                            trial['reason'] = str(error)
                        record['new_main_edges'] = len(learner.implications) - before
                    elif outcome['kind'] in ('forbidden_zero', 'forbidden_reset', 'initial', 'padding'):
                        raise AssertionError('candidate violated encoded exact language constraints: ' + str(outcome))
                    else:
                        trial['stop'] = 'checker_unresolved'
                trial['iterations'].append(record)
                with (folder / 'iterations.jsonl').open('a') as log:
                    log.write(json.dumps(record) + '\n')
                print(json.dumps({'states': states, **record}), flush=True)
                if 'stop' in trial:
                    break
            else:
                trial['stop'] = 'iteration_limit'
        except BuildTimeout as error:
            trial['stop'] = 'construction_time_limit'
            trial['reason'] = str(error)
        trial['seconds'] = time.monotonic() - start
        if learner is not None:
            trial['final_samples'] = learner.stats()
            trial['constraints'] = {'positive': sorted(learner.positive), 'main_implications': sorted(learner.implications)}
            if negative_reference is not None:
                trial['constraints']['negative_corpus_sha256'] = negative_reference['file_sha256']
                trial['constraints']['negative_corpus_points_added'] = len(learner.negative)
                trial['constraints']['negative_corpus_complete'] = len(learner.negative) == len(negative_points)
            retained = learner.implications
        (folder / 'results.json').write_text(json.dumps(trial, indent=2) + '\n')
        result['trials'].append(trial)
        if trial['stop'] != 'class_unsat':
            result['stop'] = trial['stop']
            break
    else:
        result['stop'] = 'all_requested_classes_unsat'
    result['total_seconds'] = time.monotonic() - began
    (args.output / 'results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'trials'}), flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--seconds', type=float, default=110)
    parser.add_argument('--external-seconds', type=float, default=120)
    parser.add_argument('--first-state', type=int, default=2)
    parser.add_argument('--last-state', type=int, default=6)
    parser.add_argument('--checkpoint', type=Path, default=Path(__file__).with_name('checkpoints.json'))
    parser.add_argument('--seed-edges', type=Path)
    parser.add_argument('--seed-trial')
    parser.add_argument('--target-a', type=int)
    parser.add_argument('--target-b', type=int, default=8)
    parser.add_argument('--solver-path', type=Path)
    parser.add_argument('--negative-corpus', type=Path,
                        help='exactly regenerate and load negative checkpoint samples inside the shared budget')
    parser.add_argument('--batch-per-branch', type=int, default=0,
                        help='0 uses one witness; 1..32 batches up to this many per main branch')
    parser.add_argument('--target-state-one', action='store_true',
                        help='rename the supplied target accepting endpoint to state1')
    parser.add_argument('--pumping-accepting-bound', action='store_true',
                        help='use the verified 27-negative pumping consequence: at least four states reject')
    parser.add_argument('--check-results', type=Path)
    parser.add_argument('--worker', action='store_true', help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.check_results:
        check_results(args.check_results, args.checkpoint)
        return
    if not 0 < args.seconds <= 110 or not args.seconds < args.external_seconds <= 120:
        parser.error('require 0 < seconds <= 110 and seconds<external-seconds<=120')
    if not 2 <= args.first_state <= args.last_state <= 6:
        parser.error('require 2 <= first-state <= last-state <= 6')
    if not 0 <= args.batch_per_branch <= 32:
        parser.error('require 0 <= batch-per-branch <= 32')
    if args.pumping_accepting_bound and args.first_state < 5:
        parser.error('the pumping bound requires starting at five or more states')
    if args.target_b < 0 or (args.target_a is not None and args.target_a < 0):
        parser.error('target counters must be natural numbers')
    if args.seed_trial is not None and args.seed_edges is None:
        parser.error('--seed-trial requires --seed-edges')
    if args.output is None:
        parser.error('--output is required for a bounded search')
    if args.worker:
        worker(args)
        return
    if args.output.exists():
        parser.error('output directory must be new')
    args.output.mkdir(parents=True)
    command = [sys.executable, str(Path(__file__).resolve()), '--worker', '--output', str(args.output / 'worker'), '--seconds', str(args.seconds), '--external-seconds', str(args.external_seconds), '--first-state', str(args.first_state), '--last-state', str(args.last_state), '--checkpoint', str(args.checkpoint.resolve()), '--target-b', str(args.target_b)]
    command.extend(['--batch-per-branch', str(args.batch_per_branch)])
    if args.target_state_one:
        command.append('--target-state-one')
    if args.pumping_accepting_bound:
        command.append('--pumping-accepting-bound')
    if args.seed_edges:
        command.extend(['--seed-edges', str(args.seed_edges.resolve())])
    if args.seed_trial:
        command.extend(['--seed-trial', args.seed_trial])
    if args.target_a is not None:
        command.extend(['--target-a', str(args.target_a)])
    if args.solver_path:
        command.extend(['--solver-path', str(args.solver_path.resolve())])
    if args.negative_corpus:
        command.extend(['--negative-corpus', str(args.negative_corpus.resolve())])
    files = {'source': Path(__file__), 'checkpoint': args.checkpoint}
    if args.seed_edges:
        files['seed_edges'] = args.seed_edges
    if args.negative_corpus:
        files['negative_corpus'] = args.negative_corpus
    plan = {'command': command, 'internal_seconds': args.seconds, 'external_seconds': args.external_seconds, 'address_limit_bytes': 2 * 1024 ** 3, 'positive_seed_policy': 'supplied target only', 'source_and_input_sha256': {k: hashlib.sha256(v.read_bytes()).hexdigest() for k, v in files.items()}}
    (args.output / 'plan.json').write_text(json.dumps(plan, indent=2) + '\n')
    began = time.monotonic()
    expired = False
    with (args.output / 'stdout.log').open('w') as stdout, (args.output / 'stderr.log').open('w') as stderr:
        process = subprocess.Popen(command, stdout=stdout, stderr=stderr)
        try:
            process.wait(timeout=args.external_seconds)
        except subprocess.TimeoutExpired:
            expired = True
            process.kill()
            process.wait()
    result = {'status': 'unresolved', 'exit_code': process.returncode, 'external_timeout': expired, 'elapsed_seconds': time.monotonic() - began, 'external_seconds': args.external_seconds}
    (args.output / 'exit.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))
    if expired or process.returncode != 0:
        raise SystemExit(1)
if __name__ == '__main__':
    main()
