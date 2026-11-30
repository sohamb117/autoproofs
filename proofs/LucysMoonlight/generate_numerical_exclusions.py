"""Generate bounded kernel-checkable orbit segments for 27 numerical exclusions.

Python computes untrusted endpoint numerals. Every segment equality and every
boundary condition is independently checked in the generated Lean modules.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys


def generate(source, output_dir, chunk_steps=1000, segments_per_module=4):
    if not 1 <= chunk_steps <= 1000 or not 1 <= segments_per_module <= 4:
        raise ValueError('Use at most 1000 steps/segment and four segments/module')
    raw = source.read_bytes()
    record = json.loads(raw)
    rows = record['rows']
    if len(rows) != 27 or any(row['q'] != q or row['fuel'] != 3906+6561*q
                              for q, row in enumerate(rows)):
        raise ValueError('Expected exactly the specified 27 fuels')
    last = max(row['main_steps'] for row in rows)
    if last != 104817:
        raise ValueError('Unexpected total iteration bound')
    cuts = sorted({0, last, *range(chunk_steps, last, chunk_steps),
                   *(row['main_steps'] for row in rows)})
    cut_set = set(cuts)
    states = {}
    n, weight = 4, 0
    residues = bytearray()
    for step in range(last+1):
        if step in cut_set:
            states[step] = (n, weight)
        quotient, residue = divmod(n, 3)
        residues.append(residue)
        n = 8*quotient+(3, 11, 12)[residue]
        weight += 1 if residue == 0 else 2
    if sha256(residues).hexdigest() != record['verified_residue_prefix_sha256']:
        raise ValueError('Independent residue-prefix hash mismatch')
    for row in rows:
        n, weight = states[row['main_steps']]
        if weight != row['cost'] or n % 3 != row['n_mod3']:
            raise ValueError('Independent endpoint mismatch')
        if not (row['fuel'] == weight or
                (row['fuel'] == weight+1 and n % 3 == 1)):
            raise ValueError('This row is not an excluded main boundary')
    output_dir.mkdir(parents=True, exist_ok=True)
    chunk_dir = output_dir/'NumericalExclusions'
    chunk_dir.mkdir(exist_ok=True)
    source_hash = sha256(raw).hexdigest()
    header = (f'-- Source JSON SHA-256: {source_hash}\n'
              '-- Generated endpoint numerals are untrusted until kernel-checked.\n')
    names = []
    for group, first in enumerate(range(1, len(cuts), segments_per_module)):
        name = f'Chunk{group:03d}'
        previous = ('proofs.LucysMoonlight.JointOrbit' if group == 0 else
                    f'proofs.LucysMoonlight.NumericalExclusions.Chunk{group-1:03d}')
        text = [header, f'import {previous}',
                'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
                'namespace Autoproofs.LucysMoonlight.NumericalExclusions',
                'open JointOrbit']
        if group == 0:
            text += ['def state000 : Nat × Nat := (4,0)',
                     'theorem checkpoint000 : iterate 0 (4,0) = state000 := rfl']
        for index in range(first, min(first+segments_per_module, len(cuts))):
            cut, prev = cuts[index], cuts[index-1]
            n, weight = states[cut]
            current, before = f'{index:03d}', f'{index-1:03d}'
            text += [
                f'def state{current} : Nat × Nat := ({n},{weight})',
                f'theorem segment{current} : iterate {cut-prev} state{before} = state{current} := by decide +kernel',
                f'''theorem checkpoint{current} : iterate {cut} (4,0) = state{current} := by
  change iterate ({prev}+{cut-prev}) (4,0) = state{current}
  rw [iterate_add,checkpoint{before},segment{current}]''']
        text += ['end Autoproofs.LucysMoonlight.NumericalExclusions']
        path = chunk_dir/f'{name}.lean'
        path.write_text('\n\n'.join(text)+'\n')
        names.append(path.name)
    final = [header,
             f'import proofs.LucysMoonlight.NumericalExclusions.{names[-1][:-5]}',
             'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
             '''/-! These numerical exclusions rule out membership in any
main-phase certificate. They do not establish nonhalting of these starts. -/''',
             'namespace Autoproofs.LucysMoonlight.NumericalExclusions',
             'open JointOrbit']
    for row in rows:
        q, fuel, step = row['q'], row['fuel'], row['main_steps']
        index = cuts.index(step)
        state = f'state{index:03d}'
        final.append(f'''theorem excludes_{q:02d} {{I : Nat → Nat → Prop}}
    (hI : MainPhaseCertificate I) : ¬ I {fuel} 8 :=
  rejects_of_checkpoint hI {step} {state}.1 {state}.2 {fuel}
    checkpoint{index:03d} (by decide +kernel) (by decide +kernel)''')
    disjunction = ' ∨ '.join(f'q = {q}' for q in range(27))
    final += [f'''/-- All 27 bounded numerical witnesses, checked through one shared orbit. -/
theorem excludes_all {{I : Nat → Nat → Prop}} (hI : MainPhaseCertificate I) :
    ∀ q, q < 27 → ¬ I (3906+6561*q) 8 := by
  intro q hq
  have hcases : {disjunction} := by omega
  rcases hcases with {' | '.join(['rfl']*27)}
'''+''.join(f'  · exact excludes_{q:02d} hI\n' for q in range(27)),
              '#print axioms excludes_all',
              'end Autoproofs.LucysMoonlight.NumericalExclusions']
    (output_dir/'NumericalExclusions.lean').write_text('\n\n'.join(final)+'\n')
    return {'segments': len(cuts)-1, 'chunk_modules': len(names),
            'last_step': last, 'last_endpoint_bits': states[last][0].bit_length(),
            'source_sha256': source_hash,
            'generated_bytes': sum((chunk_dir/name).stat().st_size for name in names)
                               +(output_dir/'NumericalExclusions.lean').stat().st_size}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output_dir', type=Path)
    args = parser.parse_args()
    sys.set_int_max_str_digits(0)
    print(json.dumps(generate(args.source, args.output_dir), indent=2))
