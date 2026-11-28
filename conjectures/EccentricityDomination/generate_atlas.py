"""Generate reproducible Lean certificates for all simple graphs on 2..6 vertices."""
from itertools import permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parent / "Atlas"
BLOCK = 64

def bit_index(a, b):
    hi, lo = max(a, b), min(a, b)
    return hi * (hi - 1) // 2 + lo

def pack(values, width):
    return sum(value << (width * i) for i, value in enumerate(values))

def atlas(n):
    edges = [(i, j) for i in range(n) for j in range(i)]
    entries = [None] * (1 << len(edges))
    reps = []
    for mask, found in enumerate(entries):
        if found is not None:
            continue
        idx = len(reps)
        reps.append(mask)
        occupied = [(x, y) for i, (x, y) in enumerate(edges) if mask >> i & 1]
        for p in permutations(range(n)):
            transformed = sum(1 << bit_index(p[x], p[y]) for x, y in occupied)
            if entries[transformed] is None:
                inv = [p.index(i) for i in range(n)]
                entries[transformed] = (idx << (3*n)) | pack(inv, 3)
    return reps, entries

def metrics(n, b):
    al = [[y for y in range(n) if x != y and b >> bit_index(x, y) & 1] for x in range(n)]
    rows = []
    for v in range(n):
        d = [7]*n
        d[v] = 0
        queue = [v]
        for x in queue:
            for y in al[x]:
                if d[y] == 7:
                    d[y] = d[x]+1
                    queue.append(y)
        rows.append(d)
    cut = sum(1 << i for i, dist in enumerate(rows[0]) if dist < 7)
    packed = pack([dist for row in rows for dist in row], 3)
    if cut < (1<<n) - 1:
        return (cut, packed, 0, 0)
    totals = [sum(row) for row in rows]
    ecc = sum(max(row) for row in rows)
    v = max(range(n), key=totals.__getitem__)
    if 3 * ecc < n * totals[v]:
        return (0, packed, v, 0)
    td = [s for s in range(1<<n) if all(any(s>>y & 1 for y in adj) for adj in al)]
    return (0, packed, v, min(s.bit_count() for s in td))

def select(name, values):
    lines = [f"private def {name} : Nat → Nat"]
    lines += [f"  | {i} => {hex(v)}" for i, v in enumerate(values)]
    return "\n".join(lines + ["  | _ => 0\n"])

def search(values, lo, hi, level=1):
    if hi-lo == 1:
        return hex(values[lo])
    mid = (lo+hi)//2
    pad = "  "*level
    return (f"if j < {mid} then\n{pad}  {search(values, lo, mid, level+1)}"
            f"\n{pad}else\n{pad}  {search(values, mid, hi, level+1)}")

def generate(n):
    reps, records = atlas(n)
    vals = [metrics(n, b) for b in reps]
    k = n*(n-1)//2
    width = 3*n+(len(reps)-1).bit_length()
    blocks = [pack(records[i:i+BLOCK],width) for i in range(0,len(records),BLOCK)]
    lines = ['import conjectures.EccentricityDomination.AtlasCheck','',f'namespace Autoproofs.Atlas.N{n}',
             'open Autoproofs.SmallGraphs Autoproofs.AtlasCheck',
             'set_option Elab.async false','set_option maxHeartbeats 0','set_option maxRecDepth 200000','',
             select('rep', reps).replace('private def rep','def rep')]
    for idx, name in enumerate(('cut','metric','witness','minimum')):
        lines.append(select(name,[row[idx] for row in vals]))
    lines += ['private def block ('+('j' if len(blocks)>1 else '_j')+' : Nat) : Nat :=\n  '+search(blocks,0,len(blocks)),
              f'private def record (b : Nat) := (block (b/{BLOCK}) >>> ({width}*(b%{BLOCK}))) % 2^{width}',
              f'private def index (b : Nat) := record b / 2^{3*n}',
              f'private def target (b : Nat) := rep (index b)',
              f'private theorem good : ∀ i : Fin {len(reps)}, Evidence {n} (graph {n} (rep i)) (cut i) (metric i) (witness i) (minimum i) := by decide +kernel',
              f'private def correct (b : Nat) := index b < {len(reps)} ∧ Orbit {n} b (target b) (record b)',
              'private instance (b : Nat) : Decidable (correct b) := by unfold correct; infer_instance']
    # Each independently checked block proves a universally quantified proposition.
    # The split keeps the kernel's memory use bounded on six-vertex inputs.
    stride = min(256,1<<k)
    nch = (1<<k)//stride
    for i in range(nch):
        lines += [f'private theorem chunk{i} : ∀ t : Fin {stride}, correct ({i*stride} + t.val) := by decide +kernel']
    lines += [f'private theorem cover (b : Fin (2^{k})) : correct b.val := by',
              f'  let q : Fin {nch} := ⟨b.val / {stride}, by have := b.isLt; omega⟩',
              f'  let t : Fin {stride} := ⟨b.val % {stride}, Nat.mod_lt _ (by decide)⟩',
              f'  have table (j : Fin {nch}) : ∀ u : Fin {stride}, correct (j.val * {stride} + u.val) := by']
    # Build proof selection as a list of propositions via fin_cases or a balanced dispatch.
    # fin_cases generates a direct proof for each possible block number.
    lines += [('    fin_cases j; exact chunk0' if nch==1 else f'    fin_cases j <;> first | '+ ' | '.join(f'exact chunk{i}' for i in range(nch))),
              f'  have h := table q t',
              f'  have bEq : q.val * {stride} + t.val = b.val := by dsimp [q,t]; omega',
              f'  rwa [bEq] at h',
              f'theorem classify (G : SimpleGraph (Fin {n})) : ∃ i : Fin {len(reps)}, Nonempty (G ≃g graph {n} (rep i)) := by',
              f'  obtain ⟨b,rfl⟩ := represent (k := {k}) G (by decide) (by decide)',
              f'  have h := cover b',
              f'  exact ⟨⟨_,h.1⟩,⟨isoOrbit h.2⟩⟩',
              f'theorem allGraphs (G : SimpleGraph (Fin {n})) : Claim G := by',
              f'  obtain ⟨b,rfl⟩ := represent (k := {k}) G (by decide) (by decide)',
              f'  have h := cover b',
              f'  exact claimOrbit h.2 (ofEvidence (good ⟨index b,h.1⟩))',
              '',f'end Autoproofs.Atlas.N{n}','']
    (ROOT/f'N{n}.lean').write_text('\n'.join(lines))
    print(n, len(reps), len(records), (ROOT/f'N{n}.lean').stat().st_size)

def generate_six():
    reps, _ = atlas(5)
    lines = ["import conjectures.EccentricityDomination.Extension", "", "namespace Autoproofs.Atlas.N6",
             "open Autoproofs.SmallGraphs Autoproofs.AtlasCheck Autoproofs.Extension",
             "set_option Elab.async false", "set_option maxHeartbeats 0", "set_option maxRecDepth 200000",
             "", "/-- Each 128-bit record stores a cut, distance table, witness vertex and optional total domination number. -/",
             "private def entry (row : Nat) (S : Finset (Fin 5)) := ",
             "  let s := S.sum fun x => 2^x.val",
             "  (row >>> (128*s)) % 2^128",
             "private def certified (i row : Nat) (S : Finset (Fin 5)) : Prop :=",
             "  let r := entry row S",
             "  Evidence 6 (extGraph i S) (r%64) ((r >>> 6)%2^108) ((r >>> 114)%8) ((r >>> 117)%8)",
             "private instance (i row) (S : Finset (Fin 5)) : Decidable (certified i row S) := by",
             "  unfold certified; infer_instance", ""]
    for i, rep in enumerate(reps):
        parts = []
        for subset in range(32):
            cut, d, w, g = metrics(6,rep+(subset<<10))
            parts.append(cut+(d<<6)+(w<<114)+(g<<117))
        lines += [f"private def row{i} := {hex(pack(parts,128))}",
                  f"private theorem check{i} : ∀ S : Finset (Fin 5), certified {i} row{i} S := by decide +kernel",
                  ""]
    lines += ["theorem allGraphs (G : SimpleGraph (Fin 6)) : Claim G := by",
              "  apply allSix _ G", "  intro i S", "  fin_cases i"]
    lines += [f"  · exact ofEvidence (check{i} S)" for i in range(len(reps))]
    lines += ["","end Autoproofs.Atlas.N6",""]
    (ROOT/"N6.lean").write_text("\n".join(lines))

if __name__ == '__main__':
    ROOT.mkdir(parents=True,exist_ok=True)
    for n in range(2,6):
        generate(n)
    generate_six()
