"""Reconstruct and check the five-term exchange of corpus scheme 3060.

Run python3 exchange3060.py /path/to/all_schemes.txt /path/to/ExchangeProduct.lean.
Both scheme and term indices count from zero. The only dependency is Python 3.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import islice, product
from math import lcm, prod
from pathlib import Path
import sys

CORPUS_HASH = "53cf5799fd313af4cf811f40f349d5e0baa3244a4d7e67f8d78e2faaa4731561"
LEAN_HASH = "88ab661a6c834afeefcfd139d0f3b2ccf769d64b22204b199d9931bf3742c098"
TERMS = (2, 11, 15, 21, 22)
RECIPROCALS = (Fraction(-1, 2), Fraction(1, 2), Fraction(1), Fraction(-1, 2), Fraction(1))


def read_axis(line):
    data = list(map(int, line.split()))
    if len(data) == 414:
        data = [Fraction(x, d) for x, d in zip(data[::2], data[1::2])]
    else:
        assert len(data) == 207
        data = list(map(Fraction, data))
    return [data[9*i:9*i+9] for i in range(23)]


def reconstruct(source):
    with source.open() as f:
        header = next(islice(f, 4*3060, None))
        assert header.strip() == "3 3 3 23"
        U, V, W = [read_axis(row) for row in islice(f, 3)]
    P = [[sum(V[t][i]*W[t][j]/lam for t, lam in zip(TERMS, RECIPROCALS))
          for j in range(9)] for i in range(9)]
    a, b = next((i,j) for i,j in product(range(9), repeat=2) if P[i][j])
    left = [row[b] for row in P]
    right = [z/P[a][b] for z in P[a]]
    assert all(left[i]*right[j] == P[i][j] for i,j in product(range(9), repeat=2))
    pivot = TERMS[0]
    saved = U[pivot]
    V[pivot], W[pivot] = left, right
    U[pivot] = [RECIPROCALS[0]*z for z in saved]
    for t,lam in zip(TERMS[1:],RECIPROCALS[1:]):
        U[t] = [x-RECIPROCALS[0]*z/lam for x,z in zip(U[t],saved)]
    for i,j,k in product(range(9), repeat=3):
        expect = int(i%3 == j//3 and j%3 == k//3 and k%3 == i//3)
        assert sum(U[t][i]*V[t][j]*W[t][k] for t in range(23)) == expect
    return U, V, W


def linear(entries):
    return ' + '.join(f'({w})*({x})' if w != 1 else x for w,x in entries if w) or '0'


def lean_source(axes):
    dens = [lcm(*(v.denominator for row in ax for v in row)) for ax in axes]
    A,B,C = [[[int(d*v) for v in row] for row in ax] for d,ax in zip(dens,axes)]
    def lin(v,u):
        return linear(zip(v,[f'{u} {i}' for i in range(9)]))
    lines = ['import Mathlib.Tactic.Ring','namespace RationalExchange3060',
             'variable {F : Type*} [CommRing F]','variable (a b : Fin 9 → F)']
    for i in range(23):
        lines.append(f'def p{i} : F := ({lin(A[i],"a")}) * ({lin(B[i],"b")})')
    for k in range(9):
        used = [i for i in range(23) if C[i][k]]
        sol = linear((C[i][k],f'p{i} a b') for i in used)
        tar = ' + '.join(f'a {i} * b {j}' for i in range(9) for j in range(9)
                         if i%3 == j//3 and j%3 == k//3 and k%3 == i//3)
        lines.append(f'theorem entry{k} : {sol} = {prod(dens)}*({tar}) := by')
        lines.append('  unfold '+' '.join(f'p{i}' for i in used))
        lines.append('  ring')
        lines.append(f'#print axioms entry{k}')
    lines.append('end RationalExchange3060')
    return '\n'.join(lines)+'\n'


def file_hash(path):
    hasher = sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda:f.read(1024*1024), b''):
            hasher.update(chunk)
    return hasher.hexdigest()


if __name__ == '__main__':
    source, target = map(Path, sys.argv[1:])
    assert file_hash(source) == CORPUS_HASH
    target.write_text(lean_source(reconstruct(source)))
    assert file_hash(target) == LEAN_HASH
    print("Verified all 729 rational entries. Lean source matches its original SHA-256.")
