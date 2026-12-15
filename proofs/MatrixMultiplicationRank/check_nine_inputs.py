"""Check the 24 Lean slice spaces against the pinned matrix multiplication corpus.

Usage: python3 check_nine_inputs.py all_schemes.txt NineTermObstructions.lean
The scheme, factor-axis and term indices in the Lean comments count from zero.
"""
from functools import reduce
from hashlib import sha256
from itertools import islice
from math import gcd, lcm
from pathlib import Path
import re
import sys

CORPUS_SHA256 = '53cf5799fd313af4cf811f40f349d5e0baa3244a4d7e67f8d78e2faaa4731561'


def check_hash(path):
    h = sha256()
    with path.open('rb') as f:
        for data in iter(lambda: f.read(1024*1024), b''):
            h.update(data)
    assert h.hexdigest() == CORPUS_SHA256


def primitive(x):
    d = reduce(gcd, x)
    if not d:
        return tuple(x)
    if next(i for i in x if i) < 0:
        d = -d
    return tuple(i//d for i in x)


def basis(rows):
    rows = [tuple(v) for v in rows]
    rank = 0
    for col in range(len(rows[0])):
        k = next((i for i in range(rank,len(rows)) if rows[i][col]), None)
        if k is None:
            continue
        rows[k],rows[rank] = rows[rank],rows[k]
        pivot = primitive(rows[rank])
        rows[rank] = pivot
        for i,row in enumerate(rows):
            if i != rank and row[col]:
                rows[i] = primitive([pivot[col]*u-row[col]*v for u,v in zip(row,pivot)])
        rank += 1
        if rank == len(rows):
            break
    return rows[:rank]


def axis_data(line):
    v = list(map(int,line.split()))
    if len(v)==414:
        d=lcm(*v[1::2])
        v=[x*(d//y) for x,y in zip(v[::2],v[1::2])]
    assert len(v)==207
    return [v[9*t:9*t+9] for t in range(23)]


def form(v):
    terms = []
    for j,x in enumerate(v):
        if not x:
            continue
        if x == 1:
            terms.append(f'(e {j})')
        elif x == -1:
            terms.append(f'(-(e {j}))')
        else:
            terms.append(f'(({x} : F) • (e {j}))')
    return ' + '.join(terms) or '(0 : Form F)'


def vec(v):
    return '!['+', '.join(v)+']'


def main(corpus, proof):
    check_hash(corpus)
    source = proof.read_text()
    pattern = r'-- Scheme (\d+), output axis (\d+), zero-based terms ([0-9, ]+)\.\ndef M : V F →ₗ\[F\] W F := assemble (.+)'
    cases = {}
    for n,c,indices,expected in re.findall(pattern,source):
        cases.setdefault(int(n),[]).append((int(c),list(map(int,indices.split(', '))),expected))
    count=0
    with corpus.open() as f:
        for n,header in enumerate(f):
            rows=list(islice(f,3))
            if n not in cases:
                continue
            assert header.strip()=='3 3 3 23'
            axes=list(map(axis_data,rows))
            for c,J,expected in cases[n]:
                A,B,C=[basis(zip(*(axes[k][t] for t in J))) for k in ((c+1)%3,(c+2)%3,c)]
                assert len(J)==9 and (len(A),len(B),len(C))==(5,5,8)
                matrix=[[form([sum(u*v*w for u,v,w in zip(a,b,z)) for z in C]) for b in B] for a in A]
                assert vec([vec(row) for row in matrix])==expected, (n,c,J)
                count+=1
    assert count==24
    print('Verified the 5 × 5 × 8 coefficient arrays of all 24 nine-term subsums.')


if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
