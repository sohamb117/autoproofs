"""Replay the seven certificates against the flattened Perminov corpus."""
from functools import reduce
from hashlib import sha256
from itertools import islice, product
from math import gcd, lcm
from pathlib import Path
import re
import sys

from sympy import Matrix, Rational

CASES = [(73, 1, 5), (73, 1, 21), (73, 1, 22), (85, 2, 19),
         (85, 2, 20), (85, 2, 22), (86, 2, 0)]
DIGEST = "53cf5799fd313af4cf811f40f349d5e0baa3244a4d7e67f8d78e2faaa4731561"


def read_axis(line):
    raw = list(map(int, line.split()))
    if len(raw) == 414:
        raw = [Rational(n, d) for n, d in zip(raw[::2], raw[1::2])]
    assert len(raw) == 207
    return Matrix(23, 9, raw)


def read_sources(path):
    with path.open("rb") as data:
        digest = sha256()
        for piece in iter(lambda: data.read(1 << 20), b""):
            digest.update(piece)
    assert digest.hexdigest() == DIGEST
    needed = {case[0] for case in CASES}
    result = {}
    with path.open() as data:
        for source in range(max(needed) + 1):
            next(data)
            rows = list(islice(data, 3))
            if source not in needed:
                continue
            A, B, C = map(read_axis, rows)
            for a, b, c in product(range(9), repeat=3):
                expected = int(a % 3 == b // 3 and b % 3 == c // 3 and c % 3 == a // 3)
                assert sum(A[t, a] * B[t, b] * C[t, c] for t in range(23)) == expected
            result[source] = (A, B, C)
    return result


def primitive(row):
    denominator = lcm(*(int(x.q) for x in row))
    values = [int(x * denominator) for x in row]
    divisor = reduce(gcd, values)
    return [x // divisor for x in values]


def first_array(text, name):
    match = re.search(r"^def " + name + r" : [^\n]*\n(?:(?!^def ).)*?#\[([^]]+)\]",
                      text, flags=re.MULTILINE | re.DOTALL)
    assert match, name
    return [Rational(token.strip().strip("()").replace(" ", ""))
            for token in match.group(1).split(",")]


def image(W, form):
    return Matrix(3, 3, lambda p, q: sum(
        form[3*x+y] * W[3*x+p, 3*y+q] for x, y in product(range(3), repeat=2)))


def replay(text, source, axis, deleted, original):
    key = f"{source}_{axis}_{deleted}"
    forms = [primitive(original.row(t)) for t in range(23) if t != deleted]
    assert first_array(text, "a_" + key) == sum(forms, [])
    names = re.findall(r"^def (p_" + key + r"(?:_\d+)?) : Probe", text, flags=re.MULTILINE)
    assert names
    combo = re.search(r"^def z_" + key + r" : [^\n]+\n *⟨!\[[^]]*\], (\d+),", text, re.MULTILINE)
    coefficients, rhs = [], []
    total_ranks, determinants = [], []
    for name in names:
        W = Matrix(9, 9, first_array(text, name))
        assert W.det() != 0
        D = [image(W, a) for a in forms]
        total = sum(d.rank() for d in D)
        total_ranks.append(total)
        determinants.append(W.det())
        if combo is None:
            assert total < 27
            continue
        assert total == 27
        t = int(combo.group(1))
        G = W.inv()
        for p, q in product(range(3), repeat=2):
            row = [(D[t] * G[3*y:3*y+3, 3*x:3*x+3] * D[t])[p, q]
                   for x, y in product(range(3), repeat=2)]
            coefficients.append(row)
            rhs.append(D[t][p, q])
    if combo is not None:
        M = Matrix(coefficients)
        assert M.row_join(Matrix(rhs)).rank() > M.rank()
    print(source, axis, deleted, "ranks", total_ranks, "determinants", determinants)


if __name__ == "__main__":
    corpus = read_sources(Path(sys.argv[1]))
    lean = Path(__file__).with_name("MatrixProbeCertificates.lean").read_text()
    for source, axis, deleted in CASES:
        replay(lean, source, axis, deleted, corpus[source][axis])
