"""Find a line or plane whose distinct crossing middle-factor lines are independent."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from stabilizer_rank import first_scheme, schoolbook


def canonical(vector):
    pivot = next((v for v in vector if v), None)
    return tuple(Fraction(v, pivot) for v in vector) if pivot else ()


def cross(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def row_basis(rows):
    basis = {}
    for entries in rows:
        row = list(map(Fraction, entries))
        for i, val in enumerate(row):
            if not val:
                continue
            if i not in basis:
                basis[i] = [v / val for v in row[i:]]
                break
            for j, v in enumerate(basis[i], i):
                row[j] -= val * v
    return len(basis)


def lines(images, kernels):
    # Each image is given by its columns, and each kernel by the rows that cut it out.
    coords = [(1,0,0), (0,1,0), (0,0,1)]
    normals = sorted({v for rows in kernels for row in rows if (v := canonical(row))})
    points = {coords[0]}
    for normal in normals:
        points.add(next(v for axis in coords if (v := canonical(cross(normal, axis)))))
    for a, b in combinations(normals, 2):
        points.add(canonical(cross(a, b)))
    for columns in images:
        vectors = {v for column in columns if (v := canonical(column))}
        if len(vectors) == 1:
            points.update(vectors)
    return sorted(points)


def row_vectors(m):
    return [m[i:i+3] for i in (0,3,6)]


def check(terms):
    checked = 0
    for axis in range(3):
        left = [list(zip(*row_vectors(t[axis]))) for t in terms]
        middle = [t[(axis+1) % 3] for t in terms]
        right = [row_vectors(t[(axis+2) % 3]) for t in terms]
        for kind, images, kernels in [('line', left, right), ('plane normal', right, left)]:
            for point in lines(images, kernels):
                checked += 1
                indices = [i for i in range(len(terms))
                           if any(any(cross(v, point)) for v in images[i])
                           and any(dot(w, point) for w in kernels[i])]
                directions = {canonical(middle[i]) for i in indices}
                if len(directions) <= 9 and row_basis(directions) == len(directions):
                    return checked, (axis, kind, point, indices)
    return checked, None


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    sources = parser.add_mutually_exclusive_group(required=True)
    sources.add_argument('--scheme', type=Path)
    sources.add_argument('--schoolbook', action='store_true')
    args = parser.parse_args()
    terms = schoolbook() if args.schoolbook else first_scheme(args.scheme)
    if any(not any(matrix) for term in terms for matrix in term):
        parser.error('remove zero terms before testing')
    count, witness = check(terms)
    print(f'{count} subspaces tested')
    if witness:
        axis, kind, point, indices = witness
        print(f'axis {axis}, {kind} {tuple(map(str,point))}, crossing indices {indices}')
    else:
        print('Every line and plane has dependent distinct crossing directions on every axis.')
