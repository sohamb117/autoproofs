"""Certify a nonzero, oversized Koszul minor for every enumerated binary core."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys


def koszul_rows(core):
    slices = [(core >> (16*i)) & 65535 for i in range(4)]
    for i, j in combinations(range(4), 2):
        for row in range(4):
            yield (((slices[j] >> (4*row)) & 15) << (4*i)) | (((slices[i] >> (4*row)) & 15) << (4*j))


def minor(rows, dimension):
    """Return independent original rows and pivot columns once the bound fails."""
    pivots = {}
    selected = []
    for original in rows:
        row = original
        while row:
            j = row.bit_length()-1
            if j in pivots:
                row ^= pivots[j]
            else:
                pivots[j] = row
                selected.append(original)
                if len(selected) == dimension:
                    return selected, sorted(pivots)
                break
    return None


def check_minor(selected, columns):
    # Restrict the original rows and invert the resulting square binary matrix.
    n = len(columns)
    restricted = [sum(((row >> j) & 1) << i for i, j in enumerate(columns)) for row in selected]
    augmented = [row | (1 << (n+i)) for i, row in enumerate(restricted)]
    for k in range(n):
        pivot = next(i for i in range(k, n) if (augmented[i] >> k) & 1)
        augmented[k], augmented[pivot] = augmented[pivot], augmented[k]
        for i in range(n):
            if i != k and (augmented[i] >> k) & 1:
                augmented[i] ^= augmented[k]
    inverse = [row >> n for row in augmented]
    for i, row in enumerate(inverse):
        product = 0
        for j in range(n):
            if (row >> j) & 1:
                product ^= restricted[j]
        assert product == 1 << i


def main():
    data = Path(sys.argv[1]).read_bytes()
    assert sha256(data).hexdigest() == '9d59377cbb907653b0e6b01922f9ef05512462611b71bd0564bf13852ad49fd5'
    cores = [int(word, 16) for word in data.splitlines()]
    assert len(cores) == len(set(cores)) == 62147
    for core in cores:
        certificate = minor(koszul_rows(core), 13)
        assert certificate is not None
        check_minor(*certificate)
    print(f'{len(cores)} distinct cores, each excluded by an invertible 13-by-13 first-axis Koszul minor')


if __name__ == '__main__':
    main()
