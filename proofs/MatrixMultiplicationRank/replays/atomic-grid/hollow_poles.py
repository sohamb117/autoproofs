"""Nonzero simple tensors in the space of hollow singleton corrections over F₂."""
from itertools import product


def cyclic(triple):
    for k in range(3):
        yield triple[k:] + triple[:k]


def tensor(a, b, c):
    return sum(c << (36*i + 6*j) for i in range(6) for j in range(6)
               if (a >> i) & 1 and (b >> j) & 1)


def remainder(pivots, vector):
    while vector:
        index = vector.bit_length()-1
        if index not in pivots:
            break
        vector ^= pivots[index]
    return vector


E = [1 << j for j in range(3)]
L = [(7 ^ e) << 3 for e in E]
pivots = {}
for j, i in product(range(3), range(6)):
    for term in cyclic((1 << i, E[j], L[j])):
        residual = remainder(pivots, tensor(*term))
        assert residual, 'dependent singleton coordinate'
        pivots[residual.bit_length()-1] = residual

single = {term for j in range(3) for q in range(1, 64) for term in cyclic((q, E[j], L[j]))}
double = {term for j, k in product(range(3), repeat=2) for term in cyclic((E[k], E[j] ^ L[k], L[j]))}
inside = set()
for a, b, c in product(range(1, 64), repeat=3):
    # The all-a and all-b coordinate blocks of every generator vanish.
    if ((a & 7) and (b & 7) and (c & 7)) or ((a >> 3) and (b >> 3) and (c >> 3)):
        continue
    if remainder(pivots, tensor(a, b, c)) == 0:
        inside.add((a, b, c))
assert len(pivots) == 54
assert len(single) == 567 and len(double) == 27 and single.isdisjoint(double)
assert inside == single | double
print('54 independent singleton coordinates, 567 single and 27 double alignments among 63³ simple tensors')
