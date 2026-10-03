"""The elementary generators of level 2 in Z/4 are not a normal subgroup.

This exact finite counterexample explains the normal-closure definition
needed by § 11, lemma 1. It is not a proof over arbitrary rings.
"""
from itertools import product
from copy import copy
from sage.all import IntegerModRing, identity_matrix

ring = IntegerModRing(4)
unit = identity_matrix(ring, 3)


def elementary(i, j, parameter):
    result = copy(unit)
    result[i, j] = ring(parameter)
    return result


positions = [(i, j) for i in range(3) for j in range(3) if i != j]
generators = [elementary(i, j, 2) for i, j in positions]
elements = []
for exponents in product((0, 1), repeat=len(generators)):
    result = copy(unit)
    for generator, exponent in zip(generators, exponents):
        if exponent:
            result *= generator
    result.set_immutable()
    elements.append(result)
group = set(elements)
assert len(group) == 64
assert all(a[i, i] == 1 for a in group for i in range(3))
for a in group:
    assert a.det() == 1
    for b in group:
        result = a*b
        result.set_immutable()
        assert result in group

conjugator = elementary(1, 0, 1)
conjugate = conjugator*elementary(0, 1, 2)*conjugator.inverse()
conjugate.set_immutable()
assert conjugate not in group
assert conjugate[0, 0] == 3 and conjugate[1, 1] == 3
assert conjugate.det() == 1
assert all((conjugate-unit)[i,j] in (ring(0),ring(2))
           for i in range(3) for j in range(3))
print('ok relative-elementary: 64-element level subgroup is not normal')
print(conjugate)
