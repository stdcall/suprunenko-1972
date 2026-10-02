"""§ 7, theorem 1 (printed 61): the missing free-complement hypothesis.

Exhaust all linear maps on the explicit Z/4-module Z/4 ⊕ Z/2 satisfying
the author's definition of K(P), P=Z/4 ⊕ 0. Its order is 2, whereas
the printed assertion requires order 4. With free complement Z/4,
all four shear parameters are valid and the composition law is addition.
This finite computation refutes the printed universal assertion; it does
not prove the corrected assertion for arbitrary rings and modules.
"""
from itertools import product
from sage.all import Zmod

R = Zmod(4)


def module(complement_order):
    C = Zmod(complement_order)
    points = tuple(product(R, C))
    add = lambda x, y: (x[0] + y[0], x[1] + y[1])
    scale = lambda x, a: (x[0] * a, C(x[1] * int(a)))
    return C, points, add, scale


def all_linear_maps(complement_order):
    C, points, add, scale = module(complement_order)
    result = []
    # Images of (1,0) and (0,1) determine every possible homomorphism.
    for u, v in product(points, repeat=2):
        f = {x: add(scale(u, x[0]), scale(v, R(int(x[1])))) for x in points}
        if all(f[add(x, y)] == add(f[x], f[y]) for x, y in product(points, repeat=2)) \
                and all(f[scale(x, a)] == scale(f[x], a)
                        for x, a in product(points, R)):
            result.append(f)
    # The candidate tables are distinct because generator images are distinct.
    assert len({tuple(f[x] for x in points) for f in result}) == len(result)
    return C, points, result


def hyperplane_group(complement_order):
    C, points, maps = all_linear_maps(complement_order)
    K = [f for f in maps if all(f[(a, C(0))] == (a, C(0)) for a in R)
         and all(f[x][1] == x[1] for x in points)]
    # Every member is invertible, and each square is examined exactly.
    assert all(len(set(f.values())) == len(points) for f in K)
    parameters = {f[(R(0), C(1))][0]: f for f in K}
    assert len(parameters) == len(K)
    for p, q in product(parameters, repeat=2):
        assert p + q in parameters
        assert all(parameters[p][parameters[q][x]] == parameters[p + q][x]
                   for x in points)
    return parameters


torsion = hyperplane_group(2)
assert set(torsion) == {R(0), R(2)}
assert len(torsion) == 2
printed_required_order = 4  # |(P,+)|, read from the author's assertion.
assert len(torsion) != printed_required_order
assert all(R(2) * p == 0 for p in torsion)

free = hyperplane_group(4)
assert set(free) == set(R)
assert len(free) == 4
print("ok transvections: exhaustive Z/4-module counterexample and free-complement case")
