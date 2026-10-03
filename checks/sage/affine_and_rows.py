"""Exact examples for § 8, signed row operations and the affine lemma.

The generic matrix computation confirms the signed row operation and
disproves the same description for conjugation. The degree-one example
over M_2(F_2) gives a commutator translation subgroup which is a right
ideal but not a left ideal. These are checks of these examples, rather
than proofs of the general lemmas.
"""
from itertools import product
from sage.all import GF, QQ, PolynomialRing, identity_matrix, matrix

R = PolynomialRing(QQ, 9, names=tuple(f"x{i}{j}" for i in range(3)
                                     for j in range(3)))
a = matrix(R, 3, 3, R.gens())
s = matrix(R, [[0, -1, 0], [1, 0, 0], [0, 0, 1]])
expected = matrix(R, [a.row(1), -a.row(0), a.row(2)])
assert s.inverse() * a == expected
assert s.inverse() * a * s != expected

F = GF(2)
unit = identity_matrix(F, 2)
e12 = matrix(F, [[0, 1], [0, 0]])
e21 = matrix(F, [[0, 0], [1, 0]])
h = unit + e12
assert h * h == unit
ring = [matrix(F, 2, 2, coeffs) for coeffs in product(F, repeat=4)]
key = lambda x: tuple(x.list())
ideal = {key((h - unit) * x) for x in ring}
assert len(ideal) == 4
assert key(e12) in ideal
assert key(e21 * e12) not in ideal
assert all(key((h - unit) * x * y) in ideal for x in ring for y in ring)
print("ok § 8: signed left multiplication; degree-one affine left-ideal counterexample")
