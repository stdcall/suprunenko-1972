"""§ 11: exact block factorizations and Minkowski hypotheses.

The four-factor Whitehead identity and lemma 2's factorization are
checked for 36 pairs of nonzero rational quaternions. Noncommuting pairs
are included. The examples at level 2 in Z and at (1-zeta_3) in the
Eisenstein integers show why the two exclusions in the torsion theorem
are necessary. These examples do not prove the general stable linear
group classification or Minkowski's theorem.
"""
from itertools import product
from sage.all import QQ, CyclotomicField, QuaternionAlgebra, matrix

H = QuaternionAlgebra(QQ, -1, -1)
i, j, k = H.gens()
units = (H(1), i, j, k, 1+i, 1+j)
count = 0
for x, y in product(units, repeat=2):
    one = matrix(H, [[1, 0], [0, 1]])
    expected = matrix(H, [[x, 0], [0, x.inverse()]])
    factors = (
        matrix(H, [[1, -x], [0, 1]]),
        matrix(H, [[1, 0], [x.inverse()-1, 1]]),
        matrix(H, [[1, 1], [0, 1]]),
        matrix(H, [[1, 0], [x-1, 1]]),
    )
    assert factors[0]*factors[1]*factors[2]*factors[3] == expected
    y1 = y-1
    t1 = matrix(H, [[1, (y*x).inverse()*y1], [0, 1]])
    t2 = matrix(H, [[1, -x.inverse()*y1], [0, 1]])
    t3 = matrix(H, [[1, 0], [-y.inverse()*y1*x, 1]])
    s = matrix(H, [[1, 0], [x, 1]])
    si = matrix(H, [[1, 0], [-x, 1]])
    a = matrix(H, [[y*x, 0], [0, 1]])
    expected = matrix(H, [[x, 0], [0, y]])
    assert a*t1*si*t2*s*t3 == expected
    assert s*si == one
    count += 1
assert count == 36

# Dropping q not dividing 2 permits the element -1 of order two.
assert (-1)**2 == 1 and -1 != 1 and (-1-1) % 2 == 0

# q=(1-zeta_3) does not divide 2, but q^2 divides 3. The unit zeta_3
# has order three and is congruent to 1 modulo q.
K = CyclotomicField(3)
zeta = K.gen()
O = K.ring_of_integers()
q = O.ideal(1-zeta)
assert zeta**3 == 1 and zeta != 1
assert 2 not in q and 3 in q**2 and zeta-1 in q
print("ok § 11: 36 quaternion block factorizations; two torsion exclusions")
