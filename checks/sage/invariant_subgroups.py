"""§ 10: printed noncommutative commutator and small-field parameters.

The triangular commutator in the proof of theorem 2 is checked for 252
triples of rational quaternions. All parameters over F_4 and F_5 in the
exceptional branch are checked. A rank-one projection shows that adding
a finite-rank map to the identity does not always give a unit; extending
these maps by the identity gives the same example in infinite dimension.
No general normal subgroup classification is proved by these examples.
"""
from itertools import product
from sage.all import GF, QQ, QuaternionAlgebra, identity_matrix, matrix, vector

H = QuaternionAlgebra(QQ, -1, -1)
i, j, k = H.gens()
units = (H(1), i, j, k, 1+i, 1+j)
count = 0
for beta, gamma, mu in product(units, (H(0),) + units, units):
    bi, mi = beta.inverse(), mu.inverse()
    sigma = matrix(H, [[0, beta], [1, gamma]])
    sigma_inverse = matrix(H, [[-gamma*bi, 1], [bi, 0]])
    tau = matrix(H, [[gamma*mu, mi], [-mu, 0]])
    tau_inverse = matrix(H, [[0, -mi], [mu, mu*gamma]])
    unit = identity_matrix(H, 2)
    assert sigma * sigma_inverse == sigma_inverse * sigma == unit
    assert tau * tau_inverse == tau_inverse * tau == unit
    printed = matrix(H, [[-mi*bi*mi, mi*bi*(-gamma*mu*beta-mi*gamma)],
                         [0, -mu**2*beta]])
    assert tau_inverse * sigma_inverse * tau * sigma == printed
    count += 1
assert count == 252
assert i*j*i.inverse()*j.inverse() == -1

F4 = GF(4, name="a")
for beta in F4:
    if beta:
        solutions = [x for x in F4 if x**4 == beta**(-2)]
        assert solutions == [beta**(-2)]

F5 = GF(5)
for beta in F5:
    if not beta:
        continue
    for mu in F5:
        if mu:
            assert (mu**4 != beta**(-2)) == (beta not in (F5(1), F5(-1)))
    if beta in (F5(1), F5(-1)):
        assert any(mu**2*beta == 1 for mu in F5 if mu)
for beta, change, eigenvalues in (
        (F5(1), [[1, 1], [1, -1]], [1, -1]),
        (F5(-1), [[1, 1], [2, -2]], [-2, 2])):
    sigma = matrix(F5, [[0, beta], [1, 0]])
    basis = matrix(F5, change)
    for index, eigenvalue in enumerate(eigenvalues):
        assert sigma * basis.column(index) == eigenvalue * basis.column(index)

unit = identity_matrix(QQ, 3)
projection = matrix(QQ, [[1, 0, 0], [0, 0, 0], [0, 0, 0]])
assert projection**2 == projection and projection.rank() == 1
assert (unit-projection) * vector(QQ, [1, 0, 0]) == 0
assert (unit-projection).determinant() == 0
print("ok § 10: 252 quaternion identities; all F4/F5 parameters; rank-one obstruction")
