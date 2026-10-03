"""Exact symbolic identities and bounded witnesses for chapter VII.

Native targets: lem:locally-nilpotent-two-block-semisimple-polynomial,
lem:locally-nilpotent-two-block-central-commutator-trivial,
lem:locally-nilpotent-enlarged-unitriangular,
th:nilpotent-metabelian-classification.
Generic coefficients mean identities in the stated polynomial rings;
degrees/fields are bounded. No classification theorem is proved by CAS.
"""
from sage.all import QQ, GF, PolynomialRing, CyclotomicField, matrix, identity_matrix

checks = 0


def check(condition):
    global checks
    assert condition
    checks += 1


def evaluate(poly, a):
    return sum((coefficient * a**j for j, coefficient in enumerate(poly)),
               matrix(a.base_ring(), a.nrows()))


# §29 lemma6: arbitrary b, non-scalar separable c; Bezout and Taylor.
for field in [QQ, GF(5), GF(7)]:
    polynomial = PolynomialRing(field, 'x')
    x = polynomial.gen()
    for c in [matrix(field, [[1, 0], [0, 2]]),
              matrix(field, [[0, -1], [1, 0]])]:
        phi = c.minimal_polynomial()
        gcd, bezout_phi, bezout_derivative = phi.xgcd(phi.derivative())
        check(gcd == 1)
        f2 = -bezout_derivative
        check(phi*bezout_phi - phi.derivative()*f2 == 1)
        f = x + phi*f2
        check(phi(f) % (phi**2) == 0)
        check((phi(f)-phi-phi.derivative()*phi*f2) % (phi**2) == 0)
        ring = PolynomialRing(field, 4, 'b')
        b = matrix(ring, 2, 2, ring.gens())
        u = matrix(ring, 4)
        u[:2, :2] = c; u[2:, 2:] = c; u[:2, 2:] = b
        check(evaluate(phi, u)**2 == 0)
        corrected = evaluate(f, u)
        check(corrected[:2, :2] == c and corrected[2:, 2:] == c)
        check(corrected[2:, :2] == 0)
        check(evaluate(phi, corrected) == 0)
        # A diagonal block already has minimal polynomial phi: equality,
        # rather than merely divisibility, follows without a CAS minpoly.

# §29 lemma9, matrix(17): unrestricted noncommuting 2x2 blocks a,b,B.
ring = PolynomialRing(QQ, 12, 'z')
field = ring.fraction_field()
a = matrix(field, 2, 2, ring.gens()[:4])
B = matrix(field, 2, 2, ring.gens()[4:8])
b = matrix(field, 2, 2, ring.gens()[8:12])
g = matrix(field, 4); h = identity_matrix(field, 4)
g[:2, :2] = a; g[2:, 2:] = a; g[:2, 2:] = B
h[:2, 2:] = b
commutator = g*h*g.inverse()*h.inverse()
expected = identity_matrix(field, 4)
expected[:2, 2:] = a*b*a.inverse()-b
check(commutator == expected)
check(a*b-b*a == (a*b*a.inverse()-b)*a)

# §29 lemma19: [1+J^d,1+J] lies in 1+J^(d+1), generic scalar entries.
# This is a symbolic check for sizes2–6. It applies to the block subgroup
# when the coefficients commute with the common diagonal action.
for size in range(2, 7):
    pairs = [(i,j) for i in range(size) for j in range(i+1,size)]
    ring = PolynomialRing(QQ, 2*len(pairs), 't')
    e = identity_matrix(ring, size)
    v = matrix(ring, size)
    for k,(i,j) in enumerate(pairs): v[i,j] = ring.gen(k)
    t = e+v
    inverse_t = sum(((-v)**j for j in range(size)), matrix(ring,size))
    check(t*inverse_t == e)
    for distance in range(1,size):
        u0 = matrix(ring,size)
        for k,(i,j) in enumerate(pairs):
            if j-i >= distance: u0[i,j] = ring.gen(len(pairs)+k)
        u = e+u0
        inverse_u = sum(((-u0)**j for j in range(size)), matrix(ring,size))
        result = u*t*inverse_u*inverse_t-e
        check(all(result[i,j] == 0 for i in range(size)
                  for j in range(size) if j-i <= distance))
        if distance == size-1: check(result == 0)

# §27 theorem7: clock/shift matrices, exact primitive roots, degrees2–7.
for size in range(2,8):
    field = CyclotomicField(size)
    epsilon = field.gen()
    clock = matrix.diagonal([epsilon**i for i in range(size)])
    shift = matrix(field,size)
    shift[0,size-1] = 1
    for i in range(1,size): shift[i,i-1] = 1
    check(clock*shift*clock.inverse()*shift.inverse()
          == epsilon*identity_matrix(field,size))
    check(clock**size == shift**size == identity_matrix(field,size))
    basis = [(clock**i*shift**j).list()
             for i in range(size) for j in range(size)]
    check(matrix(field,basis).rank() == size**2)

print(f'ok review_chapter_vii: {checks} exact checks; bounded degrees/fields and stated generic identities')
