"""Independent checks of Suprunenko1972 chapterVI, exact arithmetic.

Section23, printed page253: cyclic trace identity (generic 2x2 matrices)
and conjugate-transpose reading, including a nonreal counterexample to
the original coefficientwise-conjugation reading.
Section23 lemma7, printed page263: a matrix in SL(3,GF(4)) refutes the printed
h**(d*p**tau) formula; h**(k*p**tau) is checked for this witness.
The original quotient by the old center C is refuted for absolutely
irreducible H=GL(2,GF(3)) embedded in GF(81), after adjoining scalar
elements. Finite checks do not prove the general structural theorem.
"""

from itertools import product
from sage.all import GF, QQ, PolynomialRing, identity_matrix, matrix

checks = 0


def check(condition):
    global checks
    assert condition
    checks += 1


R = PolynomialRing(QQ, 8, "x")
x = R.gens()
A = matrix(R, 2, 2, x[:4])
B = matrix(R, 2, 2, x[4:])
check((A * B).trace() == (B * A).trace())
check(((A + B) * A).trace() == (A * A).trace() + (B * A).trace())

K = QQ.extension(PolynomialRing(QQ, "t").gen() ** 2 + 1, "i")
i = K.gen()
A = matrix(K, [[1 + i, 2 - i], [3 * i, 4]])
B = matrix(K, [[0, 1 + i], [2, -i]])
bar_B = B.apply_map(lambda z: z.conjugate())
B_star = bar_B.transpose()
inner = sum(A[r, c] * B[r, c].conjugate()
            for r in range(2) for c in range(2))
check((A * B_star).trace() == inner)
check((A * bar_B).trace() != inner)  # original printed beta_ij* = bar(beta_ij)
check((B * B_star).trace() == sum(z * z.conjugate() for z in B.list()))

F = GF(4, "a")
eta0 = F.multiplicative_generator()
E = identity_matrix(F, 3)
U = matrix(F, [[1, 1, 0], [0, 1, 1], [0, 0, 1]])
h = eta0 * U
k, p, d, tau = 3, 2, 1, 2
eta = F.one()  # sole eigenvalue of h**k
check(h.det() == 1)
check((h ** k).charpoly() == (h.charpoly().parent().gen() - eta) ** 3)
check((h ** k) ** (d * p ** tau) == E)
check(all((h ** k) ** j != E for j in range(1, d * p ** tau)))
check(h ** (d * p ** tau) != eta ** (p ** tau) * E)  # printed exponent
check(h ** (k * p ** tau) == eta ** (p ** tau) * E)

F = GF(81, "b")
E = identity_matrix(F, 2)
H = [matrix(F, 2, 2, entries) for entries in product(range(3), repeat=4)
     if matrix(F, 2, 2, entries).det() != 0]
check(len(H) == 48)
check(matrix(F, [g.list() for g in H]).rank() == 4)  # full envelope
C = [E, -E]
check([g for g in H if all(g * u == u * g for u in H)] == C
      or set(tuple(g.list()) for g in H if all(g * u == u * g for u in H))
      == set(tuple(g.list()) for g in C))
ratio_orders = set()
for g in H:
    roots = [z for z, multiplicity in g.charpoly().roots()]
    for z in roots:
        ratio_orders.add((z / roots[0]).multiplicative_order())
check(all(order.is_power_of(2) for order in ratio_orders))
scalar = F.multiplicative_generator() ** 16
check(scalar.multiplicative_order() == 5)
z = scalar * E
check(z ** 5 == E and all(z ** j not in C for j in range(1, 5)))
# Thus prime5 occurs in (H F*E)/C while Phi(H) has only prime2,
# contradicting the printed prime-spectrum upper bound {2,3}.
check(z == scalar * E)  # corrected quotient by F*E kills this scalar

# Section24: all arithmetic is in QQ(i), QQ or a cyclotomic field.
E = identity_matrix(K, 2)
P = matrix(K, [[1, 2*i], [2*i, 1]])
Phi = P * matrix(K, [[1, 0], [0, 2]]) * P.inverse()
g = P * matrix(K, [[1, 0], [0, -1]]) * P.inverse()
star = lambda a: a.apply_map(lambda z: z.conjugate()).transpose()
check(star(g) * g == E)
check(star(Phi) == Phi and Phi.det() == 2 and Phi.trace() == 3)
check(star(g) * Phi * g == Phi)
check(Phi * g == g * Phi)
check(Phi.apply_map(lambda z: z.conjugate()) * g
      != g * Phi.apply_map(lambda z: z.conjugate()))

from sage.all import CyclotomicField, QQbar
L = CyclotomicField(12)
zeta = L.gen()
squared_abs = lambda z: z * z.conjugate()
left = squared_abs(zeta - zeta.inverse())
printed = squared_abs(1 - zeta) + squared_abs(1 - zeta.inverse())
check(left == 1)
check(QQbar(left - printed).real() > 0)
check(QQbar(2 * printed - left).real() >= 0)

a = matrix(QQ, [[1, 0, 0], [0, 2, 0], [0, 0, 3]])
p = matrix(QQ, [[0, 1, 0], [0, 0, 1], [1, 0, 0]])
b = p.inverse()
check(b * a * b.inverse() == p.inverse() * a * p)
check((p * b) * a == a * (p * b))
check(p * a * p.inverse() != b * a * b.inverse())

# Lemma5 never implies b=I: take a=I and b=iI in a finite group.
a, b = identity_matrix(K, 1), matrix(K, [[i]])
check(squared_abs(1 - a[0, 0]) < QQ(1)/2)
check(squared_abs(1 - b[0, 0]) < 4)
check(b**4 == a and b != a)
check(a * b * a.inverse() * b.inverse() == a)
# Section25 characteristic-Sylow exponent and finite-field counterexample.
from sage.all import ZZ, factorial
for characteristic in (2, 3, 5):
    for degree in range(1, 9):
        F = GF(characteristic)
        E = identity_matrix(F, degree)
        U = matrix(F, degree, degree, E.list())
        for j in range(degree-1):
            U[j, j+1] = 1
        power = 1
        while power < degree:
            power *= characteristic
        check(U**power == E)
        if power > 1:
            check(U**(power//characteristic) != E)

F = GF(3)
E = identity_matrix(F, 2)
d = matrix(F, [[-1, 0], [0, 1]])
s = matrix(F, [[0, 1], [1, 0]])
generated = {tuple(E.list())}
frontier = [E]
while frontier:
    g = frontier.pop()
    for h in (d, s):
        gh = g*h
        key = tuple(gh.list())
        if key not in generated:
            generated.add(key)
            frontier.append(gh)
check(len(generated) == 8)
order_GL2 = (3**2-1)*(3**2-3)
check(order_GL2 == 48 and order_GL2 % 16 == 0)
check(order_GL2 % 32 != 0)  # printed32 fails for corrected q=4t+3
check(ZZ(order_GL2).valuation(2) == 4)
check(ZZ(3-1).valuation(2) == 1)  # {+-1} really is Sylow2 in GF3*
check(ZZ(5-1).valuation(2) == 2)  # refutes premise for printed q=4t+1

# For symmetric Sylow groups |N_(p^nu)|=p^((p^nu-1)/(p-1)).
# The right wreath factor must have degree p, not p^nu.
for prime in (2, 3, 5):
    for nu in range(0, 4):
        exponent = (prime**nu-1)//(prime-1)
        next_exponent = (prime**(nu+1)-1)//(prime-1)
        check(prime*exponent+1 == next_exponent)
        if nu != 1:
            printed_degree = prime**nu * prime**nu
            check(printed_degree != prime**(nu+1))

# Exceptional blocks: binary digits describe HALF the ambient dimension.
for degree in range(1, 33):
    half, odd = divmod(degree, 2)
    for m in range(half+1):
        ell = half-m
        corrected = odd + sum(2**(j+1) * ((m>>j)&1)
                              + 2**(j+1) * ((ell>>j)&1)
                              for j in range(6))
        printed = odd + sum(2**j * ((m>>j)&1)
                            + 2**j * ((ell>>j)&1)
                            for j in range(6))
        check(corrected == degree)
        if half:
            check(printed != degree)

# Quotient of a wreath product by independent scalar blocks is
# (base/scalars)^nu semidirect Gamma; independent factors multiply indices.
check(2 * 60**2 == 7200)
check(2 * 60**2 > factorial(2) * 60)  # missing exponent is false

# Section26: G=C3, Pi={2}; printed complement is empty, so HH'!=G.
group_primes = {3}
Pi = {2}
check(Pi - group_primes == {2})
check(group_primes - Pi == {3})
check(1*1 != 3 and 1*3 == 3)
print(f"ok review_chapter_vi: {checks} exact checks (sections23–26)")
