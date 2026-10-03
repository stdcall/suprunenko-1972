"""Independent exact checks for chapter IV, sections13–17.

Matrix-unit and adjoint identities are verified exactly over QQ. Generic
strict triangular nilpotency is checked symbolically for sizes 2–5.
These finite checks support the accompanying general filtration arguments;
they do not replace their proofs. Morel, Representation Theory, I.1.10.3
and I.1.10.5 justify counting simple-module isomorphism classes.
"""
from sage.all import QQ, GF, PolynomialRing, matrix, identity_matrix, vector


def unit(n, i, j):
    m = matrix(QQ, n)
    m[i, j] = 1
    return m


for n in range(1, 6):
    for i in range(n):
        for j in range(n):
            for k in range(n):
                for l in range(n):
                    assert unit(n, i, j) * unit(n, k, l) == (
                        unit(n, i, l) if j == k else matrix(QQ, n)
                    )

# The source's ν≤k is false already at ν=1, k=2.
a = unit(2, 0, 1)
assert a != 0
assert a**2 == 0
assert all(a**nu == 0 for nu in range(2, 8))

for n in range(2, 6):
    ring = PolynomialRing(QQ, n * (n - 1) // 2, 'x')
    generators = iter(ring.gens())
    a = matrix(ring, n)
    for i in range(n):
        for j in range(i + 1, n):
            a[i, j] = next(generators)
    assert a**n == 0
    assert a**(n - 1) != 0
    e = identity_matrix(ring, n)
    inverse = e + sum(((-1)**j * a**j for j in range(1, n)), matrix(ring, n))
    assert (e + a) * inverse == e

for n in range(3, 7):
    e = identity_matrix(QQ, n)
    commutator = e + unit(n, 0, 1)
    for j in range(1, n - 1):
        other = e + unit(n, j, j + 1)
        commutator = commutator * other * commutator.inverse() * other.inverse()
        assert commutator == e + unit(n, 0, j + 1)
    assert commutator != e

# Two isomorphic minimal column ideals in simple M₂(Q), one simple factor.
swap = unit(2, 0, 1) + unit(2, 1, 0)
for i in range(2):
    assert unit(2, i, 0) * swap == unit(2, i, 1)
for i in range(2):
    for j in range(2):
        for k in range(2):
            assert (unit(2, i, j) * unit(2, k, 0)) * swap == (
                unit(2, i, j) * (unit(2, k, 0) * swap)
            )
print('IV §13 exact matrix, nilpotency, inverse, commutator and class-count checks passed')

# §14 pp.130,140,142,144–146: intertwining, evaluation, restriction of
# scalars and regular centralizers. All calculations are exact over QQ.
basis = [unit(2, i, j) for i in range(2) for j in range(2)]
# Flatten matrices explicitly; Sage list(matrix) supplies rows.
def coordinates(a):
    return [a[i, j] for i in range(2) for j in range(2)]
left = [matrix(QQ, [coordinates(a * x) for x in basis]).transpose() for a in basis]
right = [matrix(QQ, [coordinates(x * a) for x in basis]).transpose() for a in basis]
for i in range(4):
    for j in range(4):
        assert left[i] * right[j] == right[j] * left[i]
        ab = basis[i] * basis[j]
        lc = sum((ab[k // 2, k % 2] * left[k] for k in range(4)), matrix(QQ, 4))
        rc = sum((ab[k // 2, k % 2] * right[k] for k in range(4)), matrix(QQ, 4))
        assert left[i] * left[j] == lc
        assert right[j] * right[i] == rc
constraints = []
for a in left:
    cols = []
    for i in range(4):
        for j in range(4):
            b = unit(4, i, j)
            cols.append([((b*a-a*b)[r,c]) for r in range(4) for c in range(4)])
    constraints.extend(matrix(QQ, cols).transpose().rows())
assert matrix(QQ, constraints).right_kernel().dimension() == 4
assert matrix(QQ, [coordinates(x) for x in basis]).rank() == 4
# Scalar envelope of {I₂} has dimension one, not four (source = refuted).
assert matrix(QQ, [coordinates(identity_matrix(QQ, 2))]).rank() == 1
# Q(sqrt2) acts regularly in dimension2; no rational invariant line since
# characteristic polynomial t²−2 is irreducible. Original n vs l inconsistent.
sqrt2 = matrix(QQ, [[0,2],[1,0]])
assert sqrt2.charpoly().is_irreducible()
assert sqrt2**2 == 2 * identity_matrix(QQ, 2)
print('IV §14 exact regular hom/antihom, centralizer, envelope and scalar-restriction checks passed')

# §15 lemma4: source GF₂-only exception refuted by trivial base over GF₃.
field = GF(3)
swap = matrix(field, [[0,1],[1,0]])
v = vector(field, [1,1])
assert swap*v == v
assert v != 0
# Corrected nontrivial one-dimensional base: no common invariant line.
sign = matrix(field, [[-1,0],[0,1]])
lines = [vector(field, [1,t]) for t in field] + [vector(field, [0,1])]
def same_line(v, w):
    return matrix(field, [v,w]).rank() == 1
assert not any(same_line(v, swap*v) and same_line(v, sign*v) for v in lines)
# Author's Kronecker ordering is b⊗a (x index fastest).
ring = PolynomialRing(QQ, 16, 'z')
z = ring.gens()
a,b,c,d = [matrix(ring,2,2,z[4*j:4*j+4]) for j in range(4)]
tensor = lambda a,b: b.tensor_product(a)
assert tensor(a,b)*tensor(c,d) == tensor(a*c,b*d)
assert tensor(a+c,b) == tensor(a,b)+tensor(c,b)
assert tensor(a,b+d) == tensor(a,b)+tensor(a,d)
assert tensor(a,identity_matrix(ring,2)) == matrix(ring,4,4,lambda i,j: a[i%2,j%2] if i//2==j//2 else 0)
print('IV §15 exact wreath counterexample/corrected example and symbolic Kronecker identities passed')

# §§15–16: all matrix-unit tensor products span the full endomorphism
# algebra; the commutant of the first factor has dimension m².
tensors = [tensor(x,y) for x in basis for y in basis]
assert matrix(QQ, [list(x.list()) for x in tensors]).rank() == 16
constraints = []
for x in basis:
    h = tensor(x, identity_matrix(QQ,2))
    columns = [(unit(4,i,j)*h-h*unit(4,i,j)).list()
               for i in range(4) for j in range(4)]
    constraints.extend(matrix(QQ, columns).transpose().rows())
assert matrix(QQ, constraints).right_kernel().dimension() == 4
a = matrix(QQ, [[1,2],[3,5]])
b = matrix(QQ, [[2,1],[1,1]])
c = matrix(QQ, [[3,1],[2,1]])
assert tensor(a,b).inverse() == tensor(a.inverse(),b.inverse())
for x in basis:
    h = tensor(x, identity_matrix(QQ,2))
    g = tensor(a,b)
    assert g*h*g.inverse() == tensor(a*x*a.inverse(),identity_matrix(QQ,2))
    # Transport an intertwiner through a change of coordinates (lemma2).
    f = tensor(identity_matrix(QQ,2),c)
    transported = g*f*g.inverse()
    conjugate_h = g*h*g.inverse()
    assert transported*conjugate_h == conjugate_h*transported
print('IV §§15–16 exact tensor span, centralizer, inverse, normalizer and intertwiner transport checks passed')

# §17: the author's inseparable semisimple example over GF(2)(s).
ring = PolynomialRing(GF(2), 's')
field = ring.fraction_field()
s = field.gen()
c = matrix(field, [[0,s],[1,0]])
zero = matrix(field,2)
a = matrix(field,4,4,lambda i,j: c[i%2,j%2] if i//2<=j//2 else 0)
b = matrix(field,4,4,lambda i,j: c[i%2,j%2] if i//2==j//2 else 0)
assert a*b == b*a
assert a**2 == b**2 == s*identity_matrix(field,4)
assert a.minimal_polynomial() == b.minimal_polynomial()
assert a.minimal_polynomial().degree() == 2
assert a.minimal_polynomial().derivative() == 0
assert a-b != 0 and (a-b)**2 == 0
u = a*b.inverse()
assert u != identity_matrix(field,4)
assert (u-identity_matrix(field,4))**2 == 0

# Non-normal H≤S₃, H-invariant projection onto an initially non-G-invariant
# complement of the diagonal fixed line. Left-coset averaging is exact.
e = identity_matrix(QQ,3)
h = matrix(QQ, [[0,1,0],[1,0,0],[0,0,1]])
x = matrix(QQ, [[0,0,1],[0,1,0],[1,0,0]])
y = matrix(QQ, [[1,0,0],[0,0,1],[0,1,0]])
v = matrix(QQ,3,1,[1,1,1])
w = matrix(QQ,1,3,[1,1,2])
projection = e-v*w/4
assert h*projection == projection*h
representatives = [e,x,y]
average = sum((g*projection*g.inverse() for g in representatives),matrix(QQ,3))/3
assert average == e-v*v.transpose()/3
assert average**2 == average
assert average.right_kernel().basis_matrix().row_space() == v.transpose().row_space()
assert all(g*average == average*g for g in [h,x,y])
for g in representatives:
    assert (g*h)*projection*(g*h).inverse() == g*projection*g.inverse()
print('IV §17 exact inseparable example and non-normal-subgroup projection averaging checks passed')
