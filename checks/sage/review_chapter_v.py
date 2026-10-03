"""Independent bounded and symbolic checks of chapter V §§18–20.

Checks the block transvection products (9)–(10) and the recursively
constructed nontrivial derived words in theorem1 for n=2..33 over GF(2)
and Z/4. The latter are witnesses, not a proof of the general derived
length theorem. Polynomial matrix identities check arbitrary scalar
parameters; a noncommutative 2x2 block pair checks multiplication order.
S5 refutes the printed omission of 'solvable' in theorem5's last clause.
Section19 checks clock/shift commutators and finite abelian automorphism
bounds. Section20 checks a symbolic graph image and standard tensor-pair
dimensions/commutators; none of these examples proves the classification.
"""

from sage.all import (
    QQ, GF, Zmod, PolynomialRing, SymmetricGroup,
    matrix, identity_matrix, prod, MatrixGroup,
)


def transvection(ring, n, i, j, value):
    result = identity_matrix(ring, n)
    result[i, j] = value
    return result


def commutator(a, b):
    return a * b * a.inverse() * b.inverse()


polynomials = PolynomialRing(QQ, names=('a', 'b'))
a, b = polynomials.gens()
x = transvection(polynomials, 3, 0, 1, a)
y = transvection(polynomials, 3, 1, 2, b)
assert commutator(x, y) == transvection(polynomials, 3, 0, 2, a*b)

# Noncommutative coefficient order is visible in these expanded blocks.
ring = Zmod(4)
A = matrix(ring, [[1, 1], [0, 1]])
B = matrix(ring, [[0, 1], [1, 0]])
assert A*B != B*A
X = identity_matrix(ring, 6)
Y = identity_matrix(ring, 6)
X[0:2, 2:4] = A
Y[2:4, 4:6] = B
expected = identity_matrix(ring, 6)
expected[0:2, 4:6] = A*B
assert commutator(X, Y) == expected


def derived_word(ring, n, i, distance):
    if distance == 1:
        return transvection(ring, n, i, i+1, ring.one())
    half = distance // 2
    return commutator(
        derived_word(ring, n, i, half),
        derived_word(ring, n, i+half, half),
    )


count = 0
for ring in (GF(2), Zmod(4)):
    for n in range(2, 34):
        mu = (n-1).bit_length()
        distance = 2**(mu-1)
        assert distance < n <= 2**mu
        word = derived_word(ring, n, 0, distance)
        assert word == transvection(ring, n, 0, distance, ring.one())
        assert word != identity_matrix(ring, n)
        count += 1

# Every maximal transitive subgroup of S5 is S5 itself; it is not solvable.
printed_maximal_transitive = SymmetricGroup(5)
assert printed_maximal_transitive.is_transitive()
assert not printed_maximal_transitive.is_solvable()
assert count == 64
print(f"ok review chapter V: {count} derived witnesses, 2 identities, S5")

# §19 lemma3/4 and theorem2: one symplectic pair in degrees2,3,5.
pair_count = 0
for p, q in ((2, 5), (3, 13), (5, 11)):
    field = GF(q)
    root = field.multiplicative_generator()**((q-1)//p)
    clock = matrix.diagonal(field, [root**i for i in range(p)])
    shift = matrix(field, p, p)
    for i in range(p):
        shift[i, (i+1) % p] = 1
    bracket = commutator(clock, shift)
    assert bracket == root**(-1)*identity_matrix(field, p)
    assert bracket.multiplicative_order() == p
    representatives = [clock**i * shift**j
                       for i in range(p) for j in range(p)]
    assert matrix(field, [x.list() for x in representatives]).rank() == p*p
    assert len({tuple(x.list()) for x in representatives}) == p*p
    for x in representatives:
        power = x**p
        assert power == power[0, 0]*identity_matrix(field, p)
        for y in representatives:
            bracket = commutator(x, y)
            assert bracket == bracket[0, 0]*identity_matrix(field, p)
            assert bracket**p == identity_matrix(field, p)
            pair_count += 1

# The product bound in theorem4 for every finite abelian group of order<=64.
from sage.libs.gap.libgap import libgap


def invariant_sequences(previous=1, current=1, sequence=()):
    if sequence:
        yield sequence
    for value in range(max(2, previous), 64//current+1):
        if value % previous == 0:
            yield from invariant_sequences(value, current*value,
                                           sequence+(value,))


abelian_count = 0
for invariants in invariant_sequences():
    order = int(prod(invariants))
    group = libgap.AbelianGroup(list(invariants))
    automorphisms = int(libgap.Size(libgap.AutomorphismGroup(group)))
    for r in range(2, 9):
        if order <= r*r:
            k = (r*r).bit_length()-1
            bound = prod(r*r-2**j for j in range(k))
            assert automorphisms <= bound
            abelian_count += 1
assert pair_count == 2**4+3**4+5**4
print(f"ok §19: {pair_count} central commutators, "
      f"{abelian_count} abelian automorphism bounds")

# Printed page210: the image of one rho-dimensional coordinate block is a graph,
# not the 2rho-dimensional sum of two blocks. Generic invertible T, rho=2.
graph_ring = PolynomialRing(QQ, names=('a', 'b', 'c', 'd'))
ga, gb, gc, gd = graph_ring.gens()
graph_field = graph_ring.fraction_field()
generic = matrix(graph_field, [[ga, gb], [gc, gd]])
assert generic.det() != 0
coordinate = identity_matrix(graph_field, 2).stack(matrix(graph_field, 2, 2, 0))
graph = identity_matrix(graph_field, 2).stack(generic)
other_coordinate = matrix(graph_field, 2, 2, 0).stack(identity_matrix(graph_field, 2))
assert graph.rank() == 2
assert coordinate.augment(other_coordinate).rank() == 4
assert graph.augment(coordinate).rank() == 4
assert graph.augment(other_coordinate).rank() == 4

# Printed page220: corrected tensor factors have total degree q^l, with prescribed
# central commutators and commuting distinct pairs, for q=2,3 and l=1..3.
standard_count = 0
for q, field_order in ((2, 5), (3, 13)):
    field = GF(field_order)
    eta = field.multiplicative_generator()**((field_order-1)//q)
    clock = matrix.diagonal(field, [eta**j for j in range(q)])
    shift = matrix(field, q, q, 0)
    for j in range(q):
        shift[(j+1)%q, j] = 1
    for degree_exponent in range(1, 4):
        cs, ds = [], []
        for i in range(1, degree_exponent+1):
            left = identity_matrix(field, q**(i-1))
            right = identity_matrix(field, q**(degree_exponent-i))
            c = left.tensor_product(clock).tensor_product(right)
            d = left.tensor_product(shift).tensor_product(right)
            unit = identity_matrix(field, q**degree_exponent)
            assert c.nrows() == d.nrows() == q**degree_exponent
            assert c**q == d**q == unit
            assert commutator(c, d) == eta*unit
            cs.append(c)
            ds.append(d)
            standard_count += 1
        for i in range(degree_exponent):
            for j in range(degree_exponent):
                if i != j:
                    assert commutator(cs[i], cs[j]) == unit
                    assert commutator(ds[i], ds[j]) == unit
                    assert commutator(cs[i], ds[j]) == unit
print(f"ok §20: generic graph rank2 versus sum rank4; {standard_count} tensor pairs")

# §21 theorem2: a missing block-degree-one example over GF3.
f3=GF(3)
signed=MatrixGroup([
    matrix.diagonal(f3, [-1,1,1]),
    matrix(f3, [[0,1,0],[1,0,0],[0,0,1]]),
    matrix(f3, [[0,0,1],[1,0,0],[0,1,0]])])
signed_matrices=[g.matrix() for g in signed]
assert signed.order()==48 and signed.is_solvable()
assert matrix(f3,[g.list() for g in signed_matrices]).rank()==9
assert 78%48!=0

# General polynomial identities for nonsplit generators; valid in odd
# characteristic under theta^2+omega^2=-1 (determinant is2).
r=PolynomialRing(QQ,names=('theta','omega'))
theta,omega=r.gens()
relation=r.ideal(theta**2+omega**2+1).groebner_basis()
qa=matrix(r,[[0,-1],[1,0]])
qb=matrix(r,[[theta,omega],[omega,-theta]])
qg=identity_matrix(r,2)+qa
qh=qa+qb
for expression in (qh*qa-qb*qh,qh*qb-qa*qh,qg*qa-qa*qg,qg*qb-qa*qb*qg):
    assert all(x.reduce(relation)==0 for x in expression.list())
assert (qh.det()-2).reduce(relation)==0

# Two negative quaternion pairs cancel to two positive pairs, GF3 degree4.
aa=matrix(f3,[[0,-1],[1,0]])
bb=matrix(f3,[[1,1],[1,-1]])
ii=identity_matrix(f3,2)
c1,d1,c2,d2=aa.tensor_product(ii),bb.tensor_product(ii),ii.tensor_product(aa),ii.tensor_product(bb)
new_pairs=[(c1*d1*d2,d1*d2),(c1*c2,(c1*c2)*d2)]
unit4=identity_matrix(f3,4)
for cc,dd in new_pairs:
    assert cc**2==dd**2==unit4 and commutator(cc,dd)==-unit4
assert all(commutator(x,y)==unit4 for x in new_pairs[0] for y in new_pairs[1])

# Exact SL2(7) candidate exceptions: find conjugates of both torus
# normalizers inside the determinant-one exceptional normalizer of Q8.
f7=GF(7)
theta7,omega7=next((x,y) for x in f7 for y in f7 if x*x+y*y==-1)
qa7=matrix(f7,[[0,-1],[1,0]])
qb7=matrix(f7,[[theta7,omega7],[omega7,-theta7]])
g3=MatrixGroup([qa7,qb7,identity_matrix(f7,2)+qa7,qa7+qb7,f7.multiplicative_generator()*identity_matrix(f7,2)])
u3={tuple(g.matrix().list()) for g in g3 if g.matrix().det()==1}
assert g3.order()==144 and len(u3)==48 and g3.is_solvable()
u1gens=[matrix.diagonal(f7,[f7.multiplicative_generator(),f7.multiplicative_generator()**-1]),qa7]
u1=MatrixGroup(u1gens)
assert u1.order()==12
extension=GF(49,name='z')
z=extension.gen()
mu=extension.multiplicative_generator()
mul=matrix(f7,[list(mu._vector_()),list((mu*z)._vector_())]).transpose()
frob=matrix(f7,[list(extension(1)._vector_()),list((z**7)._vector_())]).transpose()
g2=MatrixGroup([mul,frob])
u2gens=[g.matrix() for g in g2 if g.matrix().det()==1]
assert g2.order()==96 and len(u2gens)==16
sl=[g.matrix() for g in MatrixGroup([matrix(f7,[[1,1],[0,1]]),matrix(f7,[[1,0],[1,1]])])]
assert len(sl)==336
found=[]
for generators in (u1gens,u2gens):
    conjugator=next((t for t in sl if all(tuple((t*g*t.inverse()).list()) in u3 for g in generators)),None)
    if conjugator is None:
        # The second GL class is conjugated by a nonsquare determinant.
        nonsquare=matrix.diagonal(f7,[f7.multiplicative_generator(),1])
        conjugator=next(t*nonsquare for t in sl if all(tuple((t*nonsquare*g*(t*nonsquare).inverse()).list()) in u3 for g in generators))
    found.append(list(conjugator.list()))
print('ok §21: signed group48 envelope rank9; polynomial quaternion identities; pair cancellation; SL2(7) U1/U2 < U3, conjugators',found)
