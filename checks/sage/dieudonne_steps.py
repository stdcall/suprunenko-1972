"""§ 9, lemma 2: ten printed matrices form nine elementary row steps.

All nine transitions are checked for 36 pairs in the rational Hamilton
quaternion division algebra, including noncommuting pairs. The chosen
row multipliers are derived independently from row addition. This exact
finite check does not establish the identity over every division ring.
"""
from itertools import product
from sage.all import QQ, QuaternionAlgebra, matrix

H = QuaternionAlgebra(QQ, -1, -1)
i, j, k = H.gens()
units = (H(1), i, j, k, 1+i, 1+j)
count = 0
for alpha, beta in product(units, repeat=2):
    ai, bi = alpha.inverse(), beta.inverse()
    conjugate = alpha * beta * ai
    mu = conjugate * bi
    printed = [matrix(H, x) for x in (
        [[1, 0], [0, 1]],
        [[1, 0], [ai, 1]],
        [[0, -alpha], [ai, 1]],
        [[0, -alpha], [ai, bi]],
        [[conjugate, 0], [ai, bi]],
        [[conjugate, 0], [1, bi]],
        [[0, -mu], [1, bi]],
        [[0, -mu], [1, mu]],
        [[1, 0], [1, mu]],
        [[1, 0], [0, mu]],
    )]
    operations = (
        (1, 0, ai),
        (0, 1, -alpha),
        (1, 0, (1-bi) * ai),
        (0, 1, alpha * beta),
        (1, 0, (1-ai) * conjugate.inverse()),
        (0, 1, -conjugate),
        (1, 0, (bi-mu) * mu.inverse()),
        (0, 1, H(1)),
        (1, 0, H(-1)),
    )
    for before, after, (dst, src, coefficient) in zip(
            printed, printed[1:], operations):
        result = matrix(H, before)
        result.set_row(dst, before.row(dst) + coefficient * before.row(src))
        assert result == after
        count += 1
assert i*j != j*i
assert count == 324
print(f"ok § 9: {count} exact elementary steps over rational quaternions")
