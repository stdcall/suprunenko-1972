"""§ 12: Brenner's reduction, powered entries, and transpose convention.

The missing right elementary operation in lemma 5 is verified with
independent polynomial entries. The Bezout conjugation is checked
symbolically with rho_31=0. Lemma 8's complete sequence of matrices is
checked for 320 integer SL_2 matrices at levels 2 through 6 and exponents
1 through 8. The identity-to-minus-identity reduction is checked exactly.
A quaternion example refutes ordinary transpose as an antihomomorphism
over the same noncommutative ring; the opposite-ring convention is needed.
No general congruence subgroup theorem or Dirichlet theorem is proved.
"""
from sage.all import ZZ, QQ, PolynomialRing, QuaternionAlgebra, matrix, identity_matrix

def elementary(R, n, row, column, value):
    result = identity_matrix(R, n)
    result[row, column] = value
    return result

R = PolynomialRing(QQ, names=('a','b','c','d','e','f','g','nu','u','v'))
a,b,c,d,e,f,g,nu,u,v = R.gens()
original = matrix(R, [[a,b,c], [d,e,f], [0,0,g]])
changed = original*elementary(R,3,2,1,nu)
assert changed.column(0) == original.column(0)
assert changed[2,1] == nu*g
assert original[2,1] == 0

r = matrix(R, [[a,b,c], [d,e,f], [0,g,nu]])
t = elementary(R,3,0,1,u)*elementary(R,3,1,2,-v)
assert (t*r*t.inverse())[1,1] == e-d*u-g*v

count = 0
for level in range(2,7):
    for first in range(-4,5):
        for second in range(-4,5):
            if not first or not second:
                continue
            x = (elementary(ZZ,3,0,1,first*level)
                 * elementary(ZZ,3,1,0,second*level)
                 * elementary(ZZ,3,0,1,level))
            alpha,beta,gamma,delta = x[0,0],x[0,1],x[1,0],x[1,1]
            assert alpha*delta-beta*gamma == 1
            change = matrix(ZZ, [[0,1,0], [0,0,-1], [-1,0,0]])
            conjugate = change*x*change.inverse()
            assert conjugate == matrix(ZZ, [[delta,0,-gamma], [0,1,0], [-beta,0,alpha]])
            for exponent in range(1,9):
                dk = (1+(-1)**(exponent+1)*(beta*gamma)**exponent)//alpha
                assert alpha*dk-(-1)**(exponent+1)*(beta*gamma)**exponent == 1
                xk = matrix(ZZ, [[alpha,beta**exponent,0],
                    [(-1)**(exponent+1)*gamma**exponent,dk,0], [0,0,1]])
                product = xk*conjugate
                first_step = elementary(ZZ,3,0,2,gamma)*product
                assert first_step == matrix(ZZ, [[1,beta**exponent,0],
                    [(-1)**(exponent+1)*gamma**exponent*delta,dk,
                     (-1)**(exponent+2)*gamma**(exponent+1)], [-beta,0,alpha]])
                second_step = (elementary(ZZ,3,1,0,
                    -(-1)**(exponent+1)*gamma**exponent*(delta-1))
                    *first_step*elementary(ZZ,3,0,1,-beta**exponent))
                dk_next = (1+(-1)**(exponent+2)*(beta*gamma)**(exponent+1))//alpha
                assert second_step == matrix(ZZ, [[1,0,0],
                    [(-1)**(exponent+1)*gamma**exponent,dk_next,
                     (-1)**(exponent+2)*gamma**(exponent+1)], [-beta,beta**(exponent+1),alpha]])
                third_step = (elementary(ZZ,3,2,0,beta)
                    * elementary(ZZ,3,1,0,(-1)**exponent*gamma**exponent)*second_step)
                assert third_step == matrix(ZZ, [[1,0,0],
                    [0,dk_next,(-1)**(exponent+2)*gamma**(exponent+1)],
                    [0,beta**(exponent+1),alpha]])
                count += 1
assert count == 2560

m = matrix(ZZ, [[-1,0],[0,-1]])
expected = (matrix(ZZ,[[-1,1],[0,-1]]), matrix(ZZ,[[0,1],[-1,-1]]),
    matrix(ZZ,[[0,1],[-1,0]]), matrix(ZZ,[[1,1],[-1,0]]),
    matrix(ZZ,[[1,0],[-1,1]]), identity_matrix(ZZ,2))
operations = ((0,1,-1,'right'),(1,0,1,'right'),(0,1,-1,'right'),
              (0,1,-1,'left'),(0,1,-1,'right'),(1,0,1,'left'))
for (row,column,value,side), target in zip(operations,expected):
    t = elementary(ZZ,2,row,column,value)
    m = m*t if side == 'right' else t*m
    assert m == target

H = QuaternionAlgebra(QQ,-1,-1)
i,j,_ = H.gens()
x,y = elementary(H,3,0,1,i),elementary(H,3,1,2,j)
assert (x*y).transpose() != y.transpose()*x.transpose()
assert (x*y).transpose()[2,0] == i*j
assert (y.transpose()*x.transpose())[2,0] == j*i
print("ok § 12: polynomial reductions; 2560 powered-entry steps; 6 sign steps; transpose obstruction")
