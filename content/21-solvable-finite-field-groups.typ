#import "main-defs.typ": *
#import "statements.typ": *

#heading(level: 2)[Разрешимые группы матриц над конечным полем]
<sec:solvable-finite-field-groups>

#source(230, printed: 227)
=== Случай, когда $m=n$ <ss:solvable-finite-field-full-degree>

Будем сперва считать, что $Delta$ — произвольное поле. Пусть $G$ — максимальная
разрешимая примитивная подгруппа группы $GL(n, Delta)$, а $F=K^*$ — максимальный
абелев нормальный делитель группы $G$, где $K:Delta=n$. Обозначим буквой
$cal(G)$ группу всех автоморфизмов поля $K$ относительно поля $Delta$, а
символом $N(F)$ — нормализатор $F$ в $GL(n, Delta)$.

#lemma[
  Фактор-группа $N(F) \/ F$ изоморфна некоторой подгруппе группы $cal(G)$. Если
  $K$ — простое расширение поля $Delta$, то $N(F) \/ F ≅ cal(G)$. Группа $G$
  максимальна среди разрешимых подгрупп группы $N(F)$, а $G \/ F$ изоморфна
  некоторой разрешимой подгруппе группы $cal(G)$. Если $K$ — простое расширение
  поля $Delta$, то группа $G \/ F$ изоморфна максимальной разрешимой подгруппе
  группы $cal(G)$.
] <lem:solvable-finite-field-normalizer-galois>
#proof[
  Ясно, что $G$ является подгруппой группы $N(F)$. Рассмотрим гомоморфизм
  $ gamma: N(F) -> cal(G), quad g |-> sigma_g, $
  где $sigma_g:K -> K$, $sigma_(g)(x)=g x g^(-1)$. По условию $K:Delta=n$,
  следовательно, централизатор $K$ в $GL(n, Delta)$ равен $F$, т.~е.
  $Ker gamma=F$, а фактор-группа $N(F) \/ F$ изоморфна некоторой подгруппе
  группы $cal(G)$. Покажем теперь, что в случае, когда $K$ — простое расширение
  поля $Delta$, гомоморфизм $gamma$ сюръективен. Пусть $K=Delta(theta)$, а
  $sigma in cal(G)$. Тогда матрицы $theta$ и $theta_1=sigma(theta)$ имеют один и
  тот же неприводимый в $Delta[x]$ характеристический полином. Следовательно,
  $sigma(theta)=a theta a^(-1)$, где $a in GL(n, Delta)$. Очевидно, что
  $a in N(F)$, $sigma(x)=a x a^(-1)$ для $x in K$. Сюръективность $gamma$
  доказана. Следовательно, если $K$ — простое расширение $Delta$, то
  $N(F) \/ F ≅ cal(G)$.
]

Применим теперь лемму~@lem:solvable-finite-field-normalizer-galois к случаю,
когда $Delta$ — конечное поле. #theorem[
  Пусть $Delta=GF(p^t)$, $G$ — максимальная разрешимая примитивная подгруппа
  группы $GL(n, Delta)$, $F=K^*$ — максимальный абелев нормальный делитель
  группы $G$, где $K:Delta=n$. Тогда:

  (i) $G$ — циклическое расширение группы $K^*$ и
  $ card G=n(p^(n t)-1); $ <eq:solvable-finite-field-semilinear-order>
  #source(231, printed: 228)
  (ii) если пространство $Delta^n$ отождествить с $K$, то элементы $g$ группы
  $G$ можно записать в виде
  $ g(x)=lambda x^(p^(t u)), $ <eq:solvable-finite-field-semilinear-map>
  где $x in K$, $lambda in K^*$, $u=0,1,dots.c,n-1$.
] <th:solvable-finite-field-full-degree-semilinear>
#proof[
  По условию $Delta=GF(p^t)$, $K=GF(p^(n t))$. Следовательно,
  $cal(G)=cal(G)(K, Delta)$ — циклическая группа порядка $n$. В силу
  леммы~@lem:solvable-finite-field-normalizer-galois $G \/ F$ — циклическая
  группа порядка $n$. Отсюда вытекает (i). Докажем (ii). Положим $Delta^n=K$.
  Тогда $F$ состоит из всех отображений $f$ вида
  $ f:K -> K, quad f(x)=lambda x, quad x in K, quad lambda in K^*. $
  В силу леммы~@lem:solvable-finite-field-normalizer-galois $N(F):F=n$,
  $N(F)=G$. С другой стороны, число элементов $g$
  вида~@eq:solvable-finite-field-semilinear-map равно $card N(F)$ и для таких
  элементов $g F g^(-1)=F$. Следовательно, $G=N(F)$ состоит из всех элементов
  вида~@eq:solvable-finite-field-semilinear-map.
]

Подгруппу группы $GL(n, Delta)$, состоящую из всех элементов
вида~@eq:solvable-finite-field-semilinear-map, обозначим через
$ G_(n(p^(n t)-1)). $ <eq:solvable-finite-field-semilinear-group>

#lemma[
  Пусть пара $(n, Delta)$, где $n$ — целое число, а $Delta=GF(p^t)$, подчинена
  следующему условию:

  (a) для любого делителя $d$ числа $n$, где $1 <= d < n$, найдется такой
  простой делитель $q$ числа $n / d$, что $q divides.not p^(d t)-1$. Тогда любая
  максимальная разрешимая примитивная подгруппа группы $GL(n, Delta)$ сопряжена
  в $GL(n, Delta)$ с $G_(n(p^(n t)-1))$.
] <lem:solvable-finite-field-prime-divisor-condition>
Утверждение леммы вытекает из
следствия~@cor:maximal-primitive-solvable-roots-of-unity и
теоремы~@th:solvable-finite-field-full-degree-semilinear.

#theorem[
  Пусть $Delta=GF(p^t)$, а для каждого делителя $n_1$ числа $n$ такого, что
  $1 < n_1 <= n$, пара $(n_1, Delta)$ подчинена условию (a)
  леммы~@lem:solvable-finite-field-prime-divisor-condition. Тогда любая
  максимальная неприводимая разрешимая подгруппа $G$ группы $GL(n, Delta)$
  сопряжена в $GL(n, Delta)$ либо с группой $G_(n(p^(n t)-1))$, либо с группой
  $G_(n_1(p^(n_1 t)-1)) Wr Gamma$, где $n_1>=1$ — делитель числа $n$, $Gamma$ —
  максимальная транзитивная разрешимая подгруппа симметрической группы $S_k$,
  $k=n n_1^(-1)$.
] <th:solvable-finite-field-prime-divisor-wreath-classification>
#proof[
  Если $G$ примитивна, то теорема следует из
  леммы~@lem:solvable-finite-field-prime-divisor-condition. Пусть $G$
  импримитивна. Тогда,
  #source(232, printed: 229)
  согласно теореме~@th:solvable-imprimitive-wreath-reduction, $G$ сопряжена в
  $GL(n, Delta)$ с группой $frak(G) Wr Gamma$, где $frak(G)$ — максимальная
  примитивная разрешимая подгруппа группы $GL(n_1, Delta)$, $Gamma$ —
  максимальная транзитивная разрешимая подгруппа симметрической группы $S_k$,
  $k n_1=n$. В силу леммы~@lem:solvable-finite-field-prime-divisor-condition
  группа $frak(G)$ сопряжена в $GL(n_1, Delta)$ с группой
  $G_(n_1(p^(n_1 t)-1))$. Следовательно, $G$ сопряжена с
  $G_(n_1(p^(n_1 t)-1)) Wr Gamma$.
]
Условия теоремы~@th:solvable-finite-field-prime-divisor-wreath-classification
выполняются, в частности, если $n=q^l$, $Delta=GF(p^t)$, где $q$ — простое число
и $q divides.not p^t-1$. Действительно, в этом случае, как легко проверить,
$(q,p^(n t)-1)=1$.

=== Образующие группы $Q$ <ss:solvable-finite-field-sylow-generators>

Пусть $Delta$ — произвольное поле, $G$ — максимальная примитивная разрешимая
подгруппа группы $GL(n, Delta)$, $A$ и $F=K^*$ — группы
ряда~@eq:maximal-primitive-solvable-invariant-series (см.
§~@sec:maximal-primitive-solvable-groups,
п.~@ss:maximal-primitive-solvable-abelian-quotient), $K:Delta=m<n$, $q$ —
простой делитель числа $n / m$, а $Q \/ F$ — $q$-подгруппа Силова группы
$A \/ F$. При этих обозначениях справедлива #lemma[
  Пусть $Q=B C$, где $B$ и $C$ — такие подгруппы группы $Q$, что $(B,C)=1$,
  $C supset F$. Если $D$ — нормальный делитель группы $C$, группа $C \/ D$
  локально циклична, а центр группы $D$ содержится в $F$, то $(Q,C)=(D,D)$.
] <lem:solvable-finite-field-sylow-commutator-reduction>
#proof[
  Так как $(B,C)=1$, то $(Q,C)=(C,C)$. Возможны лишь два случая: 1) $(D,D)=1$,
  2) $(D,D)=(Q,Q)$. Во втором случае лемма очевидна. Рассмотрим первый случай.
  Пусть $(D,D)=1$. Тогда, по условию, $Z(D)=D subset F$. В силу локальной
  цикличности $C \/ D$ группа $C$ абелева. Следовательно, $(Q,C)=(C,C)=1=(D,D)$.
]
Докажем еще одну лемму о группе $Q$. #lemma[
  Пусть $Delta$ — алгебраическое расширение конечного поля, а
  $Q_0=Q ∩ SL(n, Delta)$. Тогда $(Q_0,Q_0) != 1$.
] <lem:solvable-finite-field-sylow-determinant-kernel>
#proof[
  Рассмотрим отображение
  $ delta:Q -> Delta^*, quad x |-> det x, $
  при котором, очевидно, $Ker delta=Q_0$, $Im delta subset Delta^*$,
  $Im delta ≅ Q \/ Q_0$. Так как $Delta^*$ — локально циклическая группа, то и
  фактор-группа $Q \/ Q_0$ локально циклична. Очевидно, центр $Z(Q_0)$ группы
  $Q_0$ является нормальным делителем в $G$. Следовательно, $Z(Q_0) subset F$.
  Если теперь положить
  #source(233, printed: 230)
  $B=F$, $C=Q$, $D=Q_0$, то $B$, $C$ и $D$ будут удовлетворять условиям
  леммы~@lem:solvable-finite-field-sylow-commutator-reduction. Согласно
  лемме~@lem:solvable-finite-field-sylow-commutator-reduction
  $(Q_0,Q_0)=(Q,Q) != 1$.
]
В силу следствия~@cor:maximal-primitive-solvable-sylow-pairs группу $Q$ можно
представить в виде
$ Q=(c_1)(d_1)dots.c(c_l)(d_l)F, $ <eq:solvable-finite-field-sylow-pairs>
$
  (c_j,d_j)=eta, quad eta^q=1, quad eta != 1, quad eta in F, quad c_j^q,d_j^q
  in F,
$ <eq:solvable-finite-field-sylow-pair-relations>
а элементы, принадлежащие различным парам $c_j$, $d_j$, перестановочны.
#theorem[
  Пусть $Delta$ — алгебраическое расширение конечного поля. Тогда образующие
  $c_nu$, $d_nu$ группы $Q$ можно выбрать так, что кроме
  формул~@eq:solvable-finite-field-sylow-pairs и
  @eq:solvable-finite-field-sylow-pair-relations будут верны равенства:
  $
    c_nu^q=d_nu^q=1, quad nu=1,dots.c,l,
  $ <eq:solvable-finite-field-sylow-odd-generator-powers>
  (при $q>2$) и
  $
    c_nu^2=plus.minus 1, quad d_nu^2=plus.minus 1, quad nu=1,dots.c,l,
  $ <eq:solvable-finite-field-sylow-even-generator-powers>
  (при $q=2$).
] <th:solvable-finite-field-sylow-generator-normalization>
#proof[
  Положим
  $
    B=(c_1)(d_1)dots.c(c_(j-1))(d_(j-1))(eta), \
    C=(c_j)(d_j)dots.c(c_l)(d_l)F, \
    D=cases(
      {x | x in C, x^q=1} & "при" q>2, {x | x in C, x^q=plus.minus 1} &
      "при" q=2
    ).
  $ <eq:solvable-finite-field-sylow-power-kernel>
  Тогда $Q=B C$, $(B,C)=1$, $C supset F$. Пусть $u,v in D$. При $q>2$
  $ u^q=v^q=1, quad v u=lambda u v, quad lambda in F, quad lambda^q=1; $
  $ (u v)^q=lambda^((q(q-1))/2)u^q v^q=1. $
  Следовательно, $u v in D$. При $q=2$
  $
    u^2=plus.minus 1, quad v^2=plus.minus 1, quad v u=plus.minus u v, quad (u
      v)^2=plus.minus 1,
  $
  т.~е. $u v in D$. Отсюда вытекает, что $D$ — нормальный делитель группы $C$.

  Фактор-группа $C \/ D$ локально циклична. Действительно, если $q>2$, то
  рассмотрим отображение $gamma:C -> F$,
  #source(234, printed: 231)
  $x |-> x^q$. Как легко подсчитать,
  $ gamma(x y)=(y,x)^((q(q-1))/2)x^q y^q=x^q y^q=gamma(x)gamma(y). $
  Следовательно, $gamma$ — гомоморфизм, $Im gamma subset F$, $Ker gamma=D$. Так
  как $Delta$ — алгебраическое расширение конечного поля, то $F=K^*$ — локально
  циклическая группа. Следовательно, при $q>2$ группа $C \/ D ≅ Im gamma$
  локально циклична. Если же $q=2$, то рассмотрим отображение
  $
    gamma_1:C \/ {plus.minus 1} -> F \/ {plus.minus 1}, quad {plus.minus 1}x
    |-> {plus.minus 1}x^2.
  $
  Очевидно, что $gamma_1$ — гомоморфизм, $Ker gamma_1=D \/ {plus.minus 1}$,
  $
    C \/ D ≅ (C \/ {plus.minus 1}) \/ (D \/ {plus.minus 1}) ≅ Im gamma_1
    subset F \/ {plus.minus 1}.
  $
  Следовательно, группа $C \/ D$ локально циклична и при $q=2$. Для применимости
  леммы~@lem:solvable-finite-field-sylow-commutator-reduction надо еще показать,
  что центр $Z(D)$ группы $D$ содержится в $F$. Пусть сперва $j=1$. Тогда
  $B=(eta)$, $C=Q$, а группа $D$ инвариантна в $G$. Следовательно,
  $Z(D) subset F$. Итак, при $j=1$ группы $B,C,D$ удовлетворяют условиям
  леммы~@lem:solvable-finite-field-sylow-commutator-reduction, т.~е.
  $(D,D)=(Q,C)=(C,C)$. Отсюда $(D,D) != 1$. Тогда мы можем считать, что одна
  пара $c_1,d_1$ принадлежит группе $D$, т.~е.
  $
    c_1^q=d_1^q=1 quad "при" q>2, \
    c_1^2=plus.minus 1, quad d_1^2=plus.minus 1 quad "при" q=2.
  $
  Пусть для $j-1$ пар $c_1,d_1,dots.c,c_(j-1),d_(j-1)$ выполняются условия
  $ c_1^q=d_1^q=dots.c=c_(j-1)^q=d_(j-1)^q=1 quad "при" q>2, $
  $
    c_1^2=plus.minus 1, quad d_1^2=plus.minus 1, dots.c, c_(j-1)^2=plus.minus
    1, quad d_(j-1)^2=plus.minus 1 quad "при" q=2,
  $
  а $B,C$ и $D$ заданы формулами~@eq:solvable-finite-field-sylow-power-kernel.
  Введем еще группу $overline(Q)$, положив
  $
    overline(Q)={x | x in Q, x^q=1} quad "при" q>2, \
    overline(Q)={x | x in Q, x^2=plus.minus 1} quad "при" q=2.
  $
  Группа $overline(Q)$ инвариантна в $G$, следовательно, ее центр
  $Z(overline(Q))$ содержится в $F$. Ясно, что $B subset overline(Q)$. Пусть
  $a in overline(Q)$, тогда
  $
    a=b c, quad b in B, quad c in C.
  $ <eq:solvable-finite-field-normalized-factorization>
  #source(235, printed: 232)
  Для $c$ из~@eq:solvable-finite-field-normalized-factorization имеем $c in D$,
  т.~е. $overline(Q)=B D$. Так как $(B,D)=1$, то
  $Z(D) subset Z(overline(Q)) subset F$. Таким образом, $B,C,D$ удовлетворяют
  условиям леммы~@lem:solvable-finite-field-sylow-commutator-reduction.
  Следовательно, $c_j,d_j$ можно выбрать в $D$. Отсюда и следует теорема.
]
Доказанная теорема позволяет матрицам группы $A$ придать канонический вид, если
основное поле $Delta$ является алгебраическим расширением конечного поля.

Согласно §~@sec:maximal-primitive-solvable-groups группа $A$
ряда~@eq:maximal-primitive-solvable-invariant-series приводима к виду
$ A=Q^1 dot(times) dots.c dot(times) Q^k. $
Следовательно, достаточно рассмотреть группы $Q^j ≅ Q_j$. #theorem[
  Пусть $Delta$ — алгебраическое расширение конечного поля, а $q_j=q>2$. Тогда в
  подходящем базисе пространства $K^(q^l)$ группе $Q^j$ можно придать вид
  $
    Q^j=(u_1)(v_1)dots.c(u_l)(v_l)F,
  $ <eq:solvable-finite-field-canonical-sylow-pairs>
  при этом
  $
    u_nu=E_(q^(nu-1)) dot(times) c dot(times) E_(q^(l-nu)), \
    v_nu=E_(q^(nu-1)) dot(times) d dot(times) E_(q^(l-nu)),
  $ <eq:solvable-finite-field-canonical-sylow-matrices>
  где
  $ c=diag[1,eta,dots.c,eta^(q-1)], quad d=mat(0, 1; E_(q-1), 0), $
  $ eta^q=1, quad eta != 1, quad eta in K^*, quad nu=1,dots.c,l. $
] <th:solvable-finite-field-odd-sylow-canonical-form>
#proof[
  Пусть $phi:Q_j -> Q^j$ — изоморфизм, а $overline(c)_nu=phi(c_nu)$,
  $overline(d)_nu=phi(d_nu)$, $nu=1,dots.c,l$
  (см.~@eq:solvable-finite-field-sylow-pairs). По
  теореме~@th:solvable-finite-field-sylow-generator-normalization
  $ overline(c)_nu^q=overline(d)_nu^q=1, quad nu=1,dots.c,l. $
  С другой стороны, как легко проверить,
  $ u_nu^q=v_nu^q=1, quad (u_nu,v_nu)=(overline(c)_nu,overline(d)_nu)=eta, $
  а матрицы, принадлежащие различным парам $u_nu,v_nu$, перестановочны.
  Следовательно, отображение
  $ overline(c)_nu |-> u_nu, quad overline(d)_nu |-> v_nu, quad nu=1,dots.c,l, $
  можно продолжить до центрального автоморфизма алгебры $[Q^j]=K_(q^l)$. Поэтому
  в $GL(q^l, K)$ есть такая матрица $t$, что $t overline(c)_nu t^(-1)=u_nu$,
  $t overline(d)_nu t^(-1)=v_nu$, $nu=1,dots.c,l$.
]
#source(236, printed: 233)
#theorem[
  Пусть $Delta$ — алгебраическое расширение конечного поля, а $q_j=q=2$.

  (i) Если в $K^*$ есть элемент 4-го порядка, то $Q^j$ задается
  формулами~@eq:solvable-finite-field-canonical-sylow-pairs и
  @eq:solvable-finite-field-canonical-sylow-matrices.

  (ii) Если в $K^*$ нет элемента 4-го порядка, то возможны два случая:

  1) $Q^j$ задается формулами~@eq:solvable-finite-field-canonical-sylow-pairs и
  @eq:solvable-finite-field-canonical-sylow-matrices, где надо положить $q=2$,
  $eta=-1$;

  2) $Q^j$ задается формулой~@eq:solvable-finite-field-canonical-sylow-pairs,
  $u_nu$ и $v_nu$ при $nu != l$ определяются
  формулами~@eq:solvable-finite-field-canonical-sylow-matrices, где надо
  положить $q=2$, $eta=-1$, а
  $
    u_l=E_(2^(l-1)) dot(times) mat(0, -1; 1, 0), quad v_l=E_(2^(l-1))
    dot(times) mat(gamma, delta; delta, -gamma),
  $
  $ gamma^2+delta^2+1=0, quad gamma,delta in K. $
] <th:solvable-finite-field-even-sylow-canonical-form>
#proof[
  Пусть в $K^*$ есть элемент 4-го порядка. Тогда в
  теореме~@th:solvable-finite-field-sylow-generator-normalization можно
  вместо~@eq:solvable-finite-field-sylow-even-generator-powers написать
  $c_nu^2=d_nu^2=1$, $nu=1,dots.c,l$. Следовательно,
  теорема~@th:solvable-finite-field-odd-sylow-canonical-form в этом случае верна
  и при $q=2$. Итак, (i) доказано. Пусть теперь в $K^*$ нет элемента 4-го
  порядка. Если $c_nu^2=d_nu^2=1$, $nu=1,dots.c,l$, то $Q^j$ задается
  формулами~@eq:solvable-finite-field-canonical-sylow-pairs и
  @eq:solvable-finite-field-canonical-sylow-matrices. Остается рассмотреть
  случай, когда при некотором $nu$ либо $c_nu^2=-1$, либо $d_nu^2=-1$. Если
  $c_nu^2=-d_nu^2=plus.minus 1$, то пару $c_nu,d_nu$ можно заменить такой парой
  $c_nu^prime,d_nu^prime$, что $(c_nu^prime)^2=(d_nu^prime)^2=1$. Действительно,
  пусть, например, $c_nu^2=-d_nu^2=-1$. Тогда заменим пару $c_nu,d_nu$ парой
  $c_nu d_nu,d_nu$, $(c_nu d_nu)^2=-c_nu^2 d_nu^2=1$. Следовательно, мы можем
  считать, что $c_nu^2=d_nu^2=plus.minus 1$. Покажем теперь, что $c_j,d_j$ можно
  так выбрать, что $c_j^2=d_j^2=1$, $j=1,dots.c,l-1$, а
  $c_l^2=d_l^2=plus.minus 1$. Пусть имеются две пары
  $ c_nu^2=d_nu^2=-1, quad c_mu^2=d_mu^2=-1, quad mu != nu. $
  Тогда пары $c_nu,d_nu$ и $c_mu,d_mu$ заменим парами $c_nu,d_nu d_mu$ и
  $c_nu c_mu,d_mu$; $(d_nu d_mu)^2=(c_nu c_mu)^2=1$. Согласно предыдущему, в
  свою очередь, две последние пары можно заменить такими парами
  $c_nu^prime,d_nu^prime$ и $c_mu^prime,d_mu^prime$, что
  $(c_nu^prime)^2=(d_nu^prime)^2=(c_mu^prime)^2=(d_mu^prime)^2=1$.
  Следовательно, $c_j,d_j$ можно выбрать так, что
  $ c_1^2=d_1^2=dots.c=c_(l-1)^2=d_(l-1)^2=1; quad c_l^2=d_l^2=plus.minus 1. $
  При знаке $+1$ получаем случай 1), при знаке $-1$ — случай 2).
  #source(237, printed: 234)
  Тем же условиям подчинены и матрицы $u_nu,v_nu$ из
  теоремы~@th:solvable-finite-field-even-sylow-canonical-form. Отсюда, как и при
  доказательстве теоремы~@th:solvable-finite-field-odd-sylow-canonical-form,
  получаем (ii).
]

#heading(level: 3)[Неприводимые разрешимые группы простой степени]
<ss:solvable-finite-field-prime-degree>

Здесь мы построим все максимальные неприводимые разрешимые подгруппы группы
$GL(q, Delta)$, где $q$ — простое число, а $Delta=GF(p^t)$. С самого начала
отметим, что группа $GL(q, Delta)$ разрешима, если $q=2$, а $Delta$ совпадает
либо с $GF(2)$, либо с $GF(3)$, ибо в этом случае порядок $GL(q, Delta)$ равен
либо 6, либо 48.

Пусть $G$ — максимальная неприводимая разрешимая подгруппа группы
$GL(q, Delta)$. Возможны три случая:

#enum(numbering: "1)")[
  $G$ импримитивна.
][
  $G$ примитивна, ее максимальный абелев нормальный делитель $F=K^*$, где
  $K=GF(p^(q t))$.
][
  $G$ примитивна, ее максимальный абелев нормальный делитель $F=Delta^* E_q$.
]

В первом случае группа $G$ мономиальна и, согласно
теореме~@th:solvable-imprimitive-wreath-reduction, $G$ сопряжена в
$GL(q, Delta)$ с $Delta^* Wr Gamma$, где $Gamma$ — максимальная транзитивная
разрешимая подгруппа симметрической группы $S_q$. В силу
теоремы~@th:prime-degree-solvable-classification максимальные разрешимые
транзитивные подгруппы $S_q$ сопряжены в $S_q$ и имеют порядок $q(q-1)$.
Следовательно, в этом случае
$
  card G=q(q-1)(p^t-1)^q.
$ <eq:solvable-finite-field-monomial-prime-degree-order>
Во втором случае, согласно
теореме~@th:solvable-finite-field-full-degree-semilinear, группа $G$ сопряжена в
$GL(q, Delta)$ с группой $G_(q(p^(q t)-1))$. Значительно сложнее третий случай.
Пусть группа $G$ примитивна, а ее максимальный абелев нормальный делитель
$F=Delta^* E_q$. Тогда $G$ обладает нормальным делителем
$
  A=(a)(b)F, quad a^q in F, quad b^q in F, \
  (a,b)=eta E_q, quad eta^q=1, quad eta != 1, quad eta in Delta.
$ <eq:solvable-finite-field-prime-degree-pairs>
Так как из~@eq:solvable-finite-field-prime-degree-pairs следует, что в $Delta^*$
есть элемент порядка $q$, то третий случай возможен лишь при условии, когда
$q divides p^t-1$. Очевидно, что $G$ является подгруппой нормализатора $N$
группы $A$ в $GL(q, Delta)$. Для $x in N$ можно написать
$ x a x^(-1)=lambda a^alpha b^gamma, quad x b x^(-1)=mu a^beta b^delta, $
#source(238, printed: 235)
где $lambda,mu in Delta$, $alpha,beta,gamma,delta in GF(q)$. Положим
$
  psi:N -> Sp(2, q)=SL(2, q), quad x |-> mat(alpha, beta; gamma, delta).
$ <eq:solvable-finite-field-prime-degree-symplectic-map>
Пусть сперва $q=2$ и в $Delta^*$ есть элемент $i$ 4-го порядка, т.~е.
$p^t-1 equiv 0 (mod 4)$. Тогда, согласно
теореме~@th:solvable-finite-field-even-sylow-canonical-form, $a$ и $b$ можно
выбрать так:
$
  a=mat(1, 0; 0, -1), quad b=mat(0, 1; 1, 0).
$ <eq:solvable-finite-field-split-pair>
Согласно теореме~@th:maximal-primitive-solvable-full-symplectic-image
гомоморфизм $psi:N -> SL(2, 2)$ сюръективен. Так как $Ker psi=A$, то
$N \/ A ≅ SL(2, 2) ≅ S_3$. Следовательно, $N$ — разрешимая группа, $G=N$,
$ card G=6 dot 4(p^t-1)=24(p^t-1). $ <eq:solvable-finite-field-degree-two-order>
Группа $SL(2, 2)$ порождается двумя матрицами
$ sigma=mat(1, 1; 0, 1), quad tau=mat(0, 1; 1, 1). $
Положим
$
  g=diag[1,-i], quad h=mat(1, i; 1, -i).
$ <eq:solvable-finite-field-split-normalizer-generators>
Как легко проверить, $g,h in N$, $psi(g)=sigma$, $psi(h)=tau$. Следовательно,
элементы
$ a,b,g,h,rho E_2, $ <eq:solvable-finite-field-split-group-generators>
где $rho in Delta^*$ и имеет порядок $p^t-1$, $a$ и $b$ задаются
формулами~@eq:solvable-finite-field-split-pair, а $g$ и $h$ —
формулами~@eq:solvable-finite-field-split-normalizer-generators, составляют
систему образующих группы $G$.

Пусть теперь $q=2$, но в $Delta^*$ нет элемента 4-го порядка. В силу
леммы~@lem:solvable-finite-field-sylow-determinant-kernel элементы $a$ и $b$
в~@eq:solvable-finite-field-prime-degree-pairs можно выбрать так, что
$ det a=det b=1. $ <eq:solvable-finite-field-nonsplit-determinants>
Из~@eq:solvable-finite-field-nonsplit-determinants и из включений
$a^2,b^2 in Delta^* E_2$ вытекает, что $z^2+1$ — минимальный полином матриц $a$
и $b$. Следовательно, можно положить
$ a=mat(0, -1; 1, 0). $
#source(239, printed: 236)
Отсюда и из условий $(a,b)=b^2=-E_2$ найдем
$
  b=mat(theta, omega; omega, -theta), quad theta^2+omega^2=-1, quad
  theta,omega in Delta^*.
$
В качестве образующих группы $SL(2, 2)$ возьмем матрицы
$ sigma quad "и" quad tau_1=mat(0, 1; 1, 0). $
Как легко проверить, матрицы
$
  g_1=mat(1, -1; 1, 1), quad h_1=mat(theta, omega-1; omega+1, -theta)
$ <eq:solvable-finite-field-nonsplit-normalizer-generators>
подчинены следующим условиям:
$
  g_1 a g_1^(-1)=a, quad h_1 a h_1^(-1)=b, \
  g_1 b g_1^(-1)=a b, quad h_1 b h_1^(-1)=a.
$
Следовательно, $g_1,h_1 in N$ и
$
  psi(g_1)=sigma, quad psi(h_1)=tau_1, quad N \/ A ≅ SL(2, 2), \
  N=G, quad card G=24(p^t-1).
$
Группа $G$ порождается матрицами
$ a,b,g_1,h_1,rho E_2, $ <eq:solvable-finite-field-nonsplit-group-generators>
где $a=mat(0, -1; 1, 0)$, $b=mat(theta, omega; omega, -theta)$,
$theta^2+omega^2=-1$, $theta,omega in Delta^*$, $g_1$ и $h_1$ задаются
формулами~@eq:solvable-finite-field-nonsplit-normalizer-generators, а $rho$ —
элемент порядка $p^t-1$ из $Delta^*$.

Случай $q=2$ рассмотрен полностью.

Пусть теперь $q>2$. Тогда, согласно
теореме~@th:solvable-finite-field-odd-sylow-canonical-form, матрицы $a$ и $b$
можно выбрать так:
$ a=diag[1,eta,dots.c,eta^(q-1)], quad b=mat(0, 1; E_(q-1), 0), $
$ a^q=b^q=E_q, quad eta^q=1, quad eta != 1, quad eta in Delta^*. $
Согласно теореме~@th:maximal-primitive-solvable-full-symplectic-image
гомоморфизм $psi$ сюръективен. Следовательно, $N \/ A ≅ SL(2, q)$,
$G=psi^(-1)(H)$, где $H$ — максимальная разрешимая подгруппа группы $SL(2, q)$.

#source(240, printed: 237)
#lemma[
  Пусть $H$ — подгруппа группы $SL(2, q)$. Группа $psi^(-1)(H)$ тогда и только
  тогда примитивна, когда $H$ неприводима.
] <lem:solvable-finite-field-prime-degree-primitivity>
#proof[
  Если $H$ — неприводимая подгруппа группы $SL(2, q)$, то $psi^(-1)(H)$
  примитивна в силу
  леммы~@lem:maximal-primitive-solvable-imprimitivity-arbitrary-field. Пусть
  теперь $H$ — приводимая подгруппа группы $SL(2, q)$. Тогда в $GL(2, q)$ есть
  такая матрица $d$, что матрицы группы $d H d^(-1)$ имеют вид
  $
    mat(alpha, beta; 0, delta), quad alpha,beta,delta in GF(q).
  $ <eq:solvable-finite-field-triangular-quotient>
  Матрицу $d$ можно выбрать в $SL(2, q)$. Действительно, пусть $det d=delta_1$,
  $delta_2 delta_1=1$. Тогда
  $ d_1=mat(1, 0; 0, delta_2)d in SL(2, q), $
  а матрицы группы $d_1 H d_1^(-1)=H_1$ имеют
  вид~@eq:solvable-finite-field-triangular-quotient. Группа $psi^(-1)(H_1)$
  импримитивна. В самом деле, так как матрицы из $H_1$ имеют
  вид~@eq:solvable-finite-field-triangular-quotient, то для любого элемента $g$
  из $psi^(-1)(H_1)$
  $ g a g^(-1)=lambda a^alpha, quad g(a)F g^(-1)=(a)F, $
  т.~е. $(a)F$ — абелев нормальный делитель группы $psi^(-1)(H_1)$. В силу
  теоремы~@th:clifford-second группа $psi^(-1)(H_1)$ импримитивна. Так как $H_1$
  и $H$ сопряжены в $SL(2, q)$, то $psi^(-1)(H_1)$ и $psi^(-1)(H)$ сопряжены в
  $N$. Следовательно, группа $psi^(-1)(H)$ тоже импримитивна.
]
В силу доказанной леммы построение всех максимальных разрешимых примитивных
подгрупп группы $GL(q, Delta)$ сводится к построению системы всех максимальных
разрешимых неприводимых подгрупп группы $SL(2, q)$ и разбиению этой системы на
классы подгрупп, сопряженных в $SL(2, q)$.

Если $q=3$, то $SL(2, q)$ — разрешимая группа порядка 24. Следовательно, при
$q=3$ $G=psi^(-1)(SL(2, 3))$,
$
  card G=24 dot 9 dot (p^t-1)=216(p^t-1).
$ <eq:solvable-finite-field-degree-three-order>

Пусть теперь $q>3$. Найдем максимальные разрешимые неприводимые подгруппы группы
$SL(2, q)$. Как доказано выше, максимальная разрешимая неприводимая
#source(241, printed: 238)
подгруппа группы $GL(2, q)$ сопряжена в $GL(2, q)$ с одной из следующих
групп#footnote[
  Группа $G_1$ при $q=5$ не максимальна среди разрешимых подгрупп группы
  $GL(2, 5)$. Действительно, $card GL(2, 5)=2^5 dot 15$, $card G_1=2^5$,
  $card G_3=2^5 dot 3$. Группа $G_1$ является 2-подгруппой Силова группы
  $GL(2, 5)$ и сопряжена в $GL(2, 5)$ с некоторой подгруппой группы $G_3$.
]:

$G_1$ порядка $2(q-1)^2$ ($G_1$ импримитивна),

$G_2$ порядка $2(q^2-1)$ ($G_2$ примитивна, $card F=q^2-1$),

$G_3$ порядка $24(q-1)$ ($G_3$ примитивна, $card F=q-1$).

Максимальная разрешимая неприводимая подгруппа группы $SL(2, q)$ есть
пересечение максимальной разрешимой неприводимой подгруппы группы $GL(2, q)$ с
группой $SL(2, q)$.

Построим пересечение $U_j=G_j ∩ SL(2, q)$, $j=1,2,3$. Группа $G_1$ есть
множество всех матриц вида
$ mat(lambda_1, 0; 0, lambda_2)mat(0, 1; 1, 0)^tau, $
$ lambda_1,lambda_2 in GF(q), quad tau=0,1, quad lambda_1,lambda_2 != 0. $
Следовательно, $U_1$ состоит из всех матриц вида
$ mat(lambda, 0; 0, (-1)^tau lambda^(-1))mat(0, 1; 1, 0)^tau, $
$ lambda in GF(q), quad tau=0,1, quad lambda != 0; $
$card U_1=2(q-1)$. Группа $U_1$ порождается двумя матрицами $u$ и $v$:
$ u=diag[rho,rho^(-1)], quad v=mat(0, 1; -1, 0), $
где $rho$ — элемент порядка $q-1$ из $GF(q)$. Группа $G_2$ вида
$G_(n(p^(n t)-1))$ (см.~@eq:solvable-finite-field-semilinear-group) состоит из
элементов $g$ вида
$
  g(x)=lambda x^(q^tau), quad x,lambda in GF(q^2), quad lambda != 0, quad
  tau=0,1.
$
Группа $G_2$ порождается двумя элементами $g_0$ и $f_0$, где
$ g_(0)(x)=x^q, quad f_(0)(x)=mu x, quad x in GF(q^2), $
$mu$ — элемент порядка $q^2-1$ из $GF(q^2)$. Найдем $det g_0$ и $det f_0$. Пусть
$omega in GF(q^2) without GF(q)$. Тогда $1,omega$ — базис
#source(242, printed: 239)
$GF(q^2)$ над $GF(q)$; $omega+omega^q=nu in GF(q)$. Далее, так как $g_(0)(1)=1$,
$g_(0)(omega)=omega^q=nu-omega$, то $g_0$ задается матрицей
$ mat(1, nu; 0, -1), quad det g_0=-1. $
Для вычисления $det f_0$ возьмем в качестве базиса $GF(q^2)$ над $GF(q)$
элементы $1,mu$:
$ f_(0)(1)=mu, quad f_(0)(mu)=mu^2=-mu^(q+1)+(mu^q+mu)mu; $
$ det f_0=mat(delim: "|", 0, -mu^(q+1); 1, mu^q+mu)=mu^(q+1). $
Следовательно, гомоморфизм
$ G_2 -> (GF(q))^*, quad x |-> det x $
сюръективен, его ядро совпадает с $U_2$. Отсюда
$ card U_2=2(q+1). $
Рассмотрим, наконец, $G_3$ и $U_3$. Группа $G_3$ порождается либо
элементами~@eq:solvable-finite-field-split-group-generators, либо
элементами~@eq:solvable-finite-field-nonsplit-group-generators
(в~@eq:solvable-finite-field-split-group-generators и
@eq:solvable-finite-field-nonsplit-group-generators надо заменить $p^t$ числом
$q$). В первом случае в $GF(q)$ есть элемент $i$ 4-го порядка. Легко видеть, что
$det a$, $det b$, $det(rho E_2)$ суть квадраты в поле $GF(q)$. Далее,
$h^3=(2+2i)E_2$, следовательно, $det h$ — тоже квадрат в $GF(q)$. В
силу~@eq:solvable-finite-field-split-normalizer-generators $det g=-i$.
Следовательно, $det g$ — тогда и только тогда квадрат в $GF(q)$, когда
$q equiv 1 (mod 8)$. Пусть теперь $G_3$ порождается
элементами~@eq:solvable-finite-field-nonsplit-group-generators, $det g_1=2$,
$det h_1=2$. Следовательно, $det x$ является квадратом в $GF(q)$ для всех $x$ из
$G_3$ тогда и только тогда, когда число 2 есть квадратичный вычет по модулю $q$,
т.~е. когда $q equiv plus.minus 1 (mod 8)$. Отсюда вытекает, что в обоих случаях
гомоморфизм
$ G_3 -> (GF(q))^*, quad x |-> det x $
тогда и только тогда сюръективен, когда $q equiv plus.minus 3 (mod 8)$.

Итак, если $q equiv plus.minus 3 (mod 8)$, то $card U_3=(24(q-1))/(q-1)=24$.
Если же $q equiv plus.minus 1 (mod 8)$, то $card U_3=(24(q-1))/((q-1)/2)=48$.

Таким образом, группы $U_j=G_j ∩ SL(2, q)$, $j=1,2,3$, найдены. Однако надо
заметить, что сопряженность
#source(243, printed: 240)
двух групп $B$ и $B_1$ в $GL(n, P)$ не влечет за собой сопряженность в
$SL(n, P)$ групп $B ∩ SL(n, P)$ и $B_1 ∩ SL(n, P)$. Если $P$ — произвольное
поле, $B$ — подгруппа группы $GL(n, P)$, а гомоморфизм
$
  B -> P^*, quad x |-> det x
$ <eq:solvable-finite-field-determinant-conjugacy-map>
сюръективен, то из сопряженности групп $B$ и $B_1$ в $GL(n, P)$ следует
сопряженность групп $B ∩ SL(n, P)$ и $B_1 ∩ SL(n, P)$ в $SL(n, P)$.
Действительно, пусть $B_1=t B t^(-1)$, $t in GL(n, P)$. Так как
гомоморфизм~@eq:solvable-finite-field-determinant-conjugacy-map сюръективен, то
в $B$ есть такая матрица $b$, что $det b=(det t)^(-1)$. Положим $d=t b$. Тогда
$det d=1$, $d B d^(-1)=B_1$,
$ B_1 ∩ SL(n, P)=d B d^(-1) ∩ d SL(n, P)d^(-1)=d(B ∩ SL(n, P))d^(-1). $
Мы видели, что отображение $G_j -> (GF(q))^*$, $x |-> det x$ для $j=1,2$ всегда
сюръективно, а при $j=3$ сюръективно лишь при $q equiv plus.minus 3 (mod 8)$.
Остается рассмотреть группу $G_3$ при $q equiv plus.minus 1 (mod 8)$. Пусть $r$
— такая матрица из $GL(2, q)$, что $det r$ не является квадратом в $(GF(q))^*$.
Как легко видеть, любая группа вида $d U_3 d^(-1)$, где $d in GL(2, q)$,
сопряжена в $SL(2, q)$ с одной из двух групп $U_3$, $U_4=r U_3 r^(-1)$. Покажем,
что $U_3$ и $U_4$ не сопряжены в $SL(2, q)$. Пусть $l U_4 l^(-1)=U_3$,
$l in SL(2, q)$. Тогда $l r U_3(l r)^(-1)=U_3$. Так как при
$q equiv plus.minus 1 (mod 8)$ $G_3=U_3(GF(q))^*$, то $l r G_3(l r)^(-1)=G_3$.
Далее, $d=l r in.not G_3$, ибо $det(l r)$ не является квадратом. Следовательно,
$(d)G_3$ — разрешимая группа, содержащая $G_3$ в качестве истинной подгруппы.
Последнее противоречит максимальности $G_3$. Значит, $U_3$ и $U_4$ не сопряжены
в $SL(2, q)$.

Итак, если $q>3$, то всякая максимальная примитивная разрешимая подгруппа группы
$GL(q, Delta)$ с максимальным абелевым нормальным делителем $F=Delta^* E_q$
сопряжена в $GL(q, Delta)$ с одной из следующих четырех групп:
$ psi^(-1)(U_j), quad j=1,2,3,4. $
Отсюда и из предыдущих рассмотрений настоящего пункта вытекает

#source(244, printed: 241)
#theorem[
  Пусть $Delta=GF(p^t)$, где $p$ — простое число. Тогда верны следующие
  утверждения:

  #enum(numbering: "1.")[
    Всякая максимальная неприводимая разрешимая подгруппа группы $GL(2, Delta)$
    сопряжена в $GL(2, Delta)$ с одной из трех следующих подгрупп:

    $G_(2,1)$ порядка $2(p^t-1)^2$,

    $G_(2,2)$ порядка $2(p^(2t)-1)$,

    $G_(2,3)$ порядка $24(p^t-1)$.

  ][
    Всякая максимальная неприводимая разрешимая подгруппа группы $GL(3, Delta)$
    сопряжена в $GL(3, Delta)$ с одной из трех следующих подгрупп:

    $G_(3,1)$ порядка $6(p^t-1)^3$,

    $G_(3,2)$ порядка $3(p^(3t)-1)$,

    $G_(3,3)$ порядка $216(p^t-1)$.

  ][
    Всякая максимальная неприводимая разрешимая подгруппа группы $GL(q, Delta)$,
    где $q$ — простое число, $q>3$, сопряжена в $GL(q, Delta)$ с одной из
    следующих шести подгрупп:

    $G_(q,1)$ порядка $q(q-1)(p^t-1)^q$,

    $G_(q,2)$ порядка $q(p^(q t)-1)$,

    $G_(q,3)$ порядка $2(q-1)q^2(p^t-1)$,

    $G_(q,4)$ порядка $2(q+1)q^2(p^t-1)$,

    $G_(q,5)$ порядка $48(p^t-1)q^2$, $q equiv plus.minus 1 (mod 8)$,

    или порядка $24(p^t-1)q^2$, $q equiv plus.minus 3 (mod 8)$,

    $G_(q,6)$ порядка $48(p^t-1)q^2$;

    группы $G_(q,3)$, $G_(q,4)$, $G_(q,5)$, $G_(q,6)$ существуют только при
    условии $p^t equiv 1 (mod q)$, а для существования группы $G_(q,6)$, сверх
    того, должно выполняться сравнение $q equiv plus.minus 1 (mod 8)$, причем
    $ G_(q,j+2)=psi^(-1)(U_j), quad G_(q,j+2) \/ A ≅ U_j, quad j=1,2,3,4. $
  ]
] <th:solvable-finite-field-prime-degree-classification>

*Примечания к теореме~@th:solvable-finite-field-prime-degree-classification.* 1)
Группы $G_(2,1)$, $G_(3,1)$, $G_(q,1)$ мономиальны. 2) $G_(2,2)$, $G_(3,2)$,
$G_(q,2)$ — группы вида $G_(n(p^(n t)-1))$ ($n=2,3,q$, см.
формулу~@eq:solvable-finite-field-semilinear-group). 3) Группа $G_(2,3)$
существует при $p>2$, $G_(2,1)$ — при $p^t>2$, $G_(3,3)$ — при
$3 divides p^t-1$. 4) Если $p^t=2$, то при любом простом $q$ всякая максимальная
неприводимая разрешимая
#source(245, printed: 242)
подгруппа группы $GL(q, 2)$ сопряжена в $GL(q, 2)$ с группой $G_(q,2)$ порядка
$q(2^q-1)$. 5) Если $p^t=3$, то группы $G_(2,1)$ и $G_(2,2)$ не максимальны, они
содержатся в $G_(2,3)=GL(2, 3)$. 6) Если $p^t=5$, то группа $G_(2,1)$ не
максимальна, она сопряжена с истинной подгруппой группы $G_(2,3)$. 7) Если
$p^t>2$, то в $GL(5, Delta)$ имеется либо две, либо четыре несопряженные
максимальные неприводимые разрешимые подгруппы. Если $5 divides.not p^t-1$, то
это будут $G_(5,1)$ и $G_(5,2)$. Если $5 divides p^t-1$, то к ним надо добавить
только две группы — $G_(5,4)$ и $G_(5,5)$, ибо, в силу 6), группа $G_(5,3)$ не
максимальна, она сопряжена с истинной подгруппой группы $G_(5,5)$, а группы
$G_(5,6)$ нет вовсе, так как $5 equiv.not plus.minus 1 (mod 8)$. Перечень
возможных максимальных неприводимых разрешимых подгрупп группы $GL(q, Delta)$
получен.
