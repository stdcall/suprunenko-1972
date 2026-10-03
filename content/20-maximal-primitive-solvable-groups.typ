#import "main-defs.typ": *
#import "statements.typ": *

#heading(level: 2)[Максимальные примитивные разрешимые подгруппы полной линейной
  группы] <sec:maximal-primitive-solvable-groups>

#heading(level: 3)[Фактор-группа $G \/ V$. Неприводимость $V$]
<ss:maximal-primitive-solvable-galois-quotient>

Пусть $Delta$ — произвольное поле, $G$ — максимальная примитивная разрешимая
подгруппа группы $GL(n, Delta)$, $F$ — максимальный абелев нормальный делитель
группы $G$, а $V$ — централизатор $F$ в $G$. Тогда из
леммы~@lem:primitive-solvable-maximal-abelian-field вытекает
$
  F=K^*, quad Delta E_n subset K subset Delta_n,
$ <eq:maximal-primitive-solvable-field>
где $K$ — расширение поля $Delta$, $K:Delta=m$, $m divides n$. С группой $G$
связано еще одно поле. Согласно
теореме~@th:linear-representations-maximal-theta-subgroup существует такое
расширение $Sigma$ поля $Delta$, что $G$ — подгруппа $GL(l, Sigma)$,
$
  [G]_Delta=Sigma_l, quad (Sigma:Delta) l=n.
$ <eq:maximal-primitive-solvable-envelope> #source(202, printed: 199)
$Sigma^* E_l$ — центр группы $G$. Так как $F$ — максимальный абелев нормальный
делитель группы $G$, то
$ Sigma^* E_l subset F, quad Sigma E_l subset K. $
Следовательно, поле $Sigma E_l$ совпадает с совокупностью всех элементов поля
$K$, перестановочных с каждым элементом группы $G$. Таким образом, для
гомоморфизма $f$, определяемого формулой~@eq:primitive-solvable-galois-map
§~@sec:primitive-solvable-linear-groups, справедливо соотношение
$
  Im f subset cal(G)(K \/ Sigma) subset cal(G)(K \/ Delta),
$ <eq:maximal-primitive-solvable-galois-image>
где $cal(G)(K \/ Sigma)$ — группа всех автоморфизмов поля $K$, оставляющих
неподвижным каждый элемент поля $Sigma E_l$. Так как $Ker f=V$, то
$
  G \/ V ≅ Im f subset cal(G)(K \/ Sigma), quad G:V <= K:Sigma.
$ <eq:maximal-primitive-solvable-galois-index>

#lemma[
  $[G]_Delta:Delta=(G:V)([V]_Delta:Delta)$.
] <lem:maximal-primitive-solvable-envelope-dimension>
#proof[
  Пусть
  $ g_1, dots.c, g_tau $ <eq:maximal-primitive-solvable-coset-representatives>
  — полная система представителей смежных классов группы $G$ по $V$. Тогда
  система~@eq:maximal-primitive-solvable-coset-representatives линейно
  независима над кольцом $[V]=[V]_Delta$. Действительно, пусть
  $
    g_1 v_1+dots.c+g_tau v_tau=0, quad v_j in [V],
  $ <eq:maximal-primitive-solvable-coset-dependence>
  — нетривиальное соотношение, содержащее наименьшее число ненулевых слагаемых.
  Мы можем считать, что $v_1 != 0$, $v_2 != 0$. Так как $g_1$ и $g_2$
  принадлежат двум различным смежным классам $G$ по $V$, а $V$ — централизатор
  $F$ в $G$, то в $F$ есть такой элемент $lambda$, что $lambda_1 != lambda_2$,
  где $lambda_j=g_j^(-1) lambda g_j$, $j=1,dots.c,tau$. Очевидно,
  $lambda g_j=g_j lambda_j$, $j=1,dots.c,tau$. Отсюда и
  из~@eq:maximal-primitive-solvable-coset-dependence находим:
  $
    lambda(g_1 v_1+g_2 v_2+dots.c+g_tau v_tau)-(g_1 v_1+g_2 v_2+dots.c+g_tau
      v_tau)lambda_1=0,
  $
  $ g_2 v_(2)(lambda_2-lambda_1)+dots.c+g_tau v_(tau)(lambda_tau-lambda_1)=0. $
  Последнее равенство противоречит выбору
  соотношения~@eq:maximal-primitive-solvable-coset-dependence. Следовательно,
  система~@eq:maximal-primitive-solvable-coset-representatives линейно
  независима над $[V]$. Так как любой элемент алгебры $[G]=[G]_Delta$ имеет вид
  $g_1 v_1+dots.c+g_tau v_tau$, $v_j in [V]$, то
  $ [G]:Delta=(G:V)([V]:Delta). $
]

#source(203, printed: 200)
#theorem[
  (i) $G \/ V ≅ cal(G)(K \/ Sigma)$; (ii) $K$ — нормальное сепарабельное
  расширение поля $Sigma$ с разрешимой группой Галуа $cal(G)(K \/ Sigma)$; (iii)
  $V$ — абсолютно неприводимая подгруппа группы $GL(r, K)$.
] <th:maximal-primitive-solvable-full-galois-quotient>
#proof[
  Из~@eq:maximal-primitive-solvable-envelope следует равенство
  $
    [G]_Delta:Delta=l^2(Sigma:Delta)=n^2/(Sigma:Delta).
  $ <eq:maximal-primitive-solvable-total-dimension>
  Согласно~@eq:maximal-primitive-solvable-galois-index
  $ G:V <= K:Sigma, $ <eq:maximal-primitive-solvable-galois-upper-bound>
  причем равенство $G:V=K:Sigma$ имеет место лишь тогда, когда справедливы
  утверждения (i) и (ii). Так как $V subset GL(r, K)$, то
  $
    [V]_Delta:Delta <= r^2(K:Delta)=n^2/m,
  $ <eq:maximal-primitive-solvable-centralizer-dimension>
  Очевидно, равенство $[V]:Delta=n^2/m$ имеет место только тогда, когда $V$ —
  абсолютно неприводимая подгруппа группы $GL(r, K)$. Из
  леммы~@lem:maximal-primitive-solvable-envelope-dimension и из
  формул~@eq:maximal-primitive-solvable-galois-upper-bound и
  @eq:maximal-primitive-solvable-centralizer-dimension следует
  $
    [G]:Delta=(G:V)([V]:Delta)
    <= (K:Sigma) n^2/m=((K:Sigma)n^2)/((K:Sigma)(Sigma:Delta))
    =n^2/(Sigma:Delta).
  $
  В силу~@eq:maximal-primitive-solvable-total-dimension отсюда и
  из~@eq:maximal-primitive-solvable-galois-upper-bound и
  @eq:maximal-primitive-solvable-centralizer-dimension вытекает
  $
    G:V=K:Sigma, quad [V]_Delta:Delta=n^2/m.
  $ <eq:maximal-primitive-solvable-dimension-equalities>
  Из~@eq:maximal-primitive-solvable-dimension-equalities следуют (i), (ii),
  (iii).
]
#theorem[
  $V=F <==> K:Delta=n$.
] <th:maximal-primitive-solvable-full-degree-field>
#proof[
  Согласно следствию~@cor:primitive-solvable-full-field-centralizer,
  $K:Delta=n ==> V=F$. Покажем справедливость обратной импликации. Пусть $V=F$.
  Тогда, заменяя в~@eq:maximal-primitive-solvable-dimension-equalities $V$ на
  $F$, получим
  $ K:Delta=n^2/(K:Delta), quad K:Delta=n. $
]

=== Фактор-группа $A \/ F$ <ss:maximal-primitive-solvable-abelian-quotient>

Теперь мы будем предполагать, что $V != F$, и будем рассматривать фактор-группу
$A \/ F$, подчиненную следующим требованиям:
#enum(numbering: "(i)")[
  $A \/ F$ — абелев нормальный делитель группы $G \/ F$;
][
  $A \/ F subset V \/ F$;
][
  $A \/ F$ — максимальная среди подгрупп фактор-группы $G \/ F$, обладающих
  свойствами (i) и (ii).
]

#source(204, printed: 201)
Группу $G$ будем изучать с помощью инвариантного ряда #symbolic-formula("α")[$
  G supset V supset A supset F supset (E_n).
$] <eq:maximal-primitive-solvable-invariant-series>

#lemma[
  Линейная $Delta$-оболочка $[A]$ группы $A$ есть простая алгебра над полем $K$.
  Центр алгебры $[A]$ совпадает с полем $K$.
] <lem:maximal-primitive-solvable-a-central-simple>
#proof[
  Очевидно, $[A]_Delta=[A]_K$, ибо $A supset F$, $[A]_Delta supset K$. Так как
  $A$ — нормальный делитель примитивной группы $G$, то, в силу теорем Клиффорда
  (§~@sec:normal-subgroups-reducibility,
  п.~@ss:normal-subgroups-clifford-theorems), группа $A$ вполне приводима, а ее
  неприводимые части эквивалентны. Следовательно, по
  теореме~@th:linear-representations-envelope-structure, $[A]_Delta$ — простая
  алгебра над $Delta$. Так как $[A]_Delta=[A]_K$, то $[A]=[A]_Delta$ — простая
  алгебра над $K$.

  Покажем, что $K$ — центр алгебры $[A]$. Любой ненулевой элемент $c$ из $[A]$
  имеет вид
  $ c=f_1 d_1+dots.c+f_nu d_nu, quad f_j in F, $
  где $d_j$ — элементы различных смежных классов группы $A$ по $F$. Если теперь
  $c$ принадлежит центру алгебры $[A]$, то для любого $a in A$
  $
    c-a c a^(-1)=0, quad a d_j a^(-1)=lambda_j d_j, quad lambda_j in F, quad
    j=1,dots.c,nu.
  $
  Следовательно,
  $ f_(1)(1-lambda_1)d_1+dots.c+f_(nu)(1-lambda_nu)d_nu=0. $
  Согласно лемме~@lem:primitive-solvable-quotient-span-dimension
  $d_1,dots.c,d_nu$ линейно независимы над $K$. Отсюда $lambda_j=1$,
  $j=1,dots.c,nu$. Так как $a$ — произвольный элемент $A$, то $nu=1$,
  $d_1 in F$, $c=f_1 d_1 in F$: центр $[A]$ совпадает с $K$.
]

#lemma[
  $[A]_Delta=[V]_Delta$.
] <lem:maximal-primitive-solvable-a-v-envelope>
#proof[
  Положим $[A]=[A]_Delta$. Вместе с элементом $v in V$ рассмотрим отображение
  $
    phi_v:[A] arrow [A], quad x arrow.r.long.bar v^(-1) x v.
  $ <eq:maximal-primitive-solvable-inner-action>
  Так как $v^(-1) A v=A$, то $phi_v$ — автоморфизм алгебры $[A]$. Очевидно, для
  $lambda in K$ имеем $phi_(v)(lambda)=lambda$. Согласно
  лемме~@lem:maximal-primitive-solvable-a-central-simple, $[A]$ — простая
  алгебра над $K$, а поле $K$ — ее центр. Как известно, автоморфизм простой
  алгебры, оставляющий неподвижными элементы ее центра, есть внутренний
  автоморфизм (@bib:VanDerWaerden1948, стр.~234).
  #source(205, printed: 202)
  Таким образом, для любого $v in V$ в группе $[A]^*$ обратимых элементов
  алгебры $[A]$ найдется такой элемент $u$, что
  $ u^(-1) x u=v^(-1) x v $ <eq:maximal-primitive-solvable-inner-implementer>
  при всяком $x in [A]$. Так как $K$ — центр алгебры $[A]$, то элемент $u$ при
  фиксированном $v$ определяется
  равенством~@eq:maximal-primitive-solvable-inner-implementer с точностью до
  множителя из группы $F=K^*$. Следовательно,
  @eq:maximal-primitive-solvable-inner-implementer задает отображение
  $ psi:V arrow [A]^* \/ F, quad v arrow.r.long.bar u F. $
  Как легко видеть, $psi$ — гомоморфизм. Согласно
  следствию~@cor:primitive-solvable-a-centralizer-in-v, централизатор $A$ в $V$
  равен $F$, следовательно, $Ker psi=F$. Пусть теперь $Im psi=U \/ F$. Тогда
  $ U \/ F ≅ V \/ F. $
  Так как $U$ и $V$ — подгруппы группы $GL(r, K)$, то для $u$ и $v$, связанных
  условием~@eq:maximal-primitive-solvable-inner-implementer, имеем
  $ v=d u, $ <eq:maximal-primitive-solvable-centralizer-factor>
  где $d in GL(r, K)$ перестановочно с каждым элементом группы $A$. Очевидно,
  элемент $d$ из~@eq:maximal-primitive-solvable-centralizer-factor определяется
  элементом $v$ с точностью до множителя из $F$. Следовательно,
  @eq:maximal-primitive-solvable-inner-implementer и
  @eq:maximal-primitive-solvable-centralizer-factor задают отображение
  $ psi_1:V \/ F arrow GL(r, K) \/ F, quad v F arrow.r.long.bar d F. $
  $psi_1$ — гомоморфизм. Действительно, если $v F=d F u F$, $v_1 F=d_1 F u_1 F$,
  то $v v_1 F=d d_1 F u u_1 F$. Поэтому группа $D$, где $D \/ F=Im psi_1$,
  разрешима.

  Далее, для $g in G$ имеем
  $ g^(-1) D g=D $ <eq:maximal-primitive-solvable-d-normalization>
  В самом деле, из~@eq:maximal-primitive-solvable-centralizer-factor находим
  $
    v_1=g^(-1)v g=g^(-1)d g g^(-1)u g=d_1 u_1, quad d_1=g^(-1)d g, quad
    u_1=g^(-1)u g,
  $
  где $v_1 in V$, $u_1 in g^(-1)[A]g=[A]$. Элемент $d_1$ перестановочен с каждым
  элементом $[A]=g^(-1)[A]g$. Следовательно, $u_1$ и $v_1$ определяют один и тот
  же автоморфизм алгебры $[A]$, т.~е. равенство $v_1=d_1 u_1$ есть равенство
  вида~@eq:maximal-primitive-solvable-centralizer-factor,
  $psi_(1)(v_1 F)=d_1 F$, $d_1 in D$. Отсюда
  следует~@eq:maximal-primitive-solvable-d-normalization.

  Покажем, что $D=F$. Действительно, в
  силу~@eq:maximal-primitive-solvable-d-normalization группа $G D$ разрешима.
  Следовательно, $D subset G$.
  #source(206, printed: 203)
  $D$ содержится в централизаторе группы $A$ в $G$. В силу
  следствия~@cor:primitive-solvable-a-centralizer-in-g $D=F$. Теперь легко
  показать лемму. Из~@eq:maximal-primitive-solvable-centralizer-factor
  $v=d u in F[A]=[A]$, $V subset [A]$, $[V]=[A]$.
]

#theorem[
  $A:F=n^2/m^2$, $[A]_Delta=K_r$.
] <th:maximal-primitive-solvable-a-order-envelope>
#proof[
  Ввиду теоремы~@th:maximal-primitive-solvable-full-galois-quotient $[V]=K_r$.
  Отсюда, в силу леммы~@lem:maximal-primitive-solvable-a-v-envelope,
  $ [A]:K=[V]:K=K_r:K=r^2=n^2/m^2. $
  С другой стороны, согласно
  лемме~@lem:primitive-solvable-quotient-span-dimension, $A:F=[A]:K$.
  Следовательно, $A:F=n^2/m^2$.
]
#corollary[
  Для любого простого делителя $q$ числа $n \/ m$ в $K^*=F$ найдется элемент
  порядка $q$. В частности, $char Delta in.not Pi(n \/ m)$.
] <cor:maximal-primitive-solvable-roots-of-unity>
#proof[
  Очевидно, коммутант $A'$ группы $A$ является подгруппой группы $K^*=F$. В силу
  леммы~@lem:primitive-solvable-quotient-commutators порядок $A'$ совпадает с
  экспонентой группы $A \/ F$. Следовательно, любой простой делитель числа $A:F$
  делит порядок $A'$. Отсюда и из
  теоремы~@th:maximal-primitive-solvable-a-order-envelope вытекает требуемое.
]
#corollary[
  Пусть $n$ — нечетное число, а $R$ — поле всех вещественных чисел. Тогда любая
  неприводимая разрешимая подгруппа $GL(n, R)$ мономиальна.
] <cor:maximal-primitive-solvable-real-odd-monomial>
#proof[
  Достаточно показать, что при нечетном $n>1$ в $GL(n, R)$ нет максимальных
  примитивных разрешимых подгрупп. Пусть $n>1$ — нечетное число, а $G$ —
  максимальная примитивная разрешимая подгруппа $GL(n, R)$. Тогда
  $F=K^*=R^* E_n$. Согласно
  следствию~@cor:maximal-primitive-solvable-roots-of-unity для любого простого
  делителя $q$ числа $n$ в $R^*$ есть элемент порядка $q$. Так как $q$ —
  нечетное число, то последнее невозможно.
]
#corollary[
  Пусть $n$ — нечетное число, а $Q$ — поле рациональных чисел. Если $G$ —
  максимальная примитивная разрешимая подгруппа $GL(n, Q)$, то $V=F$, т.~е.
  $K:Q=n$.
] <cor:maximal-primitive-solvable-rational-odd-degree>
#proof[
  Пусть $K:Q=m<n$. Тогда, согласно
  следствию~@cor:maximal-primitive-solvable-roots-of-unity, в $K^*$ есть элемент
  $eta$ порядка $q>2$, где $q$ — простой делитель числа $n \/ m$. Следовательно,
  $K supset Q(eta)$. Так как $Q(eta):Q=q-1$, то $K:Q$ делится на $2$. Но $K:Q$
  не может делиться на $2$, ибо $K:Q$ делит $n$, а $n$ — нечетное число.
]

#source(207, printed: 204)
#corollary[
  Пусть $n$ — нечетное число, $G$ — максимальная разрешимая примитивная
  подгруппа $GL(n, Q)$, а $F=K^*$ — максимальный абелев нормальный делитель $G$.
  Тогда $G$ совпадает с нормализатором $F$ в $GL(n, Q)$, а фактор-группа
  $G \/ F$ изоморфна группе всех автоморфизмов поля $K$ относительно поля $Q$.
] <cor:maximal-primitive-solvable-rational-normalizer>
#proof[
  Согласно предыдущему следствию $K:Q=n$. Следовательно, $K=Q(theta)$, где
  $theta$ — матрица из $GL(n, Q)$ с неприводимым характеристическим полиномом.
  Так как $K^*=F$ — нормальный делитель группы $G$, то $G$ содержится в
  нормализаторе $N(F)$ группы $F$ в $GL(n, Q)$. Пусть $cal(G)$ — группа всех
  автоморфизмов поля $K$ относительно $Q$. Совокупность всех элементов поля,
  оставляемых неподвижными каждым автоморфизмом из $cal(G)$, образует поле
  $Sigma$, $K supset Sigma supset Q E_n$. Как легко видеть, $K$ является
  нормальным расширением поля $Sigma$, а $cal(G)$ совпадает с группой Галуа
  $cal(G)(K \/ Sigma)$. Так как $n$ нечетно, а порядок $cal(G)$ равен $K:Sigma$
  и делит $n$, то группа $cal(G)$ разрешима. Каждый элемент $a$ из $N(F)$
  определяет автоморфизм $sigma_a$ поля $K$: $sigma_(a)(x)=a x a^(-1)$,
  $x in K$. Очевидно, что $sigma_a in cal(G)$, $sigma_(a b)=sigma_a sigma_b$.
  Следовательно, имеет место гомоморфизм
  $ gamma:N(F) arrow cal(G), quad a arrow.r.long.bar sigma_a. $
  Так как $F=K^*$, а $K:Q=n$, то $Ker gamma=F$. Так как группа $cal(G)$
  разрешима, то группа $N(F)$ тоже разрешима. Следовательно, $G=N(F)$. Остается
  доказать, что $G \/ F ≅ cal(G)$. Для этого достаточно установить
  сюръективность гомоморфизма $gamma$. Пусть $sigma$ — произвольный элемент из
  $cal(G)$. Ясно, что $sigma$ вполне задается матрицей $theta_1=sigma(theta)$.
  Матрицы $theta$ и $theta_1$ имеют одну и ту же общую нормальную форму,
  следовательно, в $GL(n, Q)$ есть такая матрица $t$, что
  $t theta t^(-1)=theta_1$. Очевидно, $t K t^(-1)=K$, $t F t^(-1)=F$.
  Следовательно, $t in N(F)$, т.~е. гомоморфизм $gamma$ сюръективен. Отсюда
  $G \/ F=N(F) \/ F ≅ cal(G)$.
]

#theorem[
  Фактор-группа $A \/ F$ совпадает со своим централизатором в группе
  $GL(r, K) \/ F$.
] <th:maximal-primitive-solvable-a-self-centralizing>
#proof[
  Пусть $C \/ F$ — централизатор $A \/ F$ в $GL(r, K) \/ F$. Если $a in A$,
  $c in C$, то $(c,a) in F$, причем $(c,a)^r=1$.
  #source(208, printed: 205)
  В частности, для элементов $a_j$, $b_j$ из
  теоремы~@th:primitive-solvable-symplectic-pairs имеем
  $
    (c,b_j)=epsilon_j^(alpha_j), quad (a_j,c)=epsilon_j^(beta_j), quad
    j=1,dots.c,t.
  $
  Положим $c_1=a_1^(alpha_1)b_1^(beta_1)dots.c a_t^(alpha_t)b_t^(beta_t)$. Тогда
  при $j=1,dots.c,t$
  $
    (c_1,b_j)=(c,b_j), quad (a_j,c_1)=(a_j,c); \
    (c c_1^(-1),b_j)=(a_j,c c_1^(-1))=1.
  $
  Следовательно, элемент $c c_1^(-1)$ перестановочен с каждым элементом группы
  $A$. В силу теоремы~@th:maximal-primitive-solvable-a-order-envelope
  $c c_1^(-1) in F$, $c in c_1 F subset A$, $C \/ F=A \/ F$.
]

#theorem[
  Пусть
  $
    r=q_1^(l_1) dots.c q_k^(l_k)
  $ <eq:maximal-primitive-solvable-prime-factorization>
  — каноническое разложение числа $r$, а $Q_j \/ F$ есть $q_j$-подгруппы Силова
  группы $A \/ F$, $j=1,dots.c,k$. Тогда $Q_j \/ F$ — прямое произведение $2l_j$
  групп порядка $q_j$.
] <th:maximal-primitive-solvable-elementary-sylow>
#proof[
  Очевидно, что $Q_j \/ F$ — абелев нормальный делитель порядка $q_j^(2l_j)$
  фактор-группы $G \/ F$. Надо показать, что экспонента $Q_j \/ F$ равна $q_j$.
  Пусть, вопреки теореме, экспонента $Q_j \/ F$ равна $q_j^alpha$, $alpha>1$.
  Тогда $beta=q_j^(alpha-1)>1$. Рассмотрим группу $D \/ F$, состоящую из всех
  элементов вида $(u F)^beta$, где $u F$ пробегает $Q_j \/ F$. Очевидно,
  $D != F$, $D$ — нормальный делитель группы $G$. Для любых $u$ и $v$ из $Q_j$
  имеем
  $ (u^beta,v^beta)=(u,v)^(beta^2)=(u,v)^(q_j^(2alpha-2))=1, $
  ибо порядок коммутанта $Q_j^prime$ группы $Q_j$ равен $q_j^alpha$.
  Следовательно, $D$ — абелев нормальный делитель группы $G$. Последнее
  противоречит максимальности $F$.
]
В силу теоремы~@th:primitive-solvable-symplectic-pairs из
теоремы~@th:maximal-primitive-solvable-elementary-sylow вытекает #corollary[
  Группа $Q_j$ представима в виде
  $ Q_j=(u_1)(v_1)dots.c(u_(l_j))(v_(l_j))F, $
  где $(u_i,v_i)=eta$, $eta^(q_j)=1$, $eta != 1$, $eta in F$;
  $u_i^(q_j),v_i^(q_j) in F$,
  #source(209, printed: 206)
  а элементы, принадлежащие двум различным парам, перестановочны.
] <cor:maximal-primitive-solvable-sylow-pairs>

Ясно, что теоремы~@th:maximal-primitive-solvable-a-order-envelope и
@th:maximal-primitive-solvable-elementary-sylow полностью определяют строение
фактор-группы $A \/ F$ как группы порядка $n^2 \/ m^2$, представимой в виде
прямого произведения групп простых порядков.

Ниже группы $Q_j$, $j=1,dots.c,k$,
теоремы~@th:maximal-primitive-solvable-elementary-sylow рассматриваются как
подгруппы $GL(r, K)$.

#lemma[
  (i) Если $nu != j$, то группы $Q_nu$ и $Q_j$ поэлементно перестановочны. (ii)
  Неприводимые части группы $Q_j$ попарно эквивалентны, абсолютно неприводимы и
  их степени равны $q_j^(l_j)$.
] <lem:maximal-primitive-solvable-sylow-constituents>
#proof[
  Пусть $nu != j$, $a in Q_nu$, $b in Q_j$. Тогда $(a,b)=lambda in F$,
  $(a,b)^(q_nu)=(a^(q_nu),b)=lambda^(q_nu)=1$,
  $(a,b)^(q_j)=(a,b^(q_j))=lambda^(q_j)=1$. Отсюда $lambda=1$, $a b=b a$. (i)
  доказано.

  Очевидно, что $A=Q_1 dots.c Q_k$. Отсюда и из (i) вытекает, что $A=Q_j U_j$,
  где $U_j$ — подгруппа группы $A$, каждый элемент которой перестановочен с
  каждым элементом из $Q_j$. Так как $Q_j$ — нормальный делитель неприводимой
  группы $A$, то группа $Q_j$ вполне приводима. В силу
  леммы~@lem:normal-subgroups-commuting-isotypic из равенства $A=Q_j U_j$
  вытекает эквивалентность неприводимых частей группы $Q_j$. Следовательно,
  $[Q_j]_K=T_rho$, где $T$ — тело. Пусть $sigma$ — степень неприводимой части
  группы $Q_j$. Тогда
  $ rho (T:K)=sigma, quad T_rho:K=rho^2 (T:K)=rho sigma. $
  С другой стороны, в силу
  леммы~@lem:primitive-solvable-quotient-span-dimension,
  $ [Q_j]_K:K=Q_j:F=q_j^(2l_j). $
  Отсюда
  $ rho sigma=q_j^(2l_j). $ <eq:maximal-primitive-solvable-sylow-dimension>
  Так как $sigma$ делит число $r$, то
  из~@eq:maximal-primitive-solvable-sylow-dimension вытекает
  $
    rho <= sigma <= q_j^(l_j).
  $ <eq:maximal-primitive-solvable-sylow-degree-bounds>
  Из~@eq:maximal-primitive-solvable-sylow-dimension и
  @eq:maximal-primitive-solvable-sylow-degree-bounds находим
  $rho=sigma=q_j^(l_j)$, $[Q_j]_K ≅ K_(q_j^(l_j))$, т.~е. степени неприводимых
  частей группы $Q_j$ равны $q_j^(l_j)$,
  #source(210, printed: 207)
  а неприводимые части группы $Q_j$ абсолютно неприводимы. (ii) доказано.
]

#theorem[
  Существует такой $K$-базис пространства $K^r$, при котором группы $Q_j$,
  $j=1,dots.c,k$, одновременно принимают вид
  $
    Q_j=E_(q_1^(l_1)dots.c q_(j-1)^(l_(j-1))) dot(times) Q^j dot(times) E_(r
    q_1^(-l_1)dots.c q_j^(-l_j)),
  $
  где $Q^j$ — абсолютно неприводимая подгруппа $GL(q_j^(l_j), K)$, изоморфная
  группе $Q_j$, а $dot(times)$ — знак кронекерова произведения.
] <th:maximal-primitive-solvable-sylow-kronecker-form>
#proof[
  Согласно лемме~@lem:maximal-primitive-solvable-sylow-constituents неприводимые
  части группы $Q_1$ абсолютно неприводимы, попарно эквивалентны и их степени
  равны $q_1^(l_1)$. Следовательно, в некотором $K$-базисе $K^r$ группа $Q_1$
  принимает вид
  $
    Q_1=Q^1 dot(times) E_(r q_1^(-l_1)),
  $ <eq:maximal-primitive-solvable-first-sylow-form>
  где $Q^1$ — абсолютно неприводимая подгруппа группы $GL(q_1^(l_1), K)$,
  изоморфная группе $Q_1$. Рассмотрим теперь группу $U_1=Q_2 dots.c Q_k$. Группы
  $U_1$ и $Q_1$ поэлементно перестановочны. В
  силу~@eq:maximal-primitive-solvable-first-sylow-form $U_1$ имеет вид
  $
    U_1=E_(q_1^(l_1)) dot(times) U^1,
  $ <eq:maximal-primitive-solvable-first-complement-form>
  где $U^1$ — подгруппа группы $GL(r q_1^(-l_1), K)$, изоморфная группе $U_1$. В
  частности, $Q_2=E_(q_1^(l_1)) dot(times) overline(Q)_2$,
  $ overline(Q)_2 ≅ Q_2, quad overline(Q)_2 subset GL(r q_1^(-l_1), K). $
  К группе $overline(Q)_2$ применимы те же рассуждения, что и к группе $Q_1$.
  Неприводимые части $overline(Q)_2$ попарно эквивалентны, их степени равны
  $q_2^(l_2)$. Следовательно, в некотором $K$-базисе $K^r$ одновременно
  выполняется~@eq:maximal-primitive-solvable-first-sylow-form и
  $
    Q_2=E_(q_1^(l_1)) dot(times) Q^2 dot(times) E_(r q_1^(-l_1) q_2^(-l_2)),
  $ <eq:maximal-primitive-solvable-second-sylow-form>
  где $Q^2$ — абсолютно неприводимая подгруппа группы $GL(q_2^(l_2), K)$,
  изоморфная $Q_2$. Так как $Q^1 dot(times) Q^2$ — абсолютно
  #source(211, printed: 208)
  неприводимая подгруппа группы $GL(q_1^(l_1)q_2^(l_2), K)$, то
  из~@eq:maximal-primitive-solvable-first-sylow-form и
  @eq:maximal-primitive-solvable-second-sylow-form следует
  $ Q_3=E_(q_1^(l_1)q_2^(l_2)) dot(times) overline(Q)_3. $
  Поступая так дальше, получим требуемое.
]
#corollary[
  В подходящем $K$-базисе пространства $K^r$ группу $A$ можно записать в виде
  $ A=Q^1 dot(times) dots.c dot(times) Q^k, $
  где $Q^j$ — абсолютно неприводимая подгруппа группы $GL(q_j^(l_j), K)$,
  изоморфная группе $Q_j$.
] <cor:maximal-primitive-solvable-a-kronecker-form>

#theorem[
  Пусть $P \/ F$ — подгруппа фактор-группы $Q_j \/ F$, а $C$ — централизатор $P$
  в $Q_j$. Тогда
  $ Q_j:C=P:F. $
] <th:maximal-primitive-solvable-sylow-centralizer-index>
#proof[
  Пусть $P:F=q_j^nu$. Тогда $P=(u_1)dots.c(u_nu)F$, $P \/ F$ — прямое
  произведение $nu$ циклических групп $(u_j F)$ порядка $q_j$. Согласно
  лемме~@lem:primitive-solvable-quotient-commutators индекс централизатора
  элемента $u_j$ в группе $Q_j$ равен $q_j$. Следовательно,
  $ i_1=Q_j:C <= q_j^nu. $
  Далее,
  $ Q_j=P P_1, quad P_1:F=q_j^(2l_j-nu). $
  Если $i_2$ — индекс централизатора $P_1$ в $Q_j$, то
  $ i_2 <= q_j^(2l_j-nu). $
  Так как центр $Q_j$ равен $F$, $Q_j:F=q_j^(2l_j)$, то $q_j^(2l_j) <= i_1 i_2$.
  Отсюда $i_1=q_j^nu=Q_j:C$.
]

В следующей теореме использованы обозначения
теоремы~@th:primitive-solvable-symplectic-pairs. #theorem[
  Пусть пары элементов $u_1,v_1,dots.c,u_t,v_t$ алгебры $[A]_K=K_r$ подчинены
  трем условиям: (i) $(u_j,v_j)=(a_j,b_j)$, $j=1,dots.c,t$; (ii) элементы,
  принадлежащие двум различным парам, перестановочны; (iii)
  $u_j^(nu_j)=a_j^(nu_j)$, $v_j^(nu_j)=b_j^(nu_j)$, $j=1,dots.c,t$. Тогда в
  $GL(r, K)$ имеется такой элемент $x$, что
  $ x a_j x^(-1)=u_j, quad x b_j x^(-1)=v_j, quad j=1,dots.c,t. $
] <th:maximal-primitive-solvable-pair-conjugacy>
#proof[
  #source(212, printed: 209)
  Рассмотрим $r^2$ элементов
  $
    u_1^(alpha_1)dots.c v_t^(beta_t), quad 0 <= alpha_j < nu_j, quad 0 <= beta_j
    < nu_j.
  $ <eq:maximal-primitive-solvable-new-pair-basis>
  Если $(alpha_1,dots.c,beta_t) != (gamma_1,dots.c,delta_t)$, то при некотором
  $j$, $1 <= j <= t$, либо
  $
    (u_j,u_1^(alpha_1)dots.c v_t^(beta_t)) != (u_j,u_1^(gamma_1)dots.c
      v_t^(delta_t)),
  $
  либо
  $
    (v_j,u_1^(alpha_1)dots.c v_t^(beta_t)) != (v_j,u_1^(gamma_1)dots.c
      v_t^(delta_t)).
  $
  Как и при доказательстве
  леммы~@lem:primitive-solvable-quotient-span-dimension, пользуясь этими
  неравенствами, можно доказать, что
  элементы~@eq:maximal-primitive-solvable-new-pair-basis линейно независимы над
  $K$. Следовательно, отображение $theta:K_r arrow K_r$,
  $
    sum lambda_(alpha_1 dots.c beta_t) a_1^(alpha_1)dots.c b_t^(beta_t)
    arrow.r.long.bar sum lambda_(alpha_1 dots.c beta_t) u_1^(alpha_1)dots.c
    v_t^(beta_t),
  $
  где $lambda_(alpha_1 dots.c beta_t) in K$, биективно. В силу условий (i)–(iii)
  $theta$ — автоморфизм алгебры $K_r$. Очевидно, $theta(lambda)=lambda$ для
  $lambda in K$. Следовательно, $theta$ — внутренний автоморфизм алгебры $K_r$.
  Отсюда и вытекает теорема.
]

#heading(level: 3)[Единственность инвариантного ряда
  @eq:maximal-primitive-solvable-invariant-series]
<ss:maximal-primitive-solvable-series-uniqueness>

#theorem[
  Максимальная примитивная разрешимая подгруппа $G$ группы $GL(n, Delta)$
  обладает единственным максимальным абелевым нормальным делителем.
] <th:maximal-primitive-solvable-unique-abelian-normal>
#proof[
  Пусть $F$ и $F_1 != F$ — максимальные абелевы нормальные делители группы $G$.
  Тогда, согласно лемме~@lem:primitive-solvable-maximal-abelian-field, $F=K^*$,
  $F_1=K_1^*$, где $K$ и $K_1$ — конечные расширения поля $Delta$. Как уже
  отмечалось выше (см. формулу~@eq:maximal-primitive-solvable-envelope), $G$
  является абсолютно неприводимой подгруппой $GL(l, Sigma)$, где $Sigma^* E_l$ —
  центр $G$. По теореме~@th:maximal-primitive-solvable-full-galois-quotient $K$
  — нормальное сепарабельное расширение поля $Sigma$. Следовательно,
  $K=Sigma(theta)$, где $theta$ — примитивный элемент поля $K$. Так как $F$ и
  $F_1$ максимальны и $F != F_1$, то $K != Sigma E_l$, $K_1 != Sigma E_l$. Пусть
  $phi(x)$ из $Sigma[x]$ — минимальный полином матрицы $theta$. Тогда $phi(x)=0$
  — нормальное уравнение и поле разложения $overline(K)$ полинома $phi(x)$
  изоморфно полю $K$. Положим $K:Sigma=mu$, $l mu^(-1)=rho$ и будем $G$
  рассматривать как подгруппу группы $GL(l, overline(K))$. Матрица $theta$ над
  $overline(K)$ принимает вид
  $ theta=diag[theta_1 E_rho,dots.c,theta_mu E_rho], $
  #source(213, printed: 210)
  где $theta_j$ — корни $phi(x)$. Следовательно, $f$ из $F$ имеет вид
  $ f=diag[alpha_1 E_rho,dots.c,alpha_mu E_rho]. $
  Группа $G$ как подгруппа $GL(l, overline(K))$ импримитивна. По
  теореме~@th:clifford-second, для пространства $overline(K)^l$, имеется
  разложение
  $
    overline(K)^l=Q_1+dots.c+Q_mu
  $ <eq:maximal-primitive-solvable-splitting-imprimitivity>
  на системы импримитивности группы $G$, причем оператор $theta$ векторы $Q_j$
  умножает на $theta_j$. Очевидно, в $F_1$ есть элемент $f_1$, не
  перестановочный с $theta$. Так как $F_1=K_1^*$, а $e+f_1 != 0$, то
  $e+f_1 in F_1$. Так как $f_1 theta != theta f_1$, то при некотором $j$
  $f_(1)(Q_j)=Q_i$, $i != j$. Отсюда $(e+f_1)(Q_j)$ не совпадает ни с одним
  $Q_k$. Последнее противоречит
  разложению~@eq:maximal-primitive-solvable-splitting-imprimitivity пространства
  $overline(K)^l$ на системы импримитивности $G$.
]

Добавим, что теорема~@th:maximal-primitive-solvable-unique-abelian-normal
остается верной, если примитивность $G$ заменить неприводимостью (см. теорему~14
в книге @bib:Suprunenko1958a).

#theorem[
  Пусть $B \/ F$ — нормальный делитель группы $G \/ F$, содержащийся в $Q \/ F$,
  где $Q \/ F$ есть $q$-подгруппа Силова группы $A \/ F$. Тогда группа $Q \/ F$
  представима в виде прямого произведения $Q \/ F=B \/ F times U \/ F$, где
  $U \/ F$ — нормальный делитель в $G \/ F$, причем взаимный коммутант $(B,U)$
  равен единичной группе.
] <th:maximal-primitive-solvable-normal-sylow-complement>
#proof[
  Пусть $U$ — централизатор группы $B$ в $Q$. Так как $U$ является пересечением
  централизатора $B$ в $G$ с $Q$, то $U$ — нормальный делитель в $G$. Центр
  группы $B$ совпадает с $F$. Следовательно, $U inter B=F$, т.~е.
  $B \/ F inter U \/ F=1$. Согласно
  теореме~@th:maximal-primitive-solvable-sylow-centralizer-index $Q:U=B:F$. Так
  как
  $ Q:F=(Q:U)(U:F), $
  то
  $ Q:F=(B:F)(U:F). $
  Следовательно, $Q \/ F$ — прямое произведение своих подгрупп $B \/ F$ и
  $U \/ F$.
]
#theorem[
  Группа $A$ инвариантного ряда~@eq:maximal-primitive-solvable-invariant-series
  однозначно определяется группой $G$.
] <th:maximal-primitive-solvable-unique-a>
#proof[
  Пусть группа $B$ обладает свойствами:
  #enum(numbering: "(i)")[
    $B \/ F$ — абелев нормальный делитель группы $G \/ F$;
  ][
    #source(214, printed: 211)
    $B \/ F subset V \/ F$;
  ][
    группа $B \/ F$ максимальна среди подгрупп в $G \/ F$, удовлетворяющих
    условиям (i) и (ii).
  ]
  Надо показать, что $B=A$. Пусть $q$ — простой делитель числа $r$, $P \/ F$
  есть $q$-подгруппа Силова группы $A \/ F$, а $Q \/ F$ есть $q$-подгруппа
  Силова группы $B \/ F$. Положим
  $ D \/ F=P \/ F inter Q \/ F. $
  Очевидно, что $D \/ F$ — нормальный делитель группы $G \/ F$. Согласно
  теореме~@th:maximal-primitive-solvable-normal-sylow-complement
  $ P \/ F=D \/ F times U \/ F, quad Q \/ F=D \/ F times W \/ F, $
  где прямые множители $U \/ F$ и $W \/ F$ являются нормальными делителями
  группы $G \/ F$, причем $(D,U)=(D,W)=1$, где $(D,U)$ и $(D,W)$ — взаимные
  коммутанты. Очевидно, $U \/ F inter W \/ F=1$. Следовательно, $U W \/ F$ —
  абелев нормальный делитель группы $G \/ F$;
  $ R \/ F=D \/ F times U W \/ F $
  — также ее абелев нормальный делитель. Группа $R \/ F$ содержится в $V \/ F$ и
  является $q$-группой. Очевидно,
  $ R \/ F supset P \/ F, quad R \/ F supset Q \/ F. $
  Отсюда вытекает
  $ R \/ F=P \/ F, quad R \/ F=Q \/ F, quad P=Q. $
  Так как $q$ — произвольный простой делитель числа $r$, то $A=B$.
]

Из теорем~@th:maximal-primitive-solvable-unique-abelian-normal и
@th:maximal-primitive-solvable-unique-a следует, что _группа $G$ обладает
единственным инвариантным рядом
вида_~@eq:maximal-primitive-solvable-invariant-series.

#theorem[
  Пусть $frak(N)$ — нормализатор группы $A$ в $GL(n, Delta)$, а $G_1$ — другая
  максимальная примитивная разрешимая подгруппа группы $GL(n, Delta)$ такая, что
  $ G_1 supset V_1 supset A supset F supset (E_n) $
  — ее инвариантный ряд вида~@eq:maximal-primitive-solvable-invariant-series.
  Если группы $G$ и $G_1$ сопряжены в $GL(n, Delta)$, то они сопряжены и в
  $frak(N)$.
] <th:maximal-primitive-solvable-conjugacy-in-normalizer>
#proof[
  Пусть
  $ t G t^(-1)=G_1, quad t in GL(n, Delta). $
  Рассмотрим группы: $t F t^(-1)$, $t V t^(-1)$ и $t A t^(-1)$. Группа
  $t F t^(-1)$ — максимальный абелев нормальный делитель группы
  $t G t^(-1)=G_1$. По
  теореме~@th:maximal-primitive-solvable-unique-abelian-normal $t F t^(-1)=F$.
  Следовательно,
  #source(215, printed: 212)
  $t V t^(-1)=V_1$, $t A t^(-1) subset V_1$ и $t A t^(-1) \/ F$ — максимальная
  подгруппа среди абелевых нормальных делителей группы $G_1 \/ F$, содержащихся
  в $V_1 \/ F$. По теореме~@th:maximal-primitive-solvable-unique-a
  $t A t^(-1)=A$. Отсюда $t in frak(N)$.
]

=== Фактор-группа $V \/ A$ <ss:maximal-primitive-solvable-symplectic-quotient>

Введем сперва две группы. Пусть $P$ — произвольное поле, а $op("HSp")(2l,P)$ —
совокупность всех таких матриц $h$ из $P_(2l)$, что
$ ""^t h Phi_l h=lambda Phi_l, $
где $lambda in P^*$, $""^t h$ — матрица, транспонированная к $h$,
$ Phi_l=mat(delim: "[", 0, E_l; -E_l, 0). $
Если
$ ""^t h_1 Phi_l h_1=lambda_1 Phi_l, quad lambda_1 in P^*, $
то
$ ""^t (h_1 h) Phi_(l)(h_1 h)=lambda lambda_1 Phi_l. $
Очевидно, что $op("HSp")(2l,P)$ является подгруппой группы $GL(2l, P)$.
Отображение $h arrow.r.long.bar lambda$ — гомоморфизм групп
$op("HSp")(2l,P) arrow P^*$. Ядро этого гомоморфизма состоит из всех таких
матриц $h in P_(2l)$, что
$ ""^t h Phi_l h=Phi_l. $ <eq:maximal-primitive-solvable-symplectic-form>
Группу $Sp(2l, P)$ всех матриц $h$ из $P_(2l)$, удовлетворяющих
условию~@eq:maximal-primitive-solvable-symplectic-form, назовем #idx(
  "Группа",
  "симплектическая Sp(2l,P)",
  target: <ss:maximal-primitive-solvable-symplectic-quotient>,
) _симплектической группой степени_ $2l$ над полем $P$. Группу $op("HSp")(2l,P)$
будем называть
#idx(
  "Группа",
  "гиперсимплектическая HSp(2l,P)",
  target: <ss:maximal-primitive-solvable-symplectic-quotient>,
)
_гиперсимплектической группой_.

Запишем матрицу $h in P_(2l)$ в виде
$
  h=mat(
    delim: "[",
    alpha_(11), dots.c, alpha_(l 1), beta_(11), dots.c, beta_(l 1);
    dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
    alpha_(1 l), dots.c, alpha_(l l), beta_(1 l), dots.c, beta_(l l);
    gamma_(11), dots.c, gamma_(l 1), delta_(11), dots.c, delta_(l 1);
    dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
    gamma_(1 l), dots.c, gamma_(l l), delta_(1 l), dots.c, delta_(l l)
  ).
$
и введем $2l$-мерные векторы $u_i,v_i,x_mu,y_mu$ ($i,mu=1,dots.c,l$) над полем
$P$, положив
$
  u_i=(alpha_(i 1),gamma_(i 1),dots.c,alpha_(i l),gamma_(i l)), \
  v_i=(beta_(i 1),delta_(i 1),dots.c,beta_(i l),delta_(i l)), \
  x_mu=(gamma_(1 mu),-alpha_(1 mu),dots.c,gamma_(l mu),-alpha_(l mu)), \
  y_mu=(delta_(1 mu),-beta_(1 mu),dots.c,delta_(l mu),-beta_(l mu)).
$ <eq:maximal-primitive-solvable-symplectic-vectors>

#source(216, printed: 213)
Под скалярным произведением двух векторов
вида~@eq:maximal-primitive-solvable-symplectic-vectors будем понимать сумму
произведений их одноименных компонент. #lemma[
  Матрица $h$ из $P_(2l)$ тогда и только тогда принадлежит группе
  $op("HSp")(2l,P)$, когда скалярные произведения
  векторов~@eq:maximal-primitive-solvable-symplectic-vectors подчинены следующим
  требованиям:
  $
    "1)" quad u_i x_mu=0, quad "2)" quad u_i y_i=lambda, \
    "3)" quad mu != i ==> u_i y_mu=0, quad "4)" quad v_i y_mu=0,
  $
  где $lambda=lambda(h) in P^*$.
] <lem:maximal-primitive-solvable-symplectic-vector-criterion>
#proof[
  Заметим сперва, что для любой матрицы $h$ из $P_(2l)$
  $
    v_i x_mu=-u_mu y_i.
  $ <eq:maximal-primitive-solvable-symplectic-vector-identity>
  Обратимся к матрице $""^t h Phi_l h$.
  $
    ""^t h Phi_l h=""^t h(Phi_l h)= \
    mat(
      delim: "[",
      alpha_(11), dots.c, alpha_(1 l), gamma_(11), dots.c, gamma_(1 l);
      dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
      alpha_(l 1), dots.c, alpha_(l l), gamma_(l 1), dots.c, gamma_(l l);
      beta_(11), dots.c, beta_(1 l), delta_(11), dots.c, delta_(1 l);
      dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
      beta_(l 1), dots.c, beta_(l l), delta_(l 1), dots.c, delta_(l l)
    ) \
    mat(
      delim: "[",
      gamma_(11), dots.c, gamma_(l 1), delta_(11), dots.c, delta_(l 1);
      dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
      gamma_(1 l), dots.c, gamma_(l l), delta_(1 l), dots.c, delta_(l l);
      -alpha_(11), dots.c, -alpha_(l 1), -beta_(11), dots.c, -beta_(l 1);
      dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
      -alpha_(1 l), dots.c, -alpha_(l l), -beta_(1 l), dots.c, -beta_(l l)
    )=mat(delim: "[", R, S; T, U),
  $
  где $R,S,T,U$ — матрицы порядка $l$,
  $
    R=norm(rho_(i mu)), quad rho_(i mu)=u_i x_mu; quad S=norm(sigma_(i mu)),
    quad sigma_(i mu)=u_i y_mu; \
    T=norm(tau_(i mu)), quad tau_(i mu)=v_i x_mu, quad U=norm(theta_(i mu)),
    quad theta_(i mu)=v_i y_mu.
  $
  Матрица $h$ тогда и только тогда принадлежит $op("HSp")(2l,P)$, когда $R=U=0$,
  $S=-T=lambda E_l$. Отсюда и
  из~@eq:maximal-primitive-solvable-symplectic-vector-identity следует лемма.
]

Ясно, что _лемма~@lem:maximal-primitive-solvable-symplectic-vector-criterion
остается верной, если в ее формулировке $lambda$ заменить единицей, а группу
$op("HSp")(2l,P)$ — группой_ $Sp(2l, P)$. #lemma[
  $Sp(2, P)=SL(2, P)$, $op("HSp")(2,P)=GL(2, P)$.
] <lem:maximal-primitive-solvable-degree-two-symplectic>
#proof[
  #source(217, printed: 214)
  Пусть
  $ h=mat(delim: "[", alpha, beta; gamma, delta) in P_2. $
  Тогда
  $
    ""^t h Phi_1 h=mat(delim: "[", alpha, gamma; beta, delta) mat(
      delim: "[",
      0, 1; -1, 0
    ) mat(delim: "[", alpha, beta; gamma, delta)= \
    mat(delim: "[", alpha, gamma; beta, delta) mat(
      delim: "[", gamma, delta;
      -alpha, -beta
    )=mat(delim: "[", 0, 1; -1, 0) det h.
  $
  Отсюда и следует лемма.
]

В случае, когда $P=GF(q)$, вместо $Sp(2l, P)$ мы будем писать $Sp(2l, q)$.

Перейдем теперь к изучению фактор-группы $V \/ A$. Ввиду
следствия~@cor:maximal-primitive-solvable-a-kronecker-form мы будем считать, что
группа $A$ представлена в виде кронекерова произведения
$
  A=Q^1 dot(times) dots.c dot(times) Q^k.
$ <eq:maximal-primitive-solvable-a-kronecker-decomposition>
Ясно, что $V$ является подгруппой нормализатора группы $A$ в группе $GL(r, K)$.
Пусть $N$ — нормализатор $A$ в $GL(r, K)$, а $N_j$ — нормализатор $Q^j$ в
$GL(q_j^(l_j), K)$, $j=1,dots.c,k$. Тогда верна #theorem[
  $N=N_1 dot(times) dots.c dot(times) N_k$.
] <th:maximal-primitive-solvable-kronecker-normalizer>
#proof[
  Для любого $h in N$ имеем
  $
    h Q_j h^(-1)=Q_j, \
    h(E_(q_1^(l_1)) dot(times) dots.c dot(times) Q^j dot(times) dots.c
      dot(times) E_(q_k^(l_k)))h^(-1)= \
    E_(q_1^(l_1)) dot(times) dots.c dot(times) Q^j dot(times) dots.c
    dot(times) E_(q_k^(l_k)).
  $
  Отсюда, переходя к $[Q_j]_K$, получаем
  $
    h(E_(q_1^(l_1)) dot(times) dots.c dot(times) K_(q_j^(l_j)) dot(times)
      dots.c dot(times) E_(q_k^(l_k)))h^(-1)= \
    E_(q_1^(l_1)) dot(times) dots.c dot(times) K_(q_j^(l_j)) dot(times) dots.c
    dot(times) E_(q_k^(l_k)),
  $
  $
    h(E_(q_1^(l_1)) dot(times) dots.c dot(times) x_j dot(times) dots.c
      dot(times) E_(q_k^(l_k)))h^(-1)= \
    E_(q_1^(l_1)) dot(times) dots.c dot(times) x_j^prime dot(times) dots.c
    dot(times) E_(q_k^(l_k)),
  $ <eq:maximal-primitive-solvable-factor-algebra-conjugation>
  #source(218, printed: 215)
  где $x_j,x_j^prime in K_(q_j^(l_j))$. Последнее равенство определяет
  автоморфизм $sigma_j$ алгебры $K_(q_j^(l_j))$
  $
    sigma_j:K_(q_j^(l_j)) arrow K_(q_j^(l_j)), quad x_j arrow.r.long.bar
    x_j^prime,
  $ <eq:maximal-primitive-solvable-factor-algebra-automorphism>
  причем $sigma_(j)(Q^j)=Q^j$, $sigma_(j)(lambda E)=lambda E$ для $lambda in K$.
  Следовательно, в $GL(q_j^(l_j), K)$ есть такая матрица $h_j$, что
  $sigma_(j)(x_j)=h_j x_j h_j^(-1)$ при всяком $x_j$ из $K_(q_j^(l_j))$. Так как
  $sigma_(j)(Q^j)=h_j Q^j h_j^(-1)=Q^j$, то $h_j in N_j$. Положим теперь
  $g=h_1 dot(times) dots.c dot(times) h_k$. Тогда для любого $a$ из $A$ имеем
  $g a g^(-1)=h a h^(-1)$. Отсюда $g^(-1)h=lambda in F$,
  $h=lambda h_1 dot(times) dots.c dot(times) h_k in N_1 dot(times) dots.c
  dot(times) N_k$, $N subset N_1 dot(times) dots.c dot(times) N_k$. С другой
  стороны, включение $N_1 dot(times) dots.c dot(times) N_k subset N$ очевидно.
]
#theorem[
  Фактор-группа $N \/ A$ изоморфна прямому произведению
  $N_1 \/ Q^1 times dots.c times N_k \/ Q^k$.
] <th:maximal-primitive-solvable-normalizer-direct-quotient>
#proof[
  Положим
  $
    M_j=E_(q_1^(l_1)dots.c q_(j-1)^(l_(j-1))) dot(times) N_j dot(times) E_(r
    q_1^(-l_1)dots.c q_j^(-l_j)).
  $ <eq:maximal-primitive-solvable-factor-normalizers>
  Тогда, в силу теоремы~@th:maximal-primitive-solvable-kronecker-normalizer,
  $N=M_1 dots.c M_k$. Для любого $j=1,dots.c,k$
  $ M_j inter M_1 dots.c M_(j-1) M_(j+1) dots.c M_k=F. $
  Следовательно, получаем прямое произведение
  $
    N \/ F=M_1 \/ F times M_2 \/ F times dots.c times M_k \/ F.
  $ <eq:maximal-primitive-solvable-normalizer-mod-scalars>
  С другой стороны,
  $
    A \/ F=Q_1 \/ F times dots.c times Q_k \/ F.
  $ <eq:maximal-primitive-solvable-a-mod-scalars>
  Из~@eq:maximal-primitive-solvable-normalizer-mod-scalars и
  @eq:maximal-primitive-solvable-a-mod-scalars следует, что $N \/ A$ изоморфна
  прямому произведению $M_1 \/ Q_1 times dots.c times M_k \/ Q_k$. В
  силу~@eq:maximal-primitive-solvable-factor-normalizers
  $M_j \/ Q_j ≅ N_j \/ Q^j$.
]

Рассмотрим теперь фактор-группу $N_j \/ Q^j$. Для упрощения обозначений положим
$l_j=l$, $q_j=q$. Согласно
теореме~@th:maximal-primitive-solvable-elementary-sylow $Q^j$ можно записать в
виде
$
  Q^j=(c_1)(d_1)dots.c(c_l)(d_l)K^*,
$ <eq:maximal-primitive-solvable-factor-pairs>
#source(219, printed: 216)
где $c_nu^q,d_nu^q in K^*$, $(c_nu,d_nu)=eta$, $eta^q=1$, $eta != 1$,
$eta in K^*$, а элементы, принадлежащие к двум разным парам, перестановочны.

Каждый элемент $x$ из $N_j$ определяет автоморфизм $sigma_x$ группы $Q^j$:
$sigma_(x)(u)=x u x^(-1)$, $u in Q^j$. Введем теперь гомоморфизм
$
  phi:N_j arrow Aut(Q^j \/ K^*),
$ <eq:maximal-primitive-solvable-factor-quotient-action>
положив
$
  phi:x arrow.r.long.bar overline(sigma)_x, quad overline(sigma)_(x)(u
    K^*)=sigma_(x)(u)K^*, quad x in N_j, quad u in Q^j.
$
В силу теоремы~@th:maximal-primitive-solvable-a-self-centralizing централизатор
$Q^j \/ K^*$ в $N_j \/ K^*$ совпадает с $Q^j \/ K^*$. Следовательно,
$
  Ker phi=Q^j, quad N_j \/ Q^j ≅ Im phi.
$ <eq:maximal-primitive-solvable-factor-action-kernel>

Применим теперь автоморфизм $sigma_x$ к элементам $c_i$ и $d_i$ (см.
@eq:maximal-primitive-solvable-factor-pairs):
$
  sigma_(x)(c_i)=c_i^prime=lambda_i c_1^(alpha_(1i))dots.c c_l^(alpha_(l i))
  d_1^(gamma_(1i))dots.c d_l^(gamma_(l i)), \
  sigma_(x)(d_i)=d_i^prime=mu_i c_1^(beta_(1i))dots.c c_l^(beta_(l i))
  d_1^(delta_(1i))dots.c d_l^(delta_(l i)),
$ <eq:maximal-primitive-solvable-factor-generator-images>
где $lambda_i,mu_i in K^*$, $0 <= alpha_(rho i) < q$, $0 <= beta_(rho i) < q$,
$0 <= gamma_(rho i) < q$, $0 <= delta_(rho i) < q$, $i,rho=1,dots.c,l$. Переходя
к $overline(sigma)_x$, из~@eq:maximal-primitive-solvable-factor-generator-images
получим
$
  overline(sigma)_(x)(c_i K^*)=c_1^(alpha_(1i))dots.c c_l^(alpha_(l i))
  d_1^(gamma_(1i))dots.c d_l^(gamma_(l i))K^*, \
  overline(sigma)_(x)(d_i K^*)=c_1^(beta_(1i))dots.c c_l^(beta_(l i))
  d_1^(delta_(1i))dots.c d_l^(delta_(l i))K^*,
$ <eq:maximal-primitive-solvable-factor-coset-images>
где показатели $alpha_(rho i),beta_(rho i),gamma_(rho i),delta_(rho i)$ можно
считать элементами поля $GF(q)$. Так как $overline(sigma)_x$ — автоморфизм, то,
в силу~@eq:maximal-primitive-solvable-factor-pairs, элементы
$c_i^prime,d_i^prime$ из~@eq:maximal-primitive-solvable-factor-generator-images
подчинены следующим условиям:
$
  (c_i^prime,d_i^prime)=eta, quad (c_i^prime,c_mu^prime)=1, quad
  (d_i^prime,d_mu^prime)=1, \
  mu != i ==> (c_i^prime,d_mu^prime)=1,
$ <eq:maximal-primitive-solvable-generator-commutators>
$
  (c_i^prime)^q=c_i^q, quad (d_i^prime)^q=d_i^q.
$ <eq:maximal-primitive-solvable-generator-powers>
Из равенства $(c_i,d_i)=eta$ находим
$
  (c_i^alpha,d_i^delta)=eta^(alpha delta), quad
  (d_i^gamma,c_i^beta)=eta^(-beta gamma).
$
Отсюда
$
  (c_i^alpha d_i^gamma,c_i^beta d_i^delta)=eta^(alpha delta-beta gamma).
$ <eq:maximal-primitive-solvable-pair-commutator-form>

#source(220, printed: 217)
Из~@eq:maximal-primitive-solvable-pair-commutator-form вытекает, что
условия~@eq:maximal-primitive-solvable-generator-commutators эквивалентны
следующим сравнениям:
$
  cases(
    "1)" quad sum_(rho=1)^l (alpha_(rho i)delta_(rho i)-beta_(rho i)gamma_(rho
      i)) equiv 1,
    "2)" quad sum_(rho=1)^l (alpha_(rho i)gamma_(rho mu)-alpha_(rho
      mu)gamma_(rho i)) equiv 0,
    "3)" quad sum_(rho=1)^l (beta_(rho i)delta_(rho mu)-beta_(rho
      mu)delta_(rho i)) equiv 0,
    "4)" quad mu != i ==> sum_(rho=1)^l (alpha_(rho i)delta_(rho mu)-beta_(rho
      mu)gamma_(rho i)) equiv 0
    , reverse: #true
  ) quad (mod q).
$ <eq:maximal-primitive-solvable-symplectic-congruences>

#lemma[
  Матрица
  $
    h(x)=mat(
      delim: "[",
      alpha_(11), dots.c, alpha_(1 l), beta_(11), dots.c, beta_(1 l);
      dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
      alpha_(l 1), dots.c, alpha_(l l), beta_(l 1), dots.c, beta_(l l);
      gamma_(11), dots.c, gamma_(1 l), delta_(11), dots.c, delta_(1 l);
      dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
      gamma_(l 1), dots.c, gamma_(l l), delta_(l 1), dots.c, delta_(l l)
    ),
  $ <eq:maximal-primitive-solvable-symplectic-action-matrix>
  элементы которой — показатели, фигурирующие в
  формулах~@eq:maximal-primitive-solvable-factor-coset-images, принадлежит
  симплектической группе $Sp(2l, q)$.
] <lem:maximal-primitive-solvable-action-is-symplectic>
#proof[
  Эти показатели мы условились рассматривать как элементы поля $GF(q)$. Если
  воспользоваться скалярными произведениями
  векторов~@eq:maximal-primitive-solvable-symplectic-vectors, то
  условия~@eq:maximal-primitive-solvable-symplectic-congruences можно переписать
  в виде
  $
    "1)" quad u_i y_i=1, quad "2)" quad u_i x_mu=0, \
    "3)" quad v_i y_mu=0, quad "4)" quad mu != i ==> u_i y_mu=0.
  $
  Отсюда и из леммы~@lem:maximal-primitive-solvable-symplectic-vector-criterion
  вытекает лемма~@lem:maximal-primitive-solvable-action-is-symplectic.
]

Введем, наконец, отображение
$
  psi:N_j arrow Sp(2l, q), quad x arrow.r.long.bar h(x)
$ <eq:maximal-primitive-solvable-symplectic-action-map>
(см. @eq:maximal-primitive-solvable-symplectic-action-matrix). #lemma[
  Отображение $psi$ является гомоморфизмом, $Ker psi=Q^j$. Следовательно,
  фактор-группа $N_j \/ Q^j$ изоморфна некоторой подгруппе группы $Sp(2l, q)$.
] <lem:maximal-primitive-solvable-symplectic-action-kernel>
#proof[
  #source(221, printed: 218)
  Непосредственные вычисления показывают, что для $x,y in N_j$
  $h(x y)=h(x)h(y)$. С другой стороны, из
  формул~@eq:maximal-primitive-solvable-factor-coset-images и
  @eq:maximal-primitive-solvable-symplectic-action-matrix следует, что матрица
  $h(x)$ тогда и только тогда является единичной, когда $overline(sigma)_x$ —
  тождественный автоморфизм. Отсюда и из
  теоремы~@th:maximal-primitive-solvable-a-self-centralizing следует, что
  $Ker psi=Q^j$.
]

Из теоремы~@th:maximal-primitive-solvable-normalizer-direct-quotient и
леммы~@lem:maximal-primitive-solvable-symplectic-action-kernel вытекает
#theorem[
  Фактор-группа $N \/ A$ изоморфна прямому произведению $k$ групп $H_j$,
  $j=1,dots.c,k$, где $H_j$ — некоторая подгруппа группы $Sp(2l_j, q_j)$.
  Фактор-группа $V \/ A$ изоморфна некоторой разрешимой подгруппе прямого
  произведения $k$ симплектических групп $Sp(2l_j, q_j)$, $j=1,dots.c,k$.
] <th:maximal-primitive-solvable-symplectic-product-quotient>

Возвратимся к гомоморфизму~@eq:maximal-primitive-solvable-symplectic-action-map.
#theorem[
  Пусть элементы $c_nu,d_nu$ группы $Q^j$ (см.
  формулу~@eq:maximal-primitive-solvable-factor-pairs) можно выбрать так, что
  $c_nu^q=d_nu^q=1$, $nu=1,dots.c,l$, и пусть при $q=2$ в $K^*$ имеется элемент
  $4$-го порядка. Тогда гомоморфизм $psi$ сюръективен.
] <th:maximal-primitive-solvable-full-symplectic-image>
#proof[
  Пусть $h in Sp(2l, q)$. По
  формулам~@eq:maximal-primitive-solvable-factor-generator-images построим
  элементы $c_i^prime,d_i^prime$, где в качестве показателей
  $alpha,beta,gamma,delta$ взяты элементы матрицы $h$. Возможны два случая: 1)
  $q>2$, 2) $q=2$.

  При $q>2$ положим $lambda_i=mu_i=1$. Тогда $c_i^prime,d_i^prime$ удовлетворяют
  условиям~@eq:maximal-primitive-solvable-generator-commutators и
  @eq:maximal-primitive-solvable-generator-powers. В силу
  теоремы~@th:maximal-primitive-solvable-pair-conjugacy существует такой элемент
  $g in GL(q^l, K)$, что $g c_i g^(-1)=c_i^prime$, $g d_i g^(-1)=d_i^prime$,
  $i=1,dots.c,l$. Очевидно, что $g in N_j$, $psi(g)=h$. Для $q>2$ теорема
  доказана.

  Пусть теперь $q=2$. Так как в $K^*$ имеется элемент $4$-го порядка, то
  $lambda_i$ и $mu_i$ можно подобрать так, что $(c_i^prime)^2=(d_i^prime)^2=1$.
  Следовательно, и в этом случае выполняются
  условия~@eq:maximal-primitive-solvable-generator-commutators и
  @eq:maximal-primitive-solvable-generator-powers и тоже применима
  теорема~@th:maximal-primitive-solvable-pair-conjugacy.
]

Очевидно, что условия
теоремы~@th:maximal-primitive-solvable-full-symplectic-image заведомо
выполняются, если поле $K$ алгебраически замкнуто. #theorem[
  Пусть $F=Delta^* E_n$, а
  $ n=q_1^(l_1)dots.c q_k^(l_k) $
  — каноническое разложение числа $n$. Тогда $G$ абсолютно неприводима и
  сопряжена в $GL(n, Delta)$ с группой
  $ G_1 dot(times) dots.c dot(times) G_k, $
  #source(222, printed: 219)
  где $G_j$ — максимальная примитивная разрешимая абсолютно неприводимая
  подгруппа группы $GL(q_j^(l_j), Delta)$, $j=1,dots.c,k$.
] <th:maximal-primitive-solvable-prime-power-kronecker-reduction>
#proof[
  Так как $F=Delta^* E_n$, то $F$ совпадает с центром группы $G$. Отсюда, в силу
  теоремы~@th:linear-representations-maximal-theta-subgroup,
  $[G]_Delta=Delta_n$. Следовательно, $G$ абсолютно неприводима. Из равенства
  $F=Delta^* E_n$ вытекает, что $G=V$. Следовательно, согласно
  теореме~@th:maximal-primitive-solvable-kronecker-normalizer, группа $G$
  сопряжена в $GL(n, Delta)$ с некоторой подгруппой $overline(G)$ группы
  $N=N_1 dot(times) dots.c dot(times) N_k$, где
  $N_j subset GL(q_j^(l_j), Delta)$. Так как $overline(G)$ — максимальная
  разрешимая подгруппа группы $GL(n, Delta)$, то
  $ overline(G)=G_1 dot(times) dots.c dot(times) G_k, $
  где $G_j$ — максимальная разрешимая подгруппа $GL(q_j^(l_j), Delta)$. В силу
  леммы~@lem:linear-imprimitivity-kronecker-absolute-irreducibility подгруппа
  $G_j$ абсолютно неприводима, а в силу
  леммы~@lem:linear-imprimitivity-kronecker-primitivity — примитивна.
]

#heading(level: 3)[Случай алгебраически замкнутого поля]
<ss:maximal-primitive-solvable-algebraically-closed>

Пусть теперь поле $Delta$ алгебраически замкнуто. Тогда $F=Delta^* E_n$, $V=G$,
и мы будем вместо ряда~@eq:maximal-primitive-solvable-invariant-series писать
ряд #symbolic-formula("α₁")[$
  G supset A supset F supset (E_n).
$] <eq:maximal-primitive-solvable-closed-invariant-series>
В силу теоремы~@th:maximal-primitive-solvable-a-order-envelope $A:F=n^2$.
Согласно лемме~@lem:primitive-solvable-quotient-commutators
$char Delta in.not Pi(n)$. К группе $G$ применима
теорема~@th:maximal-primitive-solvable-prime-power-kronecker-reduction,
следовательно, мы можем считать, что
$ G=G_1 dot(times) dots.c dot(times) G_k, $
где $G_j$ — максимальная примитивная разрешимая подгруппа группы
$GL(q_j^(l_j), Delta)$, $j=1,dots.c,k$, $n=q_1^(l_1)dots.c q_k^(l_k)$ —
каноническое разложение числа $n$. Поэтому мы будем считать, что $n=q^l$, где
$q$ — простое число, а $G$ — максимальная примитивная разрешимая подгруппа
группы $GL(q^l, Delta)$. Согласно
следствию~@cor:maximal-primitive-solvable-sylow-pairs группа $A$ представима в
виде
$ A=(u_1)(v_1)dots.c(u_l)(v_l)F, $ <eq:maximal-primitive-solvable-closed-pairs>
где $(u_i,v_i)=eta E_n$, $eta^q=1$, $eta != 1$, $eta in Delta^*$,
$u_i^q,v_i^q in F$, элементы из двух разных пар перестановочны.

#lemma[
  В подходящем базисе пространства $Delta^n$ группа $A$ имеет вид
  $ A=(c_1)(d_1)dots.c(c_l)(d_l)F, $
  #source(223, printed: 220)
  где
  $
    c_i=E_(q^(i-1)) dot(times) diag[1,eta,dots.c,eta^(q-1)] dot(times)
    E_(q^(l-i)), \
    d_i=E_(q^(i-1)) dot(times) mat(delim: "[", 0, 1; E_(q-1), 0) dot(times)
    E_(q^(l-i)).
  $ <eq:maximal-primitive-solvable-standard-pair-matrices>
] <lem:maximal-primitive-solvable-standard-pair-form>
#proof[
  Для элементов $u_i$ и $v_i$ (см.
  формулы~@eq:maximal-primitive-solvable-closed-pairs) можно написать
  $u_i^q,v_i^q in Delta^* E_n$. Так как поле $Delta$ алгебраически замкнуто, то
  в $Delta^*$ есть такие элементы $rho_i,tau_i$, что
  $ (rho_i u_i)^q=(tau_i v_i)^q=E_n, quad i=1,dots.c,l. $
  Полагая $a_i=rho_i u_i$, $b_i=tau_i v_i$, $i=1,dots.c,l$, получим
  $ A=(a_1)(b_1)dots.c(a_l)(b_l)F, $
  где $(a_i,b_i)=eta E_n$, $a_i^q=b_i^q=E_n$, $i=1,dots.c,l$, элементы из двух
  различных пар перестановочны.

  С другой стороны, очевидно, элементы $c_i$ и $d_i$ таковы, что
  $(c_i,d_i)=eta E_n$, $c_i^q=d_i^q=E_n$, $i=1,dots.c,l$, а элементы из двух
  различных пар перестановочны.

  В силу теоремы~@th:maximal-primitive-solvable-pair-conjugacy в $GL(n, Delta)$
  найдется такая матрица $t$, что
  $ t a_i t^(-1)=c_i, quad t b_i t^(-1)=d_i, quad i=1,dots.c,l. $
  Отсюда и вытекает лемма~@lem:maximal-primitive-solvable-standard-pair-form.
]

До конца §~@sec:maximal-primitive-solvable-groups будем считать, что
$ A=(c_1)(d_1)dots.c(c_l)(d_l)F, $
где $c_i$ и $d_i$ задаются
формулами~@eq:maximal-primitive-solvable-standard-pair-matrices, а $N$ —
нормализатор $A$ в $GL(q^l, Delta)$. Любая максимальная примитивная разрешимая
подгруппа $G$ группы $GL(q^l, Delta)$ сопряжена в $GL(q^l, Delta)$ с некоторой
максимальной разрешимой подгруппой группы $N$. Для любого элемента $x$ из $N$
имеем
$
  x c_i x^(-1)=lambda_i c_1^(alpha_(1i))dots.c c_l^(alpha_(l
  i))d_1^(gamma_(1i))dots.c d_l^(gamma_(l i)), \
  x d_i x^(-1)=mu_i c_1^(beta_(1i))dots.c c_l^(beta_(l
  i))d_1^(delta_(1i))dots.c d_l^(delta_(l i)),
$
#source(224, printed: 221)
где $lambda_i,mu_i in Delta^*$,
$alpha_(rho i),beta_(rho i),gamma_(rho i),delta_(rho i) in GF(q)$,
$i=1,dots.c,l$. Положим, далее,
$
  psi(x)=mat(
    delim: "[",
    alpha_(11), dots.c, alpha_(1 l), beta_(11), dots.c, beta_(1 l);
    dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
    alpha_(l 1), dots.c, alpha_(l l), beta_(l 1), dots.c, beta_(l l);
    gamma_(11), dots.c, gamma_(1 l), delta_(11), dots.c, delta_(1 l);
    dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
    gamma_(l 1), dots.c, gamma_(l l), delta_(l 1), dots.c, delta_(l l)
  ).
$
Тогда, согласно лемме~@lem:maximal-primitive-solvable-action-is-symplectic,
$psi(x) in Sp(2l, q)$, а по
теореме~@th:maximal-primitive-solvable-full-symplectic-image отображение
$ psi:N arrow Sp(2l, q) $
сюръективно. В силу теоремы~@th:maximal-primitive-solvable-a-self-centralizing
$Ker psi=A$, следовательно,
$ N \/ A ≅ Sp(2l, q). $ <eq:maximal-primitive-solvable-full-symplectic-quotient>

#lemma[
  Пусть $frak(G)_1$ и $frak(G)_2$ — такие две максимальные примитивные
  разрешимые подгруппы группы $GL(q^l, Delta)$, что
  $ A ◁ frak(G)_1, quad A ◁ frak(G)_2. $
  Группы $frak(G)_1$ и $frak(G)_2$ тогда и только тогда сопряжены в
  $GL(q^l, Delta)$, когда $H_1=psi(frak(G)_1)$ и $H_2=psi(frak(G)_2)$ сопряжены
  в $Sp(2l, q)$.
] <lem:maximal-primitive-solvable-symplectic-conjugacy>
#proof[
  Пусть $frak(G)_1$ и $frak(G)_2$ сопряжены в $GL(q^l, Delta)$. Тогда, по
  теореме~@th:maximal-primitive-solvable-conjugacy-in-normalizer, в $N$ есть
  такая матрица $t$, что $t frak(G)_1 t^(-1)=frak(G)_2$. Применяя к последнему
  равенству отображение $psi$, получим $u H_1 u^(-1)=H_2$, где $u=psi(t)$.
  Обратно, пусть $H_1$ и $H_2$ сопряжены в $Sp(2l, q)$. Очевидно,
  $psi^(-1)(H_1)$ и $psi^(-1)(H_2)$ — разрешимые подгруппы группы $N$. Так как
  $frak(G)_i$ — максимальные разрешимые подгруппы $N$, то
  $frak(G)_i=psi^(-1)(H_i)$, $i=1,2$. Так как $psi$ сюръективно, то из
  сопряженности $H_1$ и $H_2$ в $Sp(2l, q)$ вытекает сопряженность
  $psi^(-1)(H_1)$ и $psi^(-1)(H_2)$ в $N$. Следовательно, $frak(G)_1$ и
  $frak(G)_2$ сопряжены в $GL(q^l, Delta)$.
]

Теперь будем искать условия, при которых подгруппа группы $N$ примитивна.
#lemma[
  Пусть $B$ — подгруппа группы $N$, содержащая $A$. Группа $B$ тогда и только
  тогда импримитивна, когда она обладает таким приводимым нормальным
  #source(225, printed: 222)
  делителем $D subset A$, среди неприводимых частей которого есть
  неэквивалентные.
] <lem:maximal-primitive-solvable-imprimitive-normal-divisor>
#proof[
  Достаточность вытекает из теоремы~@th:clifford-second. Докажем необходимость.
  Пусть
  $
    Delta^n=L_1+dots.c+L_mu, quad mu>1, quad n=q^l,
  $ <eq:maximal-primitive-solvable-imprimitivity-decomposition>
  — разложение пространства $Delta^n$ на системы импримитивности группы $B$.
  Разложение~@eq:maximal-primitive-solvable-imprimitivity-decomposition
  определяет гомоморфизм
  $ gamma:B arrow S_mu. $
  Так как $B supset A$,
  то~@eq:maximal-primitive-solvable-imprimitivity-decomposition есть разложение
  $Delta^n$ на системы импримитивности группы $A$. Пусть $gamma_1$ — ограничение
  $gamma$ на $A$, $Ker gamma_1=D$. Тогда $D=A inter Ker gamma$ — инвариантная
  подгруппа в $B$. Так как $A$ неприводима, то $gamma_(1)(A)$ — транзитивная
  подгруппа симметрической группы $S_mu$. С другой стороны, $D supset F$ и,
  следовательно, $gamma_(1)(A) ≅ A \/ D$ — абелева группа. Поэтому порядок
  $gamma_(1)(A)$ равен $mu$, $A:D=mu$, $D:F=q^(2l)mu^(-1)$. Неприводимые части
  группы $D$ имеют одну и ту же степень $rho <= q^l mu^(-1)$. Пусть $sigma$ —
  число неэквивалентных неприводимых частей группы $D$. Тогда
  $ sigma <= q^l rho^(-1), quad [D]:Delta=rho^2 sigma=D:F=q^(2l)mu^(-1). $
  Отсюда
  $
    q^(2l)mu^(-1)=rho^2 sigma <= rho^2 q^l rho^(-1)=rho q^l
    <= q^l mu^(-1)q^l=q^(2l)mu^(-1).
  $
  Следовательно,
  $ rho=q^l mu^(-1), quad sigma=q^l rho^(-1)=mu. $
  Таким образом, $D$ имеет $mu>1$ неэквивалентных неприводимых частей.
]

#lemma[
  Пусть $B$ — подгруппа группы $N$, содержащая группу $A$, а $D$ — приводимый
  нормальный делитель группы $B$, обладающий двумя следующими свойствами:
  + $F subset D subset A$,
  + среди неприводимых частей группы $D$ есть неэквивалентные.
  Тогда центр $Z(D)$ группы $D$ отличен от $F$.
] <lem:maximal-primitive-solvable-reducible-divisor-center>
#proof[
  Если группа $D$ абелева, то лемма вытекает из свойства 2). Пусть группа $D$
  неабелева.
  #source(226, printed: 223)
  Тогда, как и при доказательстве
  теоремы~@th:primitive-solvable-symplectic-pairs, имеем
  $ D=(u_1)(v_1)dots.c(u_k)(v_k)D_k, $
  где $D_k$ — центр $D$, $(u_j,v_j)=eta E_n$, $u_j^q=v_j^q=1$, $j=1,dots.c,k$,
  элементы, принадлежащие различным парам, перестановочны. $D_k$ не может
  совпадать с $F$. Действительно, пусть $D_k=F$, и $W$ — централизатор $D$ в
  $A$. Тогда $D:F=q^(2k)$. В силу
  теоремы~@th:maximal-primitive-solvable-sylow-centralizer-index
  $ W:F=q^(2(l-k)). $
  Так как $D_k=F$, то $D inter W=F$. Следовательно, $A=D W$, $(D,W)=1$. Отсюда
  вытекает попарная эквивалентность неприводимых частей группы $D$ (см.
  лемму~@lem:normal-subgroups-commuting-isotypic). Последнее противоречит
  свойству 2) группы $D$. Отсюда $Z(D) != F$.
]

#lemma[
  Пусть $B$ — подгруппа группы $N$, содержащая $A$. Группа $B$ тогда и только
  тогда примитивна, когда $F$ является максимальным абелевым нормальным
  делителем в $B$.
] <lem:maximal-primitive-solvable-primitivity-abelian-normal>
Необходимость вытекает из теорем~@th:clifford-first и @th:clifford-second, а
достаточность — из двух предыдущих лемм.

#lemma[
  Пусть $C$ — такая абелева подгруппа группы $A$, что $C supset F$, $C:F=q^nu$,
  $C=(u_1)dots.c(u_nu)F$, $u_j^q=1$, $j=1,dots.c,nu$. Тогда $nu <= l$, и в
  группе $A$ есть такие элементы $u_(nu+1),dots.c,u_l,v_1,dots.c,v_l$, что
  $u_j^q=v_j^q=1$, $(u_j,v_j)=eta E_n$, $j=1,dots.c,l$, а элементы,
  принадлежащие двум различным парам $u_i,v_i$, перестановочны.
] <lem:maximal-primitive-solvable-extend-isotropic-pairs>
#proof[
  При $nu=0$ утверждение вытекает из
  теоремы~@th:primitive-solvable-symplectic-pairs.
  $C:F=q^nu ==> [C]:Delta=q^nu$. Так как группа $C$ абелева, то
  $[C]:Delta=q^nu <= q^l=n$. Следовательно, $nu <= l$. В силу
  теоремы~@th:maximal-primitive-solvable-sylow-centralizer-index централизатор
  $Z(u_1,dots.c,u_nu)$ множества $\{u_1,dots.c,u_nu\}$ в группе $A$ есть
  истинная подгруппа централизатора $Z(u_2,dots.c,u_nu)$. Следовательно, в
  $Z(u_2,dots.c,u_nu)$ найдется такой элемент $v_1$, что $(u_1,v_1)=eta E_n$,
  $v_1^q=1$. В $Z(u_1,u_3,dots.c,u_nu,v_1)$ найдется элемент $v_2$ такой, что
  $(u_2,v_2)=eta E_n$, $v_2^q=1$. Поступая так несколько раз, мы найдем в $A$
  $nu$ элементов $v_1,dots.c,v_nu$, таких, что $(v_i,v_j)=1$, $v_j^q=1$,
  $(u_i,v_i)=eta E_n$, $(u_i,v_j)=1$, $i != j$, $j=1,dots.c,nu$. Если $nu=l$, то
  лемма доказана. Если же $nu<l$, то в $Z(u_1,v_1,dots.c,u_nu,v_nu)$
  #source(227, printed: 224)
  есть такая пара элементов $u_(nu+1),v_(nu+1)$, что
  $ (u_(nu+1),v_(nu+1))=eta E_n, quad u_(nu+1)^q=v_(nu+1)^q=1. $
  Отсюда и вытекает лемма.
]

#idx(
  "Подгруппа",
  "симплектической группы",
  "s-приводимая",
  target: <eq:maximal-primitive-solvable-s-reducible-matrix>,
)
Подгруппу $H$ группы $Sp(2l, q)$ назовем _s-приводимой_, если найдутся такое
число $nu$, $1 <= nu <= l$, и такая матрица $t in Sp(2l, q)$, что матрицы группы
$t^(-1) H t$ имеют вид
$
  mat(
    delim: "[",
    alpha_(11), dots.c, alpha_(1 nu), alpha_(1,nu+1), dots.c, alpha_(1,2l);
    dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
    alpha_(nu 1), dots.c, alpha_(nu nu), alpha_(nu,nu+1), dots.c, alpha_(nu,2l);
    0, dots.c, 0, alpha_(nu+1,nu+1), dots.c, alpha_(nu+1,2l);
    dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
    0, dots.c, 0, alpha_(2l,nu+1), dots.c, alpha_(2l,2l)
  ).
$ <eq:maximal-primitive-solvable-s-reducible-matrix>
#idx(
  "Подгруппа",
  "симплектической группы",
  "s-неприводимая",
  target: <eq:maximal-primitive-solvable-s-reducible-matrix>,
)
В противном случае подгруппа $H$ группы $Sp(2l, q)$ называется _s-неприводимой_.

#theorem[
  Пусть $frak(G)$ — подгруппа группы $N$, содержащая группу $A$. Подгруппа
  $frak(G)$ тогда и только тогда примитивна, когда $psi(frak(G))$ является
  s-неприводимой подгруппой группы $Sp(2l, q)$.
] <th:maximal-primitive-solvable-s-irreducibility-criterion>
#proof[
  Положим $psi(frak(G))=H$. Тогда $psi^(-1)(H)=frak(G) A=frak(G)$. Пусть группа
  $H$ s-приводима. Тогда в $Sp(2l, q)$ есть такая матрица $t$, что все матрицы
  группы $H_1=t^(-1) H t$ имеют
  вид~@eq:maximal-primitive-solvable-s-reducible-matrix. Если
  $t_1 in psi^(-1)(t)$, то $frak(G)_1=t_1^(-1) frak(G) t_1=psi^(-1)(H_1)$. Из
  определения отображения $psi$ и вида матриц $H_1$ вытекает, что для
  $x in frak(G)_1$
  $
    x c_i x^(-1)=lambda_i c_1^(alpha_(1i))dots.c c_nu^(alpha_(nu i)), quad
    i=1,dots.c,nu, quad lambda_i in Delta^*.
  $
  Следовательно, $C=(c_1)dots.c(c_nu)F != F$ — абелев нормальный делитель группы
  $frak(G)_1$. Согласно
  лемме~@lem:maximal-primitive-solvable-primitivity-abelian-normal $frak(G)_1$
  импримитивна. Значит, импримитивна и $frak(G)$. Обратно, пусть $frak(G)$
  импримитивна. Тогда, в силу
  лемм~@lem:maximal-primitive-solvable-imprimitive-normal-divisor и
  @lem:maximal-primitive-solvable-reducible-divisor-center, $frak(G)$ обладает
  таким абелевым нормальным делителем $C_0$, что
  $ F subset C_0 subset A, quad C_0:F=q^nu, quad 1 <= nu <= l. $
  Запишем $C_0$ в виде
  $ C_0=(u_1)dots.c(u_nu)F, quad u_j^q=1, quad j=1,dots.c,nu. $
  #source(228, printed: 225)
  Согласно лемме~@lem:maximal-primitive-solvable-extend-isotropic-pairs в $A$
  найдутся такие элементы $u_(nu+1),dots.c,u_l,v_1,dots.c,v_l$, что
  $
    A=(u_1)dots.c(u_l)(v_1)dots.c(v_l)F, \
    u_j^q=v_j^q=1, quad (u_j,v_j)=eta E_n, quad j=1,dots.c,l,
  $
  а элементы из двух различных пар $u_i,v_i$ перестановочны. Согласно
  теореме~@th:maximal-primitive-solvable-pair-conjugacy в $GL(q^l, Delta)$ есть
  такой элемент $t_1$, что
  $ t_1^(-1)u_j t_1=c_j, quad t_1^(-1)v_j t_1=d_j, quad j=1,dots.c,l. $
  Очевидно, $t_1 in N$, а группа
  $ C=t_1^(-1)C_0 t_1=(c_1)dots.c(c_nu)F $
  — абелев нормальный делитель группы $frak(G)_1=t_1^(-1)frak(G)t_1$. Положим
  $t=psi(t_1)$. Тогда $psi(frak(G)_1)=t^(-1)H t$. Так как $C ◁ frak(G)_1$, то
  матрицы группы $t^(-1)H t$ имеют
  вид~@eq:maximal-primitive-solvable-s-reducible-matrix.
]

#theorem[
  Пусть $Delta$ — алгебраически замкнутое поле, а $n=q^l$, где $q$ — простое
  число, причем $q != char Delta$. Пусть, далее,
  $ H_1,dots.c,H_mu $
  — такая система максимальных s-неприводимых разрешимых подгрупп группы
  $Sp(2l, q)$, что любая максимальная s-неприводимая разрешимая подгруппа группы
  $Sp(2l, q)$ сопряжена в ней с одной и только одной подгруппой $H_j$. Тогда
  любая максимальная примитивная разрешимая подгруппа группы $GL(n, Delta)$
  сопряжена в $GL(n, Delta)$ с одной и только одной из следующих групп:
  $ frak(G)_1=psi^(-1)(H_1), dots.c, frak(G)_mu=psi^(-1)(H_mu). $
  Группа $frak(G)_j$ обладает нормальным делителем
  $ A=(c_1)(d_1)dots.c(c_l)(d_l)F, $
  где $c_i,d_i$ задаются
  формулами~@eq:maximal-primitive-solvable-standard-pair-matrices,
  $frak(G)_j \/ A ≅ H_j$, $j=1,dots.c,mu$.
] <th:maximal-primitive-solvable-closed-classification>
#proof[
  Так как отображение $psi$ сюръективно, то $psi(frak(G)_j)=H_j$. В силу выбора
  $H_j$ и леммы~@lem:maximal-primitive-solvable-symplectic-conjugacy группы
  $psi^(-1)(H_alpha)$ и $psi^(-1)(H_beta)$ при $alpha != beta$ не сопряжены в
  $GL(n, Delta)$. Пусть теперь $frak(G)$ — любая максимальная примитивная
  разрешимая подгруппа группы $GL(n, Delta)$. Согласно
  лемме~@lem:maximal-primitive-solvable-standard-pair-form
  #source(229, printed: 226)
  $frak(G)$ сопряжена в $GL(n, Delta)$ с некоторой максимальной примитивной
  разрешимой подгруппой $frak(G)^1$ группы $N$, причем $frak(G)^1 supset A$.
  Группа $psi(frak(G)^1)=H$ — разрешимая подгруппа из $Sp(2l, q)$. Согласно
  теореме~@th:maximal-primitive-solvable-s-irreducibility-criterion $H$ является
  s-неприводимой подгруппой группы $Sp(2l, q)$. Так как $frak(G)^1$ максимальна
  среди разрешимых подгрупп группы $GL(n, Delta)$, то $H$ — максимальная
  s-неприводимая разрешимая подгруппа группы $Sp(2l, q)$ и
  $frak(G)^1=psi^(-1)(H)$. По условию $H$ сопряжена в $Sp(2l, q)$ с некоторой
  $H_j$. Следовательно, $frak(G)^1$ сопряжена в $GL(n, Delta)$ с
  $psi^(-1)(H_j)$. Отсюда и вытекает теорема.
]

Заметим, что некоторые утверждения настоящего пункта можно доказать, не требуя
алгебраической замкнутости основного поля. В частности,
лемме~@lem:maximal-primitive-solvable-imprimitive-normal-divisor можно придать
следующий вид. #lemma(
  part: "а",
  continuation-of: [@lem:maximal-primitive-solvable-imprimitive-normal-divisor],
)[
  Пусть $Delta$ — произвольное поле, $n=q^l$, где $q$ — простое число, $A_1$ —
  подгруппа группы $GL(n, Delta)$, обладающая следующими свойствами:
  + Центр $A_1$ совпадает с $Delta^* E_n$, фактор-группа $A_1 \/ Delta^* E_n$
    абелева;
  + $[A_1]=Delta_n$, $A_1:F=n^2$.
  Пусть, далее, $N_1$ — нормализатор $A_1$ в $GL(n, Delta)$, а $B_1$ — подгруппа
  группы $N_1$, содержащая $A_1$. Группа $B_1$ тогда и только тогда
  импримитивна, когда она обладает нормальным делителем $D_1 subset A_1$, среди
  неприводимых частей которого есть неэквивалентные.
] <lem:maximal-primitive-solvable-imprimitivity-arbitrary-field>

Лемма~@lem:maximal-primitive-solvable-imprimitivity-arbitrary-field доказывается
почти так же, как
лемма~@lem:maximal-primitive-solvable-imprimitive-normal-divisor. Надо лишь в
доказательстве леммы~@lem:maximal-primitive-solvable-imprimitive-normal-divisor
равенство $[D]:Delta=rho^2 sigma$ заменить неравенством
$[D]:Delta <= rho^2 sigma$.

Из теоремы~@th:maximal-primitive-solvable-closed-classification в силу
теорем~@th:maximal-primitive-solvable-prime-power-kronecker-reduction,
@th:maximal-solvable-reducible-structure и
@th:solvable-imprimitive-wreath-reduction вытекает #theorem[
  Пусть $Delta$ — алгебраически замкнутое поле, а $n$ — целое положительное
  число. Тогда совокупность всех максимальных разрешимых подгрупп группы
  $GL(n, Delta)$ разбивается на конечное число классов сопряженных подгрупп; это
  число не превышает некоторой границы, зависящей только от $n$.
] <th:maximal-solvable-linear-finite-conjugacy-classes>

Для сравнения добавим, что, как показал Платонов в @bib:Platonov1969, в любой
алгебраической группе имеется лишь конечное множество несопряженных максимальных
разрешимых подгрупп.

О вещественных разрешимых линейных группах см. @bib:Suprunenko1958a.
