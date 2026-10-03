#import "main-defs.typ": *
#import "statements.typ": *

== Неприводимые нильпотентные группы матриц
<sec:irreducible-nilpotent-groups>

#source(293, printed: 290)
=== Конечность индекса центра <ss:nilpotent-center-index>

Пусть $G$ — произвольная группа. _Верхний центральный ряд_
#idx("Центральный ряд группы", "верхний")
$
  Z_0 = (e) subset Z_(1)(G) subset Z_(2)(G) subset dots
  subset Z_(n)(G) subset dots
$
группы $G$ определяется индуктивно:
$ Z_(j+1)(G) slash Z_(j)(G) $
— центр фактор-группы $G slash Z_(j)(G)$. Группа $Z_(j)(G)$ называется _$j$-м
гиперцентром_ группы $G$. Группа $G$ называется _нильпотентной_, если для
некоторого натурального $l$ $G = Z_(l)(G)$. Если $l$ — наименьшее число, для
которого $G = Z_(l)(G)$, то $l$ называется _классом нильпотентности_ группы $G$.
#idx("Класс нильпотентности группы")

В частности, абелева неединичная группа является нильпотентной группой класса 1,
а единичная группа есть нильпотентная группа класса 0.

Если $G$ и $H$ — поэлементно перестановочные подгруппы некоторой группы, группа
$H$ абелева, а $G$ — нильпотентная класса $l > 0$, то $G H$ — тоже нильпотентная
группа класса $l$.

_Нижний центральный ряд_
#idx("Центральный ряд группы", "нижний")
$ G_0 = G supset G_1 supset G_2 supset dots supset G_l supset dots $
группы $G$ также определяется индуктивно: $G_(j+1) = (G_0, G_j)$, где
$j = 0, 1, dots$, а $(G_0, G_j)$ — взаимный коммутант групп $G_0$ и $G_j$.

Группа $G$ тогда и только тогда нильпотентна класса $l$, когда $l$ — наименьшее
число, для которого $G_l$ совпадает с единичной группой.

#source(294, printed: 291)
Таким образом, _для нильпотентной группы верхний и нижний центральные ряды имеют
одну и ту же длину_ (Курош \[@bib:Kurosh1967\], стр. 388).

Пусть теперь $Delta$ — произвольное поле, $G$ — нильпотентная неприводимая
подгруппа группы $GL(n, Delta)$ класса $l$, а
$ Z_0 = (E) subset Z_1 subset Z_2 subset dots subset Z_l = G $
— верхний центральный ряд группы $G$. Тогда справедлива

#lemma[
  Пусть $G != (E_n)$. Группа $G$ содержится в такой нильпотентной подгруппе
  $frak(G)$ группы $GL(n, Delta)$, что

  #enum(numbering: "(i)")[
    класс нильпотентности группы $frak(G)$ совпадает с числом $l$ — классом
    нильпотентности группы $G$;
  ][
    $frak(G)$ — абсолютно неприводимая подгруппа группы $GL(r, Sigma)$, где
    $Sigma$ — расширение поля $Delta$, $Sigma: Delta = n r^(-1)$;
  ][
    $Z_(1)(frak(G)) = Sigma^* E_r supset Z_1 = Z_(1)(G)$.
  ]
] <lem:nilpotent-absolutely-irreducible-enlargement>

#proof[
  Пусть $[G]$ — линейная $Delta$-оболочка группы $G$. Так как группа $G$
  неприводима, то, по теореме~@th:linear-representations-envelope-structure,
  $[G] = T_rho$, где $T$ — тело, $T: Delta = n rho^(-1)$. Возможны два случая:
  1) $T$ — поле, 2) $T$ — некоммутативное тело. В первом случае, полагая
  $Sigma = T$, $r = rho$, $frak(G) = G T^*$, находим, что группа $frak(G)$
  удовлетворяет условиям (i), (ii) и (iii). Во втором случае группа $G$
  содержится в другой нильпотентной подгруппе $G_1$ класса $l$ группы
  $GL(n, Delta)$ такой, что $[G_1]: Delta > [G]: Delta$. Действительно, если
  тело $T$ некоммутативно, то в $GL(n, Delta) without T_rho$ есть матрица $h$,
  перестановочная с каждым элементом алгебры $T_rho$. Группа $G_1 = (h) G$
  является нильпотентной подгруппой $GL(n, Delta)$ класса $l$. Так как
  $h in GL(n, Delta) without T_rho$, то $[G_1] != [G]$. Следовательно,
  $[G_1]: Delta > [G]: Delta$. Отсюда и вытекает
  лемма~@lem:nilpotent-absolutely-irreducible-enlargement.
]

#lemma[
  Порядок каждого элемента фактор-группы $Z_2 slash Z_1$ является делителем
  числа $n$.
] <lem:nilpotent-second-center-exponent>

#proof[
  Если $G = (E_n)$, то утверждение очевидно. Пусть $G != (E_n)$. Согласно
  лемме~@lem:nilpotent-absolutely-irreducible-enlargement
  $G subset frak(G) subset GL(r, Sigma)$, $Z_1 subset Sigma^* E_r$,
  $r divides n$. Для $a in Z_2$, $g in G$ имеем $a g = sigma g a$,
  $sigma in Sigma^*$. Отсюда
  $ det(a g) = sigma^r det(g a), quad sigma^r = 1. $
  Следовательно,
  $ a^r g = sigma^r g a^r = g a^r, quad a^r in Z_1, quad (a Z_1)^r = Z_1. $
]

#source(295, printed: 292)
#lemma[
  Пусть $nu$ — порядок элемента $a Z_1$ фактор-группы $Z_2 slash Z_1$. Тогда в
  группе $G$ есть такой элемент $g$, что порядок элемента
  $(a, g) = a g a^(-1) g^(-1)$ также равен $nu$.
] <lem:nilpotent-central-commutator-order>

#proof[
  Если $G = (E_n)$, то $nu = 1$ и можно взять $g = E_n$. Пусть $G != (E_n)$.
  Согласно лемме~@lem:nilpotent-absolutely-irreducible-enlargement
  $ G subset GL(r, Sigma), quad Z_1 subset Sigma^* E_r. $
  Для любого элемента $g$ группы $G$
  $ (a, g) in Sigma^* E_r, quad (a, g)^r = 1. $
  Если $h in G$, то
  $ (a, g)(a, h) = (a, g h). $
  Следовательно, все коммутаторы вида $(a, g)$, где $g in G$, образуют конечную
  циклическую группу. Пусть $tau$ — ее порядок. Тогда для $g in G$
  $ (a^tau, g) = (a, g)^tau = 1, quad (a Z_1)^tau = Z_1, quad nu divides tau. $
  Далее,
  $ (a, g)^nu = (a^nu, g) = 1, quad tau divides nu, quad tau = nu. $
]

#corollary(of: [@lem:nilpotent-central-commutator-order])[
  $char Delta$ не может делить порядок элемента фактор-группы $Z_2 slash Z_1$.
] <cor:nilpotent-second-center-prime-characteristic>

#lemma[
  Пусть $Z_1 = Delta^* E_n$. Тогда $Z_2: Z_1 = [Z_2]: Delta$, где $[Z_2]$ —
  линейная $Delta$-оболочка группы $Z_2$.
] <lem:nilpotent-second-center-dimension>

#proof[
  Пусть
  $ d_1, dots, d_t $ <eq:nilpotent-central-coset-representatives>
  — представители $t$ различных смежных классов группы $Z_2$ по $Z_1$. Покажем,
  что система~@eq:nilpotent-central-coset-representatives линейно независима над
  полем $Delta$. Пусть
  $
    lambda_1 d_1 + lambda_2 d_2 + dots + lambda_t d_t = 0,
    quad lambda_j in Delta,
  $
  <eq:nilpotent-central-minimal-relation>
  — нетривиальное линейное соотношение, содержащее наименьшее число ненулевых
  слагаемых. Мы можем считать, что $lambda_1 != 0$, $lambda_2 != 0$. Для
  $g in G$
  $ g d_j g^(-1) = gamma_j d_j, quad gamma_j in Delta^*, $
  причем для $i != j$ в группе $G$ есть такой элемент $g$, что
  $ gamma_i != gamma_j, $ <eq:nilpotent-distinct-central-characters>
  #source(296, printed: 293) ибо $d_i$ и $d_j$ входят в разные классы по $Z_1$.
  Пусть элемент $g$ группы $G$ удовлетворяет
  условию~@eq:nilpotent-distinct-central-characters. Тогда
  из~@eq:nilpotent-central-minimal-relation следует
  $
    gamma_1 (lambda_1 d_1 + lambda_2 d_2 + dots + lambda_t d_t)
    - g(lambda_1 d_1 + lambda_2 d_2 + dots + lambda_t d_t)g^(-1) \
    = lambda_2 (gamma_1 - gamma_2)d_2 + dots
    + lambda_t (gamma_1 - gamma_t)d_t = 0.
  $
  Последнее равенство противоречит выбору
  соотношения~@eq:nilpotent-central-minimal-relation. Следовательно,
  @eq:nilpotent-central-coset-representatives — линейно независимая система и
  $ Z_2: Z_1 <= [Z_2]: Delta. $
  Пусть теперь элементы $u_1, dots, u_tau$ группы $Z_2$ составляют $Delta$-базис
  алгебры $[Z_2]$. Тогда они принадлежат $tau$ различным классам группы $Z_2$ по
  $Z_1$ т.~е.
  $ Z_2: Z_1 >= [Z_2]: Delta. $
  Отсюда следует лемма.
]

#lemma[
  Пусть $k$ — экспонента фактор-группы $Z_2 slash Z_1$. Тогда экспонента группы
  $Z_(j+1) slash Z_j$, $j = 1, dots, l - 1$, является делителем числа $k$.
] <lem:nilpotent-upper-central-exponents>

#proof[
  Для $j = 1$ лемма тривиальна. Предположим, что $j > 1$ и что лемма уже
  доказана для $Z_j slash Z_(j-1)$. Если $a in Z_(j+1)$, $g in G$, то
  $g a = b a g$, где $b in Z_j$. Следовательно,
  $ g Z_(j-1) a Z_(j-1) = b Z_(j-1) a Z_(j-1) g Z_(j-1). $
  Так как $b Z_(j-1) g Z_(j-1) = g Z_(j-1) b Z_(j-1)$, то
  $
    g Z_(j-1)(a Z_(j-1))^k
    = (b Z_(j-1))^k (a Z_(j-1))^k g Z_(j-1).
  $
  По индуктивному предположению $(b Z_(j-1))^k = Z_(j-1)$. Следовательно,
  $(a Z_(j-1))^k subset Z_j$, $(a Z_j)^k = Z_j$.
]

#corollary(of: [@lem:nilpotent-upper-central-exponents])[
  Порядок каждого элемента фактор-группы $G slash Z_1$ является делителем числа
  $k^(l-1)$, где $k$ — экспонента группы $Z_2 slash Z_1$.
] <cor:nilpotent-central-quotient-exponent>

#lemma[
  Пусть $Delta$ — алгебраически замкнутое поле. Тогда группа $G$ мономиальна,
  т.~е. существует такой базис $u_1, dots, u_n$ пространства $Delta^n$, что для
  каждого $g in G$
  $ g(u_1) = lambda_1 u_(i_1), dots, g(u_n) = lambda_n u_(i_n), $
  где $lambda_j in Delta^*$, а $i_1, dots, i_n$ — перестановка чисел
  $1, dots, n$.
] <lem:nilpotent-algebraically-closed-monomial>

#source(297, printed: 294)
#proof[
  Покажем, что нильпотентная неприводимая подгруппа группы $GL(n, Delta)$ при
  $n > 1$ импримитивна, если поле $Delta$ алгебраически замкнутое. Пусть
  $a in Z_2 without Z_1$. Тогда $(a) Z_1$ — абелев нормальный делитель группы
  $G$ и $(a) Z_1 subset.not Delta^* E_n$. По теореме~@th:clifford-second группа
  $G$ импримитивна. Пусть теперь $Delta^n = V_1 + dots + V_t$ — непродолжаемое
  разложение пространства $Delta^n$ на ее системы импримитивности, а
  $ H_j = {h_j | h_j in G, h_(j)(V_j) = V_j}. $
  Тогда ограничение $H_j | V_j = G_j$ — нильпотентная примитивная группа степени
  $n t^(-1) = n_1$. Следовательно, $n_1 = 1$, $t = n$. Отсюда вытекает
  мономиальность группы $G$.
]

#theorem[
  Пусть $Delta$ — произвольное поле, а $G$ — неприводимая нильпотентная
  подгруппа группы $GL(n, Delta)$ класса нильпотентности $l$. Тогда
  $ G: Z_(1)(G) <= n! n^((l-1)(n-1)) = nu(n, l), $
  причем $char Delta divides.not (G: Z_(1)(G))$.
] <th:nilpotent-center-finite-index>

#proof[
  Если $G = (E_n)$, то $n = 1$, индекс центра равен 1 и утверждение очевидно.
  Пусть $G != (E_n)$. Согласно
  лемме~@lem:nilpotent-absolutely-irreducible-enlargement $G subset frak(G)$,
  где $frak(G)$ — абсолютно неприводимая нильпотентная подгруппа класса $l$
  группы $GL(r, Sigma)$, $Z_(1)(frak(G)) = Sigma^* E_r supset Z_(1)(G)$,
  $r divides n$. Если теперь $Omega$ — алгебраически замкнутое поле, содержащее
  поле $Sigma$, то $frak(G)$ — неприводимая подгруппа группы $GL(r, Omega)$,
  $Z_(1)(frak(G)) subset Omega^* E_r$. В силу
  леммы~@lem:nilpotent-algebraically-closed-monomial $frak(G)$ является
  мономиальной подгруппой группы $GL(r, Omega)$. Следовательно, существует такой
  гомоморфизм $gamma: frak(G) arrow S_r$, где $S_r$ — симметрическая группа
  степени $r$, что $Ker gamma = frak(H)$ — подгруппа всех диагональных матриц
  группы $frak(G) subset GL(r, Omega)$. Очевидно, что
  $frak(H) supset Z_(1)(frak(G)) = Sigma^* E_r$. Пусть, далее,
  $h = diag[omega_1, dots, omega_r]$, $omega_j in Omega^*$, — произвольная
  матрица из $frak(H)$. Тогда, согласно
  лемме~@lem:nilpotent-upper-central-exponents, $h^(k^(l-1)) in Z_(1)(frak(G))$.
  Матрицу $h$ можно записать в виде
  $ h = omega_1 diag[1, alpha_2, dots, alpha_r]. $
  Так как
  $ omega_1^(k^(l-1)) = omega_2^(k^(l-1)) = dots = omega_r^(k^(l-1)), $
  то
  $ alpha_j^(k^(l-1)) = 1, quad j = 2, dots, r. $
  Если теперь $h_1 in frak(H)$ и
  $h_1 = omega'_1 diag[1, alpha_2, dots, alpha_r]$, то
  $ h_1 h^(-1) in Z_(1)(frak(G)). $
  #source(298, printed: 295)
  Следовательно,
  $ frak(H): Z_(1)(frak(G)) <= (k^(l-1))^(r-1) = k^((l-1)(r-1)). $
  Так как $frak(G): frak(H) <= r!$, то
  $
    frak(G): Z_(1)(frak(G)) <= r! k^((l-1)(r-1))
    <= n! n^((l-1)(n-1)) = nu(n, l).
  $
  Так как $G: Z_(1)(G) = G Z_(1)(frak(G)): Z_(1)(frak(G)) <= nu(n, l)$, то
  $ G: Z_(1)(G) <= nu(n, l). $
]

Из теоремы~@th:nilpotent-center-finite-index с использованием
леммы~@lem:complete-reducibility-diagonalizable-extension получаем

#corollary[
  Если поле $Delta$ совершенно, то неприводимая нильпотентная подгруппа группы
  $GL(n, Delta)$ является $d$-группой.
] <cor:nilpotent-perfect-field-diagonalizable>

=== Неприводимые нильпотентные группы матриц над алгебраически замкнутым полем
<ss:nilpotent-algebraically-closed-field>

В этом пункте предполагается $n > 1$.

#theorem[
  Пусть $G$ — неприводимая нильпотентная подгруппа группы $GL(n, Omega)$, где
  $Omega$ — алгебраически замкнутое поле. Тогда $Pi(G slash Z_(1)(G)) = Pi(n)$.
] <th:nilpotent-central-quotient-primes>

#proof[
  Согласно лемме~@lem:nilpotent-algebraically-closed-monomial группа $G$
  мономиальна. Следовательно, существует такой гомоморфизм $gamma: G arrow S_n$,
  что $Ker gamma supset Z_(1)(G)$. Так как группа $G$ неприводима, то $Im gamma$
  — транзитивная группа. Следовательно, $n divides card(Im gamma)$. Очевидно,
  что
  $
    G: Z_(1)(G) = (G: Ker gamma)(Ker gamma: Z_(1)(G)),
    quad n divides G: Z_(1)(G),
  $
  $ Pi(n) subset Pi(G slash Z_(1)(G)). $
  С другой стороны, в силу леммы~@lem:nilpotent-upper-central-exponents, порядок
  каждого элемента фактор-группы $G slash Z_(1)(G)$ делит число $k^(l-1)$, где
  $k divides n$. Следовательно, $Pi(G slash Z_(1)(G)) subset Pi(n)$.
]

#corollary[
  Если основное поле алгебраически замкнуто, то $Pi(k) = Pi(n)$, где $k$ —
  экспонента фактор-группы $Z_(2)(G) slash Z_(1)(G)$.
] <cor:nilpotent-second-center-primes>

#corollary[
  Если $Omega$ — алгебраически замкнутое поле, а $char Omega divides n$, то в
  группе $GL(n, Omega)$ нет неприводимых нильпотентных подгрупп.
] <cor:nilpotent-characteristic-dividing-degree>

#corollary[
  Пусть $Delta$ — произвольное поле, а $G$ — абсолютно неприводимая
  нильпотентная подгруппа группы $GL(n, Delta)$.

  Тогда $Pi(G slash Z_(1)(G)) = Pi(n)$.
] <cor:nilpotent-absolutely-irreducible-primes>

#theorem[
  Пусть $Omega$ — алгебраически замкнутое поле, а $G$ — неприводимая
  нильпотентная подгруппа #source(299, printed: 296) в $GL(n, Omega)$ такая, что
  $Z_(1)(G) = Omega^* E_n$. Тогда $G_0 = G inter SL(n, Omega)$ является конечной
  группой, $Pi(G_0) = Pi(n)$.
] <th:nilpotent-special-linear-finite>

#proof[
  Пусть $g in G$. Так как поле $Omega$ алгебраически замкнуто, то в $Omega^*$
  есть такой элемент $omega$, что $det g = omega^n$. Следовательно,
  $ omega^(-1) E_n g in G_0, quad G = G_0 Z_(1)(G). $
  Далее,
  $ G: Z_(1)(G) = G_0 Z_(1)(G): Z_(1)(G) = G_0: (G_0 inter Z_(1)(G)), $
  $ card(G_0 inter Z_(1)(G)) = n. $
  Отсюда
  $ G_0: (E_n) = n(G: Z_(1)(G)). $
  Следовательно, $G_0$ — конечная группа, $Pi(G_0) = Pi(n)$.
]

#corollary[
  Пусть $H$ — неприводимая нильпотентная подгруппа группы $SL(n, Omega)$, где
  $Omega$ — алгебраически замкнутое поле. Тогда группа $H$ конечна и
  $Pi(H) = Pi(n)$.
] <cor:nilpotent-special-linear-primes>

#proof[
  Пусть $G = H Omega^*$, $G_0 = G inter SL(n, Omega)$. Тогда, по
  теореме~@th:nilpotent-special-linear-finite, $G_0$ — конечная группа и
  $Pi(G_0) = Pi(n)$. Очевидно, $H subset G_0$, следовательно,
  $Pi(H) subset Pi(n)$, а $H$ конечна. Далее,
  $ G slash Omega^* E_n approx.eq H slash H inter Omega^* E_n. $
  Следовательно,
  $ Pi(H slash H inter Omega^* E_n) = Pi(G slash Omega^* E_n) = Pi(n), $
  $ Pi(H) supset Pi(n). $
  Отсюда $Pi(H) = Pi(n)$.
]

Пусть $Omega$ — алгебраически замкнутое поле, а $frak(M)_l$ — система всех таких
подгрупп группы $GL(n, Omega)$, что:

#enum(numbering: "(i)")[
  каждая группа из $frak(M)_l$ есть неприводимая нильпотентная группа класса
  $l$;
][
  группа из $frak(M)_l$ не содержится в другой нильпотентной подгруппе группы
  $GL(n, Omega)$ класса $l$.
]

Тогда справедлива

#theorem[
  Система $frak(M)_l$ разбивается на конечное число классов сопряженных в
  $GL(n, Omega)$ подгрупп.
] <th:nilpotent-fixed-class-conjugacy-finite>

#proof[
  Если $G = (E_n)$, то $n = 1$ и тривиальная группа составляет один класс
  сопряженных подгрупп. Пусть $G != (E_n)$, $G in frak(M)_l$. Тогда $Z_1 =
  Z_(1)(G) = Omega^* E_n$. В силу теоремы~@th:nilpotent-special-linear-finite
  $G = G_0 Omega^*$. Следовательно, группа $G$ однозначно определяется конечной
  группой $G_0$, порядок которой не превосходит $n nu(n, l)$.
  #source(300, printed: 297)
  Существует лишь конечное число неизоморфных групп, порядки которых не
  превосходят числа $n nu(n, l)$. Каждая конечная группа имеет лишь конечное
  число неэквивалентных неприводимых линейных представлений степени $n$ над
  полем $Omega$. Отсюда и вытекает теорема.
]

Нильпотентную группу класса нильпотентности 2 будем называть _метабелевой_.
#idx("Группа", "метабелева")
Ниже в качестве примера опишем все максимальные неприводимые метабелевы
подгруппы группы $GL(n, Omega)$, где $Omega$ — алгебраически замкнутое поле.

#theorem[
  Пусть $Omega$ — алгебраически замкнутое поле, а $G$ — неприводимая
  нильпотентная подгруппа в $GL(n, Omega)$. Если группа $Z_2 = Z_(2)(G)$
  неприводима, то $G = Z_2$, т.~е. $G$ — метабелева группа.
] <th:nilpotent-irreducible-second-center>

#proof[
  Абелеву группу $Z_2 slash Z_1$, где $Z_1 = Z_(1)(G)$, запишем в виде
  произведения $rho$ циклических групп порядков $l_1, dots, l_rho$:
  $ Z_2 slash Z_1 = (c_1 Z_1) dots (c_rho Z_1); $
  $ Z_2 = (c_1)(c_2) dots (c_rho) Z_1, quad Z_2: Z_1 = l_1 l_2 dots l_rho. $
  Согласно лемме~@lem:nilpotent-central-commutator-order в группе $G$ есть такой
  элемент $g_j$, что $(c_j, g_j) = epsilon_j E_n$, где $epsilon_j$ — элемент
  порядка $l_j$ из $Omega^*$. С другой стороны, для $g in G$
  $(c_j, g) = epsilon_j^alpha E_n$. Следовательно, $G = (g_j) F_j$, где $F_j$ —
  централизатор $c_j$ в $G$. Как легко видеть, $G: F_j = l_j$. Если теперь $F$ —
  централизатор $Z_2$ в $G$, то $G: F <= l_1 dots l_rho$, так как $F$ —
  пересечение групп $F_1, dots, F_rho$. В силу неприводимости группы $Z_2$
  $F = Z_1$. Следовательно, $G: Z_1 <= l_1 dots l_rho = Z_2: Z_1$. Отсюда
  $G = Z_2$.
]

#theorem[
  Пусть $G$ — неприводимая метабелева подгруппа группы $GL(n, Omega)$ над
  алгебраически замкнутым полем $Omega$, а $Z_(1)(G) = Omega^* E_n$. Тогда
  группа $G$ максимальна среди метабелевых подгрупп в $GL(n, Omega)$.
] <th:nilpotent-metabelian-maximal>

#proof[
  Согласно лемме~@lem:nilpotent-second-center-dimension $G: Z_(1)(G) = n^2$.
  Если $frak(G)$ — метабелева подгруппа группы $GL(n, Omega)$ и
  $frak(G) supset G$, то $Z_(1)(frak(G)) = Z_(1)(G)$ и
  $frak(G): Z_(1)(G) = n^2$. Отсюда $frak(G) = G$.
]

#theorem[
  Пусть $Omega$ — такое алгебраически замкнутое поле, что
  $char Omega divides.not n$. Запишем число $n$ в виде
  $ n = k_1 k_2 dots k_t, $ <eq:nilpotent-degree-invariant-factors>
  где $k_i > 1$, $i = 1, dots, t$, $k_j divides k_i$ при $i < j$. Тогда:

  #source(301, printed: 298)
  #enum(numbering: "(i)")[
    Каждое разложение~@eq:nilpotent-degree-invariant-factors числа $n$
    определяет максимальную неприводимую метабелеву подгруппу
    $Gamma_(k_1 k_2 dots k_t)$ группы $GL(n, Omega)$, матрицы $g$ которой имеют
    вид
    $
      g = lambda a_1^alpha_1 b_1^beta_1 dots a_t^alpha_t b_t^beta_t,
      quad lambda in Omega^*,
    $ <eq:nilpotent-metabelian-normal-form>
    где
    $
      a_j = E_(k_1 dots k_(j-1)) dot(times)
      diag[1, epsilon_j, dots, epsilon_j^(k_j-1)]
      dot(times) E_(k_(j+1) dots k_t),
    $
    $
      b_j = E_(k_1 dots k_(j-1)) dot(times)
      mat(0, 1; E_(k_j-1), 0) dot(times) E_(k_(j+1) dots k_t),
    $
    $epsilon_j$ — элемент порядка $k_j$ из $Omega^*$.
  ][
    Два различных разложения числа $n$
    вида~@eq:nilpotent-degree-invariant-factors определяют две неизоморфные
    группы $Gamma_(k_1 k_2 dots k_t)$.
  ][
    Каждая максимальная неприводимая метабелева подгруппа группы $GL(n, Omega)$
    сопряжена с одной и только с одной подгруппой $Gamma_(k_1 dots k_t)$,
    определяемой некоторым разложением числа $n$
    вида~@eq:nilpotent-degree-invariant-factors.
  ]
] <th:nilpotent-metabelian-classification>

#proof[
  Рассмотрим $Gamma_(k_1 dots k_t) = (a_1)(b_1) dots (a_t)(b_t) Omega^*$.
  Очевидно, $Gamma_(k_1 dots k_t) supset Omega^* E_n$.
  Из~@eq:nilpotent-metabelian-normal-form следует, что
  $(a_j, b_j) = epsilon_j E_n$, $(a_i, b_j) = (a_i, a_j) = (b_i, b_j) = E_n$ при
  $i != j$. Отсюда вытекает метабелевость группы $Gamma_(k_1 dots k_t)$. Из этих
  же соотношений следует линейная независимость $n^2$ элементов
  $
    a_1^alpha_1 b_1^beta_1 dots a_t^alpha_t b_t^beta_t,
    quad 0 <= alpha_j < k_j, quad 0 <= beta_j < k_j.
  $
  Таким образом, $Gamma_(k_1 dots k_t)$ — неприводимая метабелева подгруппа
  группы $GL(n, Omega)$ и $Z_(1)(Gamma_(k_1 dots k_t)) = Omega^* E_n$. Отсюда и
  из теоремы~@th:nilpotent-metabelian-maximal следует (i).

  Далее,
  $
    overline(Gamma) = Gamma_(k_1 dots k_t) slash Z_1
    = (a_1 Z_1)(b_1 Z_1) dots (a_t Z_1)(b_t Z_1),
  $
  $ Z_1 = Z_(1)(Gamma_(k_1 dots k_t)), $
  т.~е. $overline(Gamma)$ — прямое произведение $2 t$ циклических групп порядков
  $k_1, k_1, dots, k_t, k_t$. (ii) доказано.

  Пусть $G$ — произвольная максимальная неприводимая метабелева подгруппа группы
  $GL(n, Omega)$. Тогда, как #source(302, printed: 299) при доказательстве
  теоремы~@th:primitive-solvable-symplectic-pairs, можно установить, что
  $
    G = (c_1)(d_1) dots (c_t)(d_t) Omega^*,
    quad (c_nu, d_nu) = epsilon_nu E_n,
  $
  где $epsilon_nu$ — элемент порядка $k_nu$ из $Omega^*$, элементы разных пар
  перестановочны, $k_1 dots k_t = n$, $k_(j+1) divides k_j$,
  $j = 1, dots, t - 1$. Ясно, что $c_nu^k_nu, d_nu^k_nu in Omega^* E_n$. Так как
  поле $Omega$ алгебраически замкнуто, то можно считать, что
  $ c_nu^k_nu = d_nu^k_nu = E_n. $
  Следовательно, $G approx.eq Gamma_(k_1 dots k_t)$ и изоморфизм
  $
    lambda c_1^alpha_1 d_1^beta_1 dots c_t^alpha_t d_t^beta_t
    mapsto lambda a_1^alpha_1 b_1^beta_1 dots a_t^alpha_t b_t^beta_t,
    quad lambda in Omega^*,
  $
  можно продолжить до автоморфизма
  $
    sum lambda_(alpha_1 dots beta_t) c_1^alpha_1 d_1^beta_1
    dots c_t^alpha_t d_t^beta_t
    mapsto sum lambda_(alpha_1 dots beta_t) a_1^alpha_1 b_1^beta_1
    dots a_t^alpha_t b_t^beta_t
  $
  алгебры $Omega_n = [G] = [Gamma_(k_1 dots k_t)]$. Отсюда вытекает, что группы
  $G$ и $Gamma_(k_1 dots k_t)$ сопряжены в $GL(n, Omega)$.
]

#corollary[
  Группа $GL(n, Omega)$, где $char Omega divides.not n$, имеет столько
  несопряженных максимальных неприводимых метабелевых подгрупп, сколько
  существует неизоморфных абелевых групп порядка $n$.
] <cor:nilpotent-metabelian-conjugacy-count>

#corollary[
  Две максимальные неприводимые метабелевы подгруппы группы $GL(n, Omega)$ тогда
  и только тогда сопряжены в $GL(n, Omega)$, когда изоморфны их фактор-группы по
  центру.
] <cor:nilpotent-metabelian-central-quotient-conjugacy>

=== Одна бесконечная цепь неприводимых нильпотентных подгрупп в $GL(n, Omega)$
<ss:nilpotent-infinite-ascending-chain>

Следующая лемма справедлива при любом основном поле $Delta$.

#lemma[
  Пусть
  $ h = mat(0, 1; E_(n-1), 0) in GL(n, Delta), $
  <eq:nilpotent-cyclic-permutation-matrix>
  а $d$ — произвольная диагональная матрица из $SL(n, Delta)$. Тогда в группе
  $GL(n, Delta)$ есть диагональная матрица $c$ такая, что
  $ (c, h) = c h c^(-1) h^(-1) = d. $
  <eq:nilpotent-diagonal-commutator-equation>
  Если $c$ и $f$ — диагональные матрицы из $GL(n, Delta)$ и $(c, h) = (f, h)$,
  то $f = lambda c$, $lambda in Delta^*$.
] <lem:nilpotent-diagonal-commutator-solvability>

#source(303, printed: 300)
#proof[
  Пусть
  $ d = diag[delta_0, delta_1, dots, delta_(n-1)] in SL(n, Delta). $
  Как легко проверить, матрица
  $ c = diag[1, gamma_1, dots, gamma_(n-1)], $
  $ gamma_j = delta_1 dots delta_j, quad j = 1, dots, n - 1, $
  удовлетворяет условию~@eq:nilpotent-diagonal-commutator-equation.

  Пусть теперь $c$ и $f$ — диагональные матрицы из $GL(n, Delta)$ такие, что
  $(c, h) = (f, h)$. Тогда $(c^(-1) f, h) = E_n$. Однако простой подсчет
  показывает, что диагональная матрица, перестановочная с $h$, скалярна.
  Следовательно,
  $ c^(-1) f = lambda E_n, quad lambda in Delta^*, quad f = lambda c. $
]

Пусть теперь $n > 1$, $Omega$ — алгебраически замкнутое поле, а
$char Omega divides.not n$. С помощью
леммы~@lem:nilpotent-diagonal-commutator-solvability мы построим возрастающую
цепь неприводимых нильпотентных подгрупп $GL(n, Omega)$, содержащую группы
любого класса нильпотентности $l > 1$.

Сперва построим бесконечную цепь подгрупп группы диагональных невырожденных
$n times n$-матриц над $Omega$:
$ A_1, A_2, dots, A_j, dots, $
где $A_1 = Omega^* E_n$, а $A_j$ при $j > 1$ есть множество всех таких
диагональных матриц $f$ из $GL(n, Omega)$, что
$(f, h) = f h f^(-1) h^(-1) in A_(j-1)$, $h$ — матрица
вида~@eq:nilpotent-cyclic-permutation-matrix из $GL(n, Omega)$.

#lemma[
  Для любого $j >= 1$ фактор-группа $A_(j+1) slash A_j$ является циклической
  группой порядка $n$.
] <lem:nilpotent-diagonal-chain-quotients>

#proof[
  Рассмотрим сперва $A_2$. Пусть $c_2 = diag[1, epsilon, dots, epsilon^(n-1)]$,
  где $epsilon$ — элемент порядка $n$ из $Omega^*$. Легко проверяется, что
  $ c_2 h c_2^(-1) h^(-1) = epsilon E_n. $
  Если теперь
  $ u h u^(-1) h^(-1) = lambda E_n in A_1 = Omega^* E_n, $
  то $lambda^n = 1$. Следовательно, $lambda = epsilon^alpha$, $0 <= alpha < n$.
  Отсюда, в силу леммы~@lem:nilpotent-diagonal-commutator-solvability, находим
  $ A_2 = (c_2) Omega^* E_n = (c_2) A_1. $
  Таким образом, для $j = 1$ лемма доказана.

  #source(304, printed: 301)
  Пусть $j > 1$, и пусть доказано, что $A_j = (c_j) A_(j-1)$, а
  $1, c_j, dots, c_j^(n-1)$ — полная система представителей смежных классов
  группы $A_j$ по $A_(j-1)$. Покажем, что $A_(j+1) slash A_j$ — циклическая
  группа порядка $n$. Две матрицы $u$ и $v$ из $A_(j+1)$ тогда и только тогда
  принадлежат одному и тому же смежному классу по $A_j$, когда матрицы $(u, h)$
  и $(v, h)$ находятся в одном и том же смежном классе $A_j$ по $A_(j-1)$.
  Действительно, пусть
  $
    u h u^(-1) h^(-1) = d_(j-1) v h v^(-1) h^(-1), quad
    d_(j-1) in A_(j-1).
  $
  Тогда $v^(-1) u h = d_(j-1) h v^(-1) u$, откуда
  $
    (v^(-1) u, h) = d_(j-1) in A_(j-1), quad
    v^(-1) u in A_j, quad u in v A_j.
  $
  Обратно, пусть $u = d_j v$, $d_j in A_j$. Тогда
  $
    (u, h) = d_j v h v^(-1) d_j^(-1) h^(-1)
    = d_j (v h v^(-1) h^(-1)) h d_j^(-1) h^(-1) =
    (v, h) (d_j, h) = d_(j-1) (v, h),
  $
  $ (u, h) in (v, h) A_(j-1). $
  В силу леммы~@lem:nilpotent-diagonal-commutator-solvability в $A_(j+1)$ есть
  такая матрица $c_(j+1)$, что $(c_(j+1), h) = lambda c_j$, где
  $det(lambda c_j) = 1$, $lambda in Omega^*$. Очевидно, что
  $(c_(j+1)^alpha, h) = lambda^alpha c_j^alpha$. Отсюда и из предыдущего
  замечания следует, что $1, c_(j+1), dots, c_(j+1)^(n-1)$ есть полная система
  представителей смежных классов $A_(j+1)$ по $A_j$.
]

Введем теперь группы $Gamma_n^l$, положив
$ Gamma_n^l = (h) A_l, quad l > 1. $

#theorem[
  #enum(
    numbering: "(i)",
    [$Gamma_n^l$ — неприводимая нильпотентная подгруппа группы $GL(n, Omega)$
      класса $l$.],
    [При $j < l$ $A_j$ есть $j$-й гиперцентр группы $Gamma_n^l$, т. е.
      $A_j = Z_(j)(Gamma_n^l)$.],
    [$Gamma_n^l$ максимальна среди нильпотентных подгрупп группы $GL(n, Omega)$
      класса $l$.],
    [$Gamma_n^l : Z_(1)(Gamma_n^l) = n^l$.],
  )
] <th:nilpotent-cyclic-chain-maximal>

#proof[
  Группа $Gamma_n^l$ неприводима, ибо она содержит $n^2$ линейно независимых
  матриц $c_2^alpha h^beta$, $0 <= alpha < n$, $0 <= beta < n$. Из
  неприводимости $Gamma_n^l$ и включения $A_1 = Omega^* E_n subset
  Gamma_n^l$ следует, что $A_1$ есть центр группы $Gamma_n^l$.

  #source(305, printed: 302)
  Пусть $1 < j < l$ и доказано, что
  $ A_(j-1) = Z_(j-1)(Gamma_n^l). $
  Докажем равенство
  $ A_j = Z_(j)(Gamma_n^l). $ <eq:nilpotent-chain-hypercenters>
  С этой целью рассмотрим взаимный коммутант $(A_j, Gamma_n^l)$:
  $
    (A_j, Gamma_n^l) = (A_j, (h) A_l) = (A_j, (h)) subset A_(j-1),
    quad A_j subset Z_(j)(Gamma_n^l).
  $
  С другой стороны, каждая диагональная матрица группы $Z_(j)(Gamma_n^l)$
  принадлежит $A_j$. Если же $w in Gamma_n^l$ и $w$ — недиагональная матрица, то
  $w in.not Z_(j)(Gamma_n^l)$. Действительно,
  $ w = h^alpha c, quad 0 < alpha < n, quad c in A_l, $
  $
    (c_l, w) = (c_l, h^alpha) = (c_l, h)^alpha
    = lambda c_(l-1)^alpha, quad lambda in Omega^*.
  $
  Так как $j - 1 < l - 1$, то
  $
    lambda c_(l-1)^alpha in.not A_(j-1), quad
    w in.not Z_(j)(Gamma_n^l).
  $
  Следовательно, @eq:nilpotent-chain-hypercenters верно при $j < l$. Так как
  $Gamma_n^l : A_l = n$, $A_l : Z_(l-1)(Gamma_n^l) = n$, то
  $ Gamma_n^l : Z_(l-1)(Gamma_n^l) = n^2. $
  Далее, $Gamma_n^l = (h) (c_l) A_(l-1)$. Фактор-группа
  $
    Gamma_n^l slash A_(l-1) = (h) A_(l-1) slash A_(l-1) dot
    (c_l) A_(l-1) slash A_(l-1)
  $
  абелева, ибо $(h, c_l) in A_(l-1)$. Значит,
  $ Z_(l)(Gamma_n^l) = Gamma_n^l, $
  т. е. $Gamma_n^l$ — нильпотентная группа класса $l$. Очевидно, что
  $A_(l-1) : A_1 = n^(l-2)$. Следовательно,
  $ Gamma_n^l : Z_(1)(Gamma_n^l) = n^l. $
  (iv) доказано.

  Остается доказать (iii). Пусть $Gamma_n^l subset Gamma$, где $Gamma$ —
  нильпотентная подгруппа группы $GL(n, Omega)$ класса нильпотентности $l$.
  Тогда $Z_(1)(Gamma) = A_1$. Пусть $j < l$ и для всех $i$, меньших $j$,
  $Z_(i)(Gamma) subset A_i$. Покажем, что
  $ Z_(j)(Gamma) subset A_j. $ <eq:nilpotent-overgroup-hypercenters>

  #source(306, printed: 303)
  Для $g_j in Z_(j)(Gamma)$ имеем
  $
    d_(j-1) = (g_j, h) in Z_(j-1)(Gamma) subset A_(j-1), quad
    det d_(j-1) = 1.
  $
  Следовательно, в группе $A_j$ есть такой элемент $d_j$, что
  $ (d_j, h) = (g_j, h) = d_(j-1). $
  Отсюда $g_j = d_j v$, $(v, h) = 1$. Рассмотрим $(c_2, g_j)$:
  $
    (c_2, g_j) = (c_2, d_j v) = d'_(j-1)
    in Z_(j-1)(Gamma) subset A_(j-1).
  $
  Следовательно, матрица $c_2 d_j v c_2^(-1) v^(-1) d_j^(-1)$, а с ней и матрица
  $v c_2^(-1) v^(-1)$ диагональны, $(c_2, g_j) = (c_2, v)$. Далее,
  $
    (h, d'_(j-1)) = (h, c_2 v c_2^(-1) v^(-1))
    = h c_2 v c_2^(-1) v^(-1) h^(-1) v c_2 v^(-1) c_2^(-1) =
    h c_2 v c_2^(-1) h^(-1) c_2 v^(-1) c_2^(-1).
  $
  Так как $c_2 h = epsilon h c_2$, то $h^(-1) c_2 = epsilon c_2 h^(-1)$.
  Следовательно,
  $
    (h, d'_(j-1)) = h c_2 v c_2^(-1) epsilon c_2 h^(-1) v^(-1) c_2^(-1)
    = epsilon h c_2 h^(-1) c_2^(-1) = epsilon epsilon^(-1) E_n = E_n.
  $
  Таким образом, $c_2 v c_2^(-1) v^(-1)$ — диагональная матрица, перестановочная
  с $h$. Так как $det(c_2, v) = 1$, то $(c_2, v) = epsilon^alpha E_n$;
  $v = lambda h^alpha$, $lambda in Omega^*$, $g_j = lambda d_j h^alpha$.
  Рассмотрим
  $
    (c_(j+1), g_j) = (c_(j+1), lambda d_j h^alpha)
    = c_(j+1) d_j h^alpha c_(j+1)^(-1) h^(-alpha) d_j^(-1) = \
    c_(j+1) d_j d_j^(-1) h^alpha c_(j+1)^(-1) h^(-alpha)
    = (c_(j+1), h^alpha) = mu c_j^alpha in A_(j-1), quad mu in Omega^*.
  $
  Отсюда получим $alpha = 0$, $g_j = lambda d_j$, т. е.
  @eq:nilpotent-overgroup-hypercenters верно для $j < l$. В частности,
  $Z_(l-1)(Gamma) subset A_(l-1)$. Пусть теперь $g$ — произвольный элемент
  группы $Gamma$. Тогда
  $
    (g, h) = d_(l-1) in Z_(l-1)(Gamma) subset A_(l-1), quad
    det d_(l-1) = 1.
  $
  Следовательно, в группе $A_l$ есть такая матрица $d_l$, что
  $(d_l, h) = d_(l-1)$. Отсюда $g = d_l v$, $(v, h) = E_n$,
  $v = lambda h^alpha$, $g = lambda d_l h^alpha in Gamma_n^l$,
  $Gamma = Gamma_n^l$.
]

#corollary[
  Для любого $l > 1$ в группе $GL(n, Omega)$ есть конечная неприводимая
  нильпотентная класса $l$ подгруппа $frak(G)$ порядка $n^(l+1)$.
] <cor:nilpotent-finite-every-class>

#source(307, printed: 304)
#proof[
  Положим $frak(G) = Gamma_n^l inter SL(n, Omega)$. Очевидно,
  $Gamma_n^l = frak(G) Omega^* E_n$. Отсюда следует, что $frak(G)$ —
  неприводимая нильпотентная подгруппа группы $GL(n, Omega)$ класса $l$. Далее,
  $
    Gamma_n^l slash Omega^* E_n
    tilde.eq frak(G) slash (Omega^* E_n inter frak(G)).
  $
  Согласно теореме~@th:nilpotent-cyclic-chain-maximal
  $ Gamma_n^l : Omega^* E_n = n^l. $
  Очевидно, что $card(Omega^* E_n inter frak(G)) = n$. Следовательно,
  $ card frak(G) = n^(l+1). $
]

#lemma[
  Пусть $Gamma$ — такая нильпотентная класса $l$ неприводимая подгруппа группы
  $GL(n, Omega)$, что фактор-группа $Z_(2)(Gamma) slash
  Z_(1)(Gamma)$ содержит элемент порядка $n$. Тогда $Gamma$ сопряжена в
  $GL(n, Omega)$ с некоторой подгруппой группы $Gamma_n^l$.
] <lem:nilpotent-full-order-second-center>

#proof[
  Очевидно, что $Z_(1)(Gamma) subset Omega^* E_n$. Следовательно, можно считать,
  что $Z_(1)(Gamma) = Omega^* E_n$. Пусть $a Z_(1)(Gamma)$ — элемент порядка $n$
  фактор-группы $Z_(2)(Gamma) slash Z_(1)(Gamma)$. Тогда, согласно
  лемме~@lem:nilpotent-central-commutator-order, в группе $Gamma$ есть элемент
  $b$ такой, что
  $ (a, b) = epsilon E_n, $ <eq:nilpotent-full-order-commutator>
  где $epsilon$ — элемент порядка $n$ из $Omega^*$. Так как
  $Gamma supset Omega^* E_n$, а поле $Omega$ алгебраически замкнуто, то $a$ и
  $b$ можно выбрать так, что
  $ a^n = b^n = E_n. $ <eq:nilpotent-full-order-generators>
  Из равенств @eq:nilpotent-full-order-commutator и
  @eq:nilpotent-full-order-generators следует, что в подходящем базисе
  пространства $Omega^n$ матрицы $a$ и $b$ имеют вид
  $ a = c_2 = diag[1, epsilon, dots, epsilon^(n-1)], quad b = h, $
  где $h$ определяется формулой~@eq:nilpotent-cyclic-permutation-matrix.
  Следовательно, заменяя $Gamma$ группой, сопряженной с ней, мы можем считать,
  что $c_2 in Z_(2)(Gamma)$, $h in Gamma$. Пусть теперь $g$ — произвольный
  элемент группы $Gamma$. Тогда
  $
    (c_2, g) = epsilon^alpha E_n = (c_2, h^alpha), quad
    (c_2, h^(-alpha) g) = E_n.
  $
  Следовательно, $h^(-alpha) g$ — диагональная матрица. $Gamma = (h) Phi$, где
  $Phi$ — централизатор $c_2$ в $Gamma$, т. е. #source(308, printed: 305)
  совокупность всех диагональных матриц группы $Gamma$. Так как
  $Gamma_n^l = (h) A_l$, то для доказательства леммы достаточно установить
  справедливость включения $Phi subset A_l$. Положим
  $Phi_j = Phi inter Z_(j)(Gamma)$, $j = 1, dots, l$. Тогда
  $Phi_1 = Phi inter Z_(1)(Gamma) = A_1$. Пусть $j > 1$ и
  $Phi_(j-1) subset A_(j-1)$. Покажем, что $Phi_j subset A_j$. Для
  $phi in Phi_j$ имеем $(phi, h) in Phi$, $(phi, h) in A_(j-1)$,
  $(phi, h) in Phi_(j-1)$. Группа $A_j$ содержит $phi$ по построению.
  Следовательно, $Phi_j subset A_j$;
  $ Phi = Phi_l = Phi inter Z_(l)(Gamma) = Phi inter Gamma subset A_l. $
]

#theorem[
  Пусть в разложении числа $n$ все простые множители различны. Тогда каждая
  неприводимая нильпотентная подгруппа группы $GL(n, Omega)$ класса $l$
  сопряжена в $GL(n, Omega)$ с некоторой подгруппой группы $Gamma_n^l$. Любые
  две неприводимые подгруппы группы $GL(n, Omega)$, максимальные среди ее
  нильпотентных подгрупп заданного класса нильпотентности, сопряжены в ней.
] <th:nilpotent-squarefree-degree-classification>

#proof[
  Пусть $Gamma$ — неприводимая нильпотентная подгруппа группы $GL(n, Omega)$
  класса $l$. Так как число $n$ не имеет квадратных делителей, то, в силу
  следствия~@cor:nilpotent-second-center-primes, экспонента фактор-группы
  $Z_(2)(Gamma) slash Z_(1)(Gamma)$ равна $n$. Следовательно, по
  лемме~@lem:nilpotent-full-order-second-center, $Gamma$ сопряжена в
  $GL(n, Omega)$ с некоторой подгруппой группы $Gamma_n^l$. Если же $Gamma$
  максимальна среди нильпотентных класса $l$ подгрупп группы $GL(n, Omega)$, то
  $Gamma$ сопряжена с $Gamma_n^l$.
]

Нильпотентные неприводимые линейные группы над конечным полем изучались в
статьях Супруненко, Апатенок @bib:Suprunenko1959, @bib:Suprunenko1961. Полностью
описаны максимальные нильпотентные неприводимые подгруппы группы $GL(n, Delta)$
для конечного $Delta$. В частности, установлено, что в случае конечного $Delta$
две максимальные нильпотентные неприводимые подгруппы $GL(n, Delta)$ сопряжены,
если сопряжены их центры.
