#import "main-defs.typ": *
#import "statements.typ": *

== Приводимые локально нильпотентные группы
<sec:reducible-locally-nilpotent-groups>

=== Группа $Gamma_(k)(F)$ <ss:locally-nilpotent-gamma-construction>

Пусть $Delta$ — произвольное поле, $F$ — неприводимая подгруппа группы
$GL(m, Delta)$, тело $D$ — централизатор группы $F$ в алгебре $Delta_m$, $k > 1$
— целое число, а $n = k m$. Введем подгруппу $Gamma_(k)(F)$ #idx(
  "Группа",
  "Γ_k(F)",
) группы $GL(n, Delta)$, положив
$ Gamma_(k)(F) = (F dot(times) E_k) T_(k)(D), $
<eq:locally-nilpotent-gamma-definition>
где $F dot(times) E_k$ состоит из всех матриц вида
$ f dot(times) E_k = diag[f, dots, f], quad f in F, $
а $T_(k)(D)$ — группа всех матриц вида
$
  mat(
    delim: "[", E_m, d_(12), dots, d_(1k);
    0, E_m, dots, d_(2k); dots, dots, dots, dots; 0, 0, dots, E_m
  ),
  quad d_(i j) in D subset Delta_m.
$
<eq:locally-nilpotent-unitriangular-blocks>
Очевидно, что $Gamma_(k)(F)$ — прямое произведение своих подгрупп
$F dot(times) E_k$ и $T_(k)(D)$. При $k = 1$ полагаем $Gamma_(1)(F) = F$,
$T_(1)(D) = (E_m)$.

#theorem[
  Группа $Gamma_(k)(F)$ неразложима#footnote[
    То есть $Delta^n$ нельзя представить в виде прямой суммы двух нетривиальных
    инвариантных относительно $Gamma_(k)(F)$ подпространств.
  ].
] <th:locally-nilpotent-gamma-indecomposable>

#proof[
  При $k = 1$ централизатор равен телу $D$, и каждый его элемент либо равен
  нулю, либо обратим. Пусть $k > 1$. Как легко видеть, подмножество $M$ из
  $Delta_n$ тогда и только тогда разложимо, когда централизатор $M$ в $Delta_n$
  содержит элемент, минимальный полином которого равен $x (x - 1)$. Покажем, что
  каждая матрица $c$ из централизатора $C$ группы $Gamma_(k)(F)$ в алгебре
  $Delta_n$ либо нильпотентна, либо обратима, и теорема будет доказана. Пусть
  $
    c = mat(
      delim: "[", c_(11), dots, c_(1k);
      dots, dots, dots; c_(k 1), dots, c_(k k)
    ), quad c_(i j) in Delta_m.
  $

  #source(320, printed: 317)
  Так как матрица $c$ перестановочна с каждой матрицей группы
  $F dot(times) E_k$, то $c_(i j) in D$. Покажем сперва, что $c_(i j) = 0$ при
  $i > j$. Очевидно, достаточно установить, что $c_(i 1) = 0$ при
  $i = 2, dots, k$. Пусть
  $
    u = mat(
      delim: "[", E_m, 0, dots, d_(1 nu), 0;
      0, E_m, dots, 0, 0; dots, dots, dots, dots, dots;
      0, 0, dots, 0, E_m
    ), quad d_(1 nu) in D^*, quad nu = 2, dots, k.
  $
  Тогда из равенства $c u = u c$ получаем $c_(11) = c_(11) + d_(1 nu) c_(nu 1)$.
  Отсюда $c_(nu 1) = 0$. Следовательно,
  $
    c = mat(
      delim: "[", c_1, c_(12), dots, c_(1k);
      0, c_2, dots, c_(2k); dots, dots, dots, dots; 0, 0, dots, c_k
    ),
    quad c_i in D.
  $
  Очевидно, что
  $
    mat(delim: "[", c_i, c_(i,i+1); 0, c_(i+1))
    mat(delim: "[", E_m, E_m; 0, E_m)
    = mat(delim: "[", E_m, E_m; 0, E_m)
    mat(delim: "[", c_i, c_(i,i+1); 0, c_(i+1)).
  $
  Отсюда
  $ c_i = c_(i+1), quad c_1 = c_2 = dots = c_k = d in D. $
  Следовательно, матрица $c$ либо обратима, либо нильпотентна.
]

По теореме~@th:operator-groups-unitriangular-class $T_(k)(D)$ — нильпотентная
группа класса нильпотентности $k - 1$. Следовательно, $Gamma_(k)(F)$ тогда и
только тогда нильпотентна (локально нильпотентна), когда нильпотентна (локально
нильпотентна) группа $F$. В дальнейшем мы докажем, что любая неразложимая
максимальная локально нильпотентная подгруппа группы $GL(n, Delta)$, где $Delta$
— совершенное поле, сопряжена в $GL(n, Delta)$ с группой $Gamma_(k)(F)$ при
подходящих $F$ и $k$.

#heading(level: 3)[
  Эквивалентность неприводимых частей неразложимой локально нильпотентной группы
] <ss:locally-nilpotent-indecomposable-isotypic>

Здесь будет доказана

#theorem[
  Неприводимые части локально нильпотентной неразложимой подгруппы группы
  $GL(n, Delta)$, где $Delta$ — произвольное поле, попарно эквивалентны.
] <th:locally-nilpotent-indecomposable-isotypic>

#source(321, printed: 318)
Доказательству теоремы предпошлем ряд лемм. Пусть $Delta$ — произвольное поле, а
$G_(m,l)$ — нильпотентная подгруппа группы $GL(m + l, Delta)$, матрицы $g$
которой имеют вид
$ g = mat(delim: "[", a_g, b_g; 0, c_g), $
<eq:locally-nilpotent-nonequivalent-two-blocks>
где
$ gamma_1: g mapsto a_g, quad gamma_2: g mapsto c_g $
— неприводимые неэквивалентные части группы $G_(m,l)$ степени $m$ и $l$
соответственно.

#lemma[
  Пусть $h in G_(m,l)$, $gamma_(1)(h) = E_m$, $gamma_(2)(h) = E_l$, тогда
  $h = E_(m+l)$.
] <lem:locally-nilpotent-nonequivalent-block-kernel>

#proof[
  Пусть
  $ h = mat(delim: "[", E_m, b; 0, E_l) in G_(m,l), quad b != 0. $
  <eq:locally-nilpotent-two-block-unipotent>
  Для $g$ из $G_(m,l)$ коммутатор $(g, h)$ либо равен $E_(m+l)$, либо имеет
  вид~@eq:locally-nilpotent-two-block-unipotent. Отсюда и из нильпотентности
  группы $G_(m,l)$ следует, что в $G_(m,l)$ имеется такая матрица
  $h_1 != E_(m+l)$ вида~@eq:locally-nilpotent-two-block-unipotent, что
  $ (g, h_1) = E_(m+l) $
  для всех $g$ из $G_(m,l)$. Пусть
  $ h_1 = mat(delim: "[", E_m, b_1; 0, E_l), quad b_1 != 0. $
  Тогда из @eq:locally-nilpotent-nonequivalent-two-blocks находим
  $
    (g, h_1) = mat(
      delim: "[", E_m, a_g b_1 c_g^(-1) - b_1;
      0, E_l
    ) = E_(m+l).
  $
  Отсюда
  $ a_g b_1 c_g^(-1) - b_1 = 0, quad a_g b_1 = b_1 c_g. $
  В силу леммы Шура (лемма~@lem:operator-groups-schur) $b_1 = 0$. Это
  противоречие и доказывает лемму.
]

Из леммы~@lem:locally-nilpotent-nonequivalent-block-kernel вытекает

#lemma[
  Если $h in G_(m,l)$, $gamma_(1)(h) in Z_(1)(Im gamma_1)$,
  $gamma_(2)(h) in Z_(1)(Im gamma_2)$, то $h in Z_(1)(G_(m,l))$.
] <lem:locally-nilpotent-two-block-center>

#source(322, printed: 319)
#lemma[
  Индекс $Z_(1)(G_(m,l))$ в $G_(m,l)$ конечен и не делится на $char Delta$.
] <lem:locally-nilpotent-two-block-center-index>

#proof[
  Положим
  $ Gamma_1 = Im gamma_1, quad Gamma_2 = Im gamma_2. $
  По теореме~@th:nilpotent-center-finite-index индекс $Z_(1)(Gamma_i)$ в
  $Gamma_i$ конечен и не делится на $char Delta$ $(i = 1, 2)$. Введем две
  подгруппы группы $G_(m,l)$:
  $
    H_1 = gamma_1^(-1)(Z_(1)(Gamma_1)), quad
    H_2 = gamma_2^(-1)(Z_(1)(Gamma_2)).
  $
  В силу леммы~@lem:locally-nilpotent-two-block-center
  $ Z_(1)(G_(m,l)) = H_1 inter H_2. $
  Так как $H_1$ и $H_2$ — подгруппы конечного индекса, то и $Z_(1)(G_(m,l))$ —
  подгруппа конечного индекса в $G_(m,l)$. Далее,
  $ char Delta in.not Pi(G_(m,l) slash Z_(1)(G_(m,l))), $
  ибо
  $ char Delta in.not Pi(G_(m,l) slash H_i), quad i = 1, 2. $
]

#lemma[
  Группа $G_(m,l)$ вполне приводима.
] <lem:locally-nilpotent-two-block-completely-reducible>

#proof[
  Рассмотрим линейную $Delta$-оболочку $C$ группы $Z_(1)(G_(m,l))$. Элементы $c$
  из $C$ имеют вид
  $ c = mat(delim: "[", c_1, c_3; 0, c_2), $
  где $c_1 in Sigma_1$, $c_2 in Sigma_2$, а $Sigma_1$ и $Sigma_2$ — конечные
  расширения поля $Delta$. Следовательно, если $c$ — нильпотентный элемент, то
  $ c_1 = 0, quad c_2 = 0. $
  Но тогда для любого $g$ из $G_(m,l)$
  $ a_g c_3 = c_3 c_g. $
  Отсюда и из леммы Шура вытекает, что
  $ c_3 = 0, quad c = 0. $
  Таким образом, $C$ — вполне приводимая алгебра, $Z_(1)(G_(m,l))$ — вполне
  приводимая группа. В силу леммы~@lem:locally-nilpotent-two-block-center-index
  и теоремы~@th:complete-reducibility-finite-index группа $G_(m,l)$ вполне
  приводима.
]

#lemma[
  Лемма~@lem:locally-nilpotent-two-block-completely-reducible остается верной,
  если вместо нильпотентности группы $G_(m,l)$ предположить локальную
  нильпотентность.
] <lem:locally-nilpotent-two-block-local-complete-reducibility>

#source(323, printed: 320)
#proof[
  Локально нильпотентная подгруппа группы $GL(m + l, Delta)$ содержится в
  линейной $Delta$-оболочке некоторой нильпотентной подгруппы.
]

Отметим еще, что матрицу $t$ из $GL(m + l, Delta)$, трансформирующую матрицы
группы $G_(m,l)$ одновременно к виду $diag[a_g, c_g]$, можно выбрать такой:
$ t = mat(delim: "[", E_m, b; 0, E_l). $
<eq:locally-nilpotent-two-block-splitting-matrix>
Действительно, пусть
$ u_1, dots, u_(m+l) $ <eq:locally-nilpotent-two-block-basis>
— базис пространства $Delta^(m+l)$, в котором матрицы группы $G_(m,l)$ имеют
вид~@eq:locally-nilpotent-nonequivalent-two-blocks. Тогда подпространство $Q_1$,
натянутое на векторы
$ u_1, dots, u_m, $
инвариантно относительно $G_(m,l)$. Так как группа $G_(m,l)$ вполне приводима,
то
$ Delta^(m+l) = Q_1 + Q_2, $
где $Q_2$ — тоже инвариантное относительно $G_(m,l)$ подпространство. Матрица
$t_1$, выражающая базис
$ u_1, dots, u_m, g_1, dots, g_l, $
где $g_1, dots, g_l$ — базис подпространства $Q_2$, через
базис~@eq:locally-nilpotent-two-block-basis, имеет вид
$ t_1 = mat(delim: "[", E_m, b_1; 0, d). $
Следовательно,
$ t_1^(-1) g t_1 = diag[a_g, d^(-1) c_g d]. $
Если теперь $t_2 = diag[E_m, d^(-1)]$, $t = t_1 t_2$, то $t$ имеет
вид~@eq:locally-nilpotent-two-block-splitting-matrix, а
$ t^(-1) g t = diag[a_g, c_g] $
для любого $g$ из $G_(m,l)$.

#proof(
  title: [Доказательство
    теоремы~@th:locally-nilpotent-indecomposable-isotypic.],
)[
  Пусть $G$ — локально нильпотентная подгруппа группы $GL(n, Delta)$. Подходящим
  выбором базиса пространства $Delta^n$ матрицы $g$
  #source(324, printed: 321)
  группы $G$ можно одновременно трансформировать к виду
  $
    g = mat(
      delim: "[", a_(1)(g), a_(12)(g), dots, a_(1k)(g);
      0, a_(2)(g), dots, a_(2k)(g); dots, dots, dots, dots;
      0, 0, dots, a_(k)(g)
    ),
  $ <eq:locally-nilpotent-composition-blocks>
  где
  $ gamma_j: g mapsto a_(j)(g) $
  — неприводимая часть группы $G$ степени $n_j$, $j = 1, dots, k$,
  $ n_1 + dots + n_k = n. $
  Докажем следующее утверждение, равносильное
  теореме~@th:locally-nilpotent-indecomposable-isotypic:

  #symbolic-claim("*")[_Пусть среди неприводимых частей $gamma_j$ есть две
  неэквивалентные. Тогда группа $G$ разложима._]
  <claim:locally-nilpotent-nonequivalent-decomposable>

  Ясно, что есть такое $i$, $1 <= i < k$, что $gamma_i$ и $gamma_(i+1)$
  неэквивалентны. Когда $g$ пробегает группу $G$, матрица
  $ mat(delim: "[", a_(i)(g), a_(i,i+1)(g); 0, a_(i+1)(g)) $
  пробегает локально нильпотентную подгруппу группы $GL(n_i + n_(i+1), Delta)$.
  В силу леммы~@lem:locally-nilpotent-two-block-local-complete-reducibility мы
  можем считать, что
  $ a_(i,i+1)(g) = 0 $
  при любом $g$ из $G$. Следовательно, перейдя к другому базису пространства
  $Delta^n$, можно $gamma_i$ и $gamma_(i+1)$ поменять местами. Таким образом, мы
  вправе считать, что в @eq:locally-nilpotent-composition-blocks эквивалентные
  неприводимые части $gamma_j$ расположены рядом, т. е. если $gamma_i$ и
  $gamma_j$, где $i < j$, эквивалентны, а $i < nu < j$, то $gamma_nu$ и
  $gamma_i$ эквивалентны. Будем доказывать утверждение
  @claim:locally-nilpotent-nonequivalent-decomposable индукцией по числу $k$.
  Для $k = 2$ оно верно в силу
  леммы~@lem:locally-nilpotent-two-block-local-complete-reducibility. Пусть
  $k > 2$ и для случая $k - 1$ неприводимых частей утверждение
  @claim:locally-nilpotent-nonequivalent-decomposable верно. Так как среди
  неприводимых частей $gamma_j$ есть неэквивалентные, то, по индуктивному
  предположению, либо группа $G_(k-1)$ матриц
  $
    g_(k-1) = mat(
      delim: "[", a_(1)(g), dots, a_(1,k-1)(g);
      dots, dots, dots; 0, dots, a_(k-1)(g)
    ),
  $

  #source(325, printed: 322)
  либо группа $overline(G)_(k-1)$ матриц
  $
    overline(g)_(k-1) = mat(
      delim: "[", a_(2)(g), dots, a_(2k)(g);
      dots, dots, dots; 0, dots, a_(k)(g)
    )
  $
  разложима. Пусть разложима группа $G_(k-1)$. Тогда матрицам $g$ из группы $G$
  можно придать вид
  $
    g = mat(
      delim: "[", g_(k-1)(g),
      mat(delim: #none, a_(1k)(g); dots; a_(k-1,k)(g));
      0, a_(k)(g)
    )
    = mat(
      delim: "[", A_(1)(g), 0,
      mat(delim: #none, a_(1k)(g); dots; a_(tau k)(g));
      0, A_(2)(g), B(g); 0, 0, a_(k)(g)
    ),
  $
  <eq:locally-nilpotent-three-block-split>
  где
  $
    A_(1)(g) = mat(
      delim: "[", a_(1)(g), dots, a_(1 tau)(g);
      0, dots, a_(2 tau)(g); dots, dots, dots; 0, dots, a_(tau)(g)
    ),
  $
  <eq:locally-nilpotent-first-isotypic-block>
  причем неприводимые части $gamma_i$, $1 <= i <= tau$, неэквивалентны с
  $gamma_k$. Введем отображение $f_tau$ (см.
  @eq:locally-nilpotent-three-block-split и
  @eq:locally-nilpotent-first-isotypic-block):
  $
    f_tau: g mapsto mat(
      delim: "[", a_(tau)(g), a_(tau k)(g);
      0, a_(k)(g)
    ).
  $ <eq:locally-nilpotent-last-row-homomorphism>
  В силу @eq:locally-nilpotent-three-block-split и
  @eq:locally-nilpotent-first-isotypic-block для
  $ x, y in G quad f_(tau)(x y) = f_(tau)(x) f_(tau)(y), $
  т. е. $f_tau$ — гомоморфизм. Следовательно, $Im f_tau$ — локально
  нильпотентная группа. В силу
  леммы~@lem:locally-nilpotent-two-block-local-complete-reducibility и
  формулы~@eq:locally-nilpotent-two-block-splitting-matrix существует такая
  матрица
  $ t = mat(delim: "[", E_(n_tau), b; 0, E_(n_k)), $
  что
  $
    t^(-1) mat(
      delim: "[", a_(tau)(g), a_(tau k)(g);
      0, a_(k)(g)
    ) t = diag[a_(tau)(g), a_(k)(g)]
  $
  <eq:locally-nilpotent-last-row-splitting>
  #source(326, printed: 323)
  для любого $g in G$. Положим теперь
  $
    t_tau = mat(
      delim: "[", E_(n_1 + dots + n_tau),
      mat(delim: #none, 0; dots; dots; dots; b);
      0, E_(n_(tau+1) + dots + n_k)
    ).
  $
  Тогда, в силу @eq:locally-nilpotent-three-block-split и
  @eq:locally-nilpotent-last-row-splitting, матрица $t_tau^(-1) g t_tau$ будет
  иметь вид~@eq:locally-nilpotent-three-block-split, но такой, что
  $ a_(tau k)(g) = 0 $
  при любом $g in G$. После этого введем подобное
  @eq:locally-nilpotent-last-row-homomorphism отображение
  $
    f_(tau-1): g mapsto mat(
      delim: "[", a_(tau-1)(g), a_(tau-1,k)(g);
      0, a_(k)(g)
    )
  $
  и устраним в @eq:locally-nilpotent-three-block-split $a_(tau-1,k)(g)$.
  Поступая так $tau$ раз, мы докажем разложимость группы $G$. Случай, когда
  разложима группа $overline(G)_(k-1)$, рассматривается аналогично.
]

=== Неразложимые локально нильпотентные группы
<ss:locally-nilpotent-indecomposable-classification>

Пусть $G$ — локально нильпотентная неразложимая подгруппа группы $GL(n, Delta)$.
Тогда, согласно теореме~@th:locally-nilpotent-indecomposable-isotypic, в
некотором базисе пространства $Delta^n$ матрицы $g$ группы $G$ имеют вид
$
  g = mat(
    delim: "[", a(g), a_(12)(g), dots, a_(1k)(g);
    0, a(g), dots, a_(2k)(g); dots, dots, dots, dots; 0, 0, dots, a(g)
  ),
$
<eq:locally-nilpotent-isotypic-composition-blocks>
где $gamma: g mapsto a(g)$ — неприводимое представление степени $m$ группы $G$,
$k m = n$. Положим $Im gamma = A$, а централизатор группы $A$ в алгебре
$Delta_m$ обозначим буквой $D$. Справедлива

#theorem[
  Пусть $A$ является $d$-группой. Тогда группа $G$ сопряжена в $GL(n, Delta)$ с
  некоторой подгруппой группы
  $ Gamma_(k)(A) = (A dot(times) E_k) T_(k)(D). $
  <eq:locally-nilpotent-gamma-isotypic>
  #source(327, printed: 324)
  В частности, если $G$ максимальна среди локально нильпотентных подгрупп группы
  $GL(n, Delta)$, то $G$ сопряжена в $GL(n, Delta)$ с группой $Gamma_(k)(A)$.
] <th:locally-nilpotent-isotypic-d-group-conjugacy>

Иными словами, _если $A$ является $d$-группой, то в подходящем базисе
пространства $Delta^n$ матрицы $g$ группы $G$ принимают вид_
$
  g = mat(
    delim: "[", a(g), c_(12)(g) a(g), dots, c_(1k)(g) a(g);
    0, a(g), dots, c_(2k)(g) a(g); dots, dots, dots, dots;
    0, 0, dots, a(g)
  ),
$ <eq:locally-nilpotent-centralizer-normal-form>
_где $c_(i j)(g) in D$._

Согласно следствию~@cor:nilpotent-perfect-field-diagonalizable неприводимая
локально нильпотентная линейная группа над совершенным полем является
$d$-группой. Следовательно, из
теоремы~@th:locally-nilpotent-isotypic-d-group-conjugacy вытекает

#theorem(part: "а", continuation: true)[
  Пусть поле $Delta$ совершенно. Тогда неразложимая локально нильпотентная
  подгруппа $G$ группы $GL(n, Delta)$ сопряжена в $GL(n, Delta)$ с некоторой
  подгруппой группы $Gamma_(k)(A)$.
] <th:locally-nilpotent-perfect-field-indecomposable-conjugacy>

Доказательству теоремы~@th:locally-nilpotent-isotypic-d-group-conjugacy
предпошлем длинный ряд лемм.

#lemma[
  Пусть матрица $c$ является $d$-матрицей из $GL(m, Delta)$, а
  $ u = mat(delim: "[", c, b; 0, c). $
  Тогда существует в $Delta[x]$ такой полином $f(x)$, что
  $ f(u) = mat(delim: "[", c, b_1; 0, c) = u_1, $
  а минимальный полином матрицы $u_1$ совпадает с минимальным полиномом $phi(x)$
  матрицы $c$.
] <lem:locally-nilpotent-two-block-semisimple-polynomial>

#proof[
  Так как $c$ есть $d$-матрица, то полиномы $phi(x)$ и $phi'(x)$ взаимно просты.
  Следовательно, в $Delta[x]$ есть такие полиномы $f_1(x)$ и $f_2(x)$, что
  $ phi(x) f_1(x) - phi'(x) f_2(x) = 1. $
  <eq:locally-nilpotent-separable-bezout>
  Положим
  $ f(x) = x + phi(x) f_2(x). $
  #source(328, printed: 325)
  Тогда
  $
    phi(x + phi(x) f_2(x))
    = phi(x) + phi'(x) phi(x) f_2(x) + (phi(x))^2 q(x).
  $
  В силу @eq:locally-nilpotent-separable-bezout
  $ phi'(x) f_2(x) = phi(x) f_1(x) - 1. $
  Следовательно,
  $
    phi(f(x)) = phi(x)^2 f_1(x) + (phi(x))^2 q(x)
    equiv 0 quad (mod (phi(x))^2).
  $
  Отсюда
  $ phi(f(u)) = phi(u_1) = 0. $
]

#lemma[
  Пусть $a, b in Delta_n$, $c = a b - b a$, $c a = a c$, матрица $a$ является
  $d$-матрицей. Тогда матрица $c$ нильпотентна.
] <lem:locally-nilpotent-semisimple-additive-commutator>

#proof[
  Так как $c a = a c$, то для некоторого расширения $Sigma$ поля $Delta$ в
  $GL(n, Sigma)$ существует такая матрица $q$, что
  $ a_1 = q^(-1) a q = diag[alpha_1, dots, alpha_n], $
  $
    c_1 = q^(-1) c q = mat(
      delim: "[", gamma_1, ast, dots, ast;
      0, gamma_2, dots, ast; dots, dots, dots, dots; 0, 0, dots, gamma_n
    ).
  $
  Положим
  $ b_1 = norm(beta_(i j)) = q^(-1) b q. $
  Тогда $c_1 = a_1 b_1 - b_1 a_1$. Отсюда
  $
    gamma_i = alpha_i beta_(i i) - beta_(i i) alpha_i = 0,
    quad i = 1, dots, n,
  $
  т. е. матрица $c$ нильпотентна.
]

Будем сперва рассматривать нильпотентную группу $Gamma subset GL(2 m, Delta)$,
матрицы $g$ которой имеют вид
$ g = mat(delim: "[", a(g), b(g); 0, a(g)), $
<eq:locally-nilpotent-two-equal-blocks>
где $gamma: g mapsto a(g)$ — неприводимое представление группы $Gamma$ степени
$m$. Пусть $A = Im gamma$, а $D$ — централизатор группы $A$ в алгебре $Delta_m$.
Будем предполагать, что $A$ является $d$-группой. Как легко проверить,
справедлива

#source(329, printed: 326)
#lemma[
  Матрица
  $ h = mat(delim: "[", E_m, b; 0, E_m) $
  <eq:locally-nilpotent-two-block-unitriangular>
  тогда и только тогда принадлежит централизатору группы $Gamma$ в
  $GL(2 m, Delta)$, когда $b in D$.
] <lem:locally-nilpotent-two-block-unipotent-centralizer>

Ниже мы предполагаем, что матрица $h$ вида
@eq:locally-nilpotent-two-block-unitriangular, где $b in D$, принадлежит
$Z_(1)(Gamma)$.

#lemma[
  Пусть $h$ — матрица вида~@eq:locally-nilpotent-two-block-unitriangular, и
  пусть $(g, h) in Z_(1)(Gamma)$ при любом $g$ из $Gamma$. Тогда
  $(g, h) = E_(2m)$ для любого $g$ из $Gamma$.
] <lem:locally-nilpotent-two-block-central-commutator-trivial>

#proof[
  Из @eq:locally-nilpotent-two-equal-blocks и
  @eq:locally-nilpotent-two-block-unitriangular имеем
  $ (g, h) = mat(delim: "[", E_m, a(g) b (a(g))^(-1) - b; 0, E_m). $
  В силу леммы~@lem:locally-nilpotent-two-block-unipotent-centralizer для любого
  $g in Gamma$ имеем
  $ a(g) b (a(g))^(-1) - b = b_1 in D. $
  Отсюда
  $ a(g) b - b a(g) = b_1 a(g) = c. $
  <eq:locally-nilpotent-two-block-additive-commutator>
  Очевидно, матрица $c$ перестановочна с $a(g)$. Так как $A$ является
  $d$-группой, то $a(g)$ есть $d$-матрица. В силу
  леммы~@lem:locally-nilpotent-semisimple-additive-commutator $c$ —
  нильпотентная матрица. Так как матрица $a(g)$ не вырождена, то вырождена
  $b_1 in D$. Но $D$ — тело, следовательно,
  $ b_1 = 0, quad (g, h) = E_(2m). $
]

#lemma[
  Пусть матрица $h$ вида~@eq:locally-nilpotent-two-block-unitriangular
  принадлежит $Gamma$. Тогда
  $ h in Z_(1)(Gamma). $ <eq:locally-nilpotent-two-block-kernel-central>
] <lem:locally-nilpotent-two-block-kernel-central>

#proof[
  Пусть
  $ h in Gamma without Z_(1)(Gamma). $
  <eq:locally-nilpotent-two-block-noncentral-assumption>
  Очевидно, что $(g, h)$, где $g in Gamma$, тоже имеет
  вид~@eq:locally-nilpotent-two-block-unitriangular. Так как группа $Gamma$
  нильпотентна, то существуют такое целое $k > 1$, что
  $ (x_k, (x_(k-1), dots, (x_1, h) dots)) = E_(2m) $
  <eq:locally-nilpotent-two-block-vanishing-commutator>
  при любых $x_1, dots, x_k in Gamma$, и такие $g_1, dots, g_(k-1) in Gamma$,
  что
  $ (g_(k-1), (g_(k-2), dots, (g_1, h) dots)) != E_(2m). $
  <eq:locally-nilpotent-two-block-nonvanishing-commutator>

  #source(330, printed: 327)
  Пусть
  $ h_1 = (g_(k-2), dots, (g_1, h) dots), $
  если $k > 2$, и $h_1 = h$ при $k = 2$. Тогда в силу
  @eq:locally-nilpotent-two-block-vanishing-commutator и
  леммы~@lem:locally-nilpotent-two-block-central-commutator-trivial,
  $ h_1 in Z_(1)(Gamma), $
  что противоречит неравенству
  @eq:locally-nilpotent-two-block-nonvanishing-commutator.
]

#lemma[
  Пусть
  $
    v = mat(delim: "[", c, b; 0, c), quad
    v_1 = mat(delim: "[", c_1, b_1; 0, c_1)
  $
  <eq:locally-nilpotent-central-diagonal-blocks>
  — такие матрицы из $GL(2 m, Delta)$, что
  $ c, c_1 in Z_(1)(A), $ <eq:locally-nilpotent-central-diagonal-condition>
  а
  $ (g, v), (g, v_1) in Z_(1)(Gamma) $
  <eq:locally-nilpotent-central-commutator-condition>
  для каждого $g$ из $Gamma$. Пусть, далее, $alpha, beta in Delta$, а матрица
  $u = alpha v + beta v_1$ не вырождена. Тогда
  $ (g, u) in Z_(1)(Gamma) $
  при любом $g$ из $Gamma$.
] <lem:locally-nilpotent-invertible-central-block-linear-combination>

#proof[
  Из @eq:locally-nilpotent-central-diagonal-blocks и
  @eq:locally-nilpotent-central-commutator-condition получаем
  $
    (g, v v_1) = (g, v) (g, v_1) in Z_(1)(Gamma), quad
    (g, v v_1^(-1)) in Z_(1)(Gamma).
  $
  Следовательно, достаточно рассмотреть случай, когда $v_1 = E_(2m)$. Положим
  $ (g, u) = mat(delim: "[", E_m, x_(alpha beta); 0, E_m). $
  Из равенства
  $
    mat(delim: "[", a(g), b(g); 0, a(g))
    mat(delim: "[", alpha c + beta E_m, alpha b; 0, alpha c + beta E_m) = \
    mat(delim: "[", E_m, x_(alpha beta); 0, E_m)
    mat(delim: "[", alpha c + beta E_m, alpha b; 0, alpha c + beta E_m)
    mat(delim: "[", a(g), b(g); 0, a(g))
  $
  находим
  $
    alpha a(g) b + alpha b(g) c + beta b(g) = \
    (alpha c + beta E_m) b(g)
    + [alpha b + x_(alpha beta) (alpha c + beta E_m)] a(g).
  $

  #source(331, printed: 328)
  Отсюда
  $
    x_(alpha beta) (alpha c + beta E_m)
    = alpha [a(g) b - b a(g) + b(g) c - c b(g)] a(g)^(-1).
  $
  <eq:locally-nilpotent-linear-combination-commutator>
  В частности, при $alpha = 1$, $beta = 0$ получаем
  $ x_(10) c = [a(g) b - b a(g) + b(g) c - c b(g)] a(g^(-1)). $
  <eq:locally-nilpotent-unit-coefficient-commutator>
  По условию $x_(10) in D$. Из
  @eq:locally-nilpotent-linear-combination-commutator и
  @eq:locally-nilpotent-unit-coefficient-commutator
  $ x_(alpha beta) (alpha c + beta E_m) = alpha x_(10) c. $
  Следовательно,
  $ x_(alpha beta) in D, quad (g, u) in Z_(1)(Gamma). $
]

#lemma[
  Пусть $v$ и $v_1$ — матрицы
  вида~@eq:locally-nilpotent-central-diagonal-blocks, удовлетворяющие условиям
  @eq:locally-nilpotent-central-diagonal-condition и
  @eq:locally-nilpotent-central-commutator-condition, а матрица
  $ u = alpha v + beta v_1 $
  вырождена. Тогда $u$ перестановочна с каждой матрицей $g in Gamma$.
] <lem:locally-nilpotent-singular-central-block-linear-combination>

#proof[
  Так как матрица $u$ вырождена, то
  $ alpha v v_1^(-1) + beta E_(2m) = mat(delim: "[", 0, b; 0, 0). $
  Для любого $gamma != beta$ $(gamma in Delta)$, в силу
  лемм~@lem:locally-nilpotent-invertible-central-block-linear-combination и
  @lem:locally-nilpotent-two-block-central-commutator-trivial, матрица
  $alpha v v_1^(-1) + gamma E_(2m)$ перестановочна с каждой матрицей $g$ из
  $Gamma$. Очевидно, что
  $
    alpha v v_1^(-1) + gamma E_(2m)
    = mat(delim: "[", (gamma - beta) E_m, b; 0, (gamma - beta) E_m).
  $
  Следовательно, $b in D$. Так как
  $ u = mat(delim: "[", 0, b c_1; 0, 0), quad b c_1 in D, $
  то лемма доказана.
]

Положим теперь
$ V = gamma^(-1)(Z_(1)(A)). $

#lemma[
  Пусть $u$ — невырожденная матрица из линейной $Delta$-оболочки $[V]$ группы
  $V$. Тогда
  $ (g, u) in Z_(1)(Gamma) $
  для любого $g$ из $Gamma$.
] <lem:locally-nilpotent-central-preimage-envelope>

#source(332, printed: 329)
#proof[
  Для любого $v in V$, в силу
  леммы~@lem:locally-nilpotent-two-block-kernel-central, $(g, v) in
  Z_(1)(Gamma)$ при каждом $g in Gamma$. Для $u$ можно написать
  $ u = alpha_1 v_1 + dots + alpha_r v_r, $
  где $alpha_j in Delta$, $alpha_j != 0$, $v_j in V$, $j = 1, dots, r$. Введем
  $r$ матриц:
  $
    u_1 = alpha_1 v_1, quad u_2 = u_1 + alpha_2 v_2, quad dots,
    quad u = u_r = u_(r-1) + alpha_r v_r.
  $
  Если $u_1, dots, u_(r-1)$ — невырожденные матрицы, то
  лемма~@lem:locally-nilpotent-central-preimage-envelope следует из
  леммы~@lem:locally-nilpotent-invertible-central-block-linear-combination.

  Пусть матрицы $u_1, dots, u_(k-1)$ не вырождены, а $u_k$ — вырожденная
  матрица. Так как $u_(k-1)$ — невырожденная матрица, в силу
  леммы~@lem:locally-nilpotent-singular-central-block-linear-combination,
  $ u_k = mat(delim: "[", 0, t; 0, 0), quad t in D. $
  Для $u_(k+1)$ имеем
  $ u_(k+1) = u_k + alpha_(k+1) v_(k+1). $
  Если
  $
    v_(k+1) = mat(delim: "[", lambda E_m, b; 0, lambda E_m),
    quad lambda in Delta^*,
  $
  то, в силу леммы~@lem:locally-nilpotent-two-block-central-commutator-trivial,
  матрица $u_(k+1)$ перестановочна с каждой матрицей $g in Gamma$. Если же
  $
    v_(k+1) = mat(delim: "[", c, b; 0, c), quad
    c in Z_(1)(A), quad c in.not Delta^* E_m,
  $
  то
  $
    u_(k+1) = u_k + E_(2m)
    + alpha_(k+1) (v_(k+1) - alpha_(k+1)^(-1) E_(2m)).
  $
  Очевидно, что для $g in Gamma$
  $
    (g, u_k + E_(2m)) = E_(2m), quad
    (g, v_(k+1) - alpha_(k+1)^(-1) E_(2m)) in Z_(1)(Gamma).
  $
  Следовательно, $v_(k+1) - alpha_(k+1)^(-1) E_(2m)$ и $u_k + E_(2m)$ суть
  матрицы вида~@eq:locally-nilpotent-central-diagonal-blocks. В силу
  леммы~@lem:locally-nilpotent-invertible-central-block-linear-combination
  $ (g, u_(k+1)) in Z_(1)(Gamma). $
  Повторяя это рассуждение для следующих частичных сумм, получаем утверждение
  для $u = u_r$.
]

Продолжим рассмотрение алгебры $[V]$. Пусть поле $P$ — линейная $Delta$-оболочка
группы $Z_(1)(A)$. Так как $A$ есть $d$-группа, то $Z_(1)(A)$ состоит из
$d$-матриц. Следовательно, элементы группы $Z_(1)(A) subset P$ сепарабельны над
$Delta$ и $P$
#source(333, printed: 330)
является сепарабельным расширением поля $Delta$. Введем сюръективный гомоморфизм
$ psi: [V] arrow P, quad mat(delim: "[", d, b; 0, d) mapsto d in P. $

Так как $P$ — сепарабельное расширение поля $Delta$, то $P = Delta[c]$, где $c$
— примитивный элемент поля $P$. Пусть $u in psi^(-1)(c)$, а $U$ —
мультипликативная группа коммутативного кольца $Delta[u] subset
[V]$. В силу леммы~@lem:locally-nilpotent-central-preimage-envelope каждый
элемент группы $U$ перестановочен с каждой матрицей группы $Gamma$ с точностью
до множителя из $Z_(1)(Gamma)$. Очевидно, что группы $Z_(1)(Gamma)$ и $U$
перестановочны поэлементно. Следовательно, $Gamma U = U Gamma$ — тоже
нильпотентная подгруппа группы $GL(2 m, Delta)$. Таким образом, мы вправе
считать, что
$ U subset Gamma, quad U subset Z_(2)(Gamma). $

В силу леммы~@lem:locally-nilpotent-two-block-semisimple-polynomial в группе $U$
есть такая матрица $u_1$, минимальный полином которой совпадает с минимальным
полиномом примитивного элемента $c$. Будем считать, что
$ u_1 = diag[c, c], $
так как $u_1$ можно трансформировать к такому виду с помощью матрицы
$ mat(delim: "[", E_m, S; 0, E_m). $

#lemma[
  $u_1 in Z_(1)(Gamma)$.
] <lem:locally-nilpotent-primitive-scalar-central>

#proof[
  Так как $u_1 in U subset Z_(2)(Gamma)$, то
  $ (g, u_1) = mat(delim: "[", E_m, t; 0, E_m), quad t in D. $
  С другой стороны, $t c a(g) = b(g) c - c b(g)$ и $d$-матрица $c$
  перестановочна с $b(g) c - c b(g)$. В силу
  леммы~@lem:locally-nilpotent-semisimple-additive-commutator матрица $t c a(g)$
  нильпотентна. Следовательно, $t = 0$, $u_1 in Z_(1)(Gamma)$.
]

#lemma[
  Пусть
  $ h = mat(delim: "[", z, b; 0, z) in gamma^(-1)(Z_(1)(A)). $
  Тогда $h in Z_(1)(Gamma)$.
] <lem:locally-nilpotent-central-preimage-central>

#source(334, printed: 331)
#proof[
  Очевидно, для $g$ из $Gamma$ имеем
  $ (g, h) = mat(delim: "[", E_m, x; 0, E_m). $
  В силу леммы~@lem:locally-nilpotent-two-block-kernel-central
  $(g, h) in Z_(1)(Gamma)$, $x in D$. Из равенства $g h = (g, h) h g$ находим
  $ x z a(g) = a(g) b - b a(g) + b(g) z - z b(g). $
  В силу леммы~@lem:locally-nilpotent-primitive-scalar-central
  $b(g) z = z b(g)$. Следовательно,
  $ x z a(g) = a(g) b - b a(g). $
  В силу леммы~@lem:locally-nilpotent-semisimple-additive-commutator $x z a(g)$
  — нильпотентная матрица. Следовательно,
  $ x = 0, quad h in Z_(1)(Gamma). $
]

Итак, мы можем считать, что $Z_(1)(Gamma)$ состоит из всех матриц вида
$
  mat(delim: "[", z, t; 0, z), quad t in D, quad
  z in Z_(1)(A) = P^*, quad P = Delta[c].
$
<eq:locally-nilpotent-two-block-center-description>
Из леммы~@lem:locally-nilpotent-central-preimage-central и
теоремы~@th:nilpotent-center-finite-index следует

#lemma[
  Индекс $Z_(1)(Gamma)$ в $Gamma$ конечен:
  $ Gamma : Z_(1)(Gamma) = A : Z_(1)(A). $
  <eq:locally-nilpotent-two-block-center-index>
] <lem:locally-nilpotent-two-block-center-index-equality>

Пусть теперь
$ M = P^* dot(times) E_2, quad overline(Gamma) = Gamma slash M. $
Рассмотрим смежные классы группы $overline(Gamma)$ по нормальному делителю
$ overline(Z)_1 = Z_(1)(Gamma) slash M. $

#lemma[
  В каждом смежном классе группы $overline(Gamma)$ по $overline(Z)_1$ имеется
  один и только один элемент $overline(g)_1 in overline(Gamma)$, порядок
  которого конечен и не делится на $char Delta$.
] <lem:locally-nilpotent-unique-finite-order-central-coset>

#proof[
  Пусть
  $ g = mat(delim: "[", a(g), b(g); 0, a(g)) in Gamma, $
  #source(335, printed: 332)
  а класс $a(g) Z_(1)(A)$ из $A slash Z_(1)(A)$ имеет порядок $l$. По
  теореме~@th:nilpotent-center-finite-index $char Delta cancel(|) l$. В силу
  леммы~@lem:locally-nilpotent-central-preimage-central
  $
    g^l = mat(delim: "[", z, b; 0, z) in Z_(1)(Gamma), quad
    z in Z_(1)(A), quad b in D.
  $
  Далее,
  $
    h = mat(delim: "[", E_m, -l^(-1) z^(-1) b; 0, E_m)
    in Z_(1)(Gamma)
  $
  и
  $
    (g h)^l = mat(delim: "[", z, b; 0, z)
    mat(delim: "[", E_m, -z^(-1) b; 0, E_m)
    = mat(delim: "[", z, 0; 0, z) in M.
  $
  Положим $g_1 = g h$, $overline(g)_1 = g_1 M$. Тогда
  $overline(g)_1 in overline(Gamma)$, $g_1 M in overline(g) overline(Z)_1$, где
  $overline(g) = g M$. Очевидно, что порядок элемента $overline(g)_1$ равен $l$.
  Так как группа $overline(Z)_1$ изоморфна группе $H$ всех матриц вида
  $ h = mat(delim: "[", E_m, t; 0, E_m), quad t in D, $
  <eq:locally-nilpotent-two-block-central-unipotents>
  то $overline(Z)_1$ — группа без кручения, когда $char Delta = 0$, и
  $p$-группа, когда $char Delta = p$. Следовательно, порядок любого элемента из
  $overline(g)_1 overline(Z)_1$, отличного от $overline(g)_1$, либо бесконечен,
  либо делится на $char Delta$.
]

#lemma[
  В $GL(2 m, Delta)$ существует такая матрица
  $q = mat(delim: "[", E_m, b; 0, E_m)$, что матрицы $g$ группы $q^(-1) Gamma q$
  имеют вид
  $ g = mat(delim: "[", a(g), t(g) a(g); 0, a(g)), quad t(g) in D. $
] <lem:locally-nilpotent-two-block-conjugacy>

#proof[
  Совокупность $overline(N)$ всех элементов группы $overline(Gamma)$, порядки
  которых конечны и не делятся на $char Delta$, является нормальным делителем
  группы $overline(Gamma)$. В силу
  леммы~@lem:locally-nilpotent-unique-finite-order-central-coset
  $ overline(Gamma) = overline(N) overline(Z)_1. $
  Следовательно, если $overline(N) = N slash M$, то
  $ Gamma = N Z_(1)(Gamma) = N H, $
  <eq:locally-nilpotent-two-block-finite-central-product>
  #source(336, printed: 333)
  где $H$ — группа всех матриц вида
  @eq:locally-nilpotent-two-block-central-unipotents. Группа $M$ вполне
  приводима, а индекс $N : M$ конечен и не делится на $char Delta$,
  следовательно, по теореме~@th:complete-reducibility-finite-index, группа $N$
  вполне приводима. Таким образом, матрицы $g_0$ группы $N$ можно с помощью
  матрицы $q$ трансформировать к виду
  $ g_0 = mat(delim: "[", a(g_0), 0; 0, a(g_0)). $
  Матрица $q$ перестановочна с каждой матрицей из $H$. Отсюда и из
  @eq:locally-nilpotent-two-block-finite-central-product вытекает лемма.
]

Напомним, что в леммах
@lem:locally-nilpotent-two-block-unipotent-centralizer–@lem:locally-nilpotent-two-block-conjugacy
$Gamma$ — нильпотентная группа матриц вида
@eq:locally-nilpotent-two-equal-blocks.

#statement([Основная лемма], "lem", numbered: false)[
  Лемма~@lem:locally-nilpotent-two-block-conjugacy остается верной, если вместо
  нильпотентности группы $Gamma$ предположить локальную нильпотентность.
] <lem:locally-nilpotent-two-block-local-conjugacy>

#proof[
  Пусть $a_1, dots, a_p$ — максимальная система линейно независимых над $Delta$
  матриц группы $A$, а
  $ g_j = mat(delim: "[", a_j, b_j; 0, a_j), quad j = 1, dots, p, $
  <eq:locally-nilpotent-maximal-independent-blocks>
  — элементы из $Gamma$. Группа $B$, порожденная матрицами
  @eq:locally-nilpotent-maximal-independent-blocks, нильпотентна и имеет две
  эквивалентные неприводимые части. В силу
  леммы~@lem:locally-nilpotent-two-block-conjugacy мы можем считать, что $B$
  состоит из матриц вида
  $ b = mat(delim: "[", a(b), t(b) a(b); 0, a(b)), $
  <eq:locally-nilpotent-two-block-nilpotent-subgroup>
  где $t(b) in D$, т. е.
  $ B subset Gamma_(2)(A). $
  Покажем, что $Gamma subset Gamma_(2)(A)$, и лемма будет доказана. Пусть $g$ —
  произвольный элемент группы $Gamma$, а $U$ — подгруппа группы $Gamma$,
  порождаемая $B$ и $g$. Тогда, согласно
  лемме~@lem:locally-nilpotent-two-block-conjugacy, в $GL(2 m, Delta)$ есть
  такая матрица
  $ q = mat(delim: "[", E_m, W; 0, E_m), $
  что для любого $u in U$
  $ q^(-1) u q = mat(delim: "[", a(u), f(u) a(u); 0, a(u)), quad f(u) in D. $
  <eq:locally-nilpotent-two-block-local-splitting>
  #source(337, printed: 334)
  В частности, это верно и для $b in B$:
  $
    mat(delim: "[", a(b), t(b) a(b); 0, a(b))
    mat(delim: "[", E_m, W; 0, E_m) =
    mat(delim: "[", E_m, W; 0, E_m)
    mat(delim: "[", a(b), f(b) a(b); 0, a(b)).
  $
  Отсюда $a(b) W - W a(b) = (f(b) - t(b)) a(b)$. В силу
  леммы~@lem:locally-nilpotent-semisimple-additive-commutator $f(b) - t(b) = 0$,
  $W in D$. Следовательно,
  $ q g = g q, quad g in Gamma_(2)(A), quad Gamma subset Gamma_(2)(A). $
]

#lemma[
  Пусть матрицы $g$ локально нильпотентной подгруппы $G_1$ группы
  $GL(m s, Delta)$ имеют вид
  $
    g = mat(
      delim: "[",
      a(g), c_(12)(g) a(g), dots, c_(1 comma s-1)(g) a(g), a_(1 s)(g);
      0, a(g), dots, c_(2 comma s-1)(g) a(g), c_(2 s)(g) a(g);
      dots, dots, dots, dots, dots;
      0, 0, dots, a(g), c_(s-1 comma s)(g) a(g);
      0, 0, dots, 0, a(g)
    ),
  $
  <eq:locally-nilpotent-almost-centralizer-blocks>
  где $a(g)$ пробегает неприводимую локально нильпотентную подгруппу $A$ группы
  $GL(m, Delta)$, $c_(i j)(g) in D$, а $D$ — централизатор группы $A$ в алгебре
  $Delta_m$. Тогда группа $G_1 T_(s)(D)$ локально нильпотентна.
] <lem:locally-nilpotent-enlarged-unitriangular>

#proof[
  Достаточно показать, что группа $frak(G) = T_(s)(D) frak(H)$, где $frak(H)$ —
  любая нильпотентная подгруппа группы $G_1$, нильпотентна. Как показывают
  прямые вычисления, матрицы из $T_(s)(D)$ вида
  $
    mat(
      delim: "[", E_m, 0, dots, 0, d_(1 s);
      0, E_m, dots, 0, 0; dots, dots, dots, dots, dots;
      0, 0, dots, 0, E_m
    ), quad d_(1 s) in D,
  $
  <eq:locally-nilpotent-last-corner-central>
  перестановочны с каждой матрицей группы $G_1$ и, следовательно, содержатся в
  $Z_(1)(frak(G))$. Далее, коммутатор матрицы
  $
    mat(
      delim: "[", E_m, 0, dots, d_(1 comma s-1), d_(1 s);
      0, E_m, dots, 0, d_(2 s); 0, 0, dots, 0, 0;
      dots, dots, dots, dots, dots; 0, 0, dots, 0, E_m
    ), quad d_(i j) in D,
  $
  <eq:locally-nilpotent-penultimate-corner-central>
  #source(338, printed: 335)
  и любой матрицы из группы $frak(G)$ имеет вид
  @eq:locally-nilpotent-last-corner-central, следовательно, все матрицы вида
  @eq:locally-nilpotent-penultimate-corner-central входят в $Z_(2)(frak(G))$.
  Аналогично,
  $ T_(s)(D) subset Z_(s-1)(frak(G)). $
  Отсюда и следует лемма.
]

#lemma[
  Пусть локально нильпотентная подгруппа $G_1$ группы $GL(m s, Delta)$ состоит
  из матриц вида @eq:locally-nilpotent-almost-centralizer-blocks. Тогда матрицы
  $g$ группы $G_1$ можно одновременно трансформировать к виду
  $
    mat(
      delim: "[", a(g), c_(12)(g) a(g), dots,
      c_(1 comma s-1)(g) a(g), c_(1 s)(g) a(g);
      0, a(g), dots, c_(2 comma s-1)(g) a(g), c_(2 s)(g) a(g);
      dots, dots, dots, dots, dots; 0, 0, dots, 0, a(g)
    )
  $
  <eq:locally-nilpotent-all-centralizer-blocks>
  с помощью матрицы
  $
    mat(
      delim: "[", E_m, 0, dots, 0, k;
      0, E_m, dots, 0, 0; dots, dots, dots, dots, dots;
      0, 0, dots, 0, E_m
    ), quad k in Delta_m.
  $
] <lem:locally-nilpotent-last-block-conjugacy>

#proof[
  В силу леммы~@lem:locally-nilpotent-enlarged-unitriangular можно считать, что
  $T_(s)(D) subset G_1$. Следовательно, в группе $G_1$ вместе с матрицей $g$
  вида @eq:locally-nilpotent-almost-centralizer-blocks содержится матрица
  $
    g_2 = g mat(
      delim: "[", E_m, c_(12)(g), dots, c_(1 s)(g);
      0, E_m, dots, c_(2 s)(g); dots, dots, dots, dots;
      0, 0, dots, E_m
    )^(-1)
    = mat(
      delim: "[", a(g), 0, dots, 0, b(g);
      0, a(g), dots, 0, 0; dots, dots, dots, dots, dots;
      0, 0, dots, 0, a(g)
    ).
  $
  Из @eq:locally-nilpotent-all-centralizer-blocks вытекает равенство
  $ G_1 = T_(s)(D) frak(H)_1, $
  <eq:locally-nilpotent-last-corner-decomposition>
  где матрицы $g_2$ группы $frak(H)_1$ имеют вид
  $
    g_2 = mat(
      delim: "[", a(g), 0, dots, 0, b(g);
      0, a(g), dots, 0, 0; dots, dots, dots, dots, dots;
      0, 0, dots, 0, a(g)
    ).
  $
  #source(339, printed: 336)
  Группа $frak(H)_1 subset G_1$ локально нильпотентна. Так как отображение
  $ gamma_2 : g_2 arrow.r.bar mat(delim: "[", a(g), b(g); 0, a(g)) $
  является изоморфизмом, то группа $Im gamma_2$ тоже локально нильпотентна.
  Следовательно, в силу
  @lem:locally-nilpotent-two-block-local-conjugacy[основной леммы], матрицы
  группы $Im gamma_2$ одновременно трансформируются к виду
  $ mat(delim: "[", a(g), c(g) a(g); 0, a(g)), quad c(g) in D, $
  с помощью матрицы
  $ mat(delim: "[", E_m, W; 0, E_m). $
  Положим теперь
  $
    t = mat(
      delim: "[", E_m, 0, dots, 0, W;
      0, E_m, dots, 0, 0; dots, dots, dots, dots, dots;
      0, 0, dots, 0, E_m
    ) in GL(m s, Delta).
  $
  Тогда
  $
    t^(-1) g_2 t = mat(
      delim: "[", a(g), 0, dots, 0, c(g) a(g);
      0, a(g), dots, 0, 0; dots, dots, dots, dots, dots;
      0, 0, dots, 0, a(g)
    ).
  $
  Очевидно, что матрица $t$ перестановочна с каждой матрицей группы $T_(s)(D)$.
  Следовательно, в силу @eq:locally-nilpotent-last-corner-decomposition, матрица
  $t$ трансформирует матрицы группы $G_1$ к виду
  @eq:locally-nilpotent-all-centralizer-blocks.
]

#proof(
  title: [Доказательство
    теоремы~@th:locally-nilpotent-isotypic-d-group-conjugacy.],
)[
  По условию матрицы $g$ локально нильпотентной группы $G$ имеют вид
  @eq:locally-nilpotent-isotypic-composition-blocks. В силу
  @lem:locally-nilpotent-two-block-local-conjugacy[основной леммы]
  существуют в $GL(2 m, Delta)$ такие матрицы
  $
    t_j = mat(delim: "[", E_m, W_(j comma j+1); 0, E_m),
    quad j = 1, dots, k-1,
  $
  #source(340, printed: 337)
  что
  $
    t_j^(-1) mat(delim: "[", a(g), a_(j comma j+1)(g); 0, a(g)) t_j
    = mat(delim: "[", a(g), c_(j comma j+1)(g) a(g); 0, a(g)),
  $
  где
  $ c_(j comma j+1)(g) in D $
  при любом $g in G$. Положим
  $
    q_1 = mat(
      delim: "[", E_m, W_(12), 0, dots, 0;
      0, E_m, W_(23), dots, 0; dots, dots, dots, dots, dots;
      0, 0, 0, dots, W_(k-1 comma k); 0, 0, 0, dots, E_m
    ).
  $
  Тогда в матрице $q_1^(-1) g q_1$ на позиции $(j, j+1)$ расположена субматрица
  $ c_(j comma j+1)(g) a(g), quad j = 1, dots, k-1, $
  где $c_(j comma j+1)(g) in D$ при любом $g$ из $G$. В силу
  леммы~@lem:locally-nilpotent-last-block-conjugacy существует матрица $q_2$
  вида
  $
    q_2 = mat(
      delim: "[", E_m, 0, W_(13), 0, dots, 0, 0;
      0, E_m, 0, W_(24), dots, 0, 0; dots, dots, dots, dots, dots, dots, dots;
      0, 0, 0, 0, dots, 0, W_(k-2 comma k);
      0, 0, 0, 0, dots, E_m, 0; 0, 0, 0, 0, dots, 0, E_m
    ),
  $
  такая, что на позиции $(i, j)$, где $0 < j-i <= 2$, в матрице
  $ q_2^(-1) q_1^(-1) g q_1 q_2 $
  расположена субматрица $c_(i j)(g) a(g)$, $c_(i j)(g) in D$. Применяя еще
  несколько раз лемму~@lem:locally-nilpotent-last-block-conjugacy, приведем
  матрицы $g$ группы $G$ к виду @eq:locally-nilpotent-centralizer-normal-form.
]

В частности, из теоремы~@th:locally-nilpotent-isotypic-d-group-conjugacy
вытекает, что _максимальная неразложимая локально нильпотентная подгруппа $G$
группы $GL(n, Delta)$ с точностью до сопряженности в $GL(n, Delta)$ определяется
группой $Im gamma = A$, где $gamma$ — неприводимая часть группы $G$, если $A$
является $d$-группой_.

#source(341, printed: 338)
Теорему~@th:locally-nilpotent-isotypic-d-group-conjugacy, как и приведенное выше
утверждение, нельзя распространить на тот случай, когда $A = Im gamma$ не
является $d$-группой. Приведем пример коммутативной неразложимой группы, матрицы
которой нельзя одновременно трансформировать к виду
@eq:locally-nilpotent-centralizer-normal-form. Пусть $Sigma : Delta = m$,
$Sigma$ — простое несепарабельное расширение поля $Delta$,
$Sigma = Delta(omega)$, $Sigma subset Delta_m$. Пусть $R subset Delta_(2 m)$
состоит из матриц
$ r = mat(delim: "[", 0, sigma; 0, 0), $
где $sigma in Sigma subset Delta_m$. Положим
$ u = mat(delim: "[", sigma, d; 0, sigma), quad sigma = omega, $
где
$
  d = mat(
    delim: "[", 1, 0, dots, 0; 0, 0, dots, 0;
    dots, dots, dots, dots; 0, 0, dots, 0
  ) in Delta_m,
  quad frak(A) = Delta[u] + R, quad frak(A)^* = G.
$
Тогда $G$ — коммутативная неразложимая подгруппа группы $GL(2 m, Delta)$. В силу
теоремы 1 статьи Супруненко~[@bib:Suprunenko1967] матрицы группы $G$ нельзя
привести к виду @eq:locally-nilpotent-centralizer-normal-form.

#theorem(title: [Цассенхауз~[@bib:Zassenhaus1938]])[
  Локально нильпотентная подгруппа $G$ группы $GL(n, Delta)$ тогда и только
  тогда нильпотентна, когда $Im gamma$ — нильпотентная подгруппа для любой
  неприводимой части $gamma$ группы $G$.
] <th:locally-nilpotent-nilpotency-criterion>

#proof[
  Необходимость очевидна. Докажем достаточность. Пусть для любой неприводимой
  части $gamma$ группы $G$ группа $Im gamma$ нильпотентна. Ясно, что это
  свойство группы $G$ сохранится, если мы заменим поле $Delta$ алгебраически
  замкнутым полем $Omega$, содержащим поле $Delta$. Следовательно, можно
  считать, что $Im gamma$ является $d$-группой. Таким образом, к неразложимым
  частям группы $G$ применима
  теорема~@th:locally-nilpotent-isotypic-d-group-conjugacy. Так как группа
  $Gamma_(k)(A)$ нильпотентна, когда нильпотентна группа $A$, то отсюда вытекает
  нильпотентность группы $G$.
]

=== Другие результаты о локально нильпотентных группах
<ss:locally-nilpotent-further-results>
Локально нильпотентная подгруппа $GL(n, Delta)$, где $Delta$ — произвольное
поле, разрешима, следовательно, #source(342, printed: 339) в силу
теоремы~@th:solvable-d-group-complete-reducibility, локально нильпотентная
$d$-группа из $GL(n, Delta)$ всегда вполне приводима. В силу
следствия~@cor:nilpotent-perfect-field-diagonalizable для совершенного основного
поля $Delta$ справедливо обратное утверждение: локально нильпотентная вполне
приводимая группа матриц над $Delta$ является $d$-группой. В случае
несовершенного основного поля, как легко видеть, существуют даже абелевы
неприводимые группы матриц, не являющиеся $d$-группами.

#theorem[
  Пусть $G$ — вполне приводимая локально нильпотентная подгруппа группы
  $GL(n, Delta)$, где $Delta$ — произвольное поле. Тогда любая подгруппа группы
  $G$ вполне приводима.
] <th:locally-nilpotent-subgroups-completely-reducible>

#proof[
  Пусть $H$ — произвольная подгруппа группы $G$, $h_1, h_2, dots, h_r$ —
  максимальная система линейно независимых над $Delta$ элементов группы $H$, а
  $H_1$ — группа, порождаемая элементами $h_1, dots, h_r$. Теорема будет
  доказана, если мы докажем полную приводимость группы $H_1$. Дополним систему
  $h_1, h_2, dots, h_r$ до максимальной линейно независимой системы элементов
  группы $G$:
  $ h_1, h_2, dots, h_r, g_(r+1), dots, g_s. $
  <eq:locally-nilpotent-independent-group-elements>
  Так как группа $G$ вполне приводима, то группа $G_1$, порожденная системой
  @eq:locally-nilpotent-independent-group-elements, тоже вполне приводима.
  Группа $G_1$ нильпотентна и содержит $H_1$, следовательно, существует (см.
  Курош~[@bib:Kurosh1967], стр. 389) нормальный ряд вида
  $ G_1 supset H_t supset H_(t-1) supset dots supset H_1 supset (E_n). $
  <eq:locally-nilpotent-subnormal-chain>
  Очевидно, что из полной приводимости группы $G_1$ и
  теоремы~@th:clifford-second вытекает полная приводимость каждой группы ряда
  @eq:locally-nilpotent-subnormal-chain.
]

#corollary(of: [@th:locally-nilpotent-subgroups-completely-reducible])[
  Пусть $G$ — вполне приводимая локально нильпотентная группа матриц над
  произвольным полем. Тогда каждый элемент $g$ из $G$ является полупростой
  матрицей.
] <cor:locally-nilpotent-elements-semisimple>

Возвратимся снова к группам типа $Gamma_(k)(F)$
п.~@ss:locally-nilpotent-gamma-construction.

#lemma[
  Пусть неприводимая подгруппа $F$ группы $GL(m, Delta)$ является $d$-группой.
  Тогда $F dot(times) E_k$ совпадает с совокупностью всех $d$-матриц группы
  $Gamma_(k)(F)$, а $T_(k)(D)$ — с совокупностью всех унипотентных матриц группы
  $Gamma_(k)(F)$.
] <lem:locally-nilpotent-gamma-jordan-components>

#source(343, printed: 340)
#proof[
  Пусть $a = (f dot(times) E_k) u in Gamma_(k)(F)$, $f in F$, $u in T_(k)(D)$.
  Очевидно, что
  $ det(x E_n - a) = (det(x E_m - f))^k. $
  Следовательно, если $a$ унипотентна, то $det(x E_m - f) = (x-1)^m$. Так как
  $F$ является $d$-группой, то для унипотентной матрицы $a$ имеем $f = E_m$,
  $a = u in T_(k)(D)$. Таким образом, $T_(k)(D)$ совпадает с множеством всех
  унипотентных матриц группы $Gamma_(k)(F)$. Пусть теперь
  $a = (f dot(times) E_k) u$ и является $d$-матрицей. $d$-матрица
  $b = f^(-1) dot(times) E_k$ перестановочна с $a$. Следовательно, в силу
  леммы~@lem:complete-reducibility-diagonal-power, $u = a b$ — тоже $d$-матрица.
  Отсюда $u = E_n$, $a = f dot(times) E_k in F dot(times) E_k$.
]

#theorem[
  Пусть $Delta$ — произвольное поле, $G$ — локально нильпотентная подгруппа
  группы $GL(n, Delta)$, $d(G)$ — множество всех $d$-матриц группы $G$, а $u(G)$
  — множество всех унипотентных матриц группы $G$. Тогда $d(G)$ и $u(G)$ —
  нормальные делители группы $G$.
] <th:locally-nilpotent-jordan-normal-subgroups>

#proof[
  Достаточно доказать, что $d(G)$ и $u(G)$ — подгруппы группы $G$. Так как
  свойство быть $d$-матрицей и унипотентность матрицы сохраняются при расширении
  основного поля, то мы можем рассматривать $G$ как подгруппу $GL(n, P)$, где
  $P$ — алгебраически замкнутое поле, содержащее поле $Delta$.

  Очевидно, мы можем считать, что $G$ состоит из матриц вида
  $ g = diag[g_1, g_2, dots, g_t], $
  <eq:locally-nilpotent-indecomposable-diagonal-blocks>
  где $g_j$ пробегает некоторую локально нильпотентную неразложимую подгруппу
  $G_j$ группы $GL(n_j, P)$, $j = 1, 2, dots, t$, $n_1 + n_2 + dots + n_t = n$.
  Так как алгебраически замкнутое поле совершенно, то к группе $G_j$ применима
  теорема~@th:locally-nilpotent-perfect-field-indecomposable-conjugacy.
  Следовательно, мы можем считать, что $G_j subset Gamma_(k_j)(F_j)$, где $F_j$
  — неприводимая локально нильпотентная подгруппа группы $GL(m_j, P)$,
  $m_j k_j = n_j$. В силу леммы~@lem:locally-nilpotent-gamma-jordan-components
  теорема верна для группы $G_j subset Gamma_(k_j)(F_j)$. Отсюда и из формулы
  @eq:locally-nilpotent-indecomposable-diagonal-blocks вытекает справедливость
  теоремы для группы $G$.
]

#lemma[
  Пусть $F$ и $H$ — такие неприводимые подгруппы группы $GL(m, Delta)$, что
  $[F] = [H]$. Тогда из #source(344, printed: 341) строгого включения
  $F subset H$ вытекает строгое включение $Gamma_(k)(F) subset Gamma_(k)(H)$.
] <lem:locally-nilpotent-gamma-strict-inclusion>

#proof[
  Из равенства $[F] = [H]$ вытекает, что централизатор группы $H$ в $Delta_m$
  совпадает с централизатором $D$ группы $F$ в $Delta_m$. Следовательно,
  $
    Gamma_(k)(H) = (H dot(times) E_k) T_(k)(D)
    supset (F dot(times) E_k) T_(k)(D) = Gamma_(k)(F).
  $
]

#corollary(of: [@lem:locally-nilpotent-gamma-strict-inclusion])[
  Пусть $F$ — абсолютно неприводимая локально нильпотентная подгруппа группы
  $GL(m, Delta)$. Если группа $Gamma_(k)(F)$ максимальна среди локально
  нильпотентных подгрупп в $GL(n, Delta)$, то $F$ — максимальная локально
  нильпотентная подгруппа группы $GL(m, Delta)$.
] <cor:locally-nilpotent-gamma-maximal-irreducible>

Отметим без доказательства следующее свойство группы $Gamma_(k)(F)$. _Пусть
$Delta$ — совершенное поле, $F$ — неприводимая локально нильпотентная подгруппа
группы $GL(m, Delta)$, $M$ — мультипликативная группа кольца $[F]$, $k > 1$,
$m k = n$. Группа $Gamma_(k)(F)$ тогда и только тогда максимальна среди локально
нильпотентных подгрупп группы $GL(n, Delta)$, когда $F$ максимальна среди
локально нильпотентных подгрупп группы $M$_ (Супруненко~[@bib:Suprunenko1968]).

#theorem[
  Пусть $Delta$ — алгебраически замкнутое поле, а $frak(M)$ — совокупность всех
  максимальных локально нильпотентных подгрупп группы $GL(n, Delta)$. Тогда
  число классов сопряженных в $GL(n, Delta)$ подгрупп, на которые разбивается
  $frak(M)$, меньше некоторого числа $k(n)$, зависящего только от $n$.
] <th:locally-nilpotent-maximal-finitely-many-conjugacy-classes>

#proof[
  Пусть $G in frak(M)$. Тогда согласно
  теореме~@th:locally-nilpotent-perfect-field-indecomposable-conjugacy группа
  $G$ сопряжена в $GL(n, Delta)$ с группой всех матриц $g$ вида
  $ g = diag[g_1, g_2, dots, g_v], $
  где $g_j in Gamma_(k_j)(F_j)$, $F_j$ — неприводимая локально нильпотентная
  подгруппа группы $GL(m_j, Delta)$, $m_j k_j = n_j$,
  $n_1 + n_2 + dots + n_v = n$. В силу
  леммы~@lem:locally-nilpotent-gamma-strict-inclusion $F_j$ — максимальная
  локально нильпотентная подгруппа в $GL(m_j, Delta)$. Согласно
  теореме~@th:locally-nilpotent-algebraically-closed-maximal-conjugacy $F_j$ с
  точностью до сопряженности в $GL(m_j, Delta)$ определяется числом $m_j$. Таким
  образом, группа $G$ с точностью до сопряженности в $GL(n, Delta)$ задается
  представлением числа $n$ в виде
  $ n = k_1 m_1 + k_2 m_2 + dots + k_v m_v, $
  <eq:locally-nilpotent-degree-partitions>
  #source(345, printed: 342)
  где $k_j > 0$, $m_j > 0$#footnote[
    Можно добавить еще, что, в силу
    теоремы~@th:locally-nilpotent-irreducible-existence,
    $char Delta in.not Pi(m_j)$.
  ]. Следовательно, искомое число классов не превышает числа представлений $n$ в
  виде @eq:locally-nilpotent-degree-partitions.
]

В заключение приведем одну теорему без доказательства.

#theorem[
  Пусть группа $G$ допускает точное линейное представление над некоторым полем.
  Тогда следующие четыре утверждения эквивалентны:

  + $G$ — локально нильпотентная группа;
  + $G$ удовлетворяет нормализаторному условию;
  + $G$ — нильгруппа;
  + $G$ является $Z A$-группой.
] <th:locally-nilpotent-linear-group-equivalent-conditions>

Доказательство см. в статьях Гаращук~[@bib:Garashchuk1960a], Гаращук и
Супруненко~[@bib:Garashchuk1960b].
