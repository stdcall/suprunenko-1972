#import "main-defs.typ": *
#import "statements.typ": *

== Некоторые условия полной приводимости линейной группы над полем
<sec:complete-reducibility>

=== Полупростые матрицы и $d$-матрицы. $d$-группы
<ss:complete-reducibility-semisimple-matrices>

Пусть $Delta$ — произвольное поле, $V$ — линейное пространство размерности $n$
над $Delta$, а $a in End V$. Очевидно, _эндоморфизм $a$ тогда и только тогда
неприводим_ (т.~е. в $V$ нет нетривиальных инвариантных относительно $a$
подпространств), _когда его характеристический полином неприводим в
$Delta[x]$_. Хорошо также известно, что _эндоморфизм $a$ тогда и только тогда
вполне приводим_ (т.~е. $V$ — прямая сумма неприводимых инвариантных
относительно $a$ подпространств), _когда минимальный полином $m(x)$ эндоморфизма
$a$ не имеет в кольце $Delta[x]$ кратных множителей_. Вполне приводимые
эндоморфизмы из $End V$ называют также полупростыми эндоморфизмами. Матрицы
полупростых эндоморфизмов будем называть полупростыми матрицами. Иными словами,
матрица $a$ из $Delta_n$ называется _полупростой_ над $Delta$, если в
$GL(n, Delta)$ есть такая матрица $t$, что
#idx("Матрица", "полупростая")
$ t^(-1) a t = diag[a_1, dots, a_k], $
где $a_j$ — матрица с неприводимым в $Delta[x]$ характеристическим полиномом,
$j = 1, dots, k$.

#source(175, printed: 172)
Введем еще одно определение. Матрица $a in Delta_n$ называется _$d$-матрицей_,
если существует такое расширение $Sigma$ поля $Delta$ и такая матрица
$t in GL(n, Sigma)$, что
#idx("Матрица", "d-матрица")
$
  t^(-1) a t = diag[lambda_1, dots, lambda_n], quad lambda_j in Sigma;
  quad j = 1, dots, n.
$
Ясно, что в качестве $Sigma$ здесь можно взять поле разложения
характеристического полинома матрицы $a$.

Из определения $d$-матрицы и свойств минимальных полиномов матриц вытекает, что
_матрица $a$ из $Delta_n$ тогда и только тогда является $d$-матрицей, когда ее
минимальный полином $m(x)$ взаимно прост с производной $m'(x)$_. Следовательно,
_всякая $d$-матрица полупроста_. Для совершенных полей $Delta$ класс $d$-матриц
совпадает с классом полупростых матриц. В случае же несовершенного поля $Delta$
класс полупростых матриц над $Delta$ шире класса $d$-матриц над $Delta$.

Подгруппа $G$ группы $GL(n, Delta)$ называется _$d$-группой_, если каждый
элемент из $G$ является $d$-матрицей.
#idx("Группа", "d-группа")

#lemma[
  Пусть $A$ — множество попарно перестановочных $d$-матриц из $Delta_n$. Тогда
  существуют такое конечное расширение $Sigma$ поля $Delta$ и такая матрица
  $t in GL(n, Sigma)$, что все матрицы множества $t^(-1) A t$ диагональны.
] <lem:complete-reducibility-simultaneous-diagonalization>

#proof[
  Очевидно, достаточно рассмотреть лишь случай конечного $A$, ибо в $A$ есть
  конечная максимальная система линейно независимых матриц. Пусть $A$ конечно, а
  $Sigma$ — поле разложения полинома $f(x) in Delta[x]$, где $f(x)$ —
  произведение характеристических полиномов матриц $A$. Доказывать будем
  индукцией по степени $n$. Для $n = 1$ лемма очевидна. Пусть $n > 1$, и пусть
  для матриц степени, меньшей $n$, лемма доказана. Если все матрицы $a$ из $A$
  скалярны, то лемма тоже очевидна. Пусть в $A$ есть нескалярная матрица $a$.
  Так как $a$ является $d$-матрицей, то в $GL(n, Sigma)$ есть такая матрица $u$,
  что
  $ u^(-1) a u = diag[lambda_1 E_(n_1), dots, lambda_k E_(n_k)], quad k > 1, $
  $ lambda_i != lambda_j quad "при" i != j. $
  Следовательно, матрицы $b$ множества $u^(-1) A u$ имеют вид
  $ b = diag[b_1, dots, b_k], quad b_j in Sigma_(n_j), quad j = 1, dots, k. $
  #source(176, printed: 173)
  Очевидно, $b_j$ является $d$-матрицей, причем $b_j$ пробегает некоторое
  множество $B_j$ попарно перестановочных матриц из $Sigma_(n_j)$, когда $b$
  пробегает $B = u^(-1) A u$. Так как $n_j < n$, то, по индуктивному
  предположению, в $GL(n_j, Sigma)$ есть такая матрица $t_j$, что все матрицы
  $t_j^(-1) B_j t_j$ диагональны. Следовательно, все матрицы множества
  $t^(-1) A t$, где
  $ t = u dot diag[t_1, dots, t_k], $
  диагональны.
]

#lemma[
  Множество $A$ попарно перестановочных $d$-матриц из $Delta_n$ вполне
  приводимо.
] <lem:complete-reducibility-commuting-diagonalizable>

#proof[
  Пусть $Sigma$ — поле, существование которого утверждается в
  лемме~@lem:complete-reducibility-simultaneous-diagonalization, $A_1$ —
  подалгебра алгебры $Delta_n$, порождаемая $E_n$ и $A$, а $A_2$ — подалгебра
  алгебры $Sigma_n$, порождаемая $E_n$ и $A$. В силу
  леммы~@lem:complete-reducibility-simultaneous-diagonalization в $A_2$ нет
  ненулевых нильпотентных элементов. Следовательно, их нет и в $A_1 subset A_2$,
  т.~е. $A_1$ полупроста и $A$ вполне приводимо.
]

Как вытекает из леммы~@lem:complete-reducibility-simultaneous-diagonalization,
для любых перестановочных $d$-матриц $a, b in Delta_n$ и любых
$lambda, mu in Delta$ матрицы $a b$ и $lambda a + mu b$ — тоже $d$-матрицы. Ниже
приводится простой пример, показывающий, что ни это замечание, ни
лемма~@lem:complete-reducibility-commuting-diagonalizable не переносятся на
полупростые матрицы. Пусть $p$ — простое число, $x^p - delta$ — неприводимый
полином из $Delta[x]$, где $Delta$ — поле характеристики $p$. Рассмотрим
множество $A$, состоящее из двух матриц $a$ и $b$ степени $n = 2 p$:
$ a = mat(delim: "[", c, c; 0, c), quad b = mat(delim: "[", c, 0; 0, c), $
где $c$ — матрица из $Delta_p$, характеристический полином которой совпадает с
$x^p - delta$. Очевидно, $a b = b a$. Далее,
$ a^p = (b + mat(delim: "[", 0, c; 0, 0))^p = b^p = delta E_n. $
Следовательно, $x^p - delta$ — минимальный полином матрицы $a$, т.~е. $a$ и $b$
— полупростые матрицы. Очевидно, что $A$ — приводимое множество матриц. $A$
неразложимо. Действительно, если бы $A$ было разложимым, то $A$ было бы и вполне
приводимым. Однако группа $G$, #source(177, printed: 174) порождаемая матрицами
$a$ и $b$, содержит нормальный делитель $(u)$,
$ u = mat(delim: "[", E_p, E_p; 0, E_p), $
и по теореме Клиффорда не может быть вполне приводимой. Итак, $A$ — неразложимое
приводимое множество перестановочных полупростых матриц. Матрицы $a b^(-1)$,
$a - b$ не полупросты, хотя $a$, $b$, $b^(-1)$ полупросты.

#lemma[
  Пусть $G$ — группа полупростых матриц из $GL(n, Delta)$,
  $gamma_1, dots, gamma_k$ — неприводимые части группы $G$. Если все группы
  $Im gamma_j$, $j = 1, dots, k$, абелевы, то группа $G$ тоже абелева.
] <lem:complete-reducibility-abelian-parts>

#proof[
  Если все $Im gamma_j$ абелевы, то все матрицы коммутанта $G'$ группы $G$
  унипотентны. Так как каждая матрица из $G$ полупроста, то $G' = (E)$.
]

#lemma[
  Периодическая группа $G$ матриц над полем $Delta$ тогда и только тогда
  является $d$-группой, когда $char Delta in.not Pi(G)$.
] <lem:complete-reducibility-periodic-characteristic>

#proof[
  Пусть $G$ есть $d$-группа, $g in G$, $k$ — порядок элемента $g$. Тогда для
  любого простого делителя $q$ числа $k$ и некоторого расширения $Sigma$ поля
  $Delta$ в группе $Sigma^*$ есть элемент порядка $q$. Следовательно,
  $char Delta in.not Pi(G)$. Обратно. Пусть $char Delta in.not Pi(G)$. Тогда для
  любого $g$ из $G$ $char Delta$ не делит порядок $k$ элемента $g$. Минимальный
  полином матрицы $g$ делит полином $psi(x) = x^k - 1$, $(psi(x), psi'(x)) = 1$.
  Следовательно, $g$ является $d$-матрицей, а $G$ является $d$-группой.
]

#corollary(of: [@lem:complete-reducibility-periodic-characteristic])[
  Конечная группа матриц над полем $Delta$ тогда и только тогда является
  $d$-группой, когда $char Delta$ не делит ее порядок.
] <cor:complete-reducibility-finite-diagonalizable>

#lemma[
  Пусть группа $G$ матриц над полем $Delta$ имеет такой нормальный делитель $H$,
  что $H$ является $d$-группой, $G slash H$ — периодическая группа, а
  $char Delta in.not Pi(G slash H)$. Тогда $G$ является $d$-группой.
] <lem:complete-reducibility-diagonalizable-extension>

#proof[
  Для $g in G$ существует такое целое $k > 0$, что $g^k = h in H$,
  $char Delta in.not Pi(k)$. Так как $H$ есть $d$-группа, то минимальный полином
  $m(x)$ матрицы $h$ взаимно прост с $m'(x)$. Очевидно, что $m(x^k)$ —
  аннулирующий матрицу $g$ полином.

  Так как
  $ (m(x^k), k m'(x^k) x^(k-1)) = 1, $
  #source(178, printed: 175)
  то полином $m(x^k)$ не имеет кратных корней ни в каком расширении поля
  $Delta$. Следовательно, $g$ является $d$-матрицей.
]

=== Об условиях полной приводимости <ss:complete-reducibility-conditions>

#theorem(title: [Дж.~Диксон @bib:Dixon1964])[
  Пусть $G$ — подгруппа группы $GL(n, Delta)$, а $H$ — вполне приводимая
  подгруппа группы $G$ конечного индекса $j$, причем $char Delta = 0$ или
  $(char Delta, j) = 1$. Тогда группа $G$ вполне приводима.
] <th:complete-reducibility-finite-index>

#proof[
  Пусть $G$ действует в пространстве $Delta^n$, а $Q != (0)$ — подпространство
  пространства $Delta^n$, инвариантное относительно $G$. Покажем, что $Q$
  обладает инвариантным относительно $G$ дополнением. Тем самым будет доказана
  теорема. Так как $H$ — вполне приводимая подгруппа группы $G$, то
  $Delta^n = Q + L$, где $L$ — инвариантное относительно $H$ подпространство
  $Delta^n$. Введем эндоморфизм $pi$ пространства $Delta^n$, положив,
  $ pi | Q = 0, quad pi | L = e, $
  где $e$ — единица $Hom(L, L)$. Пусть $B$ — полная система представителей левых
  смежных классов группы $G$ по подгруппе $H$. Построим эндоморфизм $sigma_B$
  пространства $Delta^n$, положив
  $
    sigma_B = 1/j sum_(x in B) x pi x^(-1).
  $ <eq:complete-reducibility-average-projection>
  Так как $pi h = h pi$ для $h in H$, то $(x h) pi (x h)^(-1) = x pi x^(-1)$;
  следовательно, $sigma_B$ не зависит от выбора системы $B$. Подпространство
  $P = Im sigma_B = sigma_B Delta^n$ не зависит от выбора системы $B$.
  Действительно,
  $ x pi x^(-1) Delta^n = x pi Delta^n = x L. $
  Следовательно, если $y = x h$, $h in H$, то
  $ y pi y^(-1) Delta^n = y pi Delta^n = y L = x h L = x L. $

  Легко видеть, что для $g in G$ множество $g B$ также является полной системой
  представителей левых смежных классов группы $G$ по подгруппе $H$ и справедливо
  равенство
  $ g sigma_B = 1/j (sum_(x in B) (g x) pi (g x)^(-1))g = sigma_(g B) g. $
  <eq:complete-reducibility-average-equivariance>

  #source(179, printed: 176)
  Подпространство $P$ инвариантно относительно $G$. Действительно, из
  @eq:complete-reducibility-average-equivariance получаем
  $
    g P = g sigma_B Delta^n = sigma_(g B) g Delta^n = sigma_(g B) Delta^n
    = sigma_B Delta^n = P.
  $
  Эндоморфизм $sigma_B$ обладает следующими двумя свойствами:
  $ Ker sigma_B = Q, quad P inter Q = Im sigma_B inter Ker sigma_B = (0). $
  <eq:complete-reducibility-projection-properties>
  Действительно, для $q in Q$ $x pi x^(-1) q = 0$. Следовательно,
  $ Q subset Ker sigma_B. $ <eq:complete-reducibility-kernel-containment>
  Пусть теперь $u = q + l$, $q in Q$, $l in L$. Тогда
  $ x^(-1)(q + l) = q_1 + l_1, quad q_1 in Q, quad l_1 in L. $
  Отсюда
  $ x(q_1 + l_1) = q'_1 + x(l_1) = q + l, quad q'_1 in Q. $
  Следовательно,
  $ x(l_1) = q_2 + l, quad q_2 in Q, $
  $ x pi x^(-1)(q + l) = x pi(q_1 + l_1) = x(l_1) = q_2 + l. $
  Отсюда
  $
    sigma_(B)(q + l) = q_3 + l, quad q_3 in Q.
  $ <eq:complete-reducibility-projection-modulo-subspace>
  Если $sigma_(B)(q + l) = 0$, то, в силу
  @eq:complete-reducibility-projection-modulo-subspace, $l = 0$. Отсюда и из
  @eq:complete-reducibility-kernel-containment получаем
  $ Ker sigma_B = Q. $
  Если $sigma_(B)(q + l) in Q$, то, в силу
  @eq:complete-reducibility-projection-modulo-subspace, $l = 0$. Следовательно,
  $P inter Q = (0)$, т.~е. @eq:complete-reducibility-projection-properties
  доказано. Из @eq:complete-reducibility-projection-properties получаем
  $Delta^n = Q + P$, где $P$ — инвариантное относительно $G$ подпространство.
]

#corollary[
  Если порядок конечной группы матриц над полем $Delta$ не делится на
  $char Delta$, то группа вполне приводима.
] <cor:complete-reducibility-finite-order>

#corollary[
  Конечная $d$-группа матриц $G$ над произвольным полем $Delta$ вполне
  приводима.
] <cor:complete-reducibility-finite-diagonalizable-reducibility>

#proof[
  В силу леммы~@lem:complete-reducibility-periodic-characteristic $char Delta$
  не делит порядок группы $G$. Отсюда и из
  следствия~@cor:complete-reducibility-finite-order вытекает
  следствие~@cor:complete-reducibility-finite-diagonalizable-reducibility.
]

#theorem(title: [Платонов @bib:Platonov1964])[
  Пусть $Delta$ — произвольное поле, $G$ — подгруппа в $GL(n, Delta)$,
  обладающая таким вполне приводимым нормальным делителем $H$, #source(
    180,
    printed: 177,
  ) что $G slash H$ — локально конечная группа и
  $char Delta in.not Pi(G slash H)$. Тогда группа $G$ вполне приводима.
] <th:complete-reducibility-locally-finite-quotient>

#proof[
  Пусть $g_1, dots, g_r$ — максимальная линейно независимая система матриц из
  $G$, $G_1$ — группа, порожденная $g_1, dots, g_r$, $H$. Из локальной
  конечности группы $G slash H$ следует конечность группы $G_1 slash H$.
  $char Delta$ не делит индекс $G_1: H$, следовательно по
  теореме~@th:complete-reducibility-finite-index, группа $G_1$ вполне приводима.
  Так как линейные оболочки групп $G_1$ и $G$ совпадают, то $G$ тоже вполне
  приводима.
]

#lemma[
  Пусть $Delta$ — поле простой характеристики $p$, а $b$ — такая $d$-матрица из
  $Delta_n$, что матрица $b^p$ диагональна. Тогда $b$ тоже диагональна.
] <lem:complete-reducibility-diagonal-power>

#proof[
  Положим
  $
    a = b^p = diag[lambda_1 E_(n_1), dots, lambda_k E_(n_k)], \
    lambda_j in Delta, quad lambda_i != lambda_j quad "при" i != j.
  $
  Так как $a b = b a$, то
  $ b = diag[b_1, dots, b_k], quad b_j in Delta_(n_j); quad j = 1, dots, k. $
  Докажем, что все $b_j$ скалярны. Для $b_j$ можно написать
  $ b_j^p = lambda_j E_(n_j). $ <eq:complete-reducibility-scalar-power>
  Очевидно, что $b_j$ есть $d$-матрица. Следовательно, существует такое
  расширение $Sigma_j$ поля $Delta$, что в $GL(n_j, Sigma_j)$ найдется матрица
  $t_j$, для которой
  $ t_j b_j t_j^(-1) = diag[rho_1, dots, rho_(n_j)]. $
  Из @eq:complete-reducibility-scalar-power находим
  $
    b_j^p = t_j b_j^p t_j^(-1) = diag[rho_1^p, dots, rho_(n_j)^p]
    = lambda_j E_(n_j),
  $
  где $rho_1^p = dots = rho_(n_j)^p = lambda_j$. Так как $p = char Delta$, то
  $rho_1 = dots = rho_(n_j) = rho$,
  $ t_j b_j t_j^(-1) = rho E_(n_j), quad b_j = rho E_(n_j), quad rho in Delta. $
  Следовательно, все $b_j$ скалярны, а матрица $b$ диагональна.
]

#theorem[
  Пусть $Delta$ — произвольное поле, а $G$ есть $d$-подгруппа группы
  $GL(n, Delta)$, обладающая таким абелевым нормальным делителем $F$, что
  фактор-группа $G slash F$ локально конечна. Тогда $G$ вполне приводима.
] <th:complete-reducibility-abelian-normal-subgroup>

#source(181, printed: 178)
#proof[
  Если $char Delta = 0$, то теорема следует из
  теоремы~@th:complete-reducibility-locally-finite-quotient. Пусть
  $char Delta = p$, где $p$ — простое число. Достаточно рассматривать случай,
  когда группа $G slash F$ конечна. Пусть $G slash F$ конечна. Согласно
  лемме~@lem:complete-reducibility-simultaneous-diagonalization существует такое
  расширение $Sigma$ поля $Delta$ и такая матрица $t in GL(n, Sigma)$, что
  группа $t F t^(-1)$ состоит из диагональных матриц. Положим
  $ F_1 = t F t^(-1), quad G_1 = t G t^(-1). $
  Очевидно, что $G_1$ и $F_1$ — подгруппы в $GL(n, Sigma)$. Рассмотрим еще
  группу $F_2$ всех диагональных матриц из $GL(n, Sigma)$, содержащихся в группе
  $G_1$. Очевидно,
  $ G_1 supset F_2 supset F_1. $
  По условию $G_1 slash F_1$ — конечная группа. Пусть теперь $c F_1$ — элемент
  порядка $p^alpha$ фактор-группы $G_1 slash F_1$. Тогда $c in F_2$.
  Действительно, рассмотрим элементы
  $ c, quad c^p, dots, c^(p^(alpha-1)), quad c^(p^alpha). $
  В силу выбора $c$ $c^(p^alpha) in F_1$. Согласно
  лемме~@lem:complete-reducibility-diagonal-power $c^(p^(alpha-1))$ —
  диагональная матрица, следовательно, $c^(p^(alpha-1)) in F_2$. Применяя
  несколько раз лемму~@lem:complete-reducibility-diagonal-power, получим,
  $c in F_2$, т.~е.
  $ c F_1 in F_2 slash F_1. $
  Таким образом, $F_2 slash F_1$ содержит $p$-подгруппу Силова группы
  $G_1 slash F_1$. Отсюда вытекает, что индекс $G_1: F_2$ не делится на $p$.
  $F_2$ — вполне приводимая подгруппа $GL(n, Sigma)$. Так как
  $ t^(-1) F_2 (t) subset G subset GL(n, Delta), $
  то $t^(-1) F_2 t$ — вполне приводимая подгруппа в $G$, индекс которой взаимно
  прост с $char Delta$. По теореме~@th:complete-reducibility-finite-index группа
  $G$ вполне приводима.
]

Отметим без доказательства еще одно условие полной приводимости:

#theorem(title: [Супруненко @bib:Suprunenko1963a])[
  Пусть $Delta$ — совершенное поле, а $G$ — подгруппа группы $GL(n, Delta)$,
  имеющая вполне приводимый нормальный делитель $N$. Если фактор-группа
  $G slash N$ периодическая и $char Delta in.not Pi(G slash N)$, то группа $G$
  вполне приводима.
] <th:complete-reducibility-perfect-field>

Известны примеры приводимых, но неразложимых $d$-групп (см. Платонов, Залесский
@bib:Platonov1966d, Мерзляков @bib:Merzlyakov1966).
