#import "main-defs.typ": *
#import "statements.typ": *

== Матричное представление эндоморфизма <sec:matrix-representation>

=== Матрица эндоморфизма <ss:matrix-endomorphism>

Пусть $M$ — правый свободный $Delta$-модуль, обладающий конечным базисом
$ u_1, dots.c, u_n. $ <eq:matrix-module-basis>
#source(69, printed: 66)
Если $sigma$ — эндоморфизм модуля $M$, то
$
  sigma(u_nu) = sum_(mu=1)^n u_mu alpha_(mu nu), quad
  alpha_(mu nu) in Delta, quad nu = 1, dots.c, n.
$ <eq:matrix-endomorphism-coordinates>
Положим $a = norm(alpha_(mu nu))$. Матрицу $a$ назовем _матрицей эндоморфизма_
$sigma$ в базисе @eq:matrix-module-basis.
#idx("Матрица", "эндоморфизма")
Обозначим символом $Delta_n$ множество всех $n times n$-матриц над кольцом
$Delta$ и введем отображение
$ phi: End M arrow Delta_n, quad sigma arrow.r.bar a. $
<eq:matrix-endomorphism-map>
В силу леммы~@lem:endomorphism-basis-extension $phi$ — биекция.

#theorem[
  Отображение $phi$ — изоморфизм колец $End M$ и $Delta_n$.
] <th:matrix-endomorphism-ring-isomorphism>
#proof[
  Пусть $sigma, tau in End M$,
  $
    phi(sigma) = a = norm(alpha_(mu nu)), quad
    phi(tau) = b = norm(beta_(mu nu)).
  $
  Из @eq:matrix-endomorphism-map следует, что
  $ phi(sigma + tau) = a + b = phi(sigma) + phi(tau). $
  Для $sigma tau$ можно написать
  $
    sigma tau(u_nu) = sigma(sum_(mu=1)^n u_mu beta_(mu nu)) = \
    = sum_(mu=1)^n sigma(u_mu) beta_(mu nu) =
    sum_(mu=1)^n (sum_(k=1)^n u_k alpha_(k mu)) beta_(mu nu) = \
    = sum_(k=1)^n u_k (sum_(mu=1)^n alpha_(k mu) beta_(mu nu)) =
    sum_(k=1)^n u_k gamma_(k nu),
  $
  где $norm(gamma_(k nu)) = a b$. Следовательно,
  $ phi(sigma tau) = phi(sigma) phi(tau). $
]
Мультипликативную группу кольца $Delta_n$ обозначим $GL(n, Delta)$. Так как
мультипликативные группы изоморфных колец изоморфны, то из
теоремы~@th:matrix-endomorphism-ring-isomorphism вытекает #corollary[
  $GL(M) tilde.equiv GL(n, Delta)$.
] <cor:matrix-general-linear-isomorphism>
Группу $GL(n, Delta)$ будем называть _полной линейной группой степени $n$ над
кольцом $Delta$_. В дальнейшем изложении мы не будем делать большого различия
между группами $GL(M)$ и $GL(n, Delta)$.
#idx("Группа", "линейная", "полная GL(n, Δ)")

#lemma(part: "а")[
  Матрица из $Delta_n$ тогда и только тогда обратима в $Delta_n$, когда ее
  столбцы составляют некоторый базис правого свободного модуля $Delta^n$.
] <lem:matrix-invertible-columns>
#source(70, printed: 67)
#proof[
  Пусть $a = phi(sigma)$ (см. @eq:matrix-endomorphism-map). Матрица $a$ обратима
  в $Delta_n$ тогда и только тогда, когда $sigma$ — автоморфизм, т. е. когда
  $ sigma(u_1), dots.c, sigma(u_n) $ <eq:matrix-image-basis>
  — базис модуля $M$. Если
  $ a_1, dots.c, a_n $ <eq:matrix-columns>
  — столбцы матрицы $a$, то, в силу @eq:matrix-endomorphism-coordinates,
  равенства
  $
    sigma(u_1) gamma_1 + dots.c + sigma(u_n) gamma_n = \
    = u_1 lambda_1 + u_2 lambda_2 + dots.c + u_n lambda_n,
    quad gamma_k, lambda_k in Delta
  $
  и
  $
    a_1 gamma_1 + dots.c + a_n gamma_n =
    mat(delim: "[", lambda_1; dots.v; lambda_n)
  $
  равносильны. Поэтому @eq:matrix-image-basis — базис модуля $M$ тогда и только
  тогда, когда @eq:matrix-columns — базис модуля $Delta^n$.
]
С помощью аналогичных рассуждений, проведенных для левых модулей, доказывается
#lemma(part: "б", continuation: true)[
  Матрица $a$ из $Delta_n$ тогда и только тогда обратима в $Delta_n$, когда ее
  строки составляют базис левого $Delta$-модуля $Delta_L^n$.
] <lem:matrix-invertible-rows>
#theorem[
  Если $a$ — матрица эндоморфизма $sigma$ в базисе @eq:matrix-module-basis, а
  $b$ — матрица автоморфизма $tau$ в том же базисе, то $b^(-1) a b$ — матрица
  эндоморфизма $sigma$ в базисе
  $ tau(u_1), dots.c, tau(u_n). $ <eq:matrix-changed-basis>
] <th:matrix-change-of-basis>
#idx("Матрицы эндоморфизма в разных базисах")
#proof[
  Положим $sigma_1 = tau^(-1) sigma tau$. Согласно
  теореме~@th:matrix-endomorphism-ring-isomorphism $b^(-1) a b$ — матрица
  эндоморфизма $sigma_1$ в базисе @eq:matrix-module-basis. С другой стороны,
  матрица эндоморфизма $sigma$ в базисе @eq:matrix-changed-basis совпадает с
  матрицей эндоморфизма $sigma_1$ в базисе @eq:matrix-module-basis.
  Действительно, $sigma = tau sigma_1 tau^(-1)$, и если
  $ sigma_1(u_nu) = sum_(mu=1)^n u_mu lambda_(mu nu), $
  то
  $
    tau sigma_1 tau^(-1)(tau(u_nu)) = tau sigma_1(u_nu) = \
    = tau(sum_(mu=1)^n u_mu lambda_(mu nu)) =
    sum_(mu=1)^n tau(u_mu) lambda_(mu nu).
  $
  Отсюда и вытекает теорема.
]

#source(71, printed: 68)
=== Теорема Бернсайда <ss:matrix-burnside-theorem>

#theorem(title: [Бернсайд [@bib:Burnside1908]])[
  Пусть $Delta$ — область главных идеалов, $Sigma$ — поле отношений кольца
  $Delta$, а $G$ — подгруппа группы $GL(n, Sigma)$, обладающая следующим
  свойством: в кольце $Delta$ найдется такой отличный от нуля элемент $delta$,
  что для каждого $g in G$ $g delta in Delta_n$. Тогда в группе $GL(n, Sigma)$
  есть такая матрица $t$, что
  $ t^(-1) G t subset GL(n, Delta). $
] <th:matrix-burnside-integral-conjugacy>
#proof[
  Отметим в пространстве $Sigma^n$ какой-нибудь базис
  $ u_1, dots.c, u_n $ <eq:matrix-field-basis>
  и не будем отличать матрицы $g in G$ от автоморфизмов пространства $Sigma^n$,
  определяемых ими в базисе @eq:matrix-field-basis. Для $g in G$
  $
    g(u_j) = sum_(i=1)^n u_i gamma_(i j), quad gamma_(i j) in Sigma,
    quad gamma_(i j) delta in Delta, quad j = 1, dots.c, n.
  $ <eq:matrix-group-coordinate-denominators>
  Введем правый свободный $Delta$-модуль $M$ с базисом @eq:matrix-field-basis.
  Пространство $Sigma^n$ также можно рассматривать как $Delta$-модуль. С помощью
  формул @eq:matrix-group-coordinate-denominators каждый элемент $g$ группы $G$
  определяет гомоморфизм $Delta$-модулей:
  $ g: M arrow Sigma^n. $ <eq:matrix-group-module-homomorphism>
  Пусть теперь $N$ — подмножество всех таких $v in M$, что для любого $g in G$
  $g(v) in M$. Очевидно, что $N$ есть подмодуль модуля $M$. В $Delta$-модуле $N$
  есть $n$ линейно независимых элементов
  $ u_1 delta, dots.c, u_n delta. $
  Так как $Delta$ — область главных идеалов, то $N$ — свободный $Delta$-модуль
  размерности $n$. Наконец, подмодуль $N$ инвариантен относительно группы $G$,
  ибо для $v in N$, $h, g in G$ имеем
  $ g(v) in M, quad h g(v) in M, $
  т. е.
  $ g(v) in N. $
  #source(72, printed: 69)
  Если
  $ v_1, dots.c, v_n $ <eq:matrix-invariant-lattice-basis>
  — $Delta$-базис модуля $N$, то элементы @eq:matrix-invariant-lattice-basis
  линейно независимы над $Sigma$. В самом деле, всякий элемент $sigma in Sigma$
  имеет вид $delta nu^(-1)$, где $delta, nu in Delta$. Если
  $ v_1 delta_1 nu_1^(-1) + dots.c + v_n delta_n nu_n^(-1) = 0 $
  <eq:matrix-lattice-field-relation>
  и $delta_n != 0$, то, умножая @eq:matrix-lattice-field-relation на
  $nu_1 nu_2 dots.c nu_n$, получим
  $ v_1 x_1 + dots.c + v_n x_n = 0, quad x_i in Delta, quad x_n != 0. $
  <eq:matrix-lattice-integral-relation>
  Последнее невозможно. Итак, @eq:matrix-invariant-lattice-basis — базис
  пространства $Sigma^n$. Так как
  $
    g(v_j) = sum_(i=1)^n v_i alpha_(i j), quad
    alpha_(i j) in Delta, quad j = 1, dots.c, n,
  $
  то теорема вытекает теперь из теоремы~@th:matrix-change-of-basis.
]
#corollary[
  Если $Delta$ — область главных идеалов, $Sigma$ — поле отношений кольца
  $Delta$, а $G$ — конечная подгруппа группы $GL(n, Sigma)$, то в $GL(n, Sigma)$
  есть такая матрица $t$, что $t^(-1) G t subset GL(n, Delta)$.
] <cor:matrix-finite-integral-conjugacy>

=== Элементарные матрицы $t_(i j)(lambda)$. Специальная линейная группа
<ss:matrix-elementary-special-linear>

Пусть правый свободный $Delta$-модуль $M$ обладает базисом
$ u_1, dots.c, u_n, quad n > 1. $ <eq:matrix-elementary-basis>
Рассмотрим трансвекцию
$ tau = tau_(i j)(lambda), quad i != j, $
задаваемую равенствами
$
  tau(u_alpha) = u_alpha, quad alpha != j, \
  tau(u_j) = u_j + u_i lambda, quad lambda in Delta.
$
Очевидно, матрицей трансвекции $tau$ в базисе @eq:matrix-elementary-basis служит
$ t_(i j)(lambda) = E + e_(i j) lambda, $ <eq:matrix-elementary-definition>
где $E$ — единичная матрица, а $e_(i j) = norm(alpha_(mu nu))$,
$alpha_(i j) = 1$, $alpha_(mu nu) = 0$, если $mu != i$ или $nu != j$. Матрицы
@eq:matrix-elementary-definition будем называть _элементарными_.
#idx("Матрица", "элементарная tᵢⱼ(λ)")
В частности, $E = t_(i j)(0)$. Подгруппа $SL(n, Delta)$ группы $GL(n, Delta)$,
порожденная всеми элементарными матрицами $t_(i j)(lambda)$, называется
#source(73, printed: 70)
_специальной линейной группой_. Можно трактовать специальную линейную группу и
как подгруппу $SL(M)$ в $GL(M)$, порожденную всеми трансвекциями
$tau_(i j)(lambda)$.
#idx("Группа", "линейная", "специальная SL(n, Δ)")
Если $P_j$ — подмодуль модуля $M$ с базисом
$ u_1, dots.c, u_(j-1), u_(j+1), dots.c, u_n $
(см. @eq:matrix-elementary-basis), то
$ M = P_j + u_j Delta $
и для $p_j in P_j$
$ p_j = sum_(i != j) u_i lambda_i, quad lambda_i in Delta. $
Следовательно, для любой трансвекции $tau_(p_j)$ из $K(P_j)$
$ tau_(p_j) = product_(i != j) tau_(i j)(lambda_i). $
Отсюда и из следствия~@cor:transvection-two-hyperplane-centralizer вытекает
#lemma[
  Централизатор множества всех трансвекций вида $tau_(i j)(lambda)$ в группе
  $GL(M)$ совпадает с группой $H(M)$.
] <lem:matrix-elementary-transvection-centralizer>
Из этой леммы следует #theorem[
  Если $n > 1$, то централизатор группы $SL(n, Delta)$ в группе $GL(n, Delta)$
  совпадает с $Z(Delta)^* E_n$, где $Z(Delta)$ — центр кольца $Delta$.
] <th:matrix-special-linear-centralizer>
#lemma(title: [Басс [@bib:Bass1964a]])[
  Если $n > 2$, а $i, j, k$ — три различных индекса, не превосходящих $n$, то
  $
    t_(i j)(lambda mu) = t_(i k)(lambda) t_(k j)(mu)
    t_(i k)^(-1)(lambda) t_(k j)^(-1)(mu).
  $
  В частности,
  $
    t_(i j)(lambda) = t_(i k)(lambda) t_(k j)(1)
    t_(i k)^(-1)(lambda) t_(k j)^(-1)(1).
  $
] <lem:matrix-elementary-commutator>
#proof(title: none)[
  Действительно, если $i != j$, то
  $
    t_(i j)(lambda) t_(i j)(mu) = t_(i j)(lambda + mu), quad
    t_(i j)^(-1)(lambda) = t_(i j)(-lambda).
  $
  Далее,
  $
    t_(i k)(lambda) t_(k j)(mu) = E + e_(i k) lambda +
    e_(k j) mu + e_(i j) lambda mu, \
    t_(i k)(-lambda) t_(k j)(-mu) = E - e_(i k) lambda -
    e_(k j) mu + e_(i j) lambda mu.
  $ <eq:matrix-elementary-products>
  Для доказательства леммы остается перемножить равенства
  @eq:matrix-elementary-products.
]

#source(74, printed: 71)
Из леммы~@lem:matrix-elementary-commutator вытекает, очевидно, #theorem[
  Если $n > 2$, то $SL(n, Delta)$ совпадает со своим коммутантом и содержится,
  следовательно, в коммутанте группы $GL(n, Delta)$.
] <th:matrix-special-linear-perfect>
Обратимся теперь к случаю $n = 2$. #lemma[
  Если в $Delta^*$ есть такой элемент $alpha$, что $alpha - 1 in Delta^*$, то
  любая элементарная матрица из $GL(2, Delta)$ является коммутатором в
  $GL(2, Delta)$.
] <lem:matrix-two-dimensional-commutators>
#proof[
  Если
  $
    a = mat(delim: "[", alpha, 0; 0, 1), quad
    b = mat(delim: "[", 1, mu; 0, 1), quad mu = (alpha - 1)^(-1) lambda,
  $
  то
  $ t_(1 2)(lambda) = a b a^(-1) b^(-1). $
  Пусть теперь
  $
    c = t_(2 1)(gamma), quad gamma = -lambda (alpha - 1)^(-1),
    quad d = a^(-1),
  $
  тогда
  $ t_(2 1)(lambda) = c d c^(-1) d^(-1). $
]
#corollary(of: [@lem:matrix-two-dimensional-commutators])[
  Если $Delta = T$ — тело, отличное от $GF(2)$, то любая элементарная матрица из
  группы $GL(2, T)$ является в этой группе коммутатором.
] <cor:matrix-field-elementary-commutators>
Напротив, если $T = GF(2)$, то отличная от единичной элементарная матрица из
$GL(2, T)$ не есть коммутатор. #corollary(
  of: [@lem:matrix-two-dimensional-commutators],
)[
  Если в $Delta^*$ есть такой элемент $alpha$, что $alpha - 1 in Delta^*$, то
  группа $SL(2, Delta)$ содержится в коммутанте группы $GL(2, Delta)$.
] <cor:matrix-two-dimensional-derived-containment>
#lemma[
  Если @eq:matrix-elementary-basis — базис модуля $M$, то для любой пары
  $alpha, beta$, $1 <= alpha <= n$, $1 <= beta <= n$, $alpha != beta$, в группе
  $SL(M)$ есть такой элемент $s_(alpha beta)$, что
  $
    s_(alpha beta)(u_alpha) = u_beta, quad
    s_(alpha beta)(u_beta) = -u_alpha, quad
    s_(alpha beta)(u_i) = u_i, quad i != alpha, beta.
  $
] <lem:matrix-signed-basis-swap>
#proof[
  Положим
  $
    s_(alpha beta) = tau_(beta alpha)(1) tau_(alpha beta)(-1)
    tau_(beta alpha)(1).
  $
  Очевидно, что такой элемент обладает требуемыми свойствами.
]
Заметим, что если $a in GL(n, Delta)$, то $s_(alpha beta)^(-1) a s_(alpha beta)$
получается из $a$ перестановкой ее $alpha$-й и $beta$-й строк с последующим
умножением $beta$-й строки на $-1$.
#source(75, printed: 72)
Пусть $t$ — подстановка, действующая на множестве ${u_1, dots.c, u_n}$ базисных
элементов модуля $M$. Подстановка $t$ однозначно продолжается до автоморфизма
$f$ модуля $M$. Можно вложить симметрическую группу $S_n$ в $GL(n, Delta)$, если
отождествить $t$ с матрицей автоморфизма $f$ в базисе
@eq:matrix-elementary-basis. В частности, цикл длины $3$
$(u_alpha, u_beta, u_gamma)$ можно представить в виде
$
  (u_alpha, u_beta, u_gamma) = s_(alpha beta)^3 s_(alpha gamma)
  in SL(n, Delta).
$
Поэтому из леммы~@lem:matrix-signed-basis-swap вытекает #corollary(
  of: [@lem:matrix-signed-basis-swap],
)[
  Всякая четная подстановка содержится в группе $SL(n, Delta)$. Если $t$ —
  нечетная подстановка, то $t = f_alpha s$, $f_(alpha)(u_alpha) = -u_alpha$,
  $f_(alpha)(u_i) = u_i$, $i != alpha$, $s in SL(n, Delta)$.
] <cor:matrix-permutation-special-linear-containment>

=== Формальные леммы <ss:matrix-formal-lemmas>

Пусть $Delta^n$ — правый свободный $Delta$-модуль столбцов. Если $x in Delta^n$,
$c in Delta_n$, то $c x in Delta^n$. Как легко проверить, отображение
$ h: Delta^n arrow Delta^n, quad x arrow.r.bar c x, $
является эндоморфизмом модуля $Delta^n$. Пусть $c = norm(gamma_(i j))$. Векторы
$
  b_1 = mat(delim: "[", 1; 0; dots.v; 0), quad
  b_2 = mat(delim: "[", 0; 1; dots.v; 0), quad dots.c, quad
  b_n = mat(delim: "[", 0; 0; dots.v; 1)
$ <eq:matrix-column-standard-basis>
составляют базис модуля $Delta^n$. Далее,
$
  h(b_nu) = c b_nu = mat(
    delim: "[", gamma_(1 nu); gamma_(2 nu);
    dots.v; gamma_(n nu)
  ) = \
  = b_1 gamma_(1 nu) + b_2 gamma_(2 nu) + dots.c + b_n gamma_(n nu),
  quad nu = 1, dots.c, n.
$
Следовательно, матрица эндоморфизма $h$ в базисе
@eq:matrix-column-standard-basis совпадает с $c$. Обратно, любой эндоморфизм $h$
модуля $Delta^n$ сводится к умножению столбцов на матрицу $h$ в базисе
@eq:matrix-column-standard-basis. Это дает возможность не различать эндоморфизм
и его матрицу в базисе @eq:matrix-column-standard-basis.
#source(76, printed: 73)
#lemma(title: [Басс [@bib:Bass1964a]])[
  При $n > 1$ аддитивная группа, порождаемая $SL(n, Delta)$, совпадает с
  аддитивной группой полного матричного кольца $Delta_n$.
] <lem:matrix-special-linear-additive-span>
#proof[
  Пусть $D$ — аддитивная группа, порождаемая $SL(n, Delta)$. Для $i != j$ и
  произвольного $lambda in Delta$ $e_(i j) lambda = t_(i j)(lambda)
  - E_n in D$. Далее,
  $
    e_(i i) lambda = t_(i j)(lambda) t_(j i)(1)
    - t_(i j)(lambda) - e_(j i) in D.
  $
]
Если $Phi$ — подгруппа аддитивной группы кольца $Delta$, то символом $Phi^n$
будем обозначать подгруппу аддитивной группы модуля $Delta^n$, состоящую из всех
столбцов
$ mat(delim: "[", phi_1; dots.v; phi_n), quad phi_nu in Phi. $
#lemma(title: [Басс [@bib:Bass1964a]])[
  Пусть $n > 1$. Подгруппа $L$ аддитивной группы модуля $Delta^n$ тогда и только
  тогда инвариантна относительно $SL(n, Delta)$, когда $L = Phi^n$, где $Phi$ —
  некоторый левый идеал кольца $Delta$.
] <lem:matrix-invariant-additive-subgroups>
#proof[
  В силу предыдущего утверждения в формулировке леммы можно $SL(n, Delta)$
  заменить кольцом $Delta_n$. Пусть $L$ — инвариантная относительно $Delta_n$
  подгруппа аддитивной группы модуля $Delta^n$. Рассмотрим отображение
  $
    pi_nu: L arrow Delta, quad
    x = mat(delim: "[", x_1; dots.v; x_n) arrow.r.bar x_nu.
  $
  Положим $Im(pi_nu) = Phi_nu$. Ясно, что $Phi_nu$ — подгруппа аддитивной группы
  кольца $Delta$. $Phi_nu$ — левый идеал в $Delta$. Действительно, пусть
  $a_nu in Phi_nu$. Тогда в $L$ есть столбец
  $ a = mat(delim: "[", a_1; dots.v; a_nu; dots.v; a_n). $
  #source(77, printed: 74)
  Для $lambda in Delta$, $(e_(nu nu) lambda) a in L$. Но
  $(e_(nu nu) lambda) a = b_nu (lambda a_nu)$. Следовательно,
  $lambda a_nu in Phi_nu$, $Phi_nu$ — левый идеал. Пусть снова
  $
    a_nu in Phi_nu, quad
    a = mat(delim: "[", a_1; dots.v; a_nu; dots.v; a_n) in L.
  $
  Тогда для любого $i = 1, dots.c, n$
  $ e_(i nu) a in L, quad e_(i nu) a = b_i a_nu. $
  Следовательно, $a_nu in Phi_i$. Таким образом,
  $ Phi_1 = dots.c = Phi_n = Phi. $
  Очевидно, что
  $ L subset b_1 Phi + dots.c + b_n Phi = Phi^n. $
  С другой стороны, если $a_nu in Phi$, то
  $
    a = mat(delim: "[", a_1; dots.v; a_nu; dots.v; a_n) in L, quad
    e_(nu nu) a = b_nu a_nu in L, quad L = Phi^n.
  $
  Необходимость доказана. Докажем достаточность. Пусть $Phi$ — произвольный
  левый идеал кольца $Delta$. Покажем, что аддитивная подгруппа $Phi^n$ группы
  $Delta^n$ инвариантна относительно $Delta_n$. Пусть
  $ b = mat(delim: "[", beta_1; dots.v; beta_n) in Phi^n. $
  Тогда $beta_j in Phi$, $(e_(i j) lambda) b = b_i (lambda beta_j)
  in Phi^n$, так как $lambda beta_j in Phi$.
]

#source(78, printed: 75)
=== Аффинная группа <ss:matrix-affine-group>

Пусть $Aff(n, Delta)$ — множество всех пар вида
$ chevron.l g, a chevron.r, quad g in GL(n, Delta), quad a in Delta^n. $
<eq:matrix-affine-pairs>
Пару @eq:matrix-affine-pairs будем трактовать как отображение
$ chevron.l g, a chevron.r: Delta^n arrow Delta^n, quad x arrow.r.bar g x + a. $
Очевидно, что @eq:matrix-affine-pairs — биекция, т. е.
$Aff(n, Delta) subset S(Delta^n)$. Если $chevron.l h, b chevron.r$ — другая пара
из $Aff(n, Delta)$, то
$
  chevron.l g, a chevron.r chevron.l h, b chevron.r(x) =
  chevron.l g, a chevron.r(h x + b) = g h x + g b + a = \
  = chevron.l g h, g b + a chevron.r(x),
$
т. е.
$
  chevron.l g, a chevron.r chevron.l h, b chevron.r = chevron.l g h,
  g b + a chevron.r.
$
<eq:matrix-affine-composition>
Из @eq:matrix-affine-composition следует, что $Aff(n, Delta)$ — группа. Будем
называть ее _аффинной группой_.
#idx("Группа", "аффинная Aff(n, Δ)")
Очевидно, что $chevron.l E_n, (0) chevron.r$ — единица группы $Aff(n, Delta)$ и
$ (chevron.l g, a chevron.r)^(-1) = chevron.l g^(-1), -g^(-1) a chevron.r. $
<eq:matrix-affine-inverse>
Из @eq:matrix-affine-composition также видно, что
$
  gamma: Aff(n, Delta) arrow GL(n, Delta), quad
  chevron.l g, a chevron.r arrow.r.bar g,
$ <eq:matrix-affine-projection>
— сюръективный гомоморфизм. Далее,
$
  Ker gamma = {chevron.l E_n, a chevron.r | a in Delta^n} =
  chevron.l E_n, Delta^n chevron.r,
  #footnote[
    В дальнейшем без особых оговорок мы будем пользоваться обозначениями вида
    $chevron.l G, L chevron.r = {chevron.l g, l chevron.r | g in G, l in L}$.
  ]
$

так что
$
  GL(n, Delta) tilde.equiv Aff(n, Delta) \/ (chevron.l E_n, Delta^n chevron.r).
$
Пару $chevron.l g, a chevron.r in Aff(n, Delta)$ можно трактовать так же, как
$(n + 1) times (n + 1)$-матрицу
$
  mat(
    delim: "[", gamma_(1 1), dots.c, gamma_(1 n), a_1;
    dots.v, , dots.v, dots.v;
    gamma_(n 1), dots.c, gamma_(n n), a_n;
    0, dots.c, 0, 1
  ), quad norm(gamma_(i j)) = g, quad
  mat(delim: "[", a_1; dots.v; a_n) = a,
$
которую условимся записывать так:
$ mat(delim: "[", g, a; 0, 1). $
#source(79, printed: 76)
Такое представление элементов аффинной группы имеет смысл, так как
$
  mat(delim: "[", g, a; 0, 1) mat(delim: "[", h, b; 0, 1) =
  mat(delim: "[", g h, g b + a; 0, 1).
$
Таким образом, $Aff(n, Delta) subset GL(n + 1, Delta)$. Элементы
$chevron.l E_n, a chevron.r in chevron.l E_n, Delta^n chevron.r$ изображаются
при этом матрицами вида
$ mat(delim: "[", E_n, a; 0, 1), $
так что $chevron.l E_n, Delta^n chevron.r subset SL(n + 1, Delta)$. Из
@eq:matrix-affine-composition и @eq:matrix-affine-inverse легко получить формулу
$
  chevron.l g, 0 chevron.r chevron.l E_n, a chevron.r
  (chevron.l g, 0 chevron.r)^(-1) = chevron.l E_n, g a chevron.r,
$
откуда вытекает #lemma[
  Пусть $L$ — подгруппа аддитивной группы модуля $Delta^n$, а $H$ — подгруппа
  группы $GL(n, Delta)$. Подгруппа $chevron.l H, (0) chevron.r$ тогда и только
  тогда принадлежит нормализатору подгруппы $chevron.l E_n, L chevron.r$ в
  $Aff(n, Delta)$, когда $H L = L$.
] <lem:matrix-affine-translation-normalizer>
В дальнейшем мы будем часто употреблять выражение вида «подгруппа $A$
_нормализуется_ подгруппой $B$ в группе $G$» в смысле «$B$ содержится в
нормализаторе подгруппы $A$ в $G$». #lemma(title: [Басс [@bib:Bass1964a]])[
  Пусть $G$ — подгруппа в $Aff(n, Delta)$, $gamma$ — гомоморфизм
  @eq:matrix-affine-projection, $H = Im gamma$.
  #enum(
    numbering: "(i)",
    [Тогда взаимный коммутант $K$ групп $G$ и $chevron.l E_n, Delta^n chevron.r$
      удовлетворяет соотношению:
      $
        K = (G, chevron.l E_n, Delta^n chevron.r) =
        (chevron.l H, (0) chevron.r, chevron.l E_n, Delta^n chevron.r) =
        chevron.l E_n, A chevron.r,
      $
      где
      $ A = sum (h - E_n) Delta^n, quad h in H, $
      — аддитивная группа, порождаемая всеми столбцами $(h - E_n) a$, $h in H$,
      $a in Delta^n$.],
    [Если группа $G$ нормализуется группой $chevron.l E_n, Delta^n chevron.r$ и
      $
        G inter chevron.l E_n, Delta^n chevron.r = chevron.l E_n, (0) chevron.r,
      $
      <eq:matrix-affine-trivial-translation-intersection>
      то $G = chevron.l E_n, (0) chevron.r$.],
    [#source(80, printed: 77)
      Если группа $G$ нормализуется группой
      $chevron.l SL(n, Delta), (0) chevron.r$, то
      $K = chevron.l E_n, Phi^n chevron.r$, где $Phi$ — левый идеал кольца
      $Delta$.],
  )
] <lem:matrix-affine-commutators>
#proof[
  В силу формул @eq:matrix-affine-composition и @eq:matrix-affine-inverse для
  $chevron.l h, b chevron.r in G$,
  $chevron.l E_n, a chevron.r in chevron.l E_n, Delta^n chevron.r$
  $
    chevron.l h, b chevron.r chevron.l E_n, a chevron.r
    (chevron.l h, b chevron.r)^(-1) (chevron.l E_n, a chevron.r)^(-1) =
    chevron.l E_n, (h - E_n) a chevron.r,
  $
  откуда и вытекает (i). (ii) следует из (i). Действительно, если $A$
  нормализуется группой $chevron.l E_n, Delta^n chevron.r$, то
  $ K subset A inter chevron.l E_n, Delta^n chevron.r. $
  Если, сверх того, имеет место
  @eq:matrix-affine-trivial-translation-intersection, то, в силу (i),
  $
    H = chevron.l E_n chevron.r, quad A subset chevron.l E_n, Delta^n chevron.r,
    quad A = chevron.l E_n, (0) chevron.r.
  $
  Докажем (iii). Пусть $A$ нормализуется группой
  $chevron.l SL(n, Delta), (0) chevron.r$. В силу
  леммы~@lem:matrix-affine-translation-normalizer
  $chevron.l E_n, Delta^n chevron.r$ также нормализуется этой группой. Тогда и
  группа $K$ ею нормализуется. В силу (i) $K = chevron.l E_n, D chevron.r$, а
  $SL(n, Delta) D = D$ согласно лемме~@lem:matrix-affine-translation-normalizer.
  Следовательно, по лемме~@lem:matrix-invariant-additive-subgroups, $D = Phi^n$,
  где $Phi$ — левый идеал кольца $Delta$.
]
