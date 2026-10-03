#import "main-defs.typ": *
#import "statements.typ": *

#source(97, printed: 94)
== Нормальные делители предельной полной линейной группы
<sec:stable-linear-group>

=== Предельная полная линейная группа <ss:stable-linear-definition>
Пусть $Delta$ — ассоциативное кольцо с единицей $1$. Отождествляя матрицу
$a in GL(n, Delta)$ с матрицей $diag[a, 1] in GL(n + 1, Delta)$, получим
бесконечную возрастающую цепь подгрупп
$
  GL(1, Delta) subset GL(2, Delta) subset dots.c
  subset GL(n, Delta) subset dots.c
$
Объединение групп этой цепи назовем _предельной полной линейной группой над
кольцом $Delta$_ и обозначим символом $GL(Delta)$.
#idx("Группа", "линейная", "полная GL(n, Δ)", "предельная GL(Δ)")

Таким образом, _каждый элемент $a in GL(Delta)$ принадлежит группе
$GL(n, Delta)$ при некотором $n = n(a)$_.

Подгруппу $SL(Delta)$ группы $GL(Delta)$, порожденную всеми элементарными
матрицами
$ t_(i j)(lambda) = E + e_(i j)(lambda), quad lambda in Delta, $
назовем _предельной специальной линейной группой над кольцом $Delta$_.
#idx("Группа", "линейная", "специальная SL(n, Δ)", "предельная SL(Δ)")
#theorem(title: [Лемма Уайтхеда])[
  Коммутант группы $GL(Delta)$ совпадает с $SL(Delta)$.
] <th:stable-whitehead-lemma>
#proof[
  Пусть $K$ — коммутант группы $GL(Delta)$. Так как каждая элементарная матрица
  — коммутатор (лемма~@lem:matrix-elementary-commutator), то
  $SL(Delta) subset K$. Пусть теперь $x, y in GL(Delta)$. Тогда для некоторого
  натурального $n$ $x, y in GL(n, Delta)$. Очевидно, что
  $
    x y x^(-1) y^(-1) & = diag[x y x^(-1) y^(-1), E_n] \
                      & = diag[x, x^(-1)] diag[y, y^(-1)] diag[(y x)^(-1), y x].
  $
  <eq:stable-whitehead-block-commutator>
  #source(98, printed: 95)
  Далее,
  $
    diag[x, x^(-1)] = mat(E_n, -x; 0, E_n)
    mat(E_n, 0; x^(-1) - E_n, E_n)
    mat(E_n, E_n; 0, E_n) mat(E_n, 0; x - E_n, E_n).
  $
  С другой стороны, матрицы вида
  $ mat(E_n, a; 0, E_n), quad mat(E_n, 0; a, E_n) $
  являются произведениями элементарных матриц, ибо
  $ mat(E_n, a_1; 0, E_n) mat(E_n, a_2; 0, E_n) = mat(E_n, a_1 + a_2; 0, E_n). $
  Таким образом,
  $ mat(E_n, a; 0, E_n), quad mat(E_n, 0; a, E_n) in SL(Delta). $
  <eq:stable-block-unipotents>
  Из @eq:stable-whitehead-block-commutator и @eq:stable-block-unipotents
  вытекает
  $ x y x^(-1) y^(-1) in SL(Delta), quad K subset SL(Delta). $
  Следовательно, $K = SL(Delta)$.
]

=== Конгруэнц-подгруппа <ss:stable-congruence-subgroup>
Пусть $N$ — двусторонний идеал кольца $Delta$. Очевидно, естественный
гомоморфизм колец
$ gamma_N: Delta arrow.r Delta \/ N = overline(Delta) $
можно продолжить до сюръективного гомоморфизма матричных колец
$
  h_N: Delta_n arrow.r overline(Delta)_n, quad
  norm(a_(i j)) arrow.r.bar norm(overline(a)_(i j)), quad
  overline(a)_(i j) = gamma_(N)(a_(i j)).
$
Этот гомоморфизм, в свою очередь, определяет гомоморфизм групп
$
  g_N: GL(n, Delta) arrow.r GL(n, overline(Delta)), quad x arrow.r.bar h_(N)(x).
$
Будем называть $g_N$ _гомоморфизмом Минковского_.
#idx("Гомоморфизм Минковского")
Ядро $CL(n, Delta, N)$ этого гомоморфизма назовем _$N$-конгруэнц-подгруппой
группы $GL(n, Delta)$_.

Если $N = (0)$, то $overline(Delta) = Delta$, $g_N$ — тождественный автоморфизм.
Следовательно,
$ CL(n, Delta, (0)) = chevron.l 1 chevron.r. $
#source(99, printed: 96)
При $N = Delta$ положим $GL(n, overline(Delta)) = 1$. Тогда
$ CL(n, Delta, Delta) = GL(n, Delta). $
Введем еще группу $E(n, Delta, N)$ — нормальное замыкание в $SL(n, Delta)$ всех
элементарных матриц из $CL(n, Delta, N)$. #idx("Группа", "E(n, Δ, N)") Следующие
три леммы принадлежат Бассу~@bib:Bass1964a.
#ed-note[
  Группа, порождённая элементарными матрицами уровня $N$, может не быть
  нормальной. См. Басс @bib:Bass1964a, § 1.
]
#lemma[
  Если $n > 2$, то (i) $E(n, Delta, N) triangle.l SL(n, Delta)$#footnote[
    Если $B$ — подгруппа группы $A$, то $B triangle.l A$ означает, что $B$ —
    нормальный делитель в $A$.
  ]\;

  (ii) $E(n, Delta, N) = (SL(n, Delta), E(n, Delta, N))$.
] <lem:stable-relative-elementary-normal-perfect>
#proof[
  По определению группа $E(n, Delta, N)$ нормально порождается всеми
  элементарными матрицами $t_(i j)(mu)$, где $mu in N$. Согласно
  лемме~@lem:matrix-elementary-commutator
  $
    t_(i k)(lambda) t_(k j)(mu) t_(i k)^(-1)(lambda) t_(k j)^(-1)(mu)
    = t_(i j)(lambda mu) in E(n, Delta, N),
  $
  <eq:stable-relative-elementary-commutator>
  где $i, j, k$ попарно различны. Следовательно, для $lambda in Delta$,
  $mu in N$
  $ t_(i k)(lambda) t_(k j)(mu) t_(i k)^(-1)(lambda) in E(n, Delta, N). $
  <eq:stable-relative-first-conjugation>
  Аналогично,
  $ t_(i j)(lambda) t_(k j)(mu) t_(i j)^(-1)(lambda) in E(n, Delta, N). $
  <eq:stable-relative-second-conjugation>
  Если теперь $alpha != beta$, $(alpha - j)(beta - k) != 0$, то
  $
    t_(alpha beta)(lambda) t_(k j)(mu) t_(alpha beta)^(-1)(lambda)
    = t_(k j)(mu) in E(n, Delta, N).
  $
  <eq:stable-relative-disjoint-conjugation>
  По определению нормального замыкания для любого
  $a in SL(n, Delta)$
  $ a t_(k j)(mu) a^(-1) in E(n, Delta, N), quad mu in N, $
  и, значит, $E(n, Delta, N) triangle.l SL(n, Delta)$.

  Докажем (ii). Из (i) вытекает включение
  $ K = (SL(n, Delta), E(n, Delta, N)) subset E(n, Delta, N). $
  Полагая в @eq:stable-relative-elementary-commutator $lambda = 1$, получим
  $t_(i j)(mu) in K$. Группа $K$ нормальна в $SL(n, Delta)$ и содержит все
  нормальные образующие группы $E(n, Delta, N)$. Следовательно,
  $ K = E(n, Delta, N). $
]
#source(100, printed: 97)
#lemma[
  $(GL(n, Delta), CL(n, Delta, N)) subset E(2 n, Delta, N)$.
] <lem:stable-congruence-commutators>
#proof[
  Пусть $x in GL(n, Delta)$, $y in CL(n, Delta, N)$. Тогда $y = E_n + y_1$, где
  $y_1$ — матрица над $N$. Введем матрицы $t_1, t_2, t_3$, положив
  $
    t_1 = mat(E_n, (y x)^(-1) y_1; 0, E_n), quad
    t_2 = mat(E_n, -x^(-1) y_1; 0, E_n),
  $
  $ t_3 = mat(E_n, 0; -y^(-1) y_1 x, E_n). $
  Очевидно, что $t_1, t_2, t_3 in E(2 n, Delta, N)$. Если
  $ s = mat(E_n, 0; x, E_n), $
  то $s in SL(2 n, Delta)$. Отсюда, в силу определения нормального замыкания,
  вытекает включение
  $ t = t_1 s^(-1) t_2 s t_3 in E(2 n, Delta, N). $
  <eq:stable-congruence-block-product>
  Положим
  $ a = diag[y x, E_n], quad b = diag[x, y]. $
  Тогда
  $
    a t_1 = mat(y x, y_1; 0, E_n), quad
    a t_1 s^(-1) = mat(x, y_1; -x, E_n),
  $
  $
    a t_1 s^(-1) t_2 = mat(x, 0; -x, y), quad
    a t_1 s^(-1) t_2 s = mat(x, 0; y_1 x, y),
  $
  $ a t = diag[x, y] = b. $ <eq:stable-congruence-block-identity>
  В частности, из @eq:stable-congruence-block-product и
  @eq:stable-congruence-block-identity вытекает, что
  $ u = diag[y^(-1), y] in E(2 n, Delta, N). $
  <eq:stable-relative-inverse-block>
  Для доказательства достаточно положить $x = y^(-1)$. Пусть теперь
  $c = diag[x y, E_n]$. Тогда
  $ c u = b. $ <eq:stable-congruence-second-block-identity>
  Из @eq:stable-relative-inverse-block и
  @eq:stable-congruence-second-block-identity следует
  $
    y^(-1) x^(-1) y x = diag[y^(-1) x^(-1) y x, E_n]
    = c^(-1) a = u t^(-1) in E(2 n, Delta, N),
  $
  откуда и вытекает лемма.
]
Положим теперь
$
  CL(Delta, N) = union.big_n CL(n, Delta, N), quad
  E(Delta, N) = union.big_n E(n, Delta, N).
$
#source(101, printed: 98)
#lemma[
  $
    E(Delta, N) = (SL(Delta), E(Delta, N)) =
    (GL(Delta), CL(Delta, N)) = (GL(Delta), E(Delta, N)).
  $
] <lem:stable-relative-commutator-identities>
#proof[
  Согласно леммам~@lem:stable-relative-elementary-normal-perfect и
  @lem:stable-congruence-commutators
  $
    E(n, Delta, N) = (SL(n, Delta), E(n, Delta, N)) subset
    (GL(n, Delta), CL(n, Delta, N)) subset E(2 n, Delta, N).
  $
  Переходя к предельным группам $E(Delta, N)$, $SL(Delta)$, $GL(Delta)$ и
  $CL(Delta, N)$, получим требуемые равенства.
]

=== Нормальные делители группы $GL(Delta)$ <ss:stable-normal-subgroups>
#lemma[
  Пусть $n > 2$, $H$ — подгруппа в $GL(n, Delta)$, нормализуемая группой
  $SL(n, Delta)$, а $N$ — множество всех таких $nu in Delta$, что хотя бы одна
  элементарная матрица $t_(i j)(nu) in H$. Тогда $N$ — двусторонний идеал кольца
  $Delta$, а $H supset E(n, Delta, N)$.
] <lem:stable-elementary-level-ideal>
#proof[
  $t_(i j)(0) = E_n in H$, так что $0 in N$, $N != emptyset$. Далее, пусть
  $t_(k l)(alpha) in H$. Для $delta in Delta$ и $j != l, k$, согласно
  лемме~@lem:matrix-elementary-commutator,
  $
    t_(k j)(alpha delta) = t_(k l)(alpha) t_(l j)(delta)
    t_(k l)^(-1)(alpha) t_(l j)^(-1)(delta) in H.
  $
  <eq:stable-ideal-right-multiplication>
  Для $gamma in Delta$ и $i != k, j$
  $
    t_(i j)(gamma alpha delta) = t_(i k)(gamma) t_(k j)(alpha delta)
    t_(i k)^(-1)(gamma) t_(k j)^(-1)(alpha delta) in H.
  $
  <eq:stable-ideal-left-multiplication>
  Следовательно, истинна импликация
  $
    t_(k l)(alpha) in H arrow.r.double t_(i j)(gamma alpha delta) in H;
    quad i != j, k; quad j != l, k; quad gamma, delta in Delta.
  $
  <eq:stable-ideal-root-transfer>
  Из @eq:stable-ideal-root-transfer следует истинность импликации
  $
    alpha in N arrow.r.double gamma alpha delta in N, quad
    gamma, delta in Delta.
  $
  <eq:stable-level-ideal-absorption>
  Кроме того, положив в @eq:stable-ideal-root-transfer $gamma = delta = 1$,
  получим
  $ t_(k l)(alpha) in H arrow.r.double t_(i j)(alpha) in H, $
  <eq:stable-level-all-roots>
  где $i != j$. Пусть теперь $alpha, beta in N$. Тогда
  $t_(k l)(alpha), t_(i j)(beta) in H$. В силу @eq:stable-level-all-roots
  $
    t_(k l)(beta) in H, quad
    t_(k l)(alpha - beta) = t_(k l)(alpha) t_(k l)^(-1)(beta) in H,
    quad alpha - beta in N.
  $ <eq:stable-level-ideal-subtraction>
  Из @eq:stable-level-ideal-absorption и @eq:stable-level-ideal-subtraction
  следует, что $N$ — двусторонний идеал кольца $Delta$. В силу
  @eq:stable-level-all-roots $E(n, Delta, N) subset H$.
]
#theorem[
  (i) Пусть подгруппа $H$ группы $GL(Delta)$ нормализуется группой $SL(Delta)$.
  Тогда существует единственный двусторонний идеал $N = N(H)$ кольца $Delta$
  такой, что
  $
    E(Delta, N) subset H subset CL(Delta, N).
  $ <eq:stable-normal-subgroup-sandwich>
  #source(102, printed: 99)
  (ii) Всякая подгруппа $H$ группы $GL(Delta)$, удовлетворяющая условиям
  @eq:stable-normal-subgroup-sandwich, инвариантна в $GL(Delta)$.
] <th:stable-normal-subgroup-classification>
#proof[
  Пусть подгруппа $H$ в $GL(Delta)$ нормализуется группой $SL(Delta)$, а $N$ —
  двусторонний идеал кольца $Delta$, порождаемый элементами всех матриц $h - 1$,
  $h in H$. Тогда, очевидно, $H subset CL(Delta, N)$. Покажем, что
  $ E(Delta, N) subset H. $ <eq:stable-classification-elementary-inclusion>
  Если $H = chevron.l 1 chevron.r$, то $N = (0)$,
  $CL(Delta, (0)) = chevron.l 1 chevron.r = E(Delta, (0))$ и
  @eq:stable-classification-elementary-inclusion тривиально. Будем считать
  $H != chevron.l 1 chevron.r$. Рассмотрим группу
  $ H_n = H inter GL(n, Delta) $
  и двусторонний идеал $N_n$, порождаемый элементами матриц
  $ h - E_n, quad h in H_n. $
  Для достаточно больших $n$ $H_n != chevron.l E_n chevron.r$, $N_n != (0)$.
  Очевидно, что
  $ H_n subset Aff(n, Delta), $
  и так как $H$ нормализуется группой $SL(Delta)$, то
  $H_n = chevron.l H_n, (0) chevron.r$ нормализуется группой
  $SL(n, Delta) = chevron.l SL(n, Delta), (0) chevron.r$
  (см. §~@sec:matrix-representation). Согласно
  лемме~@lem:matrix-affine-commutators
  $
    K = (chevron.l H_n, (0) chevron.r, chevron.l E_n, Delta^n chevron.r)
    = chevron.l E_n, Phi^n chevron.r,
  $
  где $Phi$ — левый идеал кольца $Delta$. С другой стороны, по той же лемме
  $
    K = chevron.l E_n, A chevron.r, quad A = sum (h - E_n) Delta^n,
    quad h in H_n.
  $
  Следовательно, $Phi$ содержит любой элемент матрицы $h - E_n$, $h in H_n$.
  Далее, так как $H$ нормализуется группой
  $ SL(Delta) supset chevron.l E_n, Delta^n chevron.r, $
  то
  $ K subset H inter GL(n + 1, Delta) = H_(n + 1). $
  Таким образом, группа $H_(n + 1)$ содержит элементарные матрицы $t_(i j)(nu)$,
  где $nu$ — элементы матриц $h - E_n$, $h in H_n$. В силу
  леммы~@lem:stable-elementary-level-ideal
  $ H_(n + 1) supset E(n + 1, Delta, N_n). $
  Переходя к предельным группам, отсюда получим
  @eq:stable-normal-subgroup-sandwich.
  #source(103, printed: 100)
  Остается показать единственность $N = N(H)$ и (ii). Пусть подгруппа $H$ группы
  $GL(Delta)$ удовлетворяет условиям @eq:stable-normal-subgroup-sandwich. Тогда
  $
    (GL(Delta), E(Delta, N)) subset (GL(Delta), H) subset
    (GL(Delta), CL(Delta, N)).
  $
  Отсюда и из леммы~@lem:stable-relative-commutator-identities получаем
  $
    (GL(Delta), H) = E(Delta, N) subset H.
  $ <eq:stable-classification-derived-level>
  Из @eq:stable-classification-derived-level вытекает единственность $N$ и
  инвариантность группы $H$ в $GL(Delta)$.
]
О строении $Aut M$, где $M$ — свободный модуль с базисом произвольной
бесконечной мощности над коммутативным кольцом, см. статью
Максвелла~@bib:Maxwell1970.

=== Теорема Минковского <ss:stable-minkowski-theorem>
Возвратимся снова к конгруэнц-подгруппе $CL(n, Delta, N)$. #theorem(
  title: [Теорема Минковского],
)[
  Пусть $Delta$ — гауссово кольцо нулевой характеристики, $q$ — такой
  неразложимый элемент этого кольца, что $q divides.not 2$ и для всякого
  простого целого рационального $p$ $q^2 divides.not p$, а $N = q Delta$. Тогда
  $CL(n, Delta, N)$ — группа без кручения.
] <th:stable-minkowski-torsion-free>
#proof[
  Пусть в группе $CL(n, Delta, N)$ есть отличные от $E_n$ элементы конечного
  порядка. Тогда в ней найдется элемент $a$ простого порядка $p$. Очевидно, что
  $ a = E_n + q b, quad b in Delta_n, quad b != 0. $
  Далее,
  $
    a^p = (E_n + q b)^p = E_n + p q b + (p (p - 1))/2 q^2 b^2
    + dots.c + q^p b^p = E_n.
  $
  Отсюда
  $ p b + (p (p - 1))/2 q b^2 + dots.c + q^(p - 1) b^p = 0. $
  <eq:stable-minkowski-binomial>
  Возможны два случая: $q divides.not p$ и $q divides p$. В первом случае из
  @eq:stable-minkowski-binomial вытекает, что $q divides b$, т. е. $q$ делит
  каждый элемент матрицы $b$. Пусть
  $ q^alpha divides b, quad q^(alpha + 1) divides.not b, quad alpha > 0. $
  <eq:stable-minkowski-valuation>
  В силу @eq:stable-minkowski-valuation слагаемые в
  @eq:stable-minkowski-binomial, начиная со второго, делятся на
  $q^(2 alpha + 1)$. Следовательно, $p b$ и $b$ делятся на $q^(2 alpha + 1)$.
  Последнее противоречит @eq:stable-minkowski-valuation. Во втором случае, в
  силу условия теоремы, $p > 2$, $q^2 divides.not p$. Следовательно, $p = q r$,
  #source(104, printed: 101)
  $r in Delta$, $(r, q) = 1$. Формуле @eq:stable-minkowski-binomial можно
  придать следующий вид:
  $ q r b = q^2 b^2 c, $ <eq:stable-minkowski-factorization>
  где $c in Delta_n$. Так как $(r, q) = 1$, то из
  @eq:stable-minkowski-factorization следует, что $q divides b$. Пусть
  $q^alpha divides b$, $q^(alpha + 1) divides.not b$. Тогда правая часть
  равенства @eq:stable-minkowski-factorization делится на $q^(2 alpha + 2)$, а
  левая не делится на $q^(alpha + 2)$. Это противоречие и доказывает теорему во
  втором случае.
]
#corollary[
  Пусть $Delta$ и $N = q Delta$ имеют тот же смысл, что и в
  теореме~@th:stable-minkowski-torsion-free. Тогда $CL(Delta, N)$ — группа без
  кручения.
] <cor:stable-minkowski-limit-torsion-free>
#corollary[
  Периодические подгруппы группы $GL(n, ZZ)$ над кольцом $ZZ$ целых рациональных
  чисел конечны. Для любого простого $p > 2$ и любой конечной подгруппы $H$
  группы $GL(n, ZZ)$ в $GL(n, ZZ \/ p)$ существует группа, изоморфная $H$.
] <cor:stable-minkowski-finite-integer-subgroups>
#corollary[
  Пусть $Sigma$ — поле нулевой характеристики, а $x$ — переменная. Тогда всякая
  периодическая подгруппа группы $GL(n, Sigma[x])$ изоморфна некоторой подгруппе
  группы $GL(n, Sigma)$.
] <cor:stable-minkowski-polynomial-periodic-subgroups>
Для доказательства достаточно в теореме~@th:stable-minkowski-torsion-free
положить $Delta = Sigma[x]$, $q = q(x) = x$. #corollary[
  Пусть $Sigma$ — поле нулевой характеристики, а $x_1, dots.c, x_m$ —
  независимые переменные. Тогда всякая конечная подгруппа группы
  $GL(n, Sigma(x_1, dots.c, x_m))$ изоморфна некоторой подгруппе группы
  $GL(n, Sigma)$.
] <cor:stable-minkowski-rational-finite-subgroups>
#proof[
  Рассмотрим сперва конечную подгруппу $G$ группы $GL(n, Sigma(x))$. Согласно
  теореме Бернсайда (теорема~@th:matrix-burnside-integral-conjugacy) $G$
  изоморфна некоторой подгруппе группы $GL(n, Sigma[x])$, а в силу
  следствия~@cor:stable-minkowski-polynomial-periodic-subgroups — некоторой
  подгруппе группы $GL(n, Sigma)$. Отсюда индукцией по числу переменных получаем
  требуемое.
]
#theorem[
  Пусть $Delta$ — дедекиндово кольцо нулевой характеристики, а $frak(P)$ — такой
  простой идеал кольца $Delta$, что $frak(P) supset.not (2)$ и для любого
  простого $p in ZZ$ $frak(P)^2 supset.not (p)$. Тогда $CL(n, Delta, frak(P))$ —
  группа без кручения.
] <th:stable-dedekind-congruence-torsion-free>
#proof[
  Пусть $a in CL(n, Delta, frak(P))$ — элемент простого порядка $p$. Тогда
  $
    a = E_n + b, quad b in frak(P)_n, quad b = norm(beta_(i j)) != 0,
    quad beta_(i j) in frak(P)
  $
  и
  $ p b + (p (p - 1))/2 b^2 + dots.c + b^p = 0, $
  <eq:stable-dedekind-binomial>
  #source(105, printed: 102)
  $b^k = norm(beta_(i j)^k)$, $beta_(i j)^k in frak(P)$. Пусть число $l$ таково,
  что для всех $i, j$ $beta_(i j) in frak(P)^l$, но для некоторой пары $mu, nu$
  $beta_(mu nu) in.not frak(P)^(l + 1)$. Из @eq:stable-dedekind-binomial находим
  $ p beta_(mu nu) + C_p^2 beta_(mu nu)^2 + dots.c + beta_(mu nu)^p = 0. $
  <eq:stable-dedekind-entry-equation>
  Возможны два случая: $frak(P) supset.not (p)$ и $frak(P) supset (p)$. В первом
  случае
  $ p beta_(mu nu) in frak(P)^l without frak(P)^(l + 1), $
  что противоречит @eq:stable-dedekind-entry-equation. Во втором случае
  $ p != 2, quad p beta_(mu nu) in frak(P)^(l + 1) without frak(P)^(l + 2), $
  а остальные слагаемые @eq:stable-dedekind-entry-equation принадлежат идеалу
  $frak(P)^(2 l + 1)$. Это противоречие и доказывает теорему.
]
В связи с теоремами~@th:stable-minkowski-torsion-free и
@th:stable-dedekind-congruence-torsion-free представляется интересным выяснить,
для каких колец $Delta$ и идеалов $N$ группа $CL(n, Delta, N)$ является группой
без кручения.
