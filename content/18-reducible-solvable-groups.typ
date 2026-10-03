#import "main-defs.typ": *
#import "statements.typ": *

== Приводимые разрешимые группы <sec:reducible-solvable-groups>

=== Специальная треугольная группа <ss:special-triangular-group>

#source(182, printed: 179)
Пусть $Delta$ — ассоциативное кольцо с единицей $1$. Группу всех матриц вида
$
  mat(
    delim: "[",
    1, alpha_(12), alpha_(13), dots.c, alpha_(1 n);
    0, 1, alpha_(23), dots.c, alpha_(2 n);
    dots.c, dots.c, dots.c, dots.c, dots.c;
    0, 0, 0, dots.c, 1
  ),
$
где $alpha_(i j)$ — произвольные элементы кольца $Delta$, $n>1$, будем называть
_специальной треугольной группой_ и обозначать $T(n, Delta)$.

Здесь мы покажем, что группа $T(n, Delta)$ разрешима, а длина ряда ее
коммутантов зависит только от $n$. Очевидна

#lemma[
  Любые две матрицы вида
  $ mat(delim: "[", E_m, B; 0, E_(n-m)), $
  где $B$ есть $m times (n-m)$-матрица над кольцом $Delta$, перестановочны.
] <lem:unitriangular-two-block-commutativity>

Введем теперь число $mu=mu(n)$, положив
#idx("Группа", "специальная треугольная", target: <ss:special-triangular-group>)
$ mu(n)=[log_2(n-1)]+1. $
Очевидно, число $mu$ определяется неравенствами:
$ 2^mu>n-1>=2^(mu-1). $

#theorem[
  Группа $T(n, Delta)$ разрешима. Длина ряда коммутантов группы $T(n, Delta)$
  равна $mu(n)=[log_2(n-1)]+1$.
] <th:unitriangular-derived-length>

#proof[
  #source(183, printed: 180)
  Положим $T(n, Delta)=G_n$ и покажем сперва, что $mu$-й коммутант $G_n^((mu))$
  группы $G_n$ равен $(E_n)$. Доказывать равенство
  $ G_n^((mu))=(E_n) $ <eq:unitriangular-derived-trivial>
  будем индукцией по числу $mu$. Если $mu(n)<=2$, то $n<=4$, а для $n<=4$
  равенство @eq:unitriangular-derived-trivial легко проверяется. Пусть
  $mu(n)>2$, и для $mu-1$ равенство доказано. Положим $m=2^(mu-1)$. Тогда
  $ 2^(mu-1)>m-1>2^(mu-2), quad mu(m)=mu(n)-1=mu-1. $
  Следовательно, по индуктивному предположению,
  $ G_m^((mu-1))=(E_m). $
  Из последнего равенства вытекает, что матрицы $a$ группы $G_n^((mu-1))$ имеют
  такой вид, что $m-1$ диагоналей матрицы $a$, находящихся над главной
  диагональю, состоят из нулей. Так как $n-m<=m$, то матрицу $a$ удобно записать
  так:
  $ a=mat(delim: "[", E_m, B; 0, E_(n-m)). $ <eq:unitriangular-derived-block>
  В силу леммы~@lem:unitriangular-two-block-commutativity из
  @eq:unitriangular-derived-block вытекают коммутативность группы $G_n^((mu-1))$
  и равенство @eq:unitriangular-derived-trivial. Теперь надо показать, что
  $ G_n^((mu-1))!=(E_n). $ <eq:unitriangular-derived-nontrivial>
  Из определения $mu=mu(n)$ находим
  $ n>=2^(mu-1)+1. $
  Положим $2^(mu-1)+1=alpha$. В группе $G_n$ есть элементарная матрица
  $ t_(1 alpha)=t_(1 alpha)(1)=E_n+e_(1 alpha). $
  Неравенство @eq:unitriangular-derived-nontrivial можно получить с помощью
  следующей таблицы:
  $
    mat(
      delim: #none,
      t_(12), t_(13), t_(15), t_(19), dots.c, t_(1,2^(mu-2)+1), t_(1 alpha);
      t_(23), t_(24), t_(26), t_(2,10), dots.c, t_(2^(mu-2)+1,alpha), ;
      t_(34), t_(35), t_(37), t_(3,11), dots.c, , ;
      dots.v, dots.v, dots.v, dots.v, , , ;
      t_(alpha-1,alpha), t_(alpha-2,alpha), t_(alpha-4,alpha),
      t_(alpha-8,alpha), , ,
    ).
  $
  #source(184, printed: 181)
  где $t_(i j)=t_(i j)(1)$. Действительно, по
  лемме~@lem:matrix-elementary-commutator, элементы второго столбца этой таблицы
  — коммутаторы элементов первого столбца, элементы третьего столбца —
  коммутаторы элементов второго и т.~д., следовательно,
  $
    t_(13) in G_n^((1)), quad t_(15) in G_n^((2)), dots.c,
    t_(1,2^beta+1) in G_n^((beta)).
  $
  В частности,
  $
    t_(1 alpha)=t_(1,2^(mu-1)+1) in G_n^((mu-1)), quad
    G_n^((mu-1))!=(E_n).
  $
]

Рассмотрим теперь группу $T(n_1, dots.c, n_k, Delta)$, состоящую из всех матриц
вида
$
  a=mat(
    delim: "[",
    E_(n_1), a_(12), dots.c, a_(1 k);
    0, E_(n_2), dots.c, a_(2 k);
    dots.c, dots.c, dots.c, dots.c;
    0, 0, dots.c, E_(n_k)
  ),
$ <eq:block-unitriangular-matrix>
где $n_1+n_2+dots.c+n_k=n$, $a_(i j)$ — произвольная $n_i times n_j$-матрица над
кольцом $Delta$.

#theorem[
  Длина ряда коммутантов группы $T(n_1, dots.c, n_k, Delta)$ равна
  $mu(k)=[log_2(k-1)]+1$.
] <th:block-unitriangular-derived-length>

#proof[
  Положим
  $ H_k=T(n_1, dots.c, n_k, Delta) $
  и покажем сперва, что
  $ H_k^((mu))=(E_n), $ <eq:block-unitriangular-derived-trivial>
  где $mu=mu(k)$. Равенство @eq:block-unitriangular-derived-trivial будем
  доказывать индукцией по числу $mu$. Для $mu=1,2$ оно очевидно. Пусть $mu>2$ и
  для $mu-1$ @eq:block-unitriangular-derived-trivial доказано. Для $k$ верны
  неравенства
  $ 2^(mu-1)+1<=k<2^mu+1. $
  Положим $l=2^(mu-1)$. Тогда
  $ 2^(mu-2)+1<l<2^(mu-1)+1 $
  и, по индуктивному предположению,
  $ H_l^((mu-1))=(E_n). $
  #source(185, printed: 182)
  Отсюда следует, что матрицы группы $H_k^((mu-1))$ имеют вид
  $
    b=mat(
      delim: "[",
      E_(n_1), 0, dots.c, 0, b_(1,l+1), dots.c, b_(1 k);
      0, E_(n_2), 0, dots.c, 0, b_(2,l+2), b_(2 k);
      dots.c, dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
      0, dots.c, 0, E_(n_(k-l)), 0, dots.c, b_(k-l,k);
      0, dots.c, dots.c, 0, E_(n_(k-l+1)), 0, dots.c;
      dots.c, dots.c, dots.c, dots.c, dots.c, dots.c, dots.c;
      0, dots.c, dots.c, dots.c, dots.c, 0, E_(n_k)
    ).
  $
  <eq:block-unitriangular-derived-shape>
  В силу выбора числа $l$ имеем $2l>=k$, $k-l<=l$. Из последнего неравенства
  вытекает
  $
    n_1+n_2+dots.c+n_(k-l)+n_(l+1)+dots.c+n_k
    \ <=n_1+n_2+dots.c+n_(k-l)+n_(k-l+1)+n_(k-l+2)+dots.c+n_k=n.
  $
  Следовательно, матрицу @eq:block-unitriangular-derived-shape можно записать в
  виде
  $ b=mat(delim: "[", E_s, B_(s t); 0, E_t), $
  где
  $ s=n_1+dots.c+n_(k-l), quad t=n-s. $
  Отсюда и из леммы~@lem:unitriangular-two-block-commutativity следует, что
  $H_k^((mu-1))$ — абелева группа, т.~е.
  $ H_k^((mu))=(E_n). $
  Теперь остается показать, что
  $ H_k^((mu-1))!=(E_n). $ <eq:block-unitriangular-derived-nontrivial>
  Введем матрицы $T_(i j)$. Матрицу вида @eq:block-unitriangular-matrix такую,
  что
  $
    a_(i j)=mat(
      delim: "[",
      1, 0, dots.c, 0; 0, 0, dots.c, 0;
      dots.c, dots.c, dots.c, dots.c; 0, 0, dots.c, 0
    )=epsilon_(i j),
  $
  #source(186, printed: 183)
  а остальные $a_(lambda nu)=0$, обозначим символом $T_(i j)$. Положим
  $alpha=2^(mu-1)+1$ и составим следующую таблицу:
  $
    mat(
      delim: #none,
      T_(12), T_(13), T_(15), dots.c, T_(1,2^(mu-2)+1), T_(1,alpha);
      T_(23), T_(24), T_(26), dots.c, T_(2^(mu-2)+1,alpha), ;
      dots.c, dots.c, dots.c, , , ;
      T_(alpha-1,alpha), T_(alpha-2,alpha), T_(alpha-4,alpha), , ,
    )
  $
  <eq:block-unitriangular-commutator-table>
  В этой таблице матрицы второго столбца — коммутаторы матриц первого, матрицы
  третьего столбца — коммутаторы матриц второго и т.~д. Действительно, как легко
  проверить,
  $ epsilon_(i j) epsilon_(j l)=epsilon_(i l). $
  Если теперь положить
  $ T_(i j)-E_n=hat(E)_(i j), $
  то
  $ hat(E)_(i j) hat(E)_(j l)=hat(E)_(i l), $
  а при $lambda!=j$
  $ hat(E)_(i j) hat(E)_(lambda l)=0. $
  Отсюда находим
  $
    T_(i k) T_(k j)=E_n+hat(E)_(i k)+hat(E)_(k j)+hat(E)_(i j), \
    T_(i k)^(-1) T_(k j)^(-1)=E_n-hat(E)_(i k)-hat(E)_(k j)+hat(E)_(i j),
  $
  <eq:block-unitriangular-products>
  где $i,j,k$ — попарно различные числа.

  Перемножая равенства @eq:block-unitriangular-products, получим
  $
    T_(i k) T_(k j) T_(i k)^(-1) T_(k j)^(-1)
    =E_n+hat(E)_(i j)=T_(i j).
  $ <eq:block-unitriangular-commutator>
  Из @eq:block-unitriangular-commutator и следует отмеченное свойство таблицы
  @eq:block-unitriangular-commutator-table. Таким образом,
  $
    T_(13) in H_k^((1)), quad T_(15) in H_k^((2)), dots.c,
    T_(1,2^beta+1) in H_k^((beta)),
    T_(1,2^(mu-1)+1) in H_k^((mu-1)).
  $
  Следовательно, верно @eq:block-unitriangular-derived-nontrivial.
]

=== Редукция к примитивным группам <ss:solvable-reduction-to-primitive>

Пусть теперь $Delta$ — поле, а $G$ — произвольная подгруппа группы
#source(187, printed: 184)
$GL(n, Delta)$. Тогда в подходящем базисе пространства $Delta^n$ матрицы $g$
группы $G$ принимают вид
$
  g=mat(
    delim: "[",
    a_1(g), a_(12)(g), dots.c, a_(1 k)(g);
    0, a_2(g), dots.c, a_(2 k)(g);
    dots.c, dots.c, dots.c, dots.c; 0, 0, dots.c, a_(k)(g)
  ),
$
<eq:solvable-reducible-block-form>
где отображение
$ gamma_i: G->GL(n_i, Delta), quad g arrow.r.bar a_(i)(g), $
— неприводимое представление группы $G$ степени $n_i$, а $a_(i j)(g)$ есть
$n_i times n_j$-матрица над $Delta$, $n_1+n_2+dots.c+n_k=n$ (см.
§~@sec:linear-representations).

#theorem[
  Группа $G$ матриц вида @eq:solvable-reducible-block-form тогда и только тогда
  разрешима, когда разрешимы все группы
  $ G_i=Im gamma_i, quad i=1,dots.c,k. $ <eq:solvable-diagonal-images>
] <th:solvable-reducible-diagonal-criterion>

#proof[
  _Необходимость._ Пусть группа $G$ разрешима. Тогда разрешим любой ее
  гомоморфный образ. Следовательно, все группы @eq:solvable-diagonal-images
  разрешимы.

  _Достаточность._ Пусть разрешимы все группы @eq:solvable-diagonal-images.
  Рассмотрим гомоморфизм
  $ f:G->GL(n, Delta) $ <eq:solvable-diagonal-homomorphism>
  $ f(g)=diag[a_1(g),dots.c,a_(k)(g)], quad g in G. $
  Очевидно, группа $Im f$ разрешима. С другой стороны, матрицы из $Ker f$ имеют
  вид @eq:block-unitriangular-matrix. Следовательно,
  $ Ker f subset T(n_1,dots.c,n_k,Delta). $
  Отсюда вытекает разрешимость группы $Ker f$ и разрешимость группы $G$.
]

Если группа $G$ матриц вида @eq:solvable-reducible-block-form — максимальная
разрешимая подгруппа группы $GL(n, Delta)$, то группы
@eq:solvable-diagonal-images являются максимальными разрешимыми подгруппами
групп $GL(n_i, Delta)$, группа $Im f$ изоморфна прямому произведению групп
@eq:solvable-diagonal-images, а элементы $a_(i j)(g)$ суть произвольные
$n_i times n_j$-матрицы над полем $Delta$. Таким образом, максимальная
разрешимая подгруппа группы $GL(n, Delta)$ задается последовательностью групп
$G_1,dots.c,G_k$, где
#source(188, printed: 185)
$G_i$ — максимальная разрешимая неприводимая подгруппа группы $GL(n_i, Delta)$,
$ n_1+n_2+dots.c+n_k=n. $

#theorem[
  Пусть максимальная разрешимая подгруппа $frak(G)$ группы $GL(n, Delta)$
  приводима. Тогда $frak(G)$ сопряжена в $GL(n, Delta)$ с полупрямым
  произведением
  $ H T(n_1,dots.c,n_k,Delta) $ <eq:maximal-solvable-reducible-semidir>
  групп $H$ и $T(n_1,dots.c,n_k,Delta)$, где $H$ — группа всех матриц вида
  $h=diag[h_1,dots.c,h_k]$, $h_j in G_j$, $G_j$ — максимальная разрешимая
  неприводимая подгруппа группы $GL(n_j, Delta)$, $j=1,dots.c,k$, $H$ — прямое
  произведение групп $G_1,dots.c,G_k$.
] <th:maximal-solvable-reducible-structure>

#proof[
  Согласно теореме~@th:solvable-reducible-diagonal-criterion группа
  @eq:maximal-solvable-reducible-semidir разрешима. Группа $frak(G)$ сопряжена в
  $GL(n, Delta)$ с группой $G$ матриц вида @eq:solvable-reducible-block-form.
  Очевидно, что любой элемент $g in G$ представим в виде
  $ g=f(g)u, quad u in T(n_1,dots.c,n_k,Delta), quad f(g) in H. $
  Следовательно,
  $ G subset H T(n_1,dots.c,n_k,Delta). $
  Так как $G$ — максимальная разрешимая подгруппа группы $GL(n, Delta)$, то
  $ G=H T(n_1,dots.c,n_k,Delta). $
]

#theorem[
  Пусть $G$ — неприводимая разрешимая подгруппа группы $GL(n, Delta)$. Тогда $G$
  либо примитивна, либо сопряжена в $GL(n, Delta)$ с некоторой подгруппой
  сплетения
  $ overline(G) Wr Gamma, $ <eq:solvable-primitive-wreath-reduction>
  где $overline(G)$ — примитивная разрешимая подгруппа в $GL(m, Delta)$, $Gamma$
  — транзитивная разрешимая подгруппа симметрической группы $S_k$, а $k m=n$. В
  частности, максимальная разрешимая неприводимая подгруппа группы
  $GL(n, Delta)$ либо примитивна, либо сопряжена в $GL(n, Delta)$ с группой
  @eq:solvable-primitive-wreath-reduction, где $overline(G)$ — максимальная
  примитивная разрешимая подгруппа группы $GL(m, Delta)$, а $Gamma$ —
  максимальная разрешимая транзитивная подгруппа группы $S_k$.
] <th:solvable-imprimitive-wreath-reduction>

Эта теорема следует из
теоремы~@th:linear-imprimitivity-maximal-wreath-decomposition.
