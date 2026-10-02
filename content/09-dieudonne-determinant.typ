#import "main-defs.typ": *
#import "statements.typ": *

== Определитель Дьедонне <sec:dieudonne-determinant>

=== Матрицы $d(mu)$ <ss:determinant-diagonal-matrices>

Пусть $Delta = T$, где $T$ — тело. Введем матрицы $d(mu) in GL(n, T)$, $n > 1$,
положив
$ d(mu) = diag[1, dots.c, 1, mu], quad mu in T^*, $ <eq:determinant-diagonal>
т. е. $d(mu)$ — это диагональная матрица с элементами $1, dots.c, 1, mu$ на
главной диагонали. #lemma[
  Если $a in GL(n, T)$, то $a = s d(mu)$, $s in SL(n, T)$.
] <lem:determinant-diagonal-reduction>
#proof[
  Умножение слева матрицы $a$ на элементарную матрицу $t_(i j)(lambda)$
  равносильно следующей элементарной операции: прибавлению к $i$-й строке
  матрицы $a$ ее $j$-й строки, умноженной слева на $lambda$. Лемма будет
  доказана, если установить, что матрицу $a = norm(alpha_(i j))$ из $GL(n, T)$
  можно привести к виду @eq:determinant-diagonal с помощью подобных элементарных
  операций. Согласно лемме~@lem:matrix-invertible-columns столбцы матрицы
  $a = norm(alpha_(i j))$ образуют базис пространства $T^n$. Следовательно, в
  первом столбце есть отличный от нуля элемент. Мы можем
  #source(81, printed: 78)
  считать, что $alpha_(2 1) != 0$. Прибавляя к первой строке матрицы $a$ вторую,
  умноженную слева
  $ (1 - alpha_(1 1)) alpha_(2 1)^(-1), $
  получим матрицу с $1$ на позиции $(1, 1)$. Прибавляя затем первую строку,
  умноженную слева на подходящий множитель, к каждой из других строк, мы
  приведем матрицу $a$ к виду
  $
    mat(
      delim: "[", 1, mat(delim: #none, alpha_(1 2), dots.c, alpha_(1 n));
      mat(delim: #none, 0; dots.v; 0), A_(n-1)
    ) = a_1.
  $
  Но $a_1 in GL(n, T)$, поэтому столбцы этой матрицы составляют базис
  пространства $T^n$. Учитывая вид матрицы $a_1$, отсюда заключаем, что в первом
  столбце матрицы $A_(n-1)$ есть элемент из $T^*$. Если $n - 1 > 1$, то к
  матрице $A_(n-1)$ применимы предыдущие рассуждения. Таким образом, при $n > 2$
  можно считать, что первый столбец матрицы $A_(n-1)$ имеет вид
  $ mat(delim: "[", 1; 0; dots.v; 0). $
  С помощью элементарной операции можно устранить $alpha_(1 2)$. Поступая
  аналогично, мы придем к матрице вида
  $
    a_2 = mat(
      delim: "[", 1, 0, dots.c, 0, alpha_(1 n);
      0, 1, dots.c, 0, alpha_(2 n);
      dots.v, dots.v, , dots.v, dots.v;
      0, 0, dots.c, 1, alpha_(n-1,n);
      0, 0, dots.c, 0, alpha_(n n)
    ).
  $
  Так как $a_2 in GL(n, T)$, то столбцы матрицы $a_2$ образуют базис
  пространства $T^n$, поэтому
  $ alpha_(n n) = mu != 0. $
  #source(82, printed: 79)
  Очевидно, что матрицу $a_2$ можно элементарными операциями привести к виду
  @eq:determinant-diagonal.
]
#corollary(of: [@lem:determinant-diagonal-reduction])[
  Матрицы $t_(i j)(lambda)$ вместе с матрицами $d(mu)$ составляют систему
  образующих группы $GL(n, T)$.
] <cor:determinant-general-linear-generators>
#lemma[
  Пусть $n > 1$, $alpha, beta in T^*$, $mu = alpha beta alpha^(-1) beta^(-1)$.
  Тогда $d(mu) in SL(n, T)$.
] <lem:determinant-diagonal-commutator>
#proof[
  В последовательности
  $
    mat(delim: "[", 1, 0; 0, 1), quad
    mat(delim: "[", 1, 0; alpha^(-1), 1), quad
    mat(delim: "[", 0, -alpha; alpha^(-1), 1), quad
    mat(delim: "[", 0, -alpha; alpha^(-1), beta^(-1)), \
    mat(delim: "[", alpha beta alpha^(-1), 0; alpha^(-1), beta^(-1)), quad
    mat(delim: "[", alpha beta alpha^(-1), 0; 1, beta^(-1)), quad
    mat(delim: "[", 0, -mu; 1, beta^(-1)), \
    mat(delim: "[", 0, -mu; 1, mu), quad
    mat(delim: "[", 1, 0; 1, mu), quad
    mat(delim: "[", 1, 0; 0, mu)
  $
  каждая матрица получается из предыдущей с помощью одной элементарной операции.
  Следовательно, $E_n$ при $n > 1$ можно с помощью элементарных операций
  привести к виду $d(mu)$. Отсюда и вытекает лемма.
]

=== Определитель матрицы над телом <ss:determinant-over-division-ring>

Пусть $overline(T)^*$ — фактор-группа группы $T^*$ по ее коммутанту. К группе
$overline(T)^*$ присоединим $overline(0)$ внешним образом:
$overline(0) overline(T)^* = overline(T)^* overline(0) = overline(0)$.
Полученную коммутативную полугруппу обозначим символом $overline(T)$. Если
$T^* arrow overline(T)^*$ — естественный гомоморфизм, то образ элемента
$alpha in T^*$ будем обозначать $overline(alpha)$. Расширяя это отображение,
положим $overline(alpha) = overline(0)$ для $alpha = 0$. Тогда для
$alpha, beta in T$
$
  overline(alpha beta) = overline(alpha) overline(beta) =
  overline(beta) overline(alpha) = overline(beta alpha).
$
Очевидно, что $overline(1)$ — единица полугруппы $overline(T)$. Наша цель —
доказать существование отображения
$ delta: T_n arrow overline(T), $ <eq:determinant-map>
удовлетворяющего трем условиям:
#emph[#enum(
  numbering: "I.",
  [Если матрица $b$ получается из матрицы $a$ умножением слева одной из строк на
    $alpha$, то
    $ delta(b) = overline(alpha) delta(a). $],
  [#source(83, printed: 80)
    Если матрица $b$ получается из матрицы $a$ прибавлением к одной строке
    другой, то
    $ delta(b) = delta(a). $],
  [$delta(E) = overline(1)$.],
)]
Если существует отображение $delta$, удовлетворяющее условиям I, II, III, то оно
обладает следующими свойствами:
#emph[#enum(
    numbering: "1)",
    [Если $s in SL(n, T)$, то $delta(s a) = delta(a)$.],
    [Если $a = s d(mu)$, $s in SL(n, T)$, то $delta(a) = overline(mu)$.],
    [Если какая-либо строка матрицы $a$ состоит из нулей, то
      $delta(a) = overline(0)$.],
    [$a in T_n without GL(n, T) arrow.l.r.double delta(a) = overline(0)$
      (здесь $arrow.l.r.double$, как обычно, — знак эквивалентности).],
    [$delta(a b) = delta(a) delta(b)$.],
    [Если матрица $b$ получается из матрицы $a$ транспозицией двух строк, то
      $delta(b) = overline(-1) delta(a)$.],
  )
]
#proof[
  1) Так как $s$ — произведение элементарных матриц вида $t_(i j)(lambda)$, то
  достаточно показать, что
  $
    delta(t_(i j)(lambda) a) = delta(a).
  $ <eq:determinant-elementary-invariance>
  Пусть $lambda != 0$, а матрица $b$ получается из матрицы $a$ заменой $j$-й
  строки $a_j$ строкой $lambda a_j$. Тогда, согласно I,
  $delta(b) = overline(lambda) delta(a)$. С другой стороны, если матрица $c$
  получается из матрицы $b$ прибавлением к $i$-й строке $j$-й, то
  $
    delta(c) = delta(b) = overline(lambda) delta(a) =
    overline(lambda) (delta(t_(i j)(lambda) a)).
  $
  <eq:determinant-scaled-elementary-invariance>
  Так как $lambda in T^*$, то @eq:determinant-scaled-elementary-invariance
  $arrow.r.double$ @eq:determinant-elementary-invariance. 2) вытекает из 1), I и
  III. 3) следует из I. 4) Пусть
  $ a in T_n without GL(n, T). $ <eq:determinant-singular-matrix>
  Тогда, в силу леммы~@lem:matrix-invertible-rows, какая-либо строка этой
  матрицы есть левая линейная комбинация других ее строк. Поэтому в группе
  $SL(n, T)$ есть такая матрица $s$, что матрица $s a$ содержит нулевую строку.
  Поэтому $delta(a) = delta(s a) = overline(0)$. Таким образом,
  @eq:determinant-singular-matrix влечет $delta(a) = overline(0)$. Обратная
  импликация следует из 2) и леммы~@lem:determinant-diagonal-reduction. 5) Если
  матрица $a$ необратима, то, в силу леммы~@lem:matrix-invertible-columns, ее
  столбцы линейно зависимы справа. Столбцы
  #source(84, printed: 81)
  матрицы $a b$ — правые линейные комбинации столбцов матрицы $a$. По теореме
  Штейница они также линейно зависимы и, значит, матрица $a b$ необратима. Тогда
  $ delta(a b) = overline(0) = delta(a) delta(b). $
  Пусть теперь $a in GL(n, T)$. Тогда, в силу
  леммы~@lem:determinant-diagonal-reduction,
  $
    a = s d(mu), quad s in SL(n, T), \
    delta(a b) = delta(s d(mu) b) = delta(d(mu) b).
  $
  Матрица $d(mu) b$ получается из $b$ после умножения последней строки слева на
  $mu$. Поэтому
  $ delta(d(mu) b) = overline(mu) delta(b) = delta(a) delta(b). $
  6) следует из 1) и I.
]
#theorem[
  Существует единственное отображение @eq:determinant-map, удовлетворяющее
  условиям I, II, III. Это отображение — сюръективный гомоморфизм.
] <th:determinant-existence-uniqueness>
#proof[
  Из свойств 2) и 4) вытекает, что существует не более одного отображения
  @eq:determinant-map, удовлетворяющего условиям I, II, III. Поэтому достаточно
  построить такое отображение и показать, что оно — сюръективный гомоморфизм.
  Воспользуемся индукцией по числу $n$. Для $n = 1$ положим
  $delta(a) = overline(a)$. Условия I, II, III, очевидно, выполняются. Пусть
  теперь $n > 1$ и уже построено отображение
  $ delta: T_(n-1) arrow overline(T), $
  удовлетворяющее условиям I, II, III. Построим отображение @eq:determinant-map.
  Пусть $a in T_n$. Если матрица $a$ необратима, то положим
  $ delta(a) = overline(0). $
  Если же $a$ обратима, то ее строки $a_1, dots.c, a_n$ составляют базис
  пространства $T_L^n$. Следовательно, существует единственный вектор
  $(lambda_1, dots.c, lambda_n) in T^n$ такой, что
  $ sum_(nu=1)^n lambda_nu a_nu = (1, 0, dots.c, 0). $
  <eq:determinant-row-unit-relation>
  Строку $a_i$ запишем в виде
  $ a_i = (alpha_(i 1), b_i), quad b_i in T_L^(n-1). $
  #source(85, printed: 82)
  Тогда из @eq:determinant-row-unit-relation получим
  $ sum_(nu=1)^n lambda_nu b_nu = (0, dots.c, 0). $
  <eq:determinant-row-tail-relation>
  Пусть
  $ f = mat(delim: "[", b_1; b_2; dots.v; b_n), $
  а $c_i in T_(n-1)$ получается из матрицы $f$ вычеркиванием $i$-й строки. Если
  $lambda_i != 0$, $lambda_j != 0$ и $i != j$, то введем еще две матрицы $g$ и
  $h$ из $T_(n-1)$ следующим образом: $g$ получается из $c_i$ заменой $b_j$ на
  $lambda_j b_j$, а $h$ — заменой $b_j$ на $b_i$. Тогда, согласно I,
  $ delta(c_i) = overline(lambda_j^(-1)) delta(g). $
  Прибавив теперь к строке $lambda_j b_j$ матрицы $g$ каждую из других строк
  $b_nu$, умноженную слева на $lambda_nu$, получим, в силу
  @eq:determinant-row-tail-relation, вместо строки $lambda_j b_j$ строку
  $-lambda_i b_i$. Следовательно,
  $ delta(g) = overline(-lambda_i) delta(h). $
  Отсюда
  $ delta(c_i) = overline(lambda_j^(-1)) overline(-lambda_i) delta(h). $
  <eq:determinant-minor-relation>
  Заметим теперь, что матрицу $h$ можно получить из матрицы $c_j$ перестановкой
  строк. Подсчитав число нужных для этого транспозиций, найдем
  $ delta(h) = overline((-1)^(j-i-1)) delta(c_j). $
  Отсюда и из @eq:determinant-minor-relation
  $
    overline((-1)^(i+1) lambda_i^(-1)) delta(c_i) =
    overline((-1)^(j+1) lambda_j^(-1)) delta(c_j).
  $
  Последнее равенство показывает, что величина
  $ overline((-1)^(i+1) lambda_i^(-1)) delta(c_i) $
  принимает одно и то же значение для всех таких $i$, что $lambda_i != 0$.
  #source(86, printed: 83)
  Положим
  $
    delta(a) = overline((-1)^(i+1) lambda_i^(-1)) delta(c_i),
    quad lambda_i != 0.
  $ <eq:determinant-recursive-definition>
  Итак, мы построили отображение @eq:determinant-map: $delta(a) = overline(0)$,
  _если матрица $a$ необратима, для обратимой матрицы $a$ $delta(a)$
  определяется формулой_ @eq:determinant-recursive-definition. Покажем теперь,
  что это отображение удовлетворяет условиям I, II, III. Пусть $a in T_n$,
  $mu in T^*$, а матрица $b$ получается из матрицы $a$ умножением $i$-й строки
  слева на $mu$. Если матрица $a$ необратима, то необратима и $b$ и
  $ delta(b) = overline(0) = overline(mu) delta(a). $
  Если же $a$ обратима, то обратима и $b$ и, значит, $delta(a)$ и $delta(b)$
  надо вычислять по формуле @eq:determinant-recursive-definition. Очевидно, при
  переходе от $delta(a)$ к $delta(b)$ множитель $lambda_i$ надо заменить на
  $lambda_i mu^(-1)$, а другие $lambda_nu$ оставить прежними. Если
  $lambda_i != 0$, то
  $
    delta(b) = overline((-1)^(i+1) mu lambda_i^(-1)) delta(c_i) =
    overline(mu) delta(a),
  $
  ибо $c_i$ при переходе от $a$ к $b$ не меняется. Если же
  $ lambda_i = 0, quad lambda_nu != 0, $
  то $delta(c_nu)$ при переходе от $a$ к $b$ умножается на $overline(mu)$ и,
  значит,
  $ delta(b) = overline(mu) delta(a). $
  Пусть теперь матрица $b$ получается из матрицы $a$ заменой строки $a_i$ на
  строку $a_i + a_j$. Если $a$ необратима, то и $b$ необратима и
  $delta(b) = overline(0) = delta(a)$. Если же матрица $a$ обратима, то обратима
  и $b$. Так как $lambda_i (a_i + a_j) + (lambda_j - lambda_i) a_j
  = lambda_i a_i + lambda_j a_j$, то при переходе от $a$ к $b$ $lambda_j$
  заменяется на $lambda_j - lambda_i$, а другие $lambda_nu$ не изменяются.
  Очевидно, и $delta(c_nu)$ с $nu != j$ не изменяются при этом переходе.
  Следовательно, если $lambda_nu != 0$, то
  $ delta(a) = overline((-1)^(nu+1) lambda_nu^(-1)) delta(c_nu) = delta(b). $
  Если же всегда при $nu != j$ $lambda_nu = 0$, то, согласно
  @eq:determinant-row-tail-relation, $lambda_j b_j = (0, dots.c, 0)$,
  $b_j = (0, dots.c, 0)$. Поэтому при переходе от матрицы $a$ к матрице $b$
  строка $b_i$ переходит в $b_i + b_j = b_i$, т. е. матрица $c_j$ не изменяется.
  Так как $lambda_i = 0$, то $lambda_j$ также не изменяется и снова
  $delta(b) = delta(a)$. Остается проверить условие III. Пусть $a = E_n$. Тогда
  $lambda_1 = 1$, $lambda_nu = 0$ для $nu > 1$, $c_1 = E_(n-1)$. По формуле
  @eq:determinant-recursive-definition находим
  $delta(E_n) = delta(a) = delta(E_(n-1)) = 1$.
  #source(87, printed: 84)
  Итак, отображение $delta$ удовлетворяет условиям I, II, III. Согласно 5)
  $delta$ — гомоморфизм. Сюръективность отображения $delta$ следует из 2) и 4).
]
_Если тело $T$ коммутативно_ (при этом $overline(T)^* = T^*$ и можно считать
$overline(T) = T$), _то $delta(a)$ совпадает с обычным определителем_ $det a$
матрицы $a$ над полем. В самом деле, пусть $a = s d(mu)$, $s in SL(n, T)$.
Тогда, очевидно, $det a = mu$. С другой стороны, $delta(a) = overline(mu) = mu$.
Будем теперь в случае произвольного тела $T$ называть $delta(a)$ _определителем
матрицы_ $a in T_n$ и обозначать $det a$.
#idx("Определитель матрицы над телом")
Рассмотрим примеры.
#enum(
  [Пусть
    $
      a = mat(
        delim: "[", alpha_(1 1), mat(delim: #none, 0, dots.c, 0);
        mat(delim: #none, alpha_(2 1); dots.v; alpha_(n 1)), A_(n-1)
      )
      in GL(n, T).
    $
    Тогда, по формуле @eq:determinant-recursive-definition,
    $ det a = overline(alpha_(1 1)) det A_(n-1). $
    Следовательно, для
    $
      a = mat(
        delim: "[", alpha_(1 1), 0, dots.c, 0;
        alpha_(2 1), alpha_(2 2), dots.c, 0;
        dots.v, dots.v, , dots.v;
        alpha_(n 1), alpha_(n 2), dots.c, alpha_(n n)
      )
    $
    $ det a = overline(alpha_(1 1) dots.c alpha_(n n)). $],
  [Пусть $c in GL(n, T)$ — мономиальная матрица (т. е. матрица, имеющая в каждой
    строке и в каждом столбце по одному ненулевому элементу),
    $ alpha_(i_1 1), dots.c, alpha_(i_n n) $
    — все ее ненулевые элементы. Тогда
    $ det c = overline((-1)^t alpha_(i_1 1) dots.c alpha_(i_n n)), $
    где $t$ — число инверсий в перестановке $i_1, i_2, dots.c, i_n$.],
)
#source(88, printed: 85)
#theorem[
  При $n >= 2$ $SL(n, T)$ — множество всех матриц из $T_n$ с определителем,
  равным $overline(1)$.
] <th:determinant-special-linear-kernel>
#proof[
  Если $a in SL(n, T)$, то $det a = overline(1)$ в силу 1) и III. Пусть теперь
  $det a = overline(1)$. Тогда, согласно 4), $a$ — обратимая матрица и,
  следовательно, $a = s d(mu)$, где $s in SL(n, T)$,
  $overline(mu) = overline(1)$. Отсюда вытекает, что
  $ mu = mu_1 dots.c mu_k, $
  где $mu_j$ — коммутатор в $T^*$. В силу
  леммы~@lem:determinant-diagonal-commutator $d(mu_j) in SL(n, T)$ и, значит,
  $ d(mu) = d(mu_1) dots.c d(mu_k) in SL(n, T), quad a in SL(n, T). $
]
Очевидно, что
$ delta(GL(n, T)) = overline(T)^*. $
Отсюда и из теоремы~@th:determinant-special-linear-kernel вытекает #theorem[
  Если $n >= 2$, то $SL(n, T)$ — инвариантная подгруппа группы $GL(n, T)$,
  фактор-группа по которой изоморфна $overline(T)^*$.
] <th:determinant-general-linear-abelian-quotient>
#theorem[
  Пусть $n > 2$, либо $n = 2$, но $T != GF(2)$. Тогда $SL(n, T)$ — коммутант
  группы $GL(n, T)$.
] <th:determinant-general-linear-derived-subgroup>
#proof[
  Согласно теореме~@th:determinant-general-linear-abelian-quotient группа
  $SL(n, T)$ содержит коммутант группы $GL(n, T)$. В силу же
  теоремы~@th:matrix-special-linear-perfect и
  следствия~@cor:matrix-field-elementary-commutators $SL(n, T)$ содержится в
  коммутанте.
]
#corollary[
  При $n >= 2$ всякая подгруппа в $GL(n, T)$, содержащая $SL(n, T)$,
  инвариантна.
] <cor:determinant-special-linear-overgroups-normal>
Если $M$ — правое пространство над телом $T$, а $h$ — эндоморфизм этого
пространства, то положим $det h = det a$, где $a$ — матрица эндоморфизма $h$ в
некотором базисе. Так как в любом другом базисе матрица эндоморфизма $h$ имеет
вид $c^(-1) a c$ и $det(c^(-1) a c) = det a$, то $det h$ не зависит от выбора
базиса. $SL(M)$ можно теперь определить как группу всех автоморфизмов
пространства $M$ с определителем, равным $overline(1)$.
