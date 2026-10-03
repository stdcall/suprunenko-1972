#import "main-defs.typ": *
#import "statements.typ": *

#heading(level: 2)[
  Нормальные делители группы $GL(n, ZZ)$ при $n > 2$. Подгруппы конечного
  индекса
] <sec:integer-linear-group>

=== Предварительные леммы <ss:integer-preliminary-lemmas>
Пусть сперва $Delta$ — произвольное ассоциативное кольцо с единицей. Докажем две
леммы (см. Басс~@bib:Bass1964a). #lemma[
  Пусть $n > 2$, $H$ — подгруппа в $GL(n, Delta)$, нормализуемая группой
  $SL(n, Delta)$ и удовлетворяющая одному из следующих условий#footnote[
    См. конец §~@sec:matrix-representation.
  ]:

  (i) $H inter chevron.l E_(n - 1), Delta^(n - 1) chevron.r != chevron.l E_n
  chevron.r$;

  (ii) $H inter Z(Delta)^* chevron.l E_(n - 1), Delta^(n - 1) chevron.r
  subset.not Z(Delta)^* E_n$, где $Z(Delta)^*$ — мультипликативная группа центра
  кольца $Delta$;

  (iii) существуют такие $h in H$, $mu in Z(Delta)^*$, что матрица $h - mu E_n$
  имеет нулевую строку или нулевой столбец, но $h - mu E_n != 0$;

  (iv) существует такая матрица $h in H$, $h != nu E_n$, $nu in Z(Delta)^*$, что
  при всяком $delta in Delta$ матрицы $t_12(delta)$ и $h$ перестановочны.

  Тогда
  $ H supset E(n, Delta, N), quad N != (0). $
] <lem:integer-elementary-subgroup-criteria>
#proof[
  #source(106, printed: 103)
  (i) Очевидно, имеет место равенство
  $
    H inter chevron.l E_(n - 1), Delta^(n - 1) chevron.r
    = A = chevron.l E_(n - 1), B chevron.r,
  $
  где $B != (0)$ — подгруппа аддитивной группы модуля $Delta^(n - 1)$. Так как
  $H$ нормализуется группой
  $SL(n, Delta) supset chevron.l SL(n - 1, Delta), (0) chevron.r$ и
  $chevron.l E_(n - 1), Delta^(n - 1) chevron.r$ нормализуется группой
  $chevron.l SL(n - 1, Delta), (0) chevron.r$, то и
  $A = chevron.l E_(n - 1), B chevron.r$ нормализуется группой
  $chevron.l SL(n - 1, Delta), (0) chevron.r$. Согласно
  леммам~@lem:matrix-special-linear-additive-span и
  @lem:matrix-invariant-additive-subgroups
  $ B = Phi^(n - 1), $
  $Phi != 0$ — левый идеал кольца $Delta$. Поэтому для $phi in Phi$
  $t_(1 n)(phi) in A subset H$. Тогда по
  лемме~@lem:stable-elementary-level-ideal
  $ H supset E(n, Delta, N), quad N != (0). $
  (ii) Пусть
  $
    mu in Z(Delta)^*, quad d = mu chevron.l E_(n - 1), a chevron.r in H,
    quad a != (0).
  $
  Тогда для $s in SL(n - 1, Delta)$
  $
    chevron.l s, 0 chevron.r d chevron.l s, 0 chevron.r^(-1)
    = mu chevron.l E_(n - 1), s a chevron.r = d_1 in H.
  $
  Очевидно, матрицу $s$ можно выбрать так, что $s a != a$. Тогда
  $
    d d_1^(-1) != E_n, quad
    d d_1^(-1) in H inter chevron.l E_(n - 1), Delta^(n - 1) chevron.r,
  $
  т. е. группа $H$ удовлетворяет условию (i).

  (iii) Можно считать, что матрица $h - mu E_n$ имеет нулевую строку,
  $ h in H, quad mu in Z(Delta)^*, quad h != mu E_n. $
  В самом деле, если бы столбец матрицы $h - mu E_n$ был нулевым, то мы перешли
  бы к группе $attach(H, tl: t)$ над противоположным кольцом $Delta^("op")$,
  получающейся из $H$ транспонированием всех ее матриц, так как
  $attach(H, tl: t)$ нормализуется группой $SL(n, Delta^("op"))$, а
  $attach(E, tl: t)(n, Delta, N) = E(n, Delta^("op"), N^("op"))$, где $N^("op")$
  — тот же идеал в противоположном кольце. Итак, пусть одна из строк матрицы
  $h - mu E_n$ нулевая. Трансформируя $h - mu E_n$ элементом из группы
  $SL(n, Delta)$, можно добиться того, чтобы нулевой была последняя строка.
  Поэтому можно считать, что $h in Z(Delta)^* Aff(n - 1, Delta)$. Рассмотрим
  пересечение
  $ H inter Z(Delta)^* Aff(n - 1, Delta) = A. $
  #source(107, printed: 104)
  Так как $h != mu E_n$, то $A subset.not Z(Delta)^* E_n$. Если
  $A subset Z(Delta)^* chevron.l E_(n - 1), Delta^(n - 1) chevron.r$, то группа
  $H$ удовлетворяет условию (ii). Если же
  $A subset.not Z(Delta)^* chevron.l E_(n - 1), Delta^(n - 1) chevron.r$, то
  рассмотрим взаимный коммутант
  $
    K & = (A, chevron.l E_(n - 1), Delta^(n - 1) chevron.r) \
      & = (A, Z(Delta)^* chevron.l E_(n - 1), Delta^(n - 1) chevron.r).
  $
  Ясно, что $K subset H$, ибо
  $chevron.l E_(n - 1), Delta^(n - 1) chevron.r subset SL(n, Delta)$. Согласно
  теореме~@th:transvection-centralizer
  $Z(Delta)^* chevron.l E_(n - 1), Delta^(n - 1) chevron.r$ — максимальная
  абелева подгруппа в $GL(n, Delta)$, поэтому $K != chevron.l E_n chevron.r$.
  Очевидно,
  $ K = (A_1, chevron.l E_(n - 1), Delta^(n - 1) chevron.r), $
  где $A_1$ — некоторая подгруппа в $Aff(n - 1, Delta)$. Следовательно,
  $
    K subset chevron.l E_(n - 1), Delta^(n - 1) chevron.r,
    quad K != chevron.l E_n chevron.r,
  $
  т. е. группа $H$ удовлетворяет условию (i).

  (iv) Пусть $h in H$ и для любого $delta in Delta$
  $ t_12(delta) h = h t_12(delta). $
  Тогда первый столбец матрицы $h$ имеет вид
  $ mat(gamma; 0; dots.v; 0), quad gamma in Z(Delta)^*, $
  т. е. группа $H$ удовлетворяет условию (iii).
]
#lemma[
  Пусть $n > 2$, $H$ — подгруппа в $GL(n, Delta)$, нормализуемая группой
  $SL(n, Delta)$ и содержащая матрицу $h$, не принадлежащую центру группы
  $GL(n, Delta)$ и такую, что хотя бы один из ее элементов — нуль. Тогда
  $ H supset E(n, Delta, N), quad N != (0). $
] <lem:integer-noncentral-zero-entry>
#proof[
  Пусть $h = norm(gamma_(i j))$, $gamma_(k l) = 0$. Возможны два случая:
  $k != l$ и $k = l$. В первом случае, согласно
  лемме~@lem:matrix-signed-basis-swap, в группе $SL(n, Delta)$ есть такая
  матрица $c$, что
  $ c h c^(-1) = norm(alpha_(i j)), quad alpha_(n 1) = 0. $
  #source(108, printed: 105)
  Если же $k = l$, то в $SL(n, Delta)$ есть такая матрица $c$, что
  $ c h c^(-1) = norm(alpha_(i j)), quad alpha_11 = 0. $
  Следовательно, можно считать $gamma_(n 1) = 0$ или $gamma_11 = 0$. Учитывая
  лемму~@lem:integer-elementary-subgroup-criteria (iv), достаточно рассмотреть
  тот случай, когда есть такое $alpha in Delta$, что
  $ r = h t_12(alpha) h^(-1) t_12^(-1)(alpha) != E_n. $
  Очевидно, $r in H$. Далее,
  $ h t_12(alpha) h^(-1) = E_n + h e_12 alpha h^(-1) = E_n + u alpha v, $
  где $u$ — первый столбец матрицы $h$, а $v$ — вторая строка матрицы $h^(-1)$.
  Следовательно,
  $
    r & = t_12^(-1)(alpha) + u alpha v t_12^(-1)(alpha) \
      & = t_12^(-1)(alpha) + u c, quad c = alpha v t_12^(-1)(alpha).
  $
  Теперь рассмотрим отдельно два случая: 1) $gamma_(n 1) = 0$ и 2)
  $gamma_11 = 0$. Очевидно, в первом случае последняя строка матрицы $u c$
  нулевая. Следовательно, последняя строка матрицы $r$ имеет вид
  $[0 dots.c 0 1]$ и группа $H$ удовлетворяет условию (iii) предыдущей леммы.
  Если же $gamma_11 = 0$, то первая строка матрицы $r$ совпадает с первой
  строкой матрицы $t_12^(-1)(alpha)$, т. е. имеет вид $[1 -alpha 0 dots.c 0]$.
  Ясно, что $r = norm(rho_(i j))$ — нецентральный элемент и $rho_13 = 0$. Мы
  пришли к случаю, когда $k != l$.
]
Далее _$Delta$ — коммутативное евклидово кольцо_. #lemma[
  Для произвольного столбца
  $ a = mat(alpha_1; dots.v; alpha_n) in Delta^n, quad n > 1, $
  в группе $SL(n, Delta)$ есть такая матрица $s$, что
  $
    s a = mat(mu; 0; dots.v; 0), quad
    mu Delta = alpha_1 Delta + dots.c + alpha_n Delta.
  $
] <lem:integer-euclidean-column-reduction>
#proof[
  #source(109, printed: 106)
  Если $a = (0)$, то $mu = 0$, $s = E_n$. Пусть теперь $a != (0)$. Очевидно,
  $
    t_(i j)(delta) a = mat(
      alpha_1; dots.v; alpha_(i - 1);
      alpha_i + delta alpha_j; alpha_(i + 1); dots.v; alpha_n
    ).
  $
  <eq:integer-elementary-column-operation>
  Пусть $O$ — орбита группы $SL(n, Delta)$, содержащая столбец $a$. Среди
  отличных от нуля координат векторов орбиты $O$ пусть $mu$ — наименьшая по
  норме. Если $b$ — вектор из $O$, одна из координат которого есть $mu$, то, в
  силу @eq:integer-elementary-column-operation, все его координаты делятся на
  $mu$. Значит, $O$ содержит вектор
  $ mat(0; dots.v; 0; mu; 0; dots.v; 0), $
  а с ним и вектор
  $ mat(mu; 0; dots.v; 0). $
  Кроме того, из @eq:integer-elementary-column-operation следует, что для
  $s in SL(n, Delta)$ координаты векторов $a$ и $s a$ порождают один и тот же
  идеал кольца $Delta$. Значит, $alpha_1 Delta + dots.c + alpha_n Delta = mu
  Delta$.
]
#source(110, printed: 107)
#corollary(of: [@lem:integer-euclidean-column-reduction])[
  Векторы $a$ и $b$ из $Delta^n$ тогда и только тогда входят в одну орбиту
  группы $SL(n, Delta)$, когда координаты вектора $a$ и координаты вектора $b$
  порождают один и тот же идеал кольца $Delta$.
] <cor:integer-euclidean-column-orbits>
#proof[
  Необходимость, очевидно, следует из
  леммы~@lem:integer-euclidean-column-reduction. Докажем достаточность. Пусть
  $ a = mat(alpha_1; dots.v; alpha_n), quad b = mat(beta_1; dots.v; beta_n), $
  $
    alpha_1 Delta + dots.c + alpha_n Delta = beta_1 Delta + dots.c + beta_n
    Delta.
  $
  Тогда, согласно лемме~@lem:integer-euclidean-column-reduction, в группе
  $SL(n, Delta)$ есть такие матрицы $s_1$ и $s_2$, что
  $
    s_1 a = mat(mu_1; 0; dots.v; 0), quad s_2 b = mat(mu_2; 0; dots.v; 0),
    quad (mu_1) = (mu_2).
  $
  Если $mu_1 = 0$, то $mu_2 = 0$, $a = b = 0$. Пусть $mu_1 != 0$. Тогда
  $ mu_2 = epsilon mu_1, quad epsilon in Delta^*. $
  Пусть $O(a)$ и $O(b)$ — орбиты группы $SL(n, Delta)$, содержащие,
  соответственно, $a$ и $b$. Далее,
  $
    t_21(epsilon) mat(mu_1; 0; dots.v; 0)
    = mat(mu_1; mu_2; 0; dots.v; 0) in O(a);
  $
  $mu_1 = epsilon^(-1) mu_2$, $epsilon^(-1) in Delta^*$. Следовательно,
  $ mat(mu_2; 0; dots.v; 0) in O(a), $
  т. е. $O(a) = O(b)$.
]
#source(111, printed: 108)
#lemma[
  Пусть $n > 2$, $h = norm(gamma_(i j)) in Delta_n$. Тогда в группе
  $SL(n, Delta)$ найдется такая матрица $s$, что
  $ s h s^(-1) = g = norm(beta_(i j)), $
  где
  $
    mat(beta_21; beta_31; dots.v; beta_(n 1)) = mat(mu; 0; dots.v; 0), quad
    mu Delta = gamma_21 Delta + dots.c + gamma_(n 1) Delta, quad beta_11 =
    gamma_11.
  $
  <eq:integer-conjugate-first-column>
] <lem:integer-euclidean-conjugate-column>
#proof[
  Согласно лемме~@lem:integer-euclidean-column-reduction найдется такая матрица
  $s_1 in SL(n - 1, Delta)$, что
  $ s_1 mat(gamma_21; dots.v; gamma_(n 1)) = mat(mu; 0; dots.v; 0). $
  Полагая
  $ s = diag[1, s_1], $
  получим равенства @eq:integer-conjugate-first-column, $s in SL(n, Delta)$.
]
#theorem[
  Пусть $n > 2$, $H$ — подгруппа в $GL(n, Delta)$, нормализуемая группой
  $SL(n, Delta)$ и не содержащаяся в группе $Z(Delta)^* E_n$. Тогда
  $H supset E(n, Delta, N)$ для некоторого ненулевого идеала $N$ кольца $Delta$.
] <th:integer-euclidean-normalized-subgroups>
#proof[
  Пусть $g in H$ и $g in.not Z(Delta)^* E_n$. Тогда, согласно
  лемме~@lem:integer-euclidean-conjugate-column, в группе $H$ есть матрица
  $ h = norm(gamma_(i j)) = s g s^(-1), quad s in SL(n, Delta), $
  такая, что $gamma_(n 1) = 0$. Ясно, что $h in.not Z(Delta)^* E_n$. Из
  леммы~@lem:integer-noncentral-zero-entry тогда следует, что
  $H supset E(n, Delta, N)$, $N != (0)$.
]

=== Группа $CSL(n, ZZ, N)$ <ss:integer-special-congruence-group>
Пусть $Delta$ — ассоциативное кольцо с единицей, а $N$ — его двусторонний идеал.
Введем группу $CSL(n, Delta, N)$, положив
$ CSL(n, Delta, N) = CL(n, Delta, N) inter SL(n, Delta). $
Очевидно, $CSL(n, Delta, N)$ — нормальный делитель в $SL(n, Delta)$ и в
$GL(n, Delta)$. Из определения группы $CSL(n, Delta, N)$ следует включение
$E(n, Delta, N) subset CSL(n, Delta, N)$.
#idx("Группа", "CSL(n, Z, N)")

Ниже будем рассматривать случай, когда $Delta$ совпадает с кольцом $ZZ$ целых
рациональных чисел. По
#source(112, printed: 109)
определению $SL(n, ZZ)$ — группа матриц, порожденная всеми элементарными
матрицами
$ t_(i j)(lambda), quad lambda in ZZ. $
Так как
$ t_(i j)(lambda) = (t_(i j)(1))^lambda, $
то _группа $SL(n, ZZ)$ порождается $n (n - 1)$ элементарными матрицами вида
$t_(i j)(1)$, $i, j = 1, dots.c, n$_. #theorem[
  $SL(n, ZZ)$ есть группа всех $n times n$-матриц над кольцом $ZZ$ с
  определителем, равным $1$.
] <th:integer-special-linear-determinant-one>
#proof[
  Так как $det t_(i j)(lambda) = 1$, то $det g = 1$ для любой матрицы
  $g in SL(n, ZZ)$. С другой стороны, пусть $h in ZZ_n$ и $det h = 1$. С помощью
  элементарных преобразований, т. е. умножая справа или слева на элементарные
  матрицы, матрицу $h$ можно привести к виду
  $
    t_1 h t_2 = diag[plus.minus 1, dots.c, plus.minus 1] = b,
    quad t_1, t_2 in SL(n, ZZ),
  $
  где $-1$ фигурирует на диагонали матрицы $b$ четное число раз. Покажем, что
  $ b in SL(n, ZZ). $
  Для этого рассмотрим матрицу $c = diag[-1, 1, dots.c, 1, -1]$. Применяя к ней
  элементарные преобразования, будем последовательно получать
  $
    mat(
      -1, 0, dots.c, 0, 1; 0, 1, dots.c, 0, 0;
      dots.v, dots.v, dots.c, dots.v, dots.v; 0, 0, dots.c, 1, 0;
      0, 0, dots.c, 0, -1
    ), quad
    mat(
      0, 0, dots.c, 0, 1; 0, 1, dots.c, 0, 0;
      dots.v, dots.v, dots.c, dots.v, dots.v; 0, 0, dots.c, 1, 0;
      -1, 0, dots.c, 0, -1
    ),
  $
  $
    mat(
      0, 0, dots.c, 0, 1; 0, 1, dots.c, 0, 0;
      dots.v, dots.v, dots.c, dots.v, dots.v; 0, 0, dots.c, 1, 0;
      -1, 0, dots.c, 0, 0
    ), quad
    mat(
      1, 0, dots.c, 0, 1; 0, 1, dots.c, 0, 0;
      dots.v, dots.v, dots.c, dots.v, dots.v; 0, 0, dots.c, 1, 0;
      -1, 0, dots.c, 0, 0
    ),
  $
  $
    mat(
      1, 0, dots.c, 0, 0; 0, 1, dots.c, 0, 0;
      dots.v, dots.v, dots.c, dots.v, dots.v; 0, 0, dots.c, 1, 0;
      -1, 0, dots.c, 0, 1
    ), quad E_n.
  $
  #source(113, printed: 110)
  Отсюда вытекает, что $c in SL(n, ZZ)$. Следовательно, и $h in SL(n, ZZ)$.
]
Рассмотрим теперь $CSL(n, ZZ, N) = CL(n, ZZ, N) inter SL(n, ZZ)$. На множестве
$CSL(n, ZZ, N)$ определим бинарное отношение $R$, положив для
$g, h in CSL(n, ZZ, N)$ $g R h$, если $h$ получается из $g$ применением
конечного числа операций трех следующих видов: умножение на элемент из группы
$E(n, ZZ, N)$ справа или слева, трансформирование элементом из $SL(n, ZZ)$.
Очевидно, _$R$ — отношение эквивалентности_. #lemma[
  (Бреннер~@bib:Brenner1960.) Пусть $n > 2$. Тогда для любой матрицы
  $a = norm(alpha_(i j)) in CSL(n, ZZ, N)$ существует такая матрица
  $
    b = diag[c, 1], quad c in CSL(n - 1, ZZ, N),
  $ <eq:integer-congruence-block-reduction>
  что $a R b$.
] <lem:integer-brenner-congruence-reduction>
#proof[
  Если $N = ZZ$, то $CL(n, ZZ, N) = GL(n, ZZ)$,
  $CSL(n, ZZ, N) = SL(n, ZZ) = E(n, ZZ, N)$ и лемма тривиальна. Тривиальна она и
  при $N = (0)$, ибо
  $CL(n, ZZ, (0)) = CSL(n, ZZ, (0)) = E(n, ZZ, (0)) = chevron.l E_n chevron.r$.
  Пусть теперь $N = (nu)$, $nu in ZZ$, $nu > 1$. Лемма почти очевидна, если при
  некотором $i$, $1 <= i <= n$, $alpha_(i i) = 1$. В самом деле, при $k != i$
  $alpha_(k i) in N$ и, значит,
  $ t_(k i)(alpha_(k i)) in E(n, ZZ, N). $
  С другой стороны, пусть
  $ d = t_(k i)(-alpha_(k i)) a. $
  Ясно, что на позиции $(k, i)$ матрицы $d$ расположен нуль. Таким образом,
  умножая матрицу $a$ слева на матрицы из группы $E(n, ZZ, N)$, можно обратить в
  нуль все недиагональные элементы $i$-го столбца. Таким же приемом можно
  обратить в нуль все недиагональные элементы $i$-й строки. Наконец, согласно
  лемме~@lem:matrix-signed-basis-swap, в группе $SL(n, ZZ)$ есть матрица,
  трансформирующая полученную матрицу к виду
  @eq:integer-congruence-block-reduction.

  Пусть теперь матрица $r = norm(rho_(i j)) in CSL(n, ZZ, N)$ удовлетворяет
  условиям
  $ (rho_21 nu^(-1), rho_32 nu^(-1)) = 1, quad rho_31 = 0 $
  <eq:integer-brenner-coprime-entries>
  (здесь в левой части первого равенства используется обычная запись наибольшего
  общего делителя двух
  #source(114, printed: 111)
  чисел). Тогда существует такая матрица $r_1$ с $1$ на позиции $(2, 2)$, что
  $r R r_1$. В самом деле, $rho_22 = 1 + nu lambda$, а из
  @eq:integer-brenner-coprime-entries вытекает существование таких целых
  $delta_1$ и $delta_2$, что
  $
    nu lambda = rho_21 delta_1 + rho_32 delta_2.
  $ <eq:integer-brenner-bezout-identity>
  Если теперь
  $ t = t_12(delta_1) t_23(-delta_2), quad r_1 = t r t^(-1), $
  то $r R r_1$ и, в силу @eq:integer-brenner-bezout-identity, на позиции
  $(2, 2)$ матрицы $r_1$ расположена $1$.

  Для доказательства леммы остается показать существование матрицы
  $ r = norm(rho_(i j)), $
  удовлетворяющей условиям @eq:integer-brenner-coprime-entries и такой, что
  $a R r$. При этом можно считать $alpha_11 != plus.minus 1$. Тогда наибольший
  общий делитель недиагональных элементов первого столбца матрицы $a$ имеет вид
  $mu = lambda nu > 0$. Так как $det a = 1$, то
  $ (alpha_11, lambda) = 1. $
  Согласно лемме~@lem:integer-euclidean-conjugate-column матрица $a$ сопряжена в
  группе $SL(n, ZZ)$ с матрицей
  $
    f = norm(gamma_(i j)), quad gamma_11 = alpha_11, quad gamma_21 = lambda nu,
    quad gamma_(i 1) = 0 "для" i > 2.
  $
  Очевидно, что существует $i > 1$ такое, что $gamma_(3 i) != 0$. Поэтому при
  $gamma_32 = 0$ умножим $f$ справа на $t_(i 2)(nu)$ для такого $i > 2$. Это не
  меняет первого столбца и дает $gamma_32 != 0$. Таким образом, можно считать
  $ gamma_32 != 0. $
  Так как
  $ (gamma_11, lambda) = (alpha_11, lambda) = 1, $
  то, по теореме Дирихле о простых числах в арифметической прогрессии,
  существует такое $gamma in ZZ$, что
  $ (gamma_11 gamma + lambda, gamma_32 nu^(-1)) = 1. $
  Положим
  $ r = norm(rho_(i j)) = t_21(gamma nu) f. $
  Тогда $f R r$ и
  $
    rho_21 = gamma_21 + gamma_11 gamma nu = lambda nu + gamma_11 gamma nu
    = (gamma_11 gamma + lambda) nu,
  $
  $ rho_32 = gamma_32, quad rho_31 = 0. $
  В силу выбора $gamma$
  $ (rho_32 nu^(-1), rho_21 nu^(-1)) = 1. $
  Следовательно, $a R r$ и $r$ удовлетворяет условиям
  @eq:integer-brenner-coprime-entries.
]
#source(115, printed: 112)
#lemma[
  Пусть $n > 2$. Тогда истинна следующая импликация:
  $
    E(n, ZZ, N) != CSL(n, ZZ, N) arrow.r.double
    E(n - 1, ZZ, N) != CSL(n - 1, ZZ, N).
  $
] <lem:integer-congruence-descent>
#proof[
  Пусть
  $ CSL(n, ZZ, N) != E(n, ZZ, N). $ <eq:integer-congruence-proper-elementary>
  Тогда $D = CSL(n, ZZ, N) without E(n, ZZ, N) != emptyset$. Пусть $a in D$ и
  $a R b$. Так как обе части неравенства
  @eq:integer-congruence-proper-elementary инвариантны в группе $SL(n, ZZ)$, то
  $b in D$. Согласно лемме~@lem:integer-brenner-congruence-reduction существует
  матрица $b$ вида $b = diag[c, 1]$, $a R b$. Так как $b in.not E(n, ZZ, N)$, то
  $c in.not E(n - 1, ZZ, N)$. Следовательно,
  $ c in CSL(n - 1, ZZ, N) without E(n - 1, ZZ, N). $
]

=== Совпадение групп $E(3, ZZ, N)$ и $CSL(3, ZZ, N)$
<ss:integer-three-dimensional-congruence-equality>
Введем естественный гомоморфизм
$ f: SL(3, ZZ) arrow.r SL(3, ZZ) \/ E(3, ZZ, N) $
и положим $Gamma = CSL(3, ZZ, N)$. #lemma[
  $f(Gamma)$ содержится в центре группы $Im f$.
] <lem:integer-three-dimensional-central-quotient>
#proof[
  Если $g R h$ и $f(h)$ принадлежит центру $C$ группы $Im f$, то
  $f(g) = f(h) in C$. Пусть $g in Gamma$. Тогда, согласно
  лемме~@lem:integer-brenner-congruence-reduction, существует такая матрица
  $ h = mat(alpha, beta, 0; gamma, delta, 0; 0, 0, 1) in Gamma, $
  что $g R h$. Рассмотрим
  $
    h_1 & = h t_13(1) h^(-1) t_13^(-1)(1) \
        & = mat(
            1, 0, alpha; 0, 1, gamma;
            0, 0, 1
          ) t_13(-1)
          = t_13(alpha - 1) t_23(gamma).
  $
  Так как $alpha - 1$, $gamma in N$, то $h_1 in E(3, ZZ, N)$. Таким же путем
  устанавливается принадлежность группе $E(3, ZZ, N)$ и других коммутаторов
  $tilde(h)$ вида
  $ h t_(i j)(1) h^(-1) t_(i j)^(-1)(1), $
  где $(i, j) != (1, 2)$ или $(2, 1)$. Поэтому $f(tilde(h)) = E(3, ZZ, N)$,
  $f(h)$ перестановочно с $f(t_(i j)(1))$. Далее,
  $ t_12(1) = t_13(1) t_32(1) t_13(-1) t_32(-1), $
  $ t_21(1) = t_23(1) t_31(1) t_23(-1) t_31(-1), $
  #source(116, printed: 113)
  так что группа $SL(3, ZZ)$ порождается матрицами $t_(i j)(1)$, где
  $(i, j) != (1, 2)$ или $(2, 1)$. Поэтому $f(h) in C$. Следовательно, и
  $f(g) in C$.
]
#lemma[
  Пусть
  $ x = mat(alpha, beta, 0; gamma, delta, 0; 0, 0, 1) in Gamma, quad y = f(x), $
  а $k >= 1$ — целое число. Тогда в группе $Gamma$ есть такая матрица $x_k$ вида
  $ x_k = mat(alpha, beta^k, 0; (-1)^(k + 1) gamma^k, delta_k, 0; 0, 0, 1), $
  что $f(x_k) = y^k$.
] <lem:integer-congruence-powered-entry>
#proof[
  Воспользуемся индукцией по числу $k$. Для $k = 1$ лемма верна, $x_1 = x$,
  $delta_1 = delta$. Пусть лемма верна для $k$, докажем ее справедливость для
  $k + 1$. Положим
  $
    overline(x) & = mat(0, 1, 0; 0, 0, -1; -1, 0, 0) x
                  mat(0, 1, 0; 0, 0, -1; -1, 0, 0)^(-1) \
                & = mat(delta, 0, -gamma; 0, 1, 0; -beta, 0, alpha).
  $
  Согласно лемме~@lem:integer-three-dimensional-central-quotient $f(x) in C$.
  Следовательно, $f(overline(x)) = y$. По индуктивному предположению
  $f(x_k overline(x)) = f(x_k) f(overline(x)) = y^(k + 1)$. Умножая матрицу
  $
    x_k overline(x) = mat(
      alpha delta, beta^k, -alpha gamma;
      (-1)^(k + 1) gamma^k delta, delta_k, (-1)^(k + 2) gamma^(k + 1);
      -beta, 0, alpha
    )
  $
  последовательно на элементарные матрицы из группы $E(3, ZZ, N)$, получим
  $
    x_k overline(x), quad mat(
      1, beta^k, 0;
      (-1)^(k + 1) gamma^k delta, delta_k, (-1)^(k + 2) gamma^(k + 1);
      -beta, 0, alpha
    ),
  $
  $
    mat(
      1, 0, 0;
      (-1)^(k + 1) gamma^k, delta_(k + 1), (-1)^(k + 2) gamma^(k + 1);
      -beta, beta^(k + 1), alpha
    ), quad
    mat(
      1, 0, 0; 0, delta_(k + 1), (-1)^(k + 2) gamma^(k + 1);
      0, beta^(k + 1), alpha
    ).
  $
  #source(117, printed: 114)
  Трансформируя последнюю матрицу элементом группы $SL(3, ZZ)$
  (лемма~@lem:matrix-signed-basis-swap), получим $x_(k + 1)$. По построению
  $f(x_(k + 1)) = y^(k + 1)$.
]
#lemma[
  Пусть
  $ x = mat(alpha, beta, 0; gamma, delta, 0; 0, 0, 1) in Gamma, $
  а $k$ таково, что $beta^k equiv epsilon (mod alpha)$, где
  $epsilon = plus.minus 1$. Тогда
  $ x^k in E(3, ZZ, N). $
] <lem:integer-congruence-power-triviality>
#proof[
  Рассмотрим $u_k = x_k t_12(lambda nu)$, $(nu) = N$:
  $
    u_k = mat(
      alpha, alpha lambda nu + beta^k, 0;
      gamma prime, delta prime, 0; 0, 0, 1
    ).
  $
  Так как $x in CSL(3, ZZ, N)$, то $alpha = 1 + mu nu$, $nu divides beta$.
  Следовательно,
  $ nu divides beta^k + epsilon mu nu. $
  С другой стороны,
  $
    beta^k = epsilon + rho alpha, quad
    beta^k + epsilon mu nu = epsilon + rho alpha + epsilon (alpha - 1)
    = (rho + epsilon) alpha.
  $
  Следовательно, $nu divides (rho + epsilon) alpha$, и так как
  $(nu, alpha) = 1$, то $nu divides rho + epsilon$. Тогда
  $nu alpha divides (rho + epsilon) alpha$, т. е.
  $ nu alpha divides beta^k + epsilon mu nu. $
  Значит, уравнение
  $ alpha lambda nu + beta^k = -epsilon mu nu $
  разрешимо в $ZZ$ относительно $lambda$. Подставив его решение в $u_k$, получим
  $ u_k = mat(alpha, -epsilon mu nu, 0; gamma prime, delta prime, 0; 0, 0, 1). $
  Далее,
  $
    t_21(-epsilon) u_k t_21(epsilon)
    = mat(
      1, -epsilon mu nu, 0; gamma prime prime, delta prime prime, 0; 0,
      0, 1
    ).
  $
  #source(118, printed: 115)
  Очевидно, последняя матрица принадлежит группе $E(3, ZZ, N)$. Следовательно,
  $ x_k in E(3, ZZ, N). $
  Согласно лемме~@lem:integer-congruence-powered-entry
  $ f(x^k) = f(x_k) = E(3, ZZ, N), quad x^k in E(3, ZZ, N). $
]
#lemma[
  (Меннике~@bib:Mennicke1965.) $CSL(3, ZZ, N) = E(3, ZZ, N)$.
] <lem:integer-mennicke-three-dimensional-equality>
#proof[
  Пусть $x in Gamma$. Покажем, что $x in E(3, ZZ, N)$. Так как при $x R y$
  $x in E(3, ZZ, N) arrow.l.r.double y in E(3, ZZ, N)$, то, в силу
  леммы~@lem:integer-brenner-congruence-reduction, можно считать, что
  $ x = mat(alpha, beta, 0; gamma, delta, 0; 0, 0, 1). $
  Если $beta = 0$, то $alpha = plus.minus 1$ и утверждение следует из
  леммы~@lem:integer-congruence-power-triviality при $k = 1$. Далее $beta != 0$.
  Для $tau_i in ZZ$
  $
    t_21^(-1)(tau_i) x t_21(tau_i)
    = mat(alpha + tau_i beta, beta, 0; gamma prime, delta prime, 0; 0, 0, 1)
    = x_i.
  $
  Если
  $ alpha_i = alpha + tau_i beta, $
  а $k_i$ — такое целое число, что
  $
    beta^(k_i) equiv plus.minus 1 (mod alpha_i),
  $ <eq:integer-mennicke-exponent-condition>
  то, согласно лемме~@lem:integer-congruence-power-triviality,
  $ x_i^(k_i) in E(3, ZZ, N). $
  Но
  $ x_i^(k_i) = t_21^(-1)(tau_i) x^(k_i) t_21(tau_i), $
  так что $x_i^(k_i) R x^(k_i)$ и, значит,
  $ x^(k_i) in E(3, ZZ, N). $ <eq:integer-mennicke-elementary-powers>
  Пусть теперь $i = 1, 2$, $(k_1, k_2)$ — наибольший общий делитель чисел $k_1$
  и $k_2$. В силу @eq:integer-mennicke-elementary-powers
  $ x^((k_1, k_2)) in E(3, ZZ, N). $
  #source(119, printed: 116)
  Остается теперь доказать существование таких чисел $alpha_1$ и $alpha_2$ в
  прогрессии
  $ alpha + tau beta $ <eq:integer-mennicke-progression>
  и таких взаимно простых $k_1$ и $k_2$ в $ZZ$, которые удовлетворяют условиям
  @eq:integer-mennicke-exponent-condition.

  Покажем сначала существование такого простого числа $p$, что
  $ p equiv -1 (mod 4) $ <eq:integer-mennicke-prime-condition>
  и $p$ или $-p$ находится в прогрессии @eq:integer-mennicke-progression. Так
  как
  $ det x = 1, quad (alpha, beta) = 1. $
  Пусть $alpha equiv -1 (mod 4)$. Тогда $(alpha, 4 beta) = 1$, поэтому, по
  теореме Дирихле об арифметических прогрессиях, в прогрессии
  $alpha + 4 beta tau$ есть простое число $p$.

  Аналогично, если $alpha equiv 1 (mod 4)$, то в прогрессии
  $-alpha + tau (-beta)$ есть такое простое число $p$, что
  $p equiv -alpha equiv -1 (mod 4)$. Тогда $-p$ находится в прогрессии
  @eq:integer-mennicke-progression.

  Остается рассмотреть случай четного $alpha$. Тогда $beta equiv 1 (mod 2)$ и
  сравнение
  $ alpha + k beta equiv -1 (mod 4) $
  имеет единственное решение $k$. Рассмотрим прогрессию $alpha + tau beta$, где
  $tau equiv k (mod 4)$:
  $ alpha + tau beta = alpha + (4 l + k) beta = (alpha + k beta) + 4 beta l. $
  <eq:integer-mennicke-refined-progression>
  Так как $(alpha + k beta, 4 beta) = 1$, в прогрессии
  @eq:integer-mennicke-refined-progression есть простое число $p$.

  Пусть простое число $p$ удовлетворяет условию
  @eq:integer-mennicke-prime-condition и $p$ или $-p$ принадлежит прогрессии
  @eq:integer-mennicke-progression. Пусть, далее,
  $ p - 1 = 2^l q_1^(l_1) dots.c q_s^(l_s) $
  — каноническое разложение,
  $ m = beta q_1 dots.c q_s "или" m = beta "при" p - 1 = 2^l. $
  По теореме Дирихле существует такое простое число $n$, что
  $n equiv (-1) (mod m)$. Далее, так как $(p, m) = 1$, то существует такое
  простое число $r != n$, что $r equiv -p (mod m)$. Пусть $a$ — показатель числа
  $beta$ по модулю $p$, а $k_2$ — показатель числа $beta$ по модулю $n r$. Тогда
  $ a divides p - 1, quad k_2 divides phi(n r), $
  #source(120, printed: 117)
  где $phi(x)$ — функция Эйлера. В силу выбора чисел $n$ и $r$ отсюда вытекает,
  что $a$ и $k_2$ не имеют общих нечетных простых делителей. Так как $p$
  удовлетворяет условию @eq:integer-mennicke-prime-condition, то $a$ нечетно,
  либо при четном $a$ нечетно $a / 2$. Положим теперь $alpha_1 = plus.minus p$,
  $alpha_2 = plus.minus n r$ так, чтобы $alpha_1$ и $alpha_2$ принадлежали
  прогрессии @eq:integer-mennicke-progression. Пусть
  $ k_1 = a, "если" a "нечетно", $
  $ k_1 = a / 2, "если" a "четно". $
  Тогда $alpha_1$ и $alpha_2$ входят в прогрессию
  @eq:integer-mennicke-progression, а числа $k_1$ и $k_2$ удовлетворяют условиям
  @eq:integer-mennicke-exponent-condition.
]
Из лемм~@lem:integer-congruence-descent и
@lem:integer-mennicke-three-dimensional-equality вытекает #theorem[
  При $n > 2$ $CSL(n, ZZ, N) = E(n, ZZ, N)$.
] <th:integer-congruence-elementary-equality>

#heading(level: 3)[
  Нормальные делители групп $GL(n, ZZ)$ и $SL(n, ZZ)$ при $n > 2$. Подгруппы
  конечного индекса
] <ss:integer-finite-index-subgroups>
Применяя к случаю $Delta = ZZ$
теорему~@th:integer-euclidean-normalized-subgroups и учитывая
теорему~@th:integer-congruence-elementary-equality, получим следующее
утверждение: #theorem[
  (Меннике~@bib:Mennicke1965.) Пусть $n > 2$, $H$ — подгруппа в $GL(n, ZZ)$,
  нормализуемая группой $SL(n, ZZ)$ и не содержащаяся в группе $ZZ^* E_n$. Тогда
  для некоторого ненулевого идеала $N$ кольца $ZZ$
  $ H supset CSL(n, ZZ, N). $
] <th:integer-mennicke-normalized-subgroups>
#corollary[
  Пусть $n > 2$, $Gamma = GL(n, ZZ)$ или $Gamma = SL(n, ZZ)$,
  $H triangle.l Gamma$ и $H$ не содержится в центре группы $Gamma$. Тогда $H$ —
  подгруппа конечного индекса.
] <cor:integer-noncentral-normal-finite-index>
Так как всякая подгруппа конечного индекса содержит нормальный делитель группы
конечного же индекса, то из теоремы~@th:integer-mennicke-normalized-subgroups
вытекает #theorem[
  (Басс, Лазар, Серр~@bib:Bass1964b, Меннике~@bib:Mennicke1965.) Пусть $n > 2$,
  а $G$ — подгруппа группы $SL(n, ZZ)$ конечного индекса. Тогда при некотором
  $N != (0)$
  $ G supset CSL(n, ZZ, N). $
] <th:integer-congruence-subgroup-property>
Условие $n > 2$ в теоремах~@th:integer-mennicke-normalized-subgroups и
@th:integer-congruence-subgroup-property является существенным. Еще в 1887 году
были найдены примеры нормальных делителей конечного индекса группы $SL(2, ZZ)$,
не содержащих группу $CSL(2, ZZ, N)$ ни при каком $N != (0)$. Серию таких
примеров построил Райнер в @bib:Reiner1958.
#source(121, printed: 118)
Подгруппы конечного индекса в $SL(n, Delta)$, где $n > 2$, а $Delta$ — кольцо
целых алгебраических чисел конечного расширения поля рациональных чисел,
изучаются в работе Басса, Милнора и Серра~@bib:Bass1970.

В этом случае, теорема~@th:integer-congruence-subgroup-property остается верной
тогда и только тогда, когда для любого идеала $N$ кольца $Delta$ фактор-группа
$C_N = CSL(n, Delta, N) \/ E(n, Delta, N)$ является единичной группой. Если поле
$K$ имеет вещественное нормирование, то $C_N = 1$ для любого идеала $N$. Если же
поле $K$ вполне мнимо, то $C_N$ изоморфна некоторой подгруппе порядка $r = r(N)$
группы корней из $1$, лежащих в $K$. В частности, если $m$ — число корней из $1$
в поле $K$, а $m^2$ делит идеал $N$, то $r(N) = m$.
