#import "main-defs.typ": *
#import "statements.typ": *

== Эндоморфизмы <sec:endomorphisms>

=== $End M$ <ss:endomorphism-ring>

Пусть $M$ — правый $Delta$-модуль. Отображение $h: M -> M$ называется
_эндоморфизмом_ модуля $M$, если для $x, y in M$, $alpha in Delta$
$
  h(x + y) = h(x) + h(y), quad
  h(x alpha) = h(x) alpha.
$ <eq:endomorphism-linearity>
#idx("Эндоморфизм модуля")
#idx("EndM")

Обозначим символом $End M$ множество всех эндоморфизмов модуля $M$. Произведение
$g h$ двух эндоморфизмов $g$ и $h$ определим как произведение отображений. Сумму
$g + h$ определим, положив для любого $x$ из $M$
$ (g + h)(x) = g(x) + h(x). $ <eq:endomorphism-addition>

#lemma[
  При $M != (0)$ $End M$ — кольцо с единицей.
] <lem:endomorphism-ring>

#proof[
  Так как $M$ — аддитивная абелева группа, то, в силу @eq:endomorphism-linearity
  и @eq:endomorphism-addition, $End M$ — также аддитивная абелева группа.
  Ассоциативность умножения в $End M$ следует из ассоциативности умножения
  отображений. Рассмотрим $f(g + h)$, $f, g, h in End M$. Для $x in M$
  $ f(g + h)(x) = f(g(x) + h(x)) = f g(x) + f h(x) = (f g + f h)(x). $
  Следовательно, $f(g + h) = f g + f h$. Аналогично проверяется равенство
  $(g + h)f = g f + h f$.

  Очевидно, что единицей кольца $End M$ служит тождественное отображение.
]

Вместо $End M$ иногда будем писать $Hom(M, M)$.

Эндоморфизм левого $Delta$-модуля $M$ определяется как отображение $h: M -> M$,
при котором для $x, y in M$, $alpha in Delta$, $(x + y)h = x h + y h$,
$(alpha x)h = alpha(x h)$. Умножение эндоморфизмов $g$ и $h$ задается формулой
$x(g h) = (x g)h$.
#source(62, printed: 59)
Как легко проверить, справедлива

#lemma[
  Пусть $M$ — свободный $Delta$-модуль, $B$ — его базис. Тогда любое отображение
  $f: B -> M$ однозначно продолжается до эндоморфизма модуля $M$.
] <lem:endomorphism-basis-extension>

=== Полная линейная группа <ss:module-general-linear-group>

Биективный эндоморфизм модуля $M$ называется его _автоморфизмом_. Очевидно,
_множество_ $Aut M$ _всех автоморфизмов модуля_ $M$ _есть группа относительно
умножения_. Это мультипликативная группа кольца $End M$.
#idx("Автоморфизм модуля")

Группа всех автоморфизмов свободного правого $Delta$-модуля $M$ называется
_полной линейной группой_ и обозначается символом $GL(M)$.
#idx("Группа", "линейная", "полная GL(M)")

#lemma[
  Пусть $M$ — свободный $Delta$-модуль, $h$ — его эндоморфизм, $B$ — базис
  модуля $M$. Эндоморфизм $h$ тогда и только тогда является автоморфизмом, когда
  $h(B)$ — базис модуля $M$ и
  $
    B -> h(B), quad b arrow.r.bar h(b), quad
    b in B,
  $ <eq:endomorphism-basis-bijection>
  — биекция.
] <lem:endomorphism-basis-automorphism>

#proof[
  Если отображение @eq:endomorphism-basis-bijection удовлетворяет условию леммы,
  то обратное ему отображение $h(b) arrow.r.bar b$ однозначно, в силу
  леммы~@lem:endomorphism-basis-extension, продолжается до эндоморфизма $g$
  модуля $M$; $g h = h g = e$ — тождественный автоморфизм. Таким образом,
  $h in Aut M$.

  Обратно, пусть $h$ — автоморфизм модуля $M$. Тогда $h(M) = M$. Следовательно,
  каждый элемент модуля $M$ есть линейная комбинация конечной системы элементов
  вида $d = h(b)$, $b in B$. Любая конечная система $d_1 = h(b_1)$, $dots.c$,
  $d_n = h(b_n)$, $b_i in B$, линейно независима:
  $ d_1 lambda_1 + dots.c + d_n lambda_n = 0 => h(a) = 0, $
  где $lambda_i in Delta$, $a = b_1 lambda_1 + dots.c + b_n lambda_n$; но $h$ —
  биекция, поэтому $a = 0$, $lambda_i = 0$ для $i = 1, dots.c, n$.
  Следовательно, $h(B)$ — базис модуля.
]

Из предыдущих двух лемм вытекает, очевидно,

#lemma[
  Для любой пары $A$ и $B$ равномощных базисов свободного модуля $M$ существует
  автоморфизм этого модуля, переводящий $A$ на $B$. Любая биекция $A -> B$
  однозначно продолжается до автоморфизма модуля $M$.
] <lem:endomorphism-equipotent-bases>

Отсюда следует, в частности, что если $M$ — векторное пространство, то для любой
пары $a$ и $b$ ненулевых
#source(63, printed: 60)
векторов существует автоморфизм пространства $M$, переводящий $a$ в $b$, т. е.
_группа_ $GL(M)$ _транзитивна на множестве_ $M without {0}$.

#example(numbered: false)[
  Пусть $M$ — $n$-мерное пространство над конечным полем $GF(q)$. Тогда $GL(M)$
  — конечная группа порядка
  $ (q^n - 1)(q^n - q) dots.c (q^n - q^(n-1)). $
] <exm:endomorphism-finite-linear-order>

=== Гомотетии <ss:module-homotheties>

Пусть $M$ — правый $Delta$-модуль. Рассмотрим отображение
$
  rho_alpha: M -> M, quad x arrow.r.bar x alpha, quad
  x in M, quad alpha in Delta.
$
Очевидно, что $rho_alpha$ не всегда является эндоморфизмом модуля $M$. Однако
$rho_alpha in End M$, если $alpha in Z(Delta)$, где $Z(Delta)$ — центр кольца
$Delta$. Вообще верна

#lemma[
  Если в модуле $M$ есть свободный элемент, то
  $ rho_alpha in End M $ <eq:homothety-endomorphism>
  тогда и только тогда, когда $alpha in Z(Delta)$.
] <lem:homothety-central-scalar>

#proof[
  Пусть верно @eq:homothety-endomorphism. Тогда для $v in M$, $lambda in Delta$
  $rho_(alpha)(v lambda) = rho_(alpha)(v) lambda =
  v(alpha lambda)$. С другой стороны,
  $rho_(alpha)(v lambda) = (v lambda) alpha = v(lambda alpha)$. Отсюда
  $v(alpha lambda - lambda alpha) = 0$. Если теперь $v$ — свободный элемент, то
  $alpha lambda = lambda alpha$, $alpha in Z(Delta)$.
]

Очевидно, _все автоморфизмы_ $rho_alpha$, _где_ $alpha in Z(Delta)^*$,
_составляют группу_ $H(M)$. _Если в модуле $M$ есть свободный элемент, то $H(M)$
изоморфна группе $Z(Delta)^*$._ Будем называть $H(M)$ _группой гомотетий_ модуля
$M$, а ее элементы — _гомотетиями_.
#idx("Гомотетия")

Подмодуль $N$ модуля $M$ называется _инвариантным относительно эндоморфизма_
$f$, если $f(N) subset N$.

#lemma[
  Пусть $Delta$ — кольцо без делителей нуля, $M$ — правый свободный
  $Delta$-модуль, содержащий хотя бы два линейно независимых элемента, $sigma$ —
  автоморфизм модуля $M$. Если каждый подмодуль модуля $M$ вида $w Delta$
  инвариантен относительно автоморфизма $sigma$, то $sigma in H(M)$.
] <lem:homothety-invariant-cyclic-submodules>

#proof[
  Для любых $u$ и $v$ из $M$
  $
    sigma(u) = u alpha, quad sigma(v) = v beta, quad
    sigma(u + v) = (u + v) gamma, quad alpha, beta, gamma in Delta.
  $
  С другой стороны,
  $ sigma(u + v) = sigma(u) + sigma(v) = u alpha + v beta. $
  #source(64, printed: 61)
  Следовательно,
  $ u gamma + v gamma = u alpha + v beta. $
  Если теперь $u$ и $v$ линейно независимы, то отсюда следует
  $alpha = gamma = beta$.

  Так как кольцо $Delta$ без делителей нуля, то из линейной независимости $u$ и
  $v$ следует линейная независимость $w$ и $v$, где $w = u lambda$,
  $lambda != 0$, $lambda in Delta$. Поэтому
  $ sigma(w) = w alpha = u lambda alpha. $
  С другой стороны,
  $ sigma(w) = sigma(u lambda) = u alpha lambda. $
  Следовательно,
  $
    u(lambda alpha - alpha lambda) = 0, quad
    lambda alpha - alpha lambda = 0, quad alpha in Z(Delta),
  $
  где $Z(Delta)$ — центр кольца $Delta$.

  В частности, если $B$ — базис модуля $M$, то для всех $b in B$,
  $sigma(b) = b alpha$, $alpha in Z(Delta)$. Тогда для любого $a in M$
  $sigma(a) = a alpha$, $sigma in H(M)$.
]

=== Трансвекции <ss:module-transvections>

Эндоморфизм $tau$ $Delta$-модуля $M$ называется _трансвекцией_, если в $M$ есть
такая гиперплоскость $P$, каждый элемент которой неподвижен при $tau$, что
$tau(a) - a in P$ для любого $a in M$.
#idx("Трансвекции модуля")

Множество всех трансвекций, связанных с фиксированной гиперплоскостью $P$,
обозначим символом $K(P)$. Согласно определению гиперплоскости модуль $M$ можно
представить в виде прямой суммы
$ M = P + v Delta, quad v in M, quad v != 0. $ <eq:transvection-hyperplane>
Очевидно, что _эндоморфизм_ $tau$ _модуля_ $M$ _тогда и только тогда
принадлежит_ $K(P)$, _когда выполняются следующие два условия_:

#enum(numbering: "(i)", [для любого $a in P$ $tau(a) = a$;], [$tau(v) = v + p$,
  $p in P$.])

#theorem[
  Для гиперплоскости $P$ $Delta$-модуля $M$, допускающего разложение
  @eq:transvection-hyperplane со свободным элементом $v$, множество $K(P)$ —
  группа, изоморфная аддитивной группе модуля $P$.
] <th:transvection-additive-hyperplane>

#proof[
  В силу (ii) при фиксированном разложении @eq:transvection-hyperplane
  автоморфизм $tau in K(P)$ задается элементом $p$ из $P$. Положим
  $tau = tau_p$. Для $a in P$, $p, q in P$
  $
    tau_p tau_(q)(a) = a, quad
    tau_p tau_(q)(v) = tau_(p)(v + q) = v + p + q.
  $
  #source(65, printed: 62)
  Следовательно,
  $ tau_p tau_q = tau_(p+q). $
  Очевидно, что отображение
  $ gamma: K(P) -> P, quad tau_p arrow.r.bar p, $
  биективно. Так как
  $ gamma(tau_p tau_q) = gamma(tau_p) + gamma(tau_q), $
  то $gamma$ — изоморфизм.
]

Заметим, что _трансвекция — унипотентный элемент кольца_ $End M$. В самом деле,
$ (tau_p - e)(v) = v + p - v = p, $
далее,
$ (tau_p - e)^2(v) = (tau_p - e)(p) = p - p = 0, $
откуда
$ (tau_p - e)^2 = 0. $

#theorem[
  Пусть правый $Delta$-модуль $M$ допускает представление
  @eq:transvection-hyperplane, где $v$ — свободный элемент и $P$ содержит
  свободный элемент. Тогда:

  #enum(
    numbering: "(i)",
    [централизатор подгруппы $K(P)$ в $Aut M$ равен произведению $K(P) H(M)$;],
    [$K(P) H(M)$ — максимальная абелева подгруппа группы $Aut M$;],
    [множество $U$ всех унипотентных элементов группы $K(P) H(M)$ есть группа,
      равная произведению $K(P) H_u$, где $H_u$ — группа всех унипотентных
      гомотетий. Если, в частности, в центре кольца $Delta$ нет неединичных
      унипотентных элементов, то $U = K(P)$.],
  )
] <th:transvection-centralizer>

#proof[
  Пусть автоморфизм $sigma$ перестановочен с каждой трансвекцией из $K(P)$,
  $tau_p in K(P)$. Так как
  $ sigma(v) = a + v lambda, quad a in P, quad lambda in Delta, $
  то из
  $ tau_(p)(a + v lambda) = sigma(v + p) $
  получим
  $ a + (v + p) lambda = a + v lambda + sigma(p), $
  т. е.
  $ sigma(p) = p lambda $
  для любого $p in P$. Далее, для $delta in Delta$
  $ sigma(p delta) = (p delta) lambda = sigma(p) delta = p lambda delta. $
  #source(66, printed: 63)
  Если $p$ — свободный элемент, то отсюда следует $delta lambda = lambda delta$,
  т. е. $lambda$ принадлежит центру $Z(Delta)$ кольца $Delta$. Итак,
  $
    sigma(p) = p lambda, quad p in P, quad
    sigma(v) = a + v lambda, quad a in P, quad
    lambda in Z(Delta).
  $ <eq:transvection-centralizing-form>
  Автоморфизм $sigma^(-1)$ также перестановочен с каждой трансвекцией из $K(P)$,
  поэтому, согласно @eq:transvection-centralizing-form,
  $
    sigma^(-1)(p) = p mu, quad sigma^(-1)(v) = v mu + b, quad
    mu in Z(Delta), quad b in P.
  $
  Далее,
  $
    v = e(v) = sigma^(-1) sigma(v) = sigma^(-1)(a + v lambda) =
    a mu + v mu lambda + b lambda,
  $
  откуда
  $ v(1 - mu lambda) - (a mu + b lambda) = 0. $ <eq:transvection-unit-scalar>
  Так как @eq:transvection-hyperplane — прямая сумма, то из
  @eq:transvection-unit-scalar следует $v(1 - mu lambda) = 0$. Но $v$ —
  свободный элемент, значит, $1 = mu lambda$, $lambda in Z(Delta)^*$.

  Рассмотрим теперь произведение $tau^(-1) sigma$, где
  $tau = tau_(a lambda^(-1))$. Для $p in P$
  $ tau^(-1) sigma(p) = tau^(-1)(p lambda) = p lambda. $
  Так как $tau^(-1) = tau_(-a lambda^(-1))$, то
  $
    tau^(-1) sigma(v) = tau^(-1)(a + v lambda) =
    a + (v - a lambda^(-1)) lambda = v lambda.
  $
  Далее,
  $
    tau^(-1) sigma(v delta) = (v lambda) delta =
    (v delta) lambda, quad delta in Delta.
  $
  Поэтому
  $ tau^(-1) sigma(x) = x lambda $
  для любого элемента $x$ модуля $M$, т. е. $tau^(-1) sigma in H(M)$. Отсюда
  $sigma in K(P) H(M)$.

  С другой стороны, каждый элемент группы $K(P) H(M)$ перестановочен, очевидно,
  с каждой трансвекцией из $K(P)$. Таким образом, (i) доказано.

  Очевидно, что $K(P) H(M)$ — абелева группа. Отсюда и из (i) вытекает (ii).

  Пусть теперь $sigma in K(P) H(M)$. Тогда для $p in P$
  $
    sigma(p) = p lambda, quad sigma(v) = v lambda + a_1, quad
    a_1 in P, quad lambda in Z(Delta)^*.
  $
  Далее, $(sigma - e)(v) = v(lambda - 1) + a_1$,
  $
    (sigma - e)^(k)(v) = v(lambda - 1)^k + a_k, quad
    a_k in P.
  $ <eq:transvection-unipotent-scalar>
  #source(67, printed: 64)
  Если $sigma$ — унипотентный элемент, то $(sigma - e)^k = 0$ для некоторого
  $k$. Из @eq:transvection-unipotent-scalar тогда следует $v(lambda - 1)^k = 0$
  и, так как $v$ — свободный элемент, $(lambda - 1)^k = 0$, т. е. $lambda$ —
  унипотентный элемент. С другой стороны, произведение трансвекции $tau$ и
  унипотентной гомотетии $rho$ является также унипотентным элементом, ибо $tau$
  и $rho$ перестановочны.
]

Теорема~@th:transvection-centralizer верна, в частности, для свободного модуля,
один из базисов которого содержит не менее двух элементов.

#corollary[
  Если $Delta$ — кольцо без делителей нуля, а $Delta$-модуль $M$ допускает два
  таких представления $M = P + v Delta$, $M = Q + w Delta$, что $v$ и $w$ —
  свободные элементы, гиперплоскости $P$ и $Q$ содержат хотя бы по одному
  свободному элементу и $P + Q = M$, то централизатор $C$ объединения
  $K(P) union K(Q)$ в $Aut M$ есть $H(M)$.
] <cor:transvection-two-hyperplane-centralizer>

#proof[
  $C = K(P) H(M) inter K(Q) H(M)$. Если $sigma in C$, то $sigma = tau_p rho$,
  $rho in H(M)$, $p in P$. Но $H(M) subset C$; поэтому $tau_p in C$ и, значит,
  $
    tau_p = overline(tau)_(q) rho_alpha, quad q in Q, quad
    overline(tau)_(q) in K(Q), quad rho_alpha in H(M).
  $
  Так как $P + Q = M$, то в гиперплоскости $P$ есть такой элемент $a$, что
  $a = b + w delta$, $b in Q$, $delta in Delta$, $delta != 0$. Далее,
  $
    a = tau_(p)(a) = overline(tau)_(q) rho_(alpha)(a) =
    rho_alpha overline(tau)_(q)(b + w delta) =
    (b + (w + q) delta) alpha.
  $
  Следовательно, $b + w delta = (b + (w + q) delta) alpha$,
  $b - b alpha - q delta alpha = w delta(alpha - 1)$. Отсюда вытекает,
  $w delta(alpha - 1) = 0$ и, так как $w$ — свободный элемент, $alpha = 1$.
  Следовательно,
  $ tau_p = overline(tau)_(q) = e, quad sigma = rho, quad C = H(M). $
]

#corollary[
  Пусть $Delta$ — произвольное кольцо, $M$ — свободный $Delta$-модуль с базисом
  $B = {a, b, dots.c}$, содержащим не менее двух элементов, $P$ и $Q$ —
  гиперплоскости, порожденные, соответственно, множествами $B without a$ и
  $B without b$. Тогда централизатор $C$ объединения $K(P) union K(Q)$ совпадает
  с группой $H(M)$.
] <cor:transvection-basis-hyperplane-centralizer>

#proof[
  $M = P + a Delta$, $b in P$ и $M = Q + b Delta$. Поэтому, согласно
  теореме~@th:transvection-centralizer, $C = K(P) H(M) inter K(Q) H(M)$. Пусть
  $sigma in C$. Тогда $sigma = tau_p rho$, $p in P$, $rho in H(M)$. Так как
  $H(M) subset C$, то $tau_p in C$. Отсюда
  $
    tau_p = rho_alpha overline(tau)_q, quad rho_alpha in H(M), quad
    q in Q, quad overline(tau)_(q) in K(Q).
  $
  #source(68, printed: 65)
  Далее, $a = tau_(p)(a) = rho_alpha overline(tau)_(q)(a) = a alpha$. Так как
  $a$ — свободный элемент, то
  $ alpha = 1, quad tau_p = overline(tau)_q. $
  Значит, трансвекция $tau$ оставляет неподвижными все точки модулей $P$ и $Q$.
  Но $P + Q = M$, следовательно, $tau_p = e$, $sigma = rho in H(M)$, $C = H(M)$.
]

Пусть либо $Z(Delta^*) = Z(Delta)^*$, либо в $M$ есть такой базис $B$, что
$card B > 1$. Тогда верно

#corollary[
  Центр полной линейной группы $GL(M)$ совпадает с группой $H(M)$.
] <cor:transvection-general-linear-center>

#proof[
  Если $M = u Delta$, где $u$ — свободный элемент, то отображение
  $gamma arrow.r.bar sigma_gamma$, где $sigma_(gamma)(u) = u gamma$, есть
  изоморфизм группы $Delta^*$ на $GL(M)$. Следовательно, $H(M)$ — центр группы
  $GL(M)$. Если же какой-либо базис модуля $M$ содержит более одного элемента,
  то требуемое утверждение вытекает из
  следствия~@cor:transvection-basis-hyperplane-centralizer.
]

Пусть теперь $Delta = T$ — тело, а $M$ — векторное пространство над $T$
размерности $> 1$. Тогда верна

#lemma[
  Любые две отличные от $e$ трансвекции пространства $M$ сопряжены в группе
  $GL(M)$.
] <lem:transvection-conjugacy>

#proof[
  Пусть
  $
    M = P + v T = Q + w T, quad tau_p in K(P), quad
    overline(tau)_(q) in K(Q), \
    tau_p, overline(tau)_(q) != e.
  $
  Модуль $M$ имеет такие базисы ${A, v}$ и ${B, w}$, что $A$ — базис
  подпространства $P$, $B$ — базис $Q$, причем $p in A$, $q in B$. В силу
  леммы~@lem:endomorphism-equipotent-bases в группе $GL(M)$ есть такой
  автоморфизм $sigma$, что $sigma(A) = B$, $sigma(p) = q$, $sigma(v) = w$. Легко
  видеть, что
  $ sigma tau_p sigma^(-1) = overline(tau)_q. $
  В самом деле,
  $
    sigma tau_p sigma^(-1)(b) = sigma tau_(p)(a) = sigma(a) = b, quad
    a = sigma^(-1)(b), quad b in B
  $
  и
  $ sigma tau_p sigma^(-1)(w) = sigma tau_(p)(v) = sigma(v + p) = w + q. $
]
