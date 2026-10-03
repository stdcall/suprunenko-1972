#import "main-defs.typ": *
#import "statements.typ": *

== Инвариантные подгруппы в $GL(M)$ <sec:invariant-subgroups>

Пусть $M$ — правое $n$-мерное пространство над телом $T$, $n > 1$. Согласно
результатам §~@sec:matrix-representation группа $GL(M)$ всех автоморфизмов
пространства $M$ изоморфна группе $GL(n, T)$ всех обратимых $n times n$-матриц
над телом $T$.
#source(89, printed: 86)
Из свойств определителя следует, что $GL(n, T)$ есть множество всех таких матриц
$a in T_n$, что $det a != overline(0)$, а $SL(n, T)$ есть множество всех матриц
из $T_n$ с определителем, равным $overline(1)$. Но $det h$ определен и для
любого эндоморфизма $h$ пространства $M$. Пусть $SL(M)$ — группа всех таких $h$
из $End M$, что $det h = overline(1)$. Если
$ psi: GL(M) arrow.r GL(n, T) $
— такой изоморфизм, что $psi(h)$ — матрица автоморфизма $h$, то
$ psi(SL(M)) = SL(n, T), quad psi^(-1)(SL(n, T)) = SL(M). $
В дальнейшем мы часто будем отождествлять $GL(n, T)$ с $GL(M)$, $SL(n, T)$ с
$SL(M)$.

#lemma[
  Множество всех трансвекций пространства $M$ является системой образующих
  группы $SL(M)$.
] <lem:invariant-transvection-generators>
#proof[
  По лемме~@lem:transvection-conjugacy любая неединичная трансвекция $tau$ из
  $GL(M)$ сопряжена с трансвекцией $tau_(i j)(lambda)$, $lambda in T^*$. Далее,
  $det(tau_(i j)(lambda)) = det(t_(i j)(lambda)) = overline(1)$, поэтому
  $det tau = overline(1)$ и, значит, $tau in SL(M)$.

  С другой стороны, множество всех элементарных матриц $t_(i j)(lambda)$
  порождает группу $SL(n, T)$. Следовательно, множество всех трансвекций
  $tau_(i j)(lambda)$ порождает группу $SL(M)$.
]
#lemma[
  Если $n > 2$, то централизатор любой трансвекции $tau$ в группе $GL(M)$
  содержит полную систему представителей смежных классов $GL(M)$ по $SL(M)$.
] <lem:invariant-transvection-centralizer-cosets>
#proof[
  По лемме~@lem:transvection-conjugacy любые две неединичные трансвекции
  сопряжены в группе $GL(M)$, поэтому достаточно доказать лемму для одной из
  них, скажем, для $t_12(1)$. Очевидно, что при любом $mu in T^*$ матрица
  $d(mu)$ перестановочна с $t_12(1)$, поэтому централизатор матрицы $t_12(1)$ в
  $GL(n, T)$ содержит полную систему представителей смежных классов группы
  $GL(n, T)$ по $SL(n, T)$.
]
#lemma[
  Если $n > 2$, то любые две неединичные трансвекции сопряжены в группе $SL(M)$.
] <lem:invariant-special-linear-transvection-conjugacy>
#proof[
  Пусть $tau_1$ и $tau_2$ — две неединичные трансвекции. По
  лемме~@lem:transvection-conjugacy $tau_1 = g tau_2 g^(-1)$, $g in GL(M)$.
  Пусть $c$ — элемент централизатора $tau_2$ в $GL(M)$,
  #source(90, printed: 87)
  входящий в тот же смежный класс группы $GL(M)$ по $SL(M)$, что и $g$. Тогда
  $ tau_1 = (g c^(-1)) tau_2 (g c^(-1))^(-1), quad g c^(-1) in SL(M). $
]
#theorem[
  Если $n > 2$, то всякая подгруппа $Gamma$ в $GL(M)$, нормализуемая группой
  $SL(M)$, либо содержит $SL(M)$, либо содержится в центре группы $GL(M)$.
] <th:invariant-special-linear-normalized-subgroups>
#proof[
  Пусть $Gamma$ не входит в центр группы $GL(M)$. В силу
  леммы~@lem:invariant-special-linear-transvection-conjugacy достаточно
  доказать, что $Gamma$ содержит неединичную трансвекцию. Согласно
  следствию~@cor:transvection-general-linear-center и
  лемме~@lem:homothety-invariant-cyclic-submodules найдутся такие
  $sigma in Gamma$ и $a in M$, что $a$ и $b = sigma(a)$ линейно независимы.
  Пространство $M$ можно представить в виде $M = P + b T$, где $P$ —
  гиперплоскость, содержащая $a$. Рассмотрим трансвекцию $tau$:
  $ tau(p) = p, quad p in P, quad tau(b) = b + a. $
  Пусть
  $ tau_1 = sigma tau sigma^(-1). $
  Тогда $tau_1(b) = b$, $tau_1 != tau$ и, значит,
  $ rho = tau_1 tau^(-1) != e. $
  Так как $rho = sigma tau sigma^(-1) tau^(-1)$ и группа $Gamma$ инвариантна
  относительно $SL(M)$, то $rho in Gamma$. Для $x in M$ $x = p + b lambda$,
  $tau(x) = p + (b + a) lambda = x + a lambda$,
  $ tau(x) - x in a T. $ <eq:invariant-first-transvection-image>
  Аналогично,
  $ tau_1(x) - x in b T. $ <eq:invariant-conjugate-transvection-image>
  Если теперь $Q = a T + b T$, то, в силу @eq:invariant-first-transvection-image
  и @eq:invariant-conjugate-transvection-image, для $x in M$
  $ rho(x) - x in Q. $ <eq:invariant-commutator-image>
  Так как $n > 2$, то $Q$ содержится в некоторой гиперплоскости $H$ и из
  @eq:invariant-commutator-image следует
  $ rho(x) - x in H, quad rho(H) = H. $ <eq:invariant-commutator-hyperplane>
  Теперь возможны два случая:
  + $rho$ перестановочно с каждой трансвекцией из $K(H)$;
  + в $K(H)$ существует трансвекция $phi$, не перестановочная с $rho$.

  В первом случае, по теореме~@th:transvection-centralizer,
  $rho = rho_alpha tau_alpha$, где $rho_alpha in H(M)$, $tau_alpha in K(H)$,
  $tau_(alpha)(c) = c + h$, $M = H + c T$. Далее,
  #source(91, printed: 88)
  $rho(c) - c = (c + h) alpha - c = c (alpha - 1) + h alpha in H$. Поэтому
  $c (alpha - 1) = 0$, $alpha - 1 = 0$, $rho_alpha = e$,
  $rho = tau_alpha in K(H)$, $tau_alpha$ — принадлежащая группе $Gamma$
  неединичная трансвекция.

  Во втором случае $phi_1 = rho phi rho^(-1) phi^(-1) in Gamma$. Далее,
  $rho phi rho^(-1) in K(rho(H)) = K(H)$. Поэтому и $phi_1 in K(H)$.
]
Легко проверить, что теорема~@th:invariant-special-linear-normalized-subgroups
не распространяется на группы $GL(2, 2)$ и $GL(2, 3)$. Однако это единственное
исключение; доказательству этого факта мы предпошлем три леммы.

#lemma[
  Пусть $M$ — двумерное пространство над телом $T$, а $P$ и $Q$ — его одномерные
  подпространства. Тогда группы $K(P)$ и $K(Q)$ сопряжены в $SL(M)$.
] <lem:invariant-plane-transvection-groups-conjugacy>
#proof[
  Очевидно, надо рассматривать случай, когда $P != Q$. Пусть $P = p T$,
  $Q = q T$. Тогда
  $ p, q $ <eq:invariant-plane-basis>
  — базис пространства $M$. Пусть теперь автоморфизм $sigma$ задается
  равенствами $sigma(p) = q$, $sigma(q) = p (-1)$. В базисе
  @eq:invariant-plane-basis этот автоморфизм имеет матрицу
  $ mat(0, -1; 1, 0), $
  $det sigma = overline(1)$, $sigma in SL(M)$. Если $tau$ — произвольная
  трансвекция из $K(P)$, то
  $ tau(p) = p, quad tau(q) = q + p lambda. $
  Тогда
  $
    sigma tau sigma^(-1)(q) = q, quad
    sigma tau sigma^(-1)(p) = sigma tau(q (-1)) =
    sigma(q (-1) + p (-lambda)) = p + q (-lambda).
  $
  Следовательно, $sigma tau sigma^(-1) in K(Q)$. Когда $lambda$ пробегает $T$,
  то $sigma tau sigma^(-1)$ пробегает $K(Q)$, т. е.
  $ sigma K(P) sigma^(-1) = K(Q). $
]
#corollary(of: [@lem:invariant-plane-transvection-groups-conjugacy])[
  Пусть $M$ — двумерное пространство над телом $T$, $P$ — одномерное
  подпространство пространства $M$. Если подгруппа $Gamma$ группы $GL(M)$,
  содержащая $K(P)$, нормализуется группой $SL(M)$, то $Gamma supset SL(M)$.
] <cor:invariant-plane-transvection-overgroups>
#lemma[
  Пусть $M$ — двумерное пространство над телом $T$, причем тело $T$ или не
  является полем характеристики $2$, или, будучи полем характеристики $2$, не
  #source(92, printed: 89)
  содержит трансцендентных относительно своего простого подполя элементов. Если
  подгруппа $Gamma$ группы $GL(M)$ нормализуется группой $SL(M)$ и содержит
  неединичную трансвекцию, то $Gamma supset SL(M)$.
] <lem:invariant-plane-nontrivial-transvection>
#proof[
  Пусть $tau in Gamma$ — неединичная трансвекция. Для некоторого базиса $a, b$
  пространства $M$ можно написать
  $ tau(a) = a, quad tau(b) = a lambda + b, quad lambda in T^*. $
  <eq:invariant-plane-transvection>
  Пусть $sigma in GL(M)$ определяется формулами
  $ sigma(a) = a alpha, quad sigma(b) = b gamma. $
  Тогда
  $ sigma^(-1)(a) = a alpha^(-1), quad sigma^(-1)(b) = b gamma^(-1) $
  и
  $
    sigma tau sigma^(-1)(a) = a, quad
    sigma tau sigma^(-1)(b) = a alpha lambda gamma^(-1) + b.
  $
  <eq:invariant-plane-conjugate-transvection>
  Если
  $
    gamma = lambda^(-1) alpha^(-1) lambda,
  $ <eq:invariant-plane-diagonal-scalar>
  то
  $
    det sigma = overline(alpha lambda^(-1) alpha^(-1) lambda) = overline(1),
    quad sigma in SL(2, T).
  $
  Подставив @eq:invariant-plane-diagonal-scalar в
  @eq:invariant-plane-conjugate-transvection, получим
  $
    sigma tau sigma^(-1)(a) = a, quad
    sigma tau sigma^(-1)(b) = a alpha^2 lambda + b.
  $
  <eq:invariant-plane-square-transvection>
  Положим $tau = tau_lambda$. Тогда, в силу
  @eq:invariant-plane-square-transvection,
  $ sigma tau_lambda sigma^(-1) = tau_(alpha^2 lambda) in Gamma. $
  <eq:invariant-plane-square-conjugation>
  Пусть $L = {lambda in T | tau_lambda in Gamma}$. Очевидно, что $L$ — подгруппа
  аддитивной группы тела $T$. Из @eq:invariant-plane-square-conjugation
  вытекает, что $alpha^2 L subset L$ для любого $alpha in T$. Следовательно,
  $
    alpha_1, dots.c, alpha_k in T arrow.r.double
    alpha_1^2 dots.c alpha_k^2 L subset L.
  $
  Если $S$ — подгруппа аддитивной группы тела $T$, порожденная произведениями
  квадратов из $T$, то $S L subset L$. В силу
  предложения~@prop:rings-squares-span-division-ring $S = T$. Значит,
  $T L subset L$, $L = T$. Очевидно, что множество всех $tau_lambda$, где
  $lambda in T$, есть группа $K(a T)$. Таким образом, $K(a T) subset Gamma$. В
  силу леммы~@lem:invariant-plane-transvection-groups-conjugacy $Gamma$ тогда
  содержит все трансвекции и, значит, $Gamma supset SL(M)$.
]
#lemma[
  Пусть $M$ — двумерное пространство над телом $T$, $a, b$ — базис пространства
  $M$, $sigma$ — элемент вида
  $ sigma(a) = a alpha, quad sigma(b) = a beta + b gamma, $
  #source(93, printed: 90)
  $Gamma$ — подгруппа группы $GL(M)$, нормализуемая группой $SL(M)$ и содержащая
  $sigma$. Если $gamma$ не принадлежит центру $Z(T)$ тела $T$ или
  $gamma in Z(T)$, но $gamma != alpha$, то $SL(M) subset Gamma$.
] <lem:invariant-plane-triangular-element>
#proof[
  Пусть $tau$ — трансвекция вида @eq:invariant-plane-transvection. Тогда
  $
    rho = sigma tau sigma^(-1) tau^(-1) in Gamma, quad
    tau^(-1)(a) = a, quad tau^(-1)(b) = a (-lambda) + b.
  $
  Отсюда находим
  $ rho(a) = a, quad rho(b) = a (alpha lambda gamma^(-1) - lambda) + b, $
  т. е. $rho in K(a T)$.

  Теперь рассмотрим два случая: 1) тело $T$ некоммутативно, 2) $T$ — поле.

  В первом случае, согласно лемме~@lem:invariant-plane-nontrivial-transvection,
  достаточно выбрать так $lambda$, что
  $
    alpha lambda gamma^(-1) - lambda != 0.
  $ <eq:invariant-plane-nonzero-commutator>
  Если $alpha != gamma$, то условие @eq:invariant-plane-nonzero-commutator
  выполняется при $lambda = 1$. Если же $alpha = gamma$, то, по условию леммы,
  $gamma in.not Z(T)$. Тогда существует в $T$ такое $lambda$, что
  $gamma lambda != lambda gamma$ и, значит,
  $ gamma lambda gamma^(-1) - lambda != 0. $
  Рассмотрим второй случай. По условию $alpha != gamma$,
  $ alpha lambda gamma^(-1) - lambda = (alpha gamma^(-1) - 1) lambda != 0. $
  Когда $lambda$ пробегает поле $T$, $(alpha gamma^(-1) - 1) lambda$ также
  пробегает $T$. Поэтому $K(a T) subset Gamma$. Согласно
  следствию~@cor:invariant-plane-transvection-overgroups $SL(M) subset Gamma$.
]
#theorem[
  Пусть $M$ — двумерное пространство над телом $T$, содержащим хотя бы четыре
  элемента. Тогда всякая подгруппа группы $GL(M)$, нормализуемая группой
  $SL(M)$, либо содержит $SL(M)$, либо содержится в центре группы $GL(M)$.
] <th:invariant-plane-normalized-subgroups>
#proof[
  Пусть $Gamma$ — нормализуемая группой $SL(M)$ подгруппа в $GL(M)$, не
  содержащаяся в центре $GL(M)$. Тогда найдутся такие $a in M$,
  $sigma in Gamma$, что
  $ a, b = sigma(a) $ <eq:invariant-plane-noncentral-basis>
  — базис пространства $M$. Элемент $sigma$ имеет вид
  $ sigma(a) = b, quad sigma(b) = a beta + b gamma, quad beta != 0. $
  #source(94, printed: 91)
  Пусть автоморфизм $tau$ определяется равенствами
  $ tau(a) = a gamma mu + b (-mu), quad tau(b) = a mu^(-1), quad mu in T^*. $
  Матрицей его в базисе @eq:invariant-plane-noncentral-basis служит
  $ mat(gamma mu, mu^(-1); -mu, 0). $
  Следовательно, $tau in SL(M)$ и
  $ rho = (tau^(-1) sigma^(-1) tau) sigma in Gamma. $
  Далее, находим
  $ rho(a) = a (-mu^(-1) beta^(-1) mu^(-1)), $
  $
    rho(b) = a mu^(-1) beta^(-1) (-gamma mu beta - mu^(-1) gamma)
    + b (-mu^2 beta).
  $
  Попытаемся теперь подобрать параметр $mu$ так, чтобы можно было применить
  лемму~@lem:invariant-plane-triangular-element.

  Если $beta in.not Z(T)$ и $mu = 1$, то $-mu^2 beta in.not Z(T)$ и применима
  лемма~@lem:invariant-plane-triangular-element.

  Если $beta in Z(T)$, но $T$ — некоммутативное тело, то, в силу
  предложения~@prop:rings-squares-span-division-ring, найдется такое $mu in T$,
  что $mu^2 in.not Z(T)$. Тогда $-mu^2 beta in.not Z(T)$ и снова применима
  лемма~@lem:invariant-plane-triangular-element.

  Остается рассмотреть случай, когда $T$ — поле. Для применимости
  леммы~@lem:invariant-plane-triangular-element нужно так подобрать параметр
  $mu$, чтобы $-mu^(-1) beta^(-1) mu^(-1) != -mu^2 beta$. Последнее равносильно
  условию
  $ mu^4 != beta^(-2). $ <eq:invariant-plane-parameter-condition>
  Уравнение
  $ x^4 = beta^(-2) $ <eq:invariant-plane-parameter-equation>
  в поле $T$ имеет не более четырех решений. Следовательно, если в $T^*$ более
  четырех элементов, то при любом $beta$ в $T^*$ есть элемент $mu$,
  удовлетворяющий условию @eq:invariant-plane-parameter-condition. Таким
  образом, остается рассмотреть лишь два случая: 1) $T = GF(4)$, 2) $T = GF(5)$.
  В поле $GF(4)$ уравнение @eq:invariant-plane-parameter-equation имеет только
  одно решение $x = beta^(-2)$. Полагая $mu != beta^(-2)$, получим нужное
  значение параметра. Пусть теперь $T = GF(5)$. Для $mu in T^*$ $mu^4 = 1$.
  Следовательно, при $beta != plus.minus 1$ условие
  @eq:invariant-plane-parameter-condition выполняется для любого $mu in T^*$.
  Если же $beta = plus.minus 1$, то условие
  @eq:invariant-plane-parameter-condition не может быть выполнено. В этом случае
  выберем $mu$ так, чтобы $mu^2 beta = 1$. Тогда $rho$ примет вид
  $rho(a) = a (-1)$, $rho(b) = a (-2 gamma) + b (-1)$.
  #source(95, printed: 92)
  Далее, $rho^2(a) = a$, $rho^2(b) = a (4 gamma) + b$. Если $gamma != 0$, то
  $rho^2$ — неединичная трансвекция, принадлежащая группе $Gamma$. В силу
  леммы~@lem:invariant-plane-nontrivial-transvection $Gamma supset SL(M)$.
  Остается случай $gamma = 0$, $beta = plus.minus 1$. Если $beta = 1$, то
  $sigma(a) = b$, $sigma(b) = a$. Перейдем к новому базису $c, d$, где
  $c = a + b$, $d = a - b$. Тогда
  $
    sigma(c) = c, quad sigma(d) = d (-1).
  $ <eq:invariant-plane-five-first-basis>
  Если же $beta = -1$, то положим $c = a + 2 b$, $d = a - 2 b$. Тогда
  $
    sigma(c) = c (-2), quad sigma(d) = d 2.
  $ <eq:invariant-plane-five-second-basis>
  В случаях @eq:invariant-plane-five-first-basis и
  @eq:invariant-plane-five-second-basis применима
  лемма~@lem:invariant-plane-triangular-element ($gamma != alpha$).
]
Объединяя теоремы~@th:invariant-special-linear-normalized-subgroups и
@th:invariant-plane-normalized-subgroups и
следствие~@cor:determinant-special-linear-overgroups-normal, получим следующую
теорему. #theorem[
  Пусть $M$ есть $n$-мерное пространство над телом $T$, $n > 1$. Тогда всякая
  подгруппа в $GL(M)$, содержащая $SL(M)$ или содержащаяся в $H(M)$,
  инвариантна. Если $n > 2$ или $n = 2$, но $T != GF(2)$, $T != GF(3)$, то
  всякая инвариантная в $GL(M)$ подгруппа содержит $SL(M)$ или содержится в
  центре группы $GL(M)$.
] <th:invariant-general-linear-normal-subgroups>
Эта теорема позволяет получить одну серию простых групп. Обозначим символом
$Z(SL(M))$ центр группы $SL(M)$, а символом $PSL(M)$ — фактор-группу
$SL(M) \/ Z(SL(M))$. #idx("Группа", "PSL(M)") #theorem[
  Пусть $M$ есть $n$-мерное пространство над телом $T$ и $n > 2$ или $n = 2$, но
  $T$ содержит более трех элементов. Тогда $PSL(M)$ — простая группа.
] <th:invariant-projective-special-linear-simple>
#proof[
  Пусть $Gamma$ — истинная инвариантная подгруппа в $PSL(M)$. Тогда
  $Gamma = U \/ Z(SL(M))$, где $U$ — нормальный делитель в $SL(M)$, содержащий
  $Z(SL(M))$. По теоремам~@th:invariant-special-linear-normalized-subgroups и
  @th:invariant-plane-normalized-subgroups $U$ содержится в центре группы
  $GL(M)$. Но $U subset SL(M)$, поэтому $U = Z(SL(M))$. Отсюда следует простота
  группы $PSL(M)$.
]
Результаты §§~@sec:dieudonne-determinant, @sec:invariant-subgroups принадлежат
Дьедонне~@bib:Dieudonne1943. Изложение здесь близко к изложению
Артина~@bib:Artin1969.

Приведем еще без доказательства теоремы Розенберга~@bib:Rosenberg1958 о строении
$GL(M)$ для случая бесконечной размерности пространства $M$ над телом $T$.

Пусть $M : T = aleph_delta$, $delta >= 0$, $L = End M$, $G = GL(M)$, $e$ —
единица кольца $L$. Положим
#source(96, printed: 93)
$ Sigma = {s in L | (s - e)^2 = 0}. $
Тогда $Sigma$ — система образующих группы $G$. Группа $G$ совпадает со своим
коммутантом.

Для кардинала $aleph_nu$, $0 <= nu <= delta$, положим
$ F^nu = {f in L | Im f : T < aleph_nu}; $
$F^nu$ — двусторонний идеал кольца $L$. Введем группы $G_0$ и $G_(nu)(1)$:
$G_0 = (Z^* e + F^0) inter G$, где $Z$ — центр тела $T$,
$G_(nu)(1) = (e + F^nu) inter G$.

Пусть $N$ — истинный нормальный делитель группы $G$. Тогда либо $N subset G_0$,
либо $N = H G_(nu)(1)$, где $H$ — подгруппа группы $Z^* e$.
