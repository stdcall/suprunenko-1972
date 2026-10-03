#import "main-defs.typ": *
#import "statements.typ": *

== Примитивность и импримитивность <sec:linear-imprimitivity>

=== Определение импримитивности и простейшие свойства импримитивных групп
<ss:linear-imprimitivity-definition>

Пусть $V$ — линейное пространство над телом $T$, а $G$ — подгруппа группы
$GL(V)$. Если $V$ представимо в виде прямой суммы
$ V = sum Q_nu, quad nu in I, $ <eq:linear-imprimitivity-decomposition>
подпространств $Q_nu != (0)$, где $card I > 1$ и для любых $alpha in I$,
$g in G$
$
  g(Q_alpha) subset Q_beta, quad beta in I,
$ <eq:linear-imprimitivity-containment>
#source(151, printed: 148)
то группа $G$ называется _импримитивной_, разложение
@eq:linear-imprimitivity-decomposition — _разложением пространства $V$ на
системы импримитивности группы $G$_, а подпространства $Q_nu$ — _системами
импримитивности группы $G$_. В противном случае, группа называется
_примитивной_.
#idx("Группа", "линейная", "импримитивная")
#idx("Группа", "линейная", "примитивная")
#idx("Система импримитивности", "разложение на системы импримитивности")

#lemma[
  Пусть @eq:linear-imprimitivity-decomposition — разложение $V$ на системы
  импримитивности группы $G$. Тогда из включения
  @eq:linear-imprimitivity-containment следует равенство
  $ g(Q_alpha) = Q_beta. $
] <lem:linear-imprimitivity-equality>

#proof[
  Из @eq:linear-imprimitivity-containment и из определения импримитивности
  находим
  $ Q_alpha subset g^(-1)(Q_beta) subset Q_gamma, quad gamma in I. $
  <eq:linear-imprimitivity-inverse-containment>
  Так как $Q_nu$ — прямые слагаемые, то из
  @eq:linear-imprimitivity-inverse-containment вытекает
  $
    Q_alpha = Q_gamma, quad g^(-1)(Q_beta) = Q_alpha, quad g(Q_alpha) = Q_beta.
  $
]

Пусть @eq:linear-imprimitivity-decomposition — разложение пространства $V$ на
системы импримитивности группы $G$. Из леммы~@lem:linear-imprimitivity-equality
следует, что каждый элемент группы $G$ осуществляет некоторую подстановку
$overline(g)$ над системами импримитивности $Q_nu$, $nu in I$, т.~е. разложение
@eq:linear-imprimitivity-decomposition определяет сюръективный гомоморфизм
$
  gamma: G arrow Gamma, quad g mapsto overline(g),
$ <eq:linear-imprimitivity-permutation-homomorphism>
где
$ overline(g): Q_nu mapsto g(Q_nu), quad nu in I, $
а $Gamma$ — множество всех $overline(g)$. Ясно, что $Gamma$ — подгруппа
симметрической группы $S(X)$, где $X$ — множество всех $Q_nu$ из
@eq:linear-imprimitivity-decomposition. Пусть теперь $nu$ — фиксированный индекс
из $I$, а $Gamma_(Q_nu)$ — стабилизатор точки $Q_nu in X$ в группе $Gamma$.
Пользуясь гомоморфизмом @eq:linear-imprimitivity-permutation-homomorphism,
введем подгруппу $H_nu$ группы $G$, положив
$
  H_nu = gamma^(-1)(Gamma_(Q_nu)).
$ <eq:linear-imprimitivity-stabilizer-preimage>
Очевидно, что
$ H_nu = {h | h in G, h(Q_nu) = Q_nu}. $
При этих обозначениях верна

#source(152, printed: 149)
#theorem[
  Пусть $G$ — неприводимая импримитивная подгруппа группы $GL(V)$, а
  @eq:linear-imprimitivity-decomposition — разложение пространства $V$ на
  системы импримитивности $G$. Тогда:
  #enum(numbering: "(i)")[группа $Gamma$ транзитивна;][
    совокупность всех различных подгрупп $H_nu$, $nu in I$, есть класс
    сопряженных подгрупп группы $G$;
  ][
    для любого $nu in I$ ограничение $G_nu = H_nu | Q_nu$ есть неприводимая
    подгруппа группы $GL(Q_nu)$;
  ][
    для любых $alpha, beta in I$ $G_alpha$ и $G_beta$ подобны как линейные
    группы.
  ]
] <th:linear-imprimitivity-transitive-components>

#proof[
  Пусть $Y$ — орбита группы $Gamma$. Тогда сумма $W$ всех подпространств $Q_nu$,
  принадлежащих $Y$, есть инвариантное относительно $G$ подпространство
  пространства $V$. Отсюда и из неприводимости $G$ вытекает $W = V$, $Q_nu in Y$
  при любом $nu in I$, т.~е. $Gamma$ транзитивна. (i) доказано. Докажем (ii).
  Так как $Gamma$ транзитивна, то совокупность всех различных стабилизаторов
  $Gamma_x$ составляет класс сопряженных подгрупп группы $Gamma$
  (следствие~@cor:transitive-stabilizers-conjugate). Отсюда и из
  @eq:linear-imprimitivity-stabilizer-preimage вытекает (ii). Переходим к
  доказательству (iii). В силу (i) для фиксированного $alpha in I$ мы можем
  построить такое множество
  $ {g_nu}, quad nu in I, $ <eq:linear-imprimitivity-coset-representatives>
  элементов из $G$, что
  $ g_alpha = e, quad g_(nu)(Q_alpha) = Q_nu. $
  Так как ${gamma(g_nu)}$, $nu in I$, — полная система представителей левых
  смежных классов группы $Gamma$ по подгруппе $Gamma_(Q_alpha)$, то
  @eq:linear-imprimitivity-coset-representatives — полная система представителей
  левых смежных классов $G$ по $H_alpha$.

  Пусть $R_alpha$ — нетривиальное инвариантное относительно группы $G_alpha$
  подпространство пространства $Q_alpha$. Тогда
  $ R_nu = g_(nu)(R_alpha) subset Q_nu. $
  Положим
  $ R = sum R_nu, quad nu in I. $
  Для $g in G$ имеем
  $ g g_nu = g_mu h, quad h in H_alpha. $
  Поэтому
  $
    g(R_nu) = g g_(nu)(R_alpha) = g_mu h(R_alpha) subset g_(mu)(R_alpha) = R_mu.
  $
  #source(153, printed: 150)
  Следовательно, $g(R) subset R$. Так как $R != V$, то последнее противоречит
  неприводимости группы $G$. (iii) доказано. Остается доказать (iv). С помощью
  элементов @eq:linear-imprimitivity-coset-representatives зададим отображение
  $ phi: Q_alpha arrow Q_beta, quad x mapsto g_(beta)(x), quad x in Q_alpha. $
  Так как $g_(beta)(Q_alpha) = Q_beta$, то $phi$ — изоморфизм подпространств
  $Q_alpha$ и $Q_beta$. Как легко проверить,
  $ H_beta = g_beta H_alpha g_beta^(-1). $
  Для $b in G_beta = H_beta | Q_beta$ имеем
  $
    b = g_beta h_alpha g_beta^(-1) | Q_beta = phi a phi^(-1), quad a in G_alpha.
  $
  Следовательно,
  $ G_beta subset phi G_alpha phi^(-1). $
  С другой стороны, $G_alpha subset phi^(-1) G_beta phi$. Отсюда
  $ G_beta = phi G_alpha phi^(-1). $
  (iv) доказано.
]

Пусть $G$ — неприводимая импримитивная подгруппа в $GL(V)$, а
@eq:linear-imprimitivity-decomposition — разложение $V$ на системы
импримитивности группы $G$. Разложение @eq:linear-imprimitivity-decomposition
называется _непродолжаемым_, если группы $G_nu$ из
теоремы~@th:linear-imprimitivity-transitive-components примитивны.
#idx(
  "Система импримитивности",
  "разложение на системы импримитивности",
  "непродолжаемое",
)

#lemma[
  Пусть для неприводимой импримитивной подгруппы $G$ группы $GL(V)$ существует
  такое разложение @eq:linear-imprimitivity-decomposition пространства $V$ над
  телом $T$ на системы импримитивности $G$, что
  $ Q_nu: T < infinity, quad nu in I. $ <eq:linear-imprimitivity-finite-blocks>
  Тогда имеется непродолжаемое разложение $V$ на системы импримитивности $G$.
] <lem:linear-imprimitivity-maximal-refinement>

#proof[
  Если группы $G_nu$ примитивны, то @eq:linear-imprimitivity-decomposition —
  непродолжаемое разбиение. Пусть группа $G_alpha$ импримитивна и
  $ Q_alpha = Q_(alpha 1) + dots + Q_(alpha m) $
  — разложение $Q_alpha$ на системы импримитивности группы $G_alpha$. С помощью
  элементов @eq:linear-imprimitivity-coset-representatives построим систему
  подпространств
  $ Q_(nu j) = g_(nu)(Q_(alpha j)). $
  #source(154, printed: 151)
  Пространство $V$ можно представить в виде
  $ V = sum Q_(nu j), quad nu in I, quad j = 1, dots, m. $
  <eq:linear-imprimitivity-refined-decomposition>
  Для $g in G$ имеем
  $
    g(Q_(nu j)) = g g_(nu)(Q_(alpha j)) = g_mu h(Q_(alpha j)) \
    = g_(mu)(Q_(alpha k)) = Q_(mu k), quad h in H_alpha.
  $
  Следовательно, @eq:linear-imprimitivity-refined-decomposition также является
  разложением пространства $V$ на системы импримитивности группы $G$, причем
  $ Q_(alpha j): T < Q_alpha: T < infinity. $
  Отсюда и вытекает лемма.
]

#corollary(of: [@lem:linear-imprimitivity-maximal-refinement])[
  Для неприводимой импримитивной подгруппы $G$ группы $GL(V)$, где $V$ —
  пространство конечной размерности, всегда есть непродолжаемое разложение $V$
  на системы импримитивности $G$.
] <cor:linear-imprimitivity-finite-refinement>

Если для группы $G$ существует такое разложение
@eq:linear-imprimitivity-decomposition на ее системы импримитивности, что все
подпространства $Q_nu$ одномерны, то группа $G$ называется _мономиальной_.
#idx("Группа", "мономиальная")

#theorem[
  Пусть $G$ — неприводимая импримитивная подгруппа группы $GL(V)$, и пусть
  существует такое разложение @eq:linear-imprimitivity-decomposition
  пространства $V$ на системы импримитивности группы $G$, что $card I = k$, где
  $k$ — натуральное число. Тогда $G$ обладает нормальным делителем $N$, индекс
  которого в $G$ делит $k!$ и делится на $k$.
] <th:linear-imprimitivity-permutation-quotient>

#proof[
  Пусть $N = Ker gamma$ (см. @eq:linear-imprimitivity-permutation-homomorphism).
  Тогда, по теореме~@th:linear-imprimitivity-transitive-components,
  $Gamma approx.eq G slash N$ — транзитивная подгруппа симметрической группы
  $S_k$. Отсюда и следует теорема.
]

В случае, когда $V$ имеет конечную размерность $n$ над телом $T$, верна

#theorem(title: [Критерий импримитивности])[
  Неприводимая подгруппа $G$ группы $GL(V)$ тогда и только тогда импримитивна,
  когда существует такое подпространство $Q$ пространства $V$, что
  $Q: T = m < n$, $m divides n$, а индекс подгруппы $H = {h | h in G, h(Q) = Q}$
  в $G$ равен $n m^(-1)$.
] <th:linear-imprimitivity-criterion>

#proof[
  Пусть $G$ — импримитивная неприводимая подгруппа $GL(V)$, а
  @eq:linear-imprimitivity-decomposition — разложение $V$ на системы
  импримитивности $G$. Полагая
  $ Q = Q_alpha, quad H = H_alpha, $
  #source(155, printed: 152)
  видим, что $Q: T = m$, $m divides n$, а $G: H = n m^(-1)$. Необходимость
  доказана. Докажем достаточность. Пусть группа $G$ неприводима, а
  подпространство $Q$ в $V$ удовлетворяет условиям теоремы, $k = n m^(-1)$,
  $ b_1 = e, quad b_2, dots, b_k $
  — полная система представителей левых смежных классов $G$ по $H$. Построим
  подпространство
  $
    R = Q + b_(2)(Q) + dots + b_(k)(Q).
  $ <eq:linear-imprimitivity-translated-subspace>
  Для $g in G$ имеем
  $ g(b_(mu)(Q)) = b_nu h(Q) = b_(nu)(Q), quad h in H. $
  Следовательно, $g(R) = R$. Так как группа $G$ неприводима, то $R = V$. Но
  размерность $R$ равна $n$ только тогда, когда
  @eq:linear-imprimitivity-translated-subspace — прямая сумма $b_(mu)(Q)$. С
  другой стороны,
  $ g(b_(mu)(Q)) = b_(nu)(Q). $
  Таким образом, @eq:linear-imprimitivity-translated-subspace — разложение $V$
  на системы импримитивности группы $G$.
]

=== Сплетение линейной группы и группы подстановок
<ss:linear-imprimitivity-wreath-product>

Пусть $U$ — линейное пространство над телом $T$, $G_1$ — подгруппа группы
$GL(U)$, а $Gamma$ — подгруппа симметрической группы $S_k$, перемещающей числа
$1, dots, k$, $k > 1$. Декартову степень
$ U^k = V_1 $
будем трактовать как линейное пространство над телом $T$, произвольный вектор
$v in V_1$ будем записывать в виде
$ v = (u_1, dots, u_k), quad u_j in U. $
Для любых $f_1, dots, f_k in G_1$, $s in Gamma$ определим отображение
$ f: V_1 arrow V_1, quad f = chevron.l f_1, dots, f_k, s chevron.r, $
положив
$
  f(v) = f(u_1, dots, u_k) = overline(v) in V_1,
$ <eq:linear-imprimitivity-wreath-action>
где $s(nu)$-я компонента вектора $overline(v)$ равна
$ f_(nu)(u_nu), quad nu = 1, dots, k. $

#source(156, printed: 153)
Очевидно, что $f$ — автоморфизм пространства $V_1$. Множество всех таких
автоморфизмов $f$ обозначим буквой $F$. Пусть
$g = chevron.l g_1, dots, g_k, r chevron.r in F$. Тогда
$ g f(v) = g(overline(v)) = overline(overline(v)) in V_1, $
где $r s(nu)$-я компонента вектора $overline(overline(v))$ равна
$ g_(s(nu)) f_(nu)(u_nu), quad nu = 1, dots, k. $
Следовательно,
$ g f = chevron.l g_(s(1)) f_1, dots, g_(s(k)) f_k, r s chevron.r in F. $
<eq:linear-imprimitivity-wreath-multiplication>
Из @eq:linear-imprimitivity-wreath-multiplication вытекает, что $F$ — подгруппа
группы $GL(V_1)$. Группу $F$ назовем _сплетением линейной группы $G_1$ и группы
подстановок $Gamma$_ и обозначим $G_1 wreath Gamma$.
#idx("Сплетение линейной группы и группы подстановок")

_Группа $F = G_1 wreath Gamma$ импримитивна._ Действительно, пусть
подпространство $Q_j$ пространства $V_1 = U^k$ состоит из всех векторов вида
$(0, dots, u_j, dots, 0)$, где $u_j in U$ является $j$-й компонентой
($j = 1, dots, k$). Тогда, очевидно,
$ V_1 = Q_1 + dots + Q_k. $ <eq:linear-imprimitivity-wreath-blocks>
В силу @eq:linear-imprimitivity-wreath-action, для $f in F$ имеем
$ f(Q_j) = Q_(s(j)). $
Следовательно, группа $F$ импримитивна, а @eq:linear-imprimitivity-wreath-blocks
— разложение пространства $V_1$ на системы импримитивности группы $F$.

Очевидно, что отображение
$
  tilde(gamma): F arrow Gamma,
  quad chevron.l f_1, dots, f_k, s chevron.r mapsto s
$
является сюръективным гомоморфизмом, причем $Ker tilde(gamma)$ — прямое
произведение $k$ экземпляров группы $G_1$. Следовательно, $F$ — расширение
прямого произведения $k$ экземпляров группы $G_1$ с помощью группы $Gamma$.

#lemma[
  Пусть $G_1$ и $H$ — сопряженные подгруппы группы $GL(U)$, а $Gamma$ и $Phi$ —
  сопряженные подгруппы группы $S_k$. Тогда $G_1 wreath Gamma$ и $H wreath Phi$
  — сопряженные подгруппы группы $GL(U) wreath S_k$.
] <lem:linear-imprimitivity-conjugate-wreath-products>

#proof[
  Пусть
  $
    H = a G_1 a^(-1), quad Phi = b Gamma b^(-1), quad a in GL(U), quad b in S_k.
  $
  #source(157, printed: 154)
  Возьмем в $GL(U) wreath S_k$ элемент $c = chevron.l a, dots, a, b chevron.r$.
  Тогда
  $ H wreath Phi = c(G_1 wreath Gamma)c^(-1). $
  Действительно, из @eq:linear-imprimitivity-wreath-multiplication вытекает
  $ c^(-1) = chevron.l a^(-1), dots, a^(-1), b^(-1) chevron.r. $
  Для $f in F$ с помощью @eq:linear-imprimitivity-wreath-multiplication находим
  $
    f c^(-1) = chevron.l f_(b^(-1)(1)) a^(-1), dots,
    f_(b^(-1)(k)) a^(-1), s b^(-1) chevron.r,
  $
  $
    c f c^(-1) &= chevron.l a f_(b^(-1)(1)) a^(-1), dots,
    a f_(b^(-1)(k)) a^(-1), b s b^(-1) chevron.r \
    &= chevron.l h_1, dots, h_k, phi chevron.r, quad h_j in H, quad phi in Phi.
  $
  Следовательно,
  $
    c f c^(-1) in H wreath Phi,
    quad c(G_1 wreath Gamma)c^(-1) subset H wreath Phi.
  $
  Таким же приемом докажем, что
  $ c^(-1)(H wreath Phi)c subset G_1 wreath Gamma. $
  Отсюда
  $ c(G_1 wreath Gamma)c^(-1) = H wreath Phi. $
]

#lemma[
  Пусть $G_1$ — неприводимая подгруппа группы $GL(U)$, а $Gamma$ — транзитивная
  подгруппа симметрической группы $S_k$, $k > 1$. Тогда группа
  $F = G_1 wreath Gamma$ почти всегда неприводима. Единственным исключением
  служит случай, когда $G_1$ — единичная группа.#ed-note[
    Исключение в оригинале ограничено одномерным пространством над $GF(2)$. При
    единичной $G_1$ диагональная прямая инвариантна над любым телом, в частности
    над $GF(3)$.
  ]
] <lem:linear-imprimitivity-wreath-irreducibility>

#proof[
  Пусть выполняются условия леммы, $G_1 != (e)$, $R != (0)$ — инвариантное
  относительно $F$ подпространство пространства $V_1$, $v in R$, $v != 0$. Тогда
  $ v = q_1 + dots + q_k, quad q_j in Q_j, quad q_alpha != 0. $
  Подпространство неподвижных векторов группы $G_1$ инвариантно и, в силу
  неприводимости и неединичности $G_1$, равно нулю. Так как $F$ содержит прямое
  произведение $k$ экземпляров группы $G_1$, то в $F$ есть такой элемент $f$,
  что
  $ f(q_nu) = q_nu quad "для" nu != alpha, $
  $ f(q_alpha) = p_alpha in Q_alpha, quad p_alpha != q_alpha. $
  Далее, $f(v) - v in R$, следовательно,
  $
    v_alpha = p_alpha - q_alpha in R, quad v_alpha != 0,
    quad v_alpha in Q_alpha.
  $
  #source(158, printed: 155)
  Так как группа $G_1$ неприводима, то $Q_alpha subset R$. В силу транзитивности
  группы $Gamma$ отсюда вытекает, что
  $ Q_nu subset R, quad nu = 1, dots, k. $
  Следовательно,
  $ R = V_1, $
  т.~е. группа $F$ неприводима.

  Остается рассмотреть случай, когда $G_1$ — единичная группа. В силу
  неприводимости $G_1$ пространство $U$ одномерно. Выберем в каждом $Q_j$
  соответствующий базисный вектор $q_j$. Тогда для $f in F$ имеем
  $ f(q_j) = q_(s(j)), quad s in Gamma. $
  Следовательно, для $v = q_1 + dots + q_k$ $f(v) = v$. Отсюда вытекает
  приводимость $F$.
]

Пусть теперь $G$ — неприводимая импримитивная подгруппа $GL(V)$, где $V$ —
конечномерное линейное пространство над телом $T$,
$ V = Q_1 + dots + Q_k $ <eq:linear-imprimitivity-finite-decomposition>
— разложение $V$ на системы импримитивности группы $G$, а
$ gamma: G arrow Gamma $ <eq:linear-imprimitivity-finite-permutation-action>
— гомоморфизм, определяемый разложением
@eq:linear-imprimitivity-finite-decomposition (см.
@eq:linear-imprimitivity-permutation-homomorphism). Так как группа $Gamma$
транзитивна, то в $G$ можно выбрать такие элементы
$
  g_1 = e, quad g_2, dots, g_k,
$ <eq:linear-imprimitivity-finite-representatives>
что
$ g_(nu)(Q_1) = Q_nu, quad nu = 1, dots, k. $
Положим, как выше,
$
  H_nu = {h | h in G, h(Q_nu) = Q_nu}, quad G_nu = H_nu | Q_nu, \
  nu = 1, dots, k.
$ <eq:linear-imprimitivity-finite-stabilizers>
Если $phi_nu = g_nu | Q_1$, то, как следует из доказательства утверждения (iv)
теоремы~@th:linear-imprimitivity-transitive-components,
$ G_nu = phi_nu G_1 phi_nu^(-1). $ <eq:linear-imprimitivity-finite-conjugacy>
Следовательно, если
$ v_(11), dots, v_(1 m) $ <eq:linear-imprimitivity-first-basis>
#source(159, printed: 156)
— какой-либо базис пространства $Q_1$, а
$ v_(nu j) = g_(nu)(v_(1 j)), quad j = 1, dots, m, $
то группа $G_nu$ в базисе
$ v_(nu 1), dots, v_(nu m) $ <eq:linear-imprimitivity-transported-basis>
задается той же группой $A_1$ матриц над $T$, что и группа $G_1$ в базисе
@eq:linear-imprimitivity-first-basis.

При этих обозначениях верна

#lemma[
  Группа $G$ подобна как линейная группа некоторой подгруппе сплетения
  $G_1 wreath Gamma$.
] <lem:linear-imprimitivity-wreath-embedding>

#proof[
  Сперва построим подгруппу $B$ группы $GL(V)$, изоморфную прямому произведению
  групп $G_1, dots, G_k$. Положим
  $ B = B_1 times dots times B_k, quad B_j | Q_j = G_j, $
  а $B_j | Q_i$ — единичная группа при $i != j$. Тогда для любого $g in G$
  $ g B g^(-1) = B. $
  Действительно, в силу @eq:linear-imprimitivity-finite-decomposition,
  $ g(Q_j) = Q_nu. $
  Если $x in Q_nu$, $b_j in B_j$, то
  $ g b_j g^(-1)(x) = g a_j g^(-1)(x) = a_(nu)(x) = b_(nu)(x), $
  где $a_j in G_j$, $a_nu in G_nu$, $b_nu in B_nu$. Если же $x in Q_mu$,
  $mu != nu$, то $g^(-1)(x) in Q_i$, $i != j$, следовательно,
  $ g b_j g^(-1)(x) = g b_(j)(g^(-1)(x)) = g g^(-1)(x) = x. $
  Отсюда
  $ g B_j g^(-1) = B_nu, quad g B g^(-1) = B. $
  Рассмотрим теперь группу $overline(F) = B G$. Так как для $b in B$
  $ b(Q_j) = Q_j, $
  то группа $overline(F)$ тоже импримитивна и
  @eq:linear-imprimitivity-finite-decomposition есть разложение пространства $V$
  на системы импримитивности группы $overline(F)$. Покажем, что группы
  $overline(F)$ и $G_1 wreath Gamma$ подобны как #source(160, printed: 157)
  линейные группы. В качестве $T$-базиса $V$ возьмем систему векторов
  $ v_(11), dots, v_(1 m), dots, v_(k 1), dots, v_(k m) $
  <eq:linear-imprimitivity-total-basis>
  (см. @eq:linear-imprimitivity-first-basis и
  @eq:linear-imprimitivity-transported-basis). Для $g in overline(F)$ имеем
  $
    g(v_(nu mu)) = sum_(j=1)^m v_(i_nu j) alpha_(j mu)^nu,
    quad alpha_(j mu)^nu in T,
  $ <eq:linear-imprimitivity-block-action>
  где $i_1, dots, i_k$ — перестановка чисел $1, dots, k$. Из
  @eq:linear-imprimitivity-block-action, в силу выбора базиса
  @eq:linear-imprimitivity-total-basis, находим
  $
    g_nu g_(i_nu)^(-1) g(v_(nu mu)) = sum_(j=1)^m v_(nu j) alpha_(j mu)^nu
    = h^nu(v_(nu mu)), quad h^nu in H_nu.
  $
  <eq:linear-imprimitivity-block-transport>
  Из @eq:linear-imprimitivity-block-action и
  @eq:linear-imprimitivity-block-transport вытекает
  $
    a_nu = norm(alpha_(j mu)^nu) in A_1.
  $ <eq:linear-imprimitivity-block-matrices>
  Соотношения @eq:linear-imprimitivity-block-action и
  @eq:linear-imprimitivity-block-matrices показывают, что $overline(F)$ подобна
  как линейная группа группе $G_1 wreath Gamma$. Так как $overline(F) supset G$,
  то лемма доказана.
]

Пусть теперь $overline(theta)$ — какое-либо абстрактное теоретико-групповое
свойство, подчиненное двум следующим условиям:
#enum(numbering: "1)")[
  Если группа обладает свойством $overline(theta)$, то любая ее подгруппа и
  фактор-группа тоже обладают свойством $overline(theta)$.
][
  Если нормальный делитель $N$ группы $H$ и фактор-группа $H slash N$ обладают
  свойством $overline(theta)$, то и $H$ обладает свойством $overline(theta)$.
]
Группу, обладающую свойством $overline(theta)$, будем кратко называть
$overline(theta)$-группой. $overline(theta)$-группами являются, например,
разрешимые группы, $Pi$-группы и, в частности, $p$-группы. Из определения
$overline(theta)$-группы следует, что сплетение $G_1 wreath Gamma$ тогда и
только тогда является $overline(theta)$-группой, когда $G_1$ и $Gamma$ суть
$overline(theta)$-группы.

#theorem[
  Пусть $G$ — неприводимая максимальная $overline(theta)$-подгруппа группы
  $GL(V)$, где $V$ — линейное пространство конечной размерности $n$ над телом
  $T$. Тогда $G$ либо примитивна, либо подобна как линейная группа сплетению
  $G_1 wreath Gamma$, где $G_1$ — максимальная примитивная
  $overline(theta)$-подгруппа группы $GL(Q)$, а $Gamma$ — максимальная
  транзитивная $overline(theta)$-подгруппа симметрической группы $S_k$, $Q$ —
  подпространство пространства $V$, $(Q: T) k = n$.
] <th:linear-imprimitivity-maximal-wreath-decomposition>

#source(161, printed: 158)
#proof[
  Если группа $G$ примитивна, то теорема очевидна. Пусть $G$ импримитивна.
  Тогда, в силу леммы~@lem:linear-imprimitivity-maximal-refinement, для $G$
  существует непродолжаемое разложение
  @eq:linear-imprimitivity-finite-decomposition пространства $V$ на системы
  импримитивности группы $G$. Так как $G$ является $overline(theta)$-группой, то
  группы $G_1$ и $Gamma$, связанные с разложением
  @eq:linear-imprimitivity-finite-decomposition, — тоже
  $overline(theta)$-группы. Согласно
  лемме~@lem:linear-imprimitivity-wreath-embedding группа $G$ подобна как
  линейная группа некоторой подгруппе сплетения $G_1 wreath Gamma$, причем $G_1$
  примитивна, а $Gamma$ транзитивна. Так как $G$ максимальна среди
  $overline(theta)$-подгрупп $GL(V)$, а $G_1 wreath Gamma$ есть
  $overline(theta)$-подгруппа, то $G$ подобна $G_1 wreath Gamma$. Из
  максимальности $G$ также следует максимальность $G_1$ в $GL(Q)$ и
  максимальность $Gamma$ в $S_k$ среди $overline(theta)$-подгрупп.
]

=== Кронекерово произведение линейных преобразований
<ss:linear-imprimitivity-kronecker-product>

Пусть $X$ — пространство линейных форм над полем $Delta$ с переменными
$ x_1, dots, x_n, $ <eq:linear-imprimitivity-first-variables>
$Y$ — пространство линейных форм над $Delta$ с переменными
$ y_1, dots, y_m, $ <eq:linear-imprimitivity-second-variables>
а $V$ есть $n m$-мерное пространство билинейных форм над $Delta$ с базисом
$ x_1 y_1, dots, x_n y_1, dots, x_1 y_m, dots, x_n y_m. $
<eq:linear-imprimitivity-bilinear-basis>
Пусть, далее, $f in Hom(X, X)$, $g in Hom(Y, Y)$, $a = norm(alpha_(i j))$ —
матрица $f$ в базисе @eq:linear-imprimitivity-first-variables, а
$b = norm(beta_(k l))$ — матрица $g$ в базисе
@eq:linear-imprimitivity-second-variables. _Кронекеровым произведением
эндоморфизмов $f$ и $g$_ назовем эндоморфизм $f dot(times) g$ пространства $V$,
определяемый формулами
#idx("Кронекерово произведение", "эндоморфизмов")
$
  (f dot(times) g)(x_i y_j) = f(x_i) g(y_j), \
  i = 1, dots, n, quad j = 1, dots, m.
$ <eq:linear-imprimitivity-kronecker-action>
Очевидно, что
$
  (f dot(times) g)(x_i y_j) =
  sum_(k=1)^n sum_(l=1)^m x_k y_l alpha_(k i) beta_(l j), \
  i = 1, dots, n, quad j = 1, dots, m.
$
<eq:linear-imprimitivity-kronecker-expansion>
Как легко проверить, $n m$-матрица над $Delta$
$
  mat(
    delim: "[", a beta_(11), dots, a beta_(1 m);
    dots, dots, dots; a beta_(m 1), dots, a beta_(m m)
  ) = a dot(times) b
$
<eq:linear-imprimitivity-kronecker-matrix>
#source(162, printed: 159)
служит матрицей эндоморфизма $f dot(times) g$ в базисе
@eq:linear-imprimitivity-bilinear-basis. Матрица $a dot(times) b$, определяемая
равенством @eq:linear-imprimitivity-kronecker-matrix, называется _кронекеровым
произведением матриц $a$ и $b$_.
#idx("Кронекерово произведение", "матриц")

Пусть теперь $alpha in Delta$, $a$ и $c$ — матрицы из $Delta_n$, а $b$ и $d$ —
из $Delta_m$. Тогда из @eq:linear-imprimitivity-kronecker-matrix вытекают
следующие равенства:
$
  (a dot(times) b) alpha &= a alpha dot(times) b = a dot(times) b alpha, \
  (a + c) dot(times) b &= a dot(times) b + c dot(times) b, \
  a dot(times)(b + d) &= a dot(times) b + a dot(times) d, \
  (a dot(times) b)(c dot(times) d) &= a c dot(times) b d, \
  a dot(times) E_m &= diag[a, dots, a] in Delta_(n m), \
  E_n dot(times) b &= mat(
    delim: "[", beta_(11) E_n, dots, beta_(1 m) E_n;
    dots, dots, dots; beta_(m 1) E_n, dots, beta_(m m) E_n
  ).
$ <eq:linear-imprimitivity-kronecker-identities>
В частности, для обратимых матриц $a$ и $b$ имеем
$ a^(-1) dot(times) b^(-1) = (a dot(times) b)^(-1). $
Из @eq:linear-imprimitivity-kronecker-matrix следует, что
$
  a dot(times) b = E_(n m) <=> a = alpha E_n, quad b = beta E_m,
  quad alpha beta = 1, quad alpha, beta in Delta.
$
<eq:linear-imprimitivity-kronecker-kernel>
Если $A$ — подмножество $Delta_n$, а $B$ — подмножество $Delta_m$, то
_кронекеровым произведением_ $A dot(times) B$ назовем множество всех
$a dot(times) b$, где $a in A$, $b in B$.

Кронекерово произведение определяет сюръективный гомоморфизм
$
  h: GL(n, Delta) times GL(m, Delta) arrow GL(n, Delta) dot(times) GL(m, Delta),
$
где $GL(n, Delta) times GL(m, Delta)$ — прямое произведение групп, а
$h: (a, b) mapsto a dot(times) b$. Из @eq:linear-imprimitivity-kronecker-kernel
следует, что $Ker h$ состоит из всех пар вида
$ chevron.l alpha E_n, alpha^(-1) E_m chevron.r, quad alpha in Delta^*, $
т.~е.
$ Ker h approx.eq Delta^*. $
Отсюда вытекает

#lemma[
  Пусть $A$ — подгруппа $GL(n, Delta)$, а $B$ — подгруппа $GL(m, Delta)$. Тогда
  $ A dot(times) B approx.eq (A times B) slash M, $
  #source(163, printed: 160)
  где $A times B$ — прямое произведение, а $M$ — подгруппа группы $A times B$,
  изоморфная некоторой подгруппе группы $Delta^*$.
] <lem:linear-imprimitivity-kronecker-quotient>

#lemma[
  Пусть $G$ — абсолютно неприводимая подгруппа $GL(n, Delta)$. Тогда
  централизатор $C$ группы $G dot(times) E_m$ в $GL(n m, Delta)$ совпадает с
  $E_n dot(times) GL(m, Delta)$.
] <lem:linear-imprimitivity-kronecker-centralizer>

#proof[
  Запишем матрицы группы $GL(n m, Delta)$ как $m times m$-матрицы
  $c = norm(c_(i j))$ над $Delta_n$. Если $c in C$, то все $c_(i j)$, в силу
  @eq:linear-imprimitivity-kronecker-identities, принадлежат централизатору $G$
  в $Delta_n$. Так как $G$ абсолютно неприводима, то
  $ c_(i j) = gamma_(i j) E_n, quad gamma_(i j) in Delta. $
  Отсюда и из последнего равенства @eq:linear-imprimitivity-kronecker-identities
  вытекает требуемое.
]

#lemma[
  Пусть $A$ — подгруппа $GL(n, Delta)$, а $B$ — подгруппа $GL(m, Delta)$. Группа
  $A dot(times) B$ тогда и только тогда абсолютно неприводима, когда обе группы
  $A$ и $B$ абсолютно неприводимы.
] <lem:linear-imprimitivity-kronecker-absolute-irreducibility>

#proof[
  Рассмотрим линейную $Delta$-оболочку $[A dot(times) B]_Delta$ группы
  $A dot(times) B$. Из @eq:linear-imprimitivity-kronecker-identities следует
  включение
  $ [A dot(times) B]_Delta supset [A]_Delta dot(times) [B]_Delta. $
  <eq:linear-imprimitivity-kronecker-envelope>
  Пусть $A$ и $B$ абсолютно неприводимы. Тогда
  $ [A]_Delta = Delta_n, quad [B]_Delta = Delta_m. $
  Если теперь $e_(i j)$ ($i, j = 1, dots, n$) — канонический базис пространства
  $Delta_n$, $epsilon_(k l)$ ($k, l = 1, dots, m$) — канонический базис в
  $Delta_m$, то, как вытекает из @eq:linear-imprimitivity-kronecker-matrix,
  произведения $e_(i j) dot(times) epsilon_(k l)$ составят базис алгебры
  $Delta_(n m)$. Отсюда и из @eq:linear-imprimitivity-kronecker-envelope следует
  $ [A dot(times) B]_Delta = Delta_(n m). $
  Достаточность доказана. Докажем необходимость. Пусть
  $ a_1, dots, a_k $
  — максимальная система линейно независимых элементов в $A$,
  $ b_1, dots, b_l $
  — максимальная система линейно независимых элементов в $B$. Тогда, в силу
  @eq:linear-imprimitivity-kronecker-identities, любой элемент группы
  #source(164, printed: 161)
  $A dot(times) B$ есть линейная комбинация $k l$ элементов вида
  $ a_i dot(times) b_j, quad i = 1, dots, k, quad j = 1, dots, l. $
  Следовательно, из абсолютной неприводимости $A dot(times) B$ вытекает
  абсолютная неприводимость групп $A$ и $B$.
]

Заметим, что в лемме~@lem:linear-imprimitivity-kronecker-absolute-irreducibility
абсолютно неприводимые группы нельзя заменить неприводимыми. Неприводимость
$A dot(times) B$ всегда влечет за собой неприводимость $A$ и $B$, но, как
показывает следующий пример, группа $A dot(times) B$ может оказаться приводимой,
когда обе группы неприводимы. Действительно, пусть $R$ — поле вещественных
чисел, $A = B$ — группа всех вещественных матриц вида
$ mat(delim: "[", alpha, beta; -beta, alpha), quad alpha^2 + beta^2 != 0. $
Очевидно, $A dot(times) A$ — абелева подгруппа группы $GL(4, R)$. Но в
$GL(4, R)$ нет неприводимых абелевых подгрупп.

Возвратимся снова к произвольному полю $Delta$.

#lemma[
  Из примитивности группы $A dot(times) B$ следует примитивность групп $A$ и
  $B$.
] <lem:linear-imprimitivity-kronecker-primitivity>

#proof[
  Пусть группа $A$ импримитивна, а
  $ u_(11), dots, u_(1 r_1); dots; u_(s 1), dots, u_(s r_s) $
  — базисы $s$ систем импримитивности группы $A$. Построим подпространство $Q_i$
  размерности $r_i m$ пространства $V$ с базисом
  $ u_(i k) y_j, quad k = 1, dots, r_i; quad j = 1, dots, m. $
  Очевидно, что
  $ V = Q_1 + dots + Q_s $
  — разложение $V$ на системы импримитивности $A dot(times) B$. Таким же приемом
  доказывается, что импримитивность $B$ влечет импримитивность $A dot(times) B$.
]
