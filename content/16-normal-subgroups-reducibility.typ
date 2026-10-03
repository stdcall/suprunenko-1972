#import "main-defs.typ": *
#import "statements.typ": *

== О нормальных делителях вполне приводимых групп
<sec:normal-subgroups-reducibility>

=== Леммы о нормализаторе <ss:normal-subgroups-normalizer>

Пусть $V$ — конечномерное линейное пространство над телом $T$, $H$ — подгруппа
группы $GL(V)$, а $G$ — нормализатор подгруппы $H$ в $GL(V)$. Будем
рассматривать пространство $V$ как #source(165, printed: 162) операторную
аддитивную группу $V(Omega)$ с областью операторов $Omega = T union H$. Таким
образом, допустимыми подгруппами группы $V(Omega)$ окажутся такие
подпространства $W$ пространства $V$, что $h(W) = W$ для $h$ из $H$. При этих
предположениях докажем две следующие леммы.

#lemma[
  Пусть $g in G$, а $W$ — допустимая подгруппа группы $V(Omega)$. Тогда верны
  три утверждения:
  #enum(numbering: "(i)")[
    $g(W)$ — допустимая подгруппа группы $V(Omega)$;
  ][
    группа $H | g(W)$ подобна группе $H | W$;
  ][
    $g(W)$ тогда и только тогда операторно проста, когда $W$ операторно проста.
  ]
] <lem:normal-subgroups-normalizer-transport>

#proof[
  По условию $h(W) = W$ для любого $h$ из $H$. С другой стороны, каждый элемент
  $overline(h)$ группы $H$ можно записать в виде
  $ overline(h) = g h g^(-1), quad h in H. $
  Отсюда
  $ overline(h)(g(W)) = g h(W) = g(W). $
  (i) доказано. Для доказательства (ii) рассмотрим отображение
  $gamma: W arrow g(W)$, $x mapsto g(x)$. Так как $g in GL(V)$, то $gamma$ —
  изоморфизм подпространств $W$ и $g(W)$ (операторность изоморфизма $gamma$ не
  утверждается!). Группа $H | g(W)$ есть множество всех отображений вида
  $overline(h) | g(W)$, где $overline(h) = g h g^(-1)$, $h in H$. Для $x in W$
  $ overline(h)(g(x)) = g h g^(-1) g(x). $
  Полагая $h | W = h_W$, отсюда находим
  $
    overline(h)(g(x)) = gamma h_W gamma^(-1)(g(x)), \
    overline(h) | g(W) = gamma h_W gamma^(-1).
  $
  Следовательно, группа $H | g(W)$ подобна $H | W$. Утверждение (iii) легко
  получить из (i).
]

#lemma[
  Пусть $g in G$, а $W_1$ и $W_2$ — операторно изоморфные допустимые подгруппы
  группы $V(Omega)$. Тогда $g(W_2)$ операторно изоморфна группе $g(W_1)$.
] <lem:normal-subgroups-isomorphism-transport>

#proof[
  Пусть
  $ f: W_1 arrow W_2 $
  — операторный изоморфизм. Тогда для $lambda in T$, $x, y in W_1$, $h in H$
  имеем
  $
    f(x + y) = f(x) + f(y), quad f(x lambda) = f(x) lambda,
    quad f(h x) = h f(x).
  $
  #source(166, printed: 163)
  Введем отображение
  $ f_1: g(W_1) arrow g(W_2), quad g(x) mapsto g(f(x)). $
  Очевидно, $f_1$ биективно. Для $f_1$ находим
  $
    f_(1)(g(x) + g(y)) & = f_(1)(g(x + y)) = g(f(x + y)) \
                       & = g(f(x) + f(y)) = g f(x) + g f(y) \
                       & = f_(1)(g(x)) + f_(1)(g(y)),
  $
  $
    f_(1)(g(x) lambda) & = f_(1)(g(x lambda)) = g(f(x lambda)) \
                       & = g(f(x) lambda) = g(f(x)) lambda = f_(1)(g(x)) lambda.
  $
  Для любого $h in H$ положим
  $ h_1 = g^(-1) h g. $
  Тогда
  $
    f_(1)[h(g(x))] & = f_(1)[g(h_(1)(x))] = g[f(h_(1)(x))] \
                   & = g(h_1 f(x)) = g h_(1)(f(x)) \
                   & = h g(f(x)) = h f_(1)(g(x)).
  $
  Следовательно, $f_1$ — операторный изоморфизм.
]

Приведем еще одну простую лемму о централизаторе группы $H$ в $GL(V)$.

#lemma[
  Если $g$ принадлежит централизатору группы $H$ в группе $GL(V)$, а $W$ —
  допустимая подгруппа группы $V(Omega)$, то подгруппы $W$ и $g(W)$ операторно
  изоморфны.
] <lem:normal-subgroups-centralizer-isomorphism>

#proof[
  Отображение $gamma: W arrow g(W)$, где $gamma(x) = g(x)$ для $x in W$,
  является операторным изоморфизмом. Действительно, для любого $h$ из $H$ можно
  написать
  $ gamma(h(x)) = g h(x) = h g(x) = h gamma(x). $
]

=== Теоремы Клиффорда <ss:normal-subgroups-clifford-theorems>

Пусть, как и выше, $V$ — конечномерное линейное пространство над телом $T$.
#idx("Теорема", "Клиффорда", "первая", target: <th:clifford-first>)

#theorem(title: [Первая теорема Клиффорда])[
  Пусть $G$ — неприводимая подгруппа группы $GL(V)$, а $H$ — нормальный делитель
  группы $G$. Тогда справедливы два следующих утверждения:
  #enum(numbering: "(i)")[
    $H$ вполне приводим;
  ][
    для любых двух инвариантных неприводимых относительно $H$ подпространств
    $W_1$ и $W_2$ пространства $V$, группы $H | W_1$ и $H | W_2$ подобны.
  ]
] <th:clifford-first>

#source(167, printed: 164)
#proof[
  Пусть $L_1$ — неприводимое инвариантное относительно $H$ подпространство
  пространства $V$. Если $L_1 = V$, то теорема доказана. Если $L_1 != V$, то в
  $G$ найдется такой элемент $g_2$, что
  $ g_(2)(L_1) != L_1. $ <eq:normal-subgroups-distinct-translate>
  В силу леммы~@lem:normal-subgroups-normalizer-transport $g_(2)(L_1)$ —
  инвариантное неприводимое относительно $H$ подпространство. Так как верно
  @eq:normal-subgroups-distinct-translate, то $L_1 + g_(2)(L_1)$ — прямая сумма.
  Пусть теперь
  $ g_2, dots, g_r $ <eq:normal-subgroups-independent-translates>
  — такие элементы группы $G$, что
  $ L = L_1 + g_(2)(L_1) + dots + g_(r)(L_1) $
  — прямая сумма, а для каждого $g in G$ сумма $L + g(L_1)$ уже не является
  прямой. Так как размерность пространства $V$ конечна, то такие элементы
  @eq:normal-subgroups-independent-translates существуют. Из построения
  пространства $L$ и неприводимости пространства $g(L_1)$ относительно $H$
  находим
  $
    g(L_1) inter L != (0), quad g(L_1) subset L, \
    g g_(j)(L_1) subset L, quad g(L) = L.
  $
  Отсюда и из неприводимости группы $G$ вытекает равенство $L = V$.
  Следовательно,
  $
    V = L_1 + g_(2)(L_1) + dots + g_(r)(L_1),
  $ <eq:normal-subgroups-clifford-decomposition>
  т.~е. (i) доказано. Согласно
  предложению~@prop:operator-groups-semisimple-complement любая операторно
  простая подгруппа $W$ вполне приводимой группы $V(Omega)$, где
  $Omega = T union H$, операторно изоморфна одному из слагаемых $g_(j)(L_1)$ из
  @eq:normal-subgroups-clifford-decomposition. Отсюда и из
  леммы~@lem:normal-subgroups-normalizer-transport вытекает (ii).
]

#corollary[
  Нормальный делитель вполне приводимой подгруппы группы $GL(V)$ вполне
  приводим.
] <cor:normal-subgroups-complete-reducibility>

Сохраняя обозначения теоремы~@th:clifford-first, обратимся к разложению
@eq:normal-subgroups-clifford-decomposition и положим
$ L_nu = g_(nu)(L_1), quad nu = 2, dots, r. $
Очевидно, что
$ L_1, dots, L_r $ <eq:normal-subgroups-simple-summands>
— операторно простые допустимые подгруппы группы $V(Omega)$,
$Omega = T union H$. Разобьем систему подпространств
@eq:normal-subgroups-simple-summands на классы, относя $L_mu$ и $L_nu$ к одному
классу тогда и только тогда, когда $L_mu$ и $L_nu$ операторно изоморфны.

#source(168, printed: 165)
Пусть $k$ — число этих классов. Построим $k$ прямых сумм
$ Q_1, dots, Q_k $
подпространств @eq:normal-subgroups-simple-summands, входящих в один класс.
Тогда, очевидно,
$ V = Q_1 + dots + Q_k. $ <eq:normal-subgroups-isotypic-decomposition>
#idx("Теорема", "Клиффорда", "вторая", target: <th:clifford-second>)

#theorem(title: [Вторая теорема Клиффорда])[
  Если $k > 1$, то @eq:normal-subgroups-isotypic-decomposition — разложение
  пространства $V$ на системы импримитивности группы $G$.
] <th:clifford-second>

#proof[
  Пусть $g in G$, рассмотрим
  $ g(Q_i), quad i = 1, dots, k. $
  Согласно лемме~@lem:normal-subgroups-isomorphism-transport $g(Q_i)$ — прямая
  сумма операторно простых операторно изоморфных подгрупп. В силу
  предложения~@prop:operator-groups-isotypic-components каждая операторно
  простая подгруппа группы $V(Omega)$ содержится в одной из подгрупп $Q_j$,
  $j = 1, dots, k$, причем две операторно простые операторно изоморфные
  подгруппы попадают в одну и ту же группу $Q_j$. Следовательно,
  $ g(Q_i) subset Q_j. $
  Отсюда и из определения импримитивности (см. @sec:linear-imprimitivity)
  вытекает, что @eq:normal-subgroups-isotypic-decomposition — разложение
  пространства $V$ на системы импримитивности группы $G$, если $k > 1$.
]

С помощью подпространств @eq:normal-subgroups-simple-summands введем
неприводимые части группы $H$, т.~е. неприводимые представления $d_j$ вида
$ d_j: H arrow GL(L_j), quad h mapsto h | L_j, quad j = 1, dots, r. $
<eq:normal-subgroups-irreducible-parts>
Из теоремы~@th:clifford-second вытекает

#corollary[
  Неприводимые части нормального делителя $H$ примитивной неприводимой группы
  $G$ попарно эквивалентны.
] <cor:normal-subgroups-primitive-equivalent-parts>

Число представлений $d_j$ (см. @eq:normal-subgroups-irreducible-parts),
эквивалентных фиксированному представлению $d_nu$, назовем _кратностью
представления $d_nu$_.

#corollary[
  Неприводимые части нормального делителя $H$ неприводимой группы $G$ имеют одну
  и ту же кратность.
] <cor:normal-subgroups-equal-multiplicities>

#source(169, printed: 166)
#proof[
  В силу теоремы~@th:linear-imprimitivity-transitive-components $Q_j$ имеют одну
  и ту же размерность. Подпространства $L_i$ также одной и той же размерности.
  Следовательно, все неприводимые части группы $H$ имеют одну и ту же кратность,
  равную
  $ (Q_1: T)(L_1: T)^(-1). $
]

#corollary[
  Если степень и кратность неприводимой части группы $H$ равны $1$, то $G$
  мономиальна.
] <cor:normal-subgroups-monomial>

#lemma[
  Пусть неприводимая подгруппа $G$ группы $GL(V)$ представима в виде
  $ G = H F, $ <eq:normal-subgroups-commuting-product>
  где $H$ и $F$ — поэлементно перестановочные нормальные делители $G$. Тогда
  неприводимые части группы $H(F)$ попарно эквивалентны.
] <lem:normal-subgroups-commuting-isotypic>

#proof[
  Пусть $L_1$ — операторно простая допустимая подгруппа группы $V(Omega)$,
  $Omega = T union H$. Тогда, согласно
  @eq:normal-subgroups-clifford-decomposition и
  предложению~@prop:operator-groups-semisimple-complement, любая операторно
  простая допустимая подгруппа группы $V(Omega)$ операторно изоморфна группе
  вида $g(L_1)$, где $g in G$. В силу
  @eq:normal-subgroups-commuting-product
  $ g(L_1) = f(L_1), quad f in F. $
  Отсюда и из леммы~@lem:normal-subgroups-centralizer-isomorphism вытекает
  требуемое.
]

Применим теперь лемму~@lem:normal-subgroups-commuting-isotypic к случаю, когда
$T = Delta$, где $Delta$ — поле, а $G$ — абсолютно неприводимая подгруппа
$GL(n, Delta)$.

#lemma[
  Пусть абсолютно неприводимая подгруппа $G$ группы $GL(n, Delta)$ представима в
  виде @eq:normal-subgroups-commuting-product, $l$ — степень неприводимой части
  группы $H$, $m$ — степень неприводимой части $F$, причем $l m <= n$. Тогда
  $l m = n$, а неприводимые части групп $H$ и $F$ абсолютно неприводимы.
] <lem:normal-subgroups-absolute-degree-product>

#proof[
  По условию
  $ [G]_Delta: Delta = n^2. $
  Согласно лемме~@lem:normal-subgroups-commuting-isotypic
  $ [H]_Delta: Delta <= l^2, quad [F]_Delta: Delta <= m^2. $
  С другой стороны, в силу @eq:normal-subgroups-commuting-product,
  $ n^2 = [G]_Delta: Delta <= ([H]_Delta: Delta)([F]_Delta: Delta) <= l^2 m^2. $
  #source(170, printed: 167)
  Отсюда
  $
    n <= l m, quad n = l m, quad [H]_Delta: Delta = l^2,
    quad [F]_Delta: Delta = m^2.
  $
  Следовательно, неприводимые части групп $H$ и $F$ абсолютно неприводимы.
]

#theorem[
  Пусть абсолютно неприводимая подгруппа $G$ группы $GL(n, Delta)$ представима в
  виде @eq:normal-subgroups-commuting-product, $l$ — степень неприводимой части
  $H$, $m$ — степень неприводимой части $F$ и $l m <= n$. Тогда группа $G$
  сопряжена в $GL(n, Delta)$ с группой матриц
  $ overline(G) = overline(H) dot(times) overline(F), $
  где $overline(H)$ — абсолютно неприводимая подгруппа группы $GL(l, Delta)$,
  $overline(F)$ — абсолютно неприводимая подгруппа $GL(m, Delta)$;
  $overline(H) approx.eq H$, $overline(F) approx.eq F$.
] <th:normal-subgroups-kronecker-decomposition>

#proof[
  Согласно лемме~@lem:normal-subgroups-absolute-degree-product $l m = n$. В силу
  леммы~@lem:normal-subgroups-commuting-isotypic матрицы $h$ группы $H$ в
  некотором базисе $B$ пространства $Delta^n$ имеют вид
  $ h = overline(h) dot(times) E_m, $
  где $overline(h)$ пробегает неприводимую подгруппу $overline(H)$ группы
  $GL(l, Delta)$, изоморфную $H$. В силу
  леммы~@lem:normal-subgroups-absolute-degree-product $overline(H)$ абсолютно
  неприводима. Отсюда и из леммы~@lem:linear-imprimitivity-kronecker-centralizer
  вытекает, что матрицы $f$ группы $F$ в базисе $B$ имеют вид
  $ f = E_l dot(times) overline(f), $
  где $overline(f)$ пробегает абсолютно неприводимую подгруппу $overline(F)$
  группы $GL(m, Delta)$, изоморфную группе $F$. Следовательно, матрицы группы
  $G$ в базисе $B$ имеют вид $overline(h) dot(times) overline(f)$, причем любая
  матрица $overline(h) dot(times) overline(f)$ принадлежит $G$.
]

=== О нормализаторе вполне приводимой группы
<ss:normal-subgroups-completely-reducible-normalizer>

Пусть снова $V$ — конечномерное линейное пространство над телом $T$, а $H$ —
вполне приводимая подгруппа группы $GL(V)$. Как и выше, $V$ будем рассматривать
как аддитивную операторную группу $V(Omega)$ с областью операторов
$Omega = T union H$. Пусть
$ V = L_1 + dots + L_m $ <eq:normal-subgroups-semisimple-decomposition>
— разложение $V(Omega)$ в прямую сумму операторно простых допустимых подгрупп
$ L_j, quad j = 1, dots, m. $ <eq:normal-subgroups-semisimple-summands>

#source(171, printed: 168)
Разобьем систему подгрупп @eq:normal-subgroups-semisimple-summands на классы,
помещая $L_i$ и $L_j$ в один и тот же класс тогда и только тогда, когда $L_i$ и
$L_j$ операторно изоморфны. Пусть $k$ — число таких классов, а $Q_1, dots, Q_k$
— прямые суммы подгрупп $L_j$, входящих в один и тот же класс. Очевидно,
$ V = Q_1 + dots + Q_k. $ <eq:normal-subgroups-canonical-isotypic-decomposition>
Построим еще одно разложение пространства $V$ в прямую сумму допустимых
подгрупп. С этой целью систему подгрупп @eq:normal-subgroups-semisimple-summands
разобьем на классы другим способом. Подгруппы $L_i$ и $L_j$ будем относить к
одному и тому же классу тогда и только тогда, когда группы $H | L_i$ и $H | L_j$
подобны. Пусть $l$ — число новых классов, а $W_1, dots, W_l$ — суммы подгрупп
$L_j$, входящих в один и тот же класс. Тогда
$ V = W_1 + dots + W_l. $ <eq:normal-subgroups-similarity-decomposition>
В силу предложения~@prop:operator-groups-isotypic-components разложение
@eq:normal-subgroups-canonical-isotypic-decomposition не зависит от разложения
@eq:normal-subgroups-semisimple-decomposition и определяется группой $V(Omega)$
единственным образом с точностью до перестановки слагаемых, а любые операторно
простые операторно изоморфные подгруппы группы $V(Omega)$ содержатся в одной и
той же группе $Q_j$.

Аналогичными свойствами обладает и разложение
@eq:normal-subgroups-similarity-decomposition.

#lemma[
  Разложение @eq:normal-subgroups-similarity-decomposition единственно с
  точностью до перестановки слагаемых. Пусть $P$ и $P_1$ — операторно простые
  подгруппы группы $V(Omega)$ такие, что группы $H | P$ и $H | P_1$ подобны.
  Тогда для некоторого $mu$
  $
    P subset W_mu, quad P_1 subset W_mu.
  $ <eq:normal-subgroups-same-similarity-block>
] <lem:normal-subgroups-similarity-block-uniqueness>

#proof[
  Докажем справедливость включений @eq:normal-subgroups-same-similarity-block:
  Согласно предложению~@prop:operator-groups-semisimple-complement $P$
  операторно изоморфна некоторой группе $L_i$ из разложения
  @eq:normal-subgroups-semisimple-decomposition, $P_1$ — группе $L_j$. Так как
  ограничения $H | P$ и $H | P_1$ подобны, то отсюда следует, что и группы
  $H | L_i$ и $H | L_j$ также подобны. Пусть
  $ L_i subset Q_lambda, quad L_j subset Q_nu. $
  Тогда, в силу приведенных свойств разложения
  @eq:normal-subgroups-canonical-isotypic-decomposition,
  $ P subset Q_lambda, quad P_1 subset Q_nu. $
  #source(172, printed: 169)
  Так как $H | L_i$ и $H | L_j$ подобны, то найдется такое $mu$, $1 <= mu <= l$,
  что
  $ Q_nu subset W_mu, quad Q_lambda subset W_mu. $
  Следовательно,
  $ P subset W_mu, quad P_1 subset W_mu. $
  @eq:normal-subgroups-same-similarity-block доказано. Из построения разложения
  @eq:normal-subgroups-similarity-decomposition и из
  предложения~@prop:operator-groups-semisimple-complement вытекает, что для
  любых операторно простых подгрупп $U_1$ и $U_2$ из $W_mu$ группы $H | U_1$ и
  $H | U_2$ подобны. Отсюда и из @eq:normal-subgroups-same-similarity-block
  вытекает единственность разложения
  @eq:normal-subgroups-similarity-decomposition.
]

Пусть теперь $N(H)$ — нормализатор $H$ в $GL(V)$, а $C(H)$ — централизатор $H$ в
$GL(V)$.

#lemma[
  Каждое слагаемое $W_mu$ разложения
  @eq:normal-subgroups-similarity-decomposition является инвариантным
  подпространством относительно группы $N(H)$, а каждое слагаемое $Q_j$
  разложения @eq:normal-subgroups-canonical-isotypic-decomposition является
  инвариантным подпространством относительно группы $C(H)$.
] <lem:normal-subgroups-invariant-blocks>

#proof[
  Пусть $g in N(H)$, а $P$ — операторно простая допустимая подгруппа $W_mu$.
  Согласно лемме~@lem:normal-subgroups-normalizer-transport группы $H | P$ и
  $H | g(P)$ подобны. В силу
  леммы~@lem:normal-subgroups-similarity-block-uniqueness $g(P) subset W_mu$.
  Следовательно,
  $ g(W_mu) = W_mu. $
  Аналогично из леммы~@lem:normal-subgroups-centralizer-isomorphism вытекает
  вторая часть леммы~@lem:normal-subgroups-invariant-blocks.
]

#lemma[
  Пусть $g in N(H)$. Тогда
  $ g(Q_i) = Q_j $ <eq:normal-subgroups-isotypic-permutation>
  при некотором $j$.
] <lem:normal-subgroups-permuted-isotypic-blocks>

#proof[
  По построению $Q_i$ — прямая сумма операторно простых операторно изоморфных
  подгрупп группы $V(Omega)$. В силу
  леммы~@lem:normal-subgroups-isomorphism-transport $g(Q_i)$ — тоже прямая сумма
  операторно простых операторно изоморфных подгрупп группы $V(Omega)$.
  Следовательно,
  $ g(Q_i) subset Q_j $
  при некотором $j$. Ясно, что
  $ Q_i subset g^(-1)(Q_j) subset Q_lambda. $
  Так как $Q_i$ и $Q_lambda$ — прямые слагаемые, то
  $ lambda = i, quad g^(-1)(Q_j) = Q_i, quad g(Q_i) = Q_j. $
]

#source(173, printed: 170)
Очевидно, из построения разложений
@eq:normal-subgroups-canonical-isotypic-decomposition и
@eq:normal-subgroups-similarity-decomposition вытекает, что каждое слагаемое
$W_mu$ разложения @eq:normal-subgroups-similarity-decomposition является прямой
суммой некоторых слагаемых $Q_j$ разложения
@eq:normal-subgroups-canonical-isotypic-decomposition.

Из лемм~@lem:normal-subgroups-invariant-blocks и
@lem:normal-subgroups-permuted-isotypic-blocks следует

#lemma[
  Пусть $Q_j subset W_mu$, а $U$ — прямая сумма всех $Q_nu$, входящих в $W_mu$ и
  имеющих ту же размерность, что и $Q_j$. Тогда $U$ — инвариантное относительно
  $N(H)$ подпространство пространства $V$.
] <lem:normal-subgroups-equal-dimension-blocks>

В заключение рассмотрим случай, когда $T = Delta$, где $Delta$ — алгебраически
замкнутое поле, а неприводимые части группы $H$ попарно эквивалентны. При этих
условиях в подходящем базисе пространства $V = Delta^n$ матрицы $h in H$
принимают вид
$ h = h_1 dot(times) E_l, $ <eq:normal-subgroups-isotypic-matrix-form>
где $h_1$ пробегает неприводимую подгруппу $H_1$ группы $GL(m, Delta)$,
изоморфную $H$, $m l = n$.

#lemma[
  Пусть подгруппа $H$ группы $GL(n, Delta)$ состоит из матриц вида
  @eq:normal-subgroups-isotypic-matrix-form. Тогда ее нормализатор $N(H)$ в
  $GL(n, Delta)$ совпадает с группой $N_1 dot(times) GL(l, Delta)$, где $N_1$ —
  нормализатор $H_1$ в $GL(m, Delta)$.
] <lem:normal-subgroups-isotypic-normalizer>

#proof[
  Непосредственная проверка показывает, что
  $
    N_1 dot(times) GL(l, Delta) subset N(H).
  $ <eq:normal-subgroups-normalizer-containment>
  Пусть теперь $g in N(H)$, $h in H$. Тогда
  $
    g h g^(-1) = g(h_1 dot(times) E_l)g^(-1) = overline(h)_1 dot(times) E_l,
    quad overline(h)_1 in H_1.
  $
  Очевидно, отображение
  $ gamma_1: h_1 mapsto overline(h)_1 $
  является автоморфизмом группы $H_1$; его можно продолжить до автоморфизма
  $ gamma: [H_1]_Delta arrow [H_1]_Delta. $
  Так как группа $H_1$ неприводима и поле $Delta$ алгебраически замкнуто, то
  $ [H_1]_Delta = Delta_m. $
  #source(174, printed: 171)
  Следовательно, $gamma$ — внутренний автоморфизм $Delta_m$, и поэтому для
  $g in N(H)$ в $GL(m, Delta)$ найдется такой элемент $g_1$, что при любом
  $h_1 in H_1$
  $ g(h_1 dot(times) E_l)g^(-1) = g_1 h_1 g_1^(-1) dot(times) E_l. $
  Отсюда вытекает, что $g_1 in N_1$. Ясно, что для любого $h in H$
  $ g h g^(-1) = (g_1 dot(times) E_l)h(g_1 dot(times) E_l)^(-1). $
  Следовательно, $(g_1 dot(times) E_l)^(-1)g$ принадлежит централизатору $C(H)$
  группы $H$ в $GL(n, Delta)$. Согласно
  лемме~@lem:linear-imprimitivity-kronecker-centralizer
  $ C(H) = E_m dot(times) GL(l, Delta). $
  Отсюда
  $
    g in (g_1 dot(times) E_l)(E_m dot(times) GL(l, Delta))
    subset N_1 dot(times) GL(l, Delta).
  $
  Последнее включение вместе с @eq:normal-subgroups-normalizer-containment
  доказывает лемму.
]
