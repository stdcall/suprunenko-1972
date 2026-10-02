#import "main-defs.typ": *
#import "statements.typ": *

== Импримитивность <sec:permutation-imprimitivity>

=== Системы импримитивности <ss:systems-of-imprimitivity>

#idx("Импримитивность", target: <sec:permutation-imprimitivity>)
#idx("Примитивность", target: <sec:permutation-imprimitivity>)
#idx(
  "Разбиение на системы импримитивности",
  target: <ss:systems-of-imprimitivity>,
)
Пусть $Gamma$ — транзитивная группа подстановок множества $X$. Если существует
разбиение
$
  X = union X_alpha, quad alpha in I,
$ <eq:imprimitivity-partition>
множества $X$#footnote[Разбиением множества $X$ называют представление его в
  виде объединения непересекающихся подмножеств, т.~е. в
  равенстве~@eq:imprimitivity-partition $X_alpha ∩ X_beta = emptyset$ при
  $alpha != beta$.], удовлетворяющее следующим условиям:

(i) $card I > 1$;

(ii) существует такое $alpha in I$, что $card X_alpha > 1$;

(iii) для любых $alpha in I$, $g in Gamma$ найдется такое $beta in I$, что
$g(X_alpha) subset X_beta$,

то~@eq:imprimitivity-partition называется _разбиением множества $X$ на системы
импримитивности группы $Gamma$_, а группа $Gamma$ — _импримитивной_. Если же
такого разбиения не существует, то группа $Gamma$ называется _примитивной_.

#lemma[
  Если~@eq:imprimitivity-partition — разбиение множества $X$ на системы
  импримитивности группы $Gamma$, то все множества $X_lambda$
  #source(21, printed: 18)
  имеют одну и ту же мощность. Для $alpha in I$, $g in Gamma$ существует такое
  $beta in I$, что
  $
    g(X_alpha) = X_beta.
  $ <eq:blocks-permuted>
] <lem:block-equal-cardinality>

#proof[
  Рассмотрим $g(X_alpha)$. Согласно (iii) $g(X_alpha) subset X_beta$,
  $beta in I$, и, значит, $X_alpha subset g^(-1)(X_beta)$. Если
  $x in g(X_alpha)$, то $g^(-1)(x) in X_alpha$. Отсюда и из (iii) вытекает
  $g^(-1)(X_beta) subset X_alpha$. Следовательно, @eq:blocks-permuted доказано.
  Так как группа $Gamma$ транзитивна, то для любых $gamma$, $delta in I$ в ней
  есть такая подстановка $h$, что $h(X_gamma) subset X_delta$. В
  силу~@eq:blocks-permuted $h(X_gamma) = X_delta$, значит, множества $X_gamma$ и
  $X_delta$ равномощны.
]

#corollary(of: [@lem:block-equal-cardinality])[
  Транзитивная группа подстановок простой степени примитивна.
] <cor:prime-degree-primitive>

#theorem[
  Дважды транзитивная группа подстановок примитивна.
] <th:doubly-transitive-primitive>

#proof[
  Пусть $Gamma$ — импримитивная группа подстановок множества $X$,
  @eq:imprimitivity-partition — разбиение этого множества на системы
  импримитивности группы $Gamma$, $a$, $a_1 in X_alpha$, $b in X_beta$,
  $a != a_1$, $alpha != beta$. Если бы группа $Gamma$ была дважды транзитивной,
  то в ней нашлась бы такая подстановка $g$, что
  $
    g(a) = a,
  $ <eq:block-fixed-point>
  $
    g(a_1) = b.
  $ <eq:block-crossed-point>
  Из~@eq:block-fixed-point тогда следовало бы $g(X_alpha) = X_alpha$, а
  из~@eq:block-crossed-point — $g(X_alpha) = X_beta$. Полученное противоречие
  доказывает теорему.
]

Заметим, что _разбиение множества $X$ на системы импримитивности группы $Gamma$
определяет некоторый гомоморфизм этой группы_. Действительно, введем отображение
$
  phi: Gamma -> S(I), quad g arrow.r.bar overline(g), quad
  overline(g)(alpha) = beta, quad "если" g(X_alpha) = X_beta.
$ <eq:block-action-homomorphism>
Очевидно, $phi$ — гомоморфизм; будем его называть _гомоморфизмом, определяемым
разбиением_ @eq:imprimitivity-partition. Ядро этого гомоморфизма $Ker phi$
_состоит из всех таких подстановок $g_0 in Gamma$, что
$g_(0)(X_alpha) = X_alpha$ для любого $alpha in I$_. Так как $Gamma$
транзитивна, то _$Im phi$ является транзитивной подгруппой группы $S(I)$_.

#source(22, printed: 19)
Для фиксированного $alpha_1 in I$ с разложением~@eq:imprimitivity-partition
свяжем две следующие подгруппы:
$
  H_(alpha_1) = {g | g in Gamma, g(X_(alpha_1)) = X_(alpha_1)}, quad
  H_(alpha_1) subset Gamma,
$
$
  F_(alpha_1) = H_(alpha_1) | X_(alpha_1), quad
  F_(alpha_1) subset S(X_(alpha_1)).
$
_Пусть ${g_alpha}$, $alpha in I$, — такое множество элементов из $Gamma$, что
$g_(alpha)(X_(alpha_1)) = X_alpha$. Тогда_
$
  Gamma = union g_alpha H_(alpha_1), quad alpha in I,
$
_— разбиение группы $Gamma$ на левые смежные классы по $H_(alpha_1)$._

#proof(title: none)[
  Действительно, при $alpha != beta$
  $
    g_alpha H_(alpha_1) != g_beta H_(alpha_1),
  $
  ибо $g_alpha H_(alpha_1)(X_(alpha_1)) = X_alpha$,
  $g_beta H_(alpha_1)(X_(alpha_1)) = X_beta$. Если теперь $g in Gamma$, то
  $g(X_(alpha_1)) = X_alpha$ при некотором $alpha in I$. Далее,
  $g_alpha^(-1) g(X_(alpha_1)) = X_(alpha_1)$. Следовательно,
  $g_alpha^(-1) g in H_(alpha_1)$, $g in g_alpha H_(alpha_1)$.
]

Отметим, что _$F_(alpha_1)$ — транзитивная подгруппа группы
$S(X_(alpha_1))$_. Это следует из транзитивности группы $Gamma$ и определения
группы $F_(alpha_1)$.

=== Критерий примитивности <ss:primitivity-criterion>

#theorem[
  Транзитивная группа степени большей $1$ тогда и только тогда примитивна, когда
  ее стационарная подгруппа максимальна.
] <th:primitive-maximal-stabilizer>

#proof[
  Пусть $Gamma$ — транзитивная группа подстановок множества $X$, $a in X$,
  $Gamma_a$ — стационарная подгруппа в $Gamma$, и пусть $Gamma_a$ не максимальна
  в $Gamma$, т.~е. существует промежуточная подгруппа $U$:
  $
    Gamma supset U supset Gamma_a, quad Gamma != U, quad U != Gamma_a.
  $
  Выведем отсюда импримитивность группы $Gamma$. С этой целью напишем разбиение
  группы $Gamma$ на левые смежные классы по подгруппе $U$:
  $
    Gamma = union g_alpha U = union U_alpha, quad U_alpha = g_alpha U,
    quad alpha in I,
  $ <eq:intermediate-subgroup-cosets>
  и положим $X_alpha = U_(alpha)(a)$. Так как группа $Gamma$ транзитивна, то
  $
    X = union X_alpha, quad alpha in I.
  $ <eq:intermediate-subgroup-blocks>

  #source(23, printed: 20)
  Покажем, что~@eq:intermediate-subgroup-blocks — разбиение, т.~е. что
  $X_alpha ∩ X_beta = emptyset$ при $alpha != beta$. Действительно, пусть
  $u(a) = v(a)$, $u in U_alpha$, $v in U_beta$. Тогда $u^(-1) v(a) = a$,
  $u^(-1) v in Gamma_a$, $v in u Gamma_a subset U_alpha$. Последнее противоречит
  разбиению~@eq:intermediate-subgroup-cosets. Итак,
  @eq:intermediate-subgroup-blocks — разбиение. Покажем теперь,
  что~@eq:intermediate-subgroup-blocks — разбиение на системы импримитивности
  группы $Gamma$. Рассмотрим $g(X_alpha)$, $g in Gamma$:
  $
    g(X_alpha) = g U_(alpha)(a) = g g_alpha U(a) = g_beta U(a)
    = U_(beta)(a) = X_beta,
  $
  т.~е.
  $
    g(X_alpha) = X_beta.
  $ <eq:intermediate-block-action>
  Так как $U != Gamma_a$, то $card X_alpha > 1$; $U != Gamma$, следовательно,
  $card I > 1$. Отсюда и из~@eq:intermediate-block-action вытекает,
  что~@eq:intermediate-subgroup-blocks — разбиение множества $X$ на системы
  импримитивности группы $Gamma$.

  Обратно. Пусть $Gamma$ — импримитивная группа. Докажем существование
  промежуточной подгруппы $U$:
  $
    Gamma supset U supset Gamma_a, quad Gamma != U, quad U != Gamma_a.
  $ <eq:block-stabilizer-intermediate>
  Пусть $a in X_alpha$, где $X_alpha$ — одна из систем импримитивности группы
  $Gamma$. Введем множество $U$ всех таких подстановок $h in Gamma$, что
  $h(X_alpha) = X_alpha$. Так как $Gamma$ — транзитивная группа,
  $X_alpha != {a}$ и $X_alpha != X$, то $U$ — промежуточная между $Gamma$ и
  $Gamma_a$ подгруппа. @eq:block-stabilizer-intermediate доказано.
]

#corollary[
  Регулярная группа подстановок степени большей $1$ либо импримитивна, либо
  имеет простой порядок.
] <cor:regular-primitive-prime-order>

#corollary[
  Транзитивная группа подстановок степени большей $1$, все подгруппы которой
  инвариантны, почти всегда импримитивна. Исключение составляют группы, порядок
  и степень которых есть одно и то же простое число.
] <cor:dedekind-primitive-prime-order>

#corollary[
  Стационарная подгруппа симметрической группы степени большей $1$ максимальна.
] <cor:symmetric-stabilizer-maximal>

Из первой части доказательства теоремы вытекает

#corollary[
  Пусть $Gamma$ — транзитивная подгруппа в $S(X)$, $a in X$, а $Gamma_a$ —
  стабилизатор точки $a$ в $Gamma$. Если $U$ — такая подгруппа группы $Gamma$,
  что $Gamma supset U supset Gamma_a$, $Gamma != U$, $U != Gamma_a$, то $U(a)$ —
  одна из систем импримитивности группы $Gamma$.
] <cor:intermediate-subgroup-block>

=== Продолжение разбиения на системы импримитивности <ss:block-refinements>

Пусть $Gamma$ — импримитивная группа подстановок множества $X$,
$
  X = union X_alpha, quad alpha in I, quad X = union Y_beta, quad beta in B
$ <eq:two-block-partitions>
#source(24, printed: 21)
— два разбиения множества $X$ на системы импримитивности группы $Gamma$. Если
каждое множество $Y_beta$ является истинным подмножеством некоторого множества
$X_alpha$, то второе разбиение называется _продолжением первого_.

#lemma[
  Если для какого-либо $beta_1 in B$
  $
    Y_(beta_1) subset X_(alpha_1), quad alpha_1 in I,
  $ <eq:block-refinement-inclusion>
  — строгое включение, то второе разбиение~@eq:two-block-partitions есть
  продолжение первого.
] <lem:one-block-refinement>

#proof[
  Пусть $beta in B$. В силу транзитивности группы $Gamma$ в ней есть такая
  подстановка $g$, что $g(Y_(beta_1)) = Y_beta$. Из включения
  @eq:block-refinement-inclusion следует, что
  $
    Y_beta = g(Y_(beta_1)) subset g(X_(alpha_1)) = X_alpha, quad alpha in I,
  $
  — строгое включение.
]

#idx("Разбиение на системы импримитивности", "непродолжаемое")
Если для некоторого разбиения множества $X$ на системы импримитивности группы
$Gamma$ нет продолжения, то оно называется _непродолжаемым_.

С помощью группы $F_(alpha_1)$, введенной в начале параграфа, сформулируем одно
условие непродолжаемости разбиения на системы импримитивности.

#lemma[
  Первое из двух разбиений~@eq:two-block-partitions тогда и только тогда
  непродолжаемо, когда группа $F_(alpha_1)$ примитивна.
] <lem:unrefinable-block-primitive>

#proof[
  Пусть второе из разбиений~@eq:two-block-partitions есть продолжение первого.
  Тогда
  $
    X_(alpha_1) supset Y_(beta_1), quad beta_1 in B, quad
    X_(alpha_1) != Y_(beta_1).
  $ <eq:proper-block-refinement>
  Положим
  $
    H = {h | h in Gamma, h(Y_(beta_1)) = Y_(beta_1)}.
  $
  Тогда, так как $X_(alpha_1)$ — одна из систем импримитивности группы $Gamma$,
  то из~@eq:proper-block-refinement следует
  $
    H subset H_(alpha_1) = {g | g in Gamma, g(X_(alpha_1)) = X_(alpha_1)}.
  $
  Группа $F_(alpha_1)$ транзитивна, следовательно,
  $H | X_(alpha_1) subset F_(alpha_1)$ — строгое включение. Если теперь
  $y_1 in Y_(beta_1)$, а $(F_(alpha_1))_(y_1)$ — стабилизатор точки $y_1$ в
  группе $F_(alpha_1)$, то $(F_(alpha_1))_(y_1) subset H | X_(alpha_1)$ — тоже
  строгое включение. Согласно критерию примитивности $F_(alpha_1)$ импримитивна.

  Обратно, если $F_(alpha_1)$ импримитивна, то первое из двух разбиений
  @eq:two-block-partitions продолжаемо. Действительно, пусть
  $F_(alpha_1)$
  #source(25, printed: 22)
  импримитивна, а $Y_(beta_1)$ — одна из ее систем импримитивности. Положим
  $
    V = {v | v in F_(alpha_1), v(Y_(beta_1)) = Y_(beta_1)}.
  $
  Тогда
  $
    F_(alpha_1) supset V supset (F_(alpha_1))_a,
  $
  где $(F_(alpha_1))_a$ — стабилизатор $a in Y_(beta_1)$ в группе $F_(alpha_1)$,
  причем оба включения строгие. Положим
  $
    U = {u | u in Gamma, u(X_(alpha_1)) = X_(alpha_1),
      u | X_(alpha_1) in V}.
  $
  Тогда для стабилизатора $Gamma_a$ точки $a$ в $Gamma$ имеем
  $Gamma supset U supset Gamma_a$, где оба включения строгие. Очевидно,
  $U(a) = Y_(beta_1)$. Следовательно, $Y_(beta_1)$ — система импримитивности
  группы $Gamma$. Так как $Y_(beta_1) subset X_(alpha_1)$ и включение строгое,
  то, в силу леммы~@lem:one-block-refinement, первое
  разложение~@eq:two-block-partitions продолжаемо.
]

Очевидно, что _если множество $X$ конечно, то для любой импримитивной подгруппы
в $S(X)$ существует непродолжаемое разбиение множества $X$ на ее системы
импримитивности_.

=== Импримитивные группы и сплетения <ss:permutation-wreath-products>

Среди импримитивных групп подстановок отличаются особой «правильностью» группы,
получаемые с помощью сплетения транзитивных групп. Определение сплетения групп
подстановок принадлежит Л.~А.~Калужнину (см. Калужнин [@bib:Kaloujnine1945],
[@bib:Kaloujnine1946], [@bib:Kaloujnine1948]).

#idx(
  "Сплетение",
  "полное групп подстановок",
  target: <ss:permutation-wreath-products>,
)
Дадим определение сплетения групп подстановок. Пусть $X = A times B$ — декартово
произведение множеств $A$ и $B$, $card A > 1$, $card B > 1$, $F$ — группа
подстановок множества $A$, $G$ — группа подстановок множества $B$, а $Pi$ —
множество всех отображений $pi: B -> F$. Каждую пару $h = ⟨ g, pi ⟩$, где
$g in G$, $pi in Pi$, отождествим с отображением
$
  h: X -> X, quad x = (a, b) arrow.r.bar (f_(b)(a), g(b)), quad f_b = pi(b),
$ <eq:wreath-product-action>
$a in A$, $b in B$.

На множестве $Pi$ введем аддитивную операцию $+$, положив для $pi_1$,
$pi_2 in Pi$, $b in B$
$
  (pi_1 + pi_2)(b) = f_1 f_2, quad f_1 = pi_(1)(b), quad f_2 = pi_(2)(b).
$
Тогда _$⟨ Pi, + ⟩$ — группа, изоморфная полному прямому произведению $nu$
экземпляров группы $F$, где $nu = card B$_.

#source(26, printed: 23)
Очевидно, для $g in G$, $pi in Pi$ _произведение отображений $pi g$ существует и
$pi g in Pi$_.

#lemma[
  Пусть $g$, $g_1 in G$, $pi$, $pi_1 in Pi$. Тогда
  $
    ⟨ g, pi ⟩ ⟨ g_1, pi_1 ⟩
    = ⟨ g g_1, pi g_1 + pi_1 ⟩.
  $
] <lem:wreath-product-multiplication>

#proof[
  Положим $h = ⟨ g, pi ⟩$, $h_1 = ⟨ g_1, pi_1 ⟩$. Тогда,
  согласно~@eq:wreath-product-action,
  $
    h h_(1)(a, b) & = h(pi_(1)(b)(a), g_(1)(b))
                    = (pi g_(1)(b) pi_(1)(b)(a), g g_(1)(b)) \
                  & = ((pi g_1 + pi_1)(b)(a), g g_(1)(b))
                    = ⟨ g g_1, pi g_1 + pi_1 ⟩(a, b).
  $
]

С помощью леммы~@lem:wreath-product-multiplication легко заключить, что
_совокупность всех отображений $h = ⟨ g, pi ⟩$ является некоторой подгруппой
группы $S(X)$_. Действительно, в силу леммы~@lem:wreath-product-multiplication
эта совокупность есть полугруппа с единицей $⟨ e, 0 ⟩$, где $e$ — единица $G$, а
$0$ — нуль $⟨ Pi, + ⟩$. В силу той же леммы
$
  ⟨ g, pi ⟩^(-1) = ⟨ g^(-1), -pi g^(-1) ⟩.
$
Группа всех отображений $h = ⟨ g, pi ⟩$ называется _полным сплетением групп $F$
и $G$_ и обозначается $F Wr G$.

#lemma[
  Группа $F Wr G$ обладает таким нормальным делителем $N$, что

  (i) $(F Wr G) \/ N ≅ G$,

  (ii) $N$ — полное прямое произведение $nu$ экземпляров группы $F$, где
  $nu = card B$.
] <lem:wreath-product-base-quotient>

#proof[
  Рассмотрим отображение
  $
    gamma: F Wr G -> G, quad ⟨ g, pi ⟩ arrow.r.bar g.
  $
  В силу леммы~@lem:wreath-product-multiplication отображение $gamma$ —
  сюръективный гомоморфизм. Очевидно, $Ker gamma = N = {⟨ e, pi
    ⟩}$. Следовательно, $(F Wr G) \/ N ≅ G$. Согласно
  лемме~@lem:wreath-product-multiplication
  $⟨ e, pi ⟩ ⟨ e, pi_1 ⟩ = ⟨ e, pi + pi_1
  ⟩$. Отсюда $N ≅ ⟨ Pi, + ⟩$.
]

#corollary(of: [@lem:wreath-product-base-quotient])[
  Если $card A = mu$, $card B = nu$, где $mu$ и $nu$ — натуральные числа, то
  $F Wr G$ — группа подстановок порядка $(card G)(card F)^nu$ степени $mu nu$.
] <cor:wreath-product-order-degree>

С помощью формулы~@eq:wreath-product-action легко проверяется

#lemma[
  Группа $F Wr G$ тогда и только тогда транзитивна, когда транзитивны обе группы
  $F$ и $G$.
] <lem:wreath-product-transitivity>

Пусть группы $F$ и $G$ транзитивны. Положим для $b in B$ $X_b = A times b$.
Тогда, очевидно, $X = union X_b$, $b in B$, — разбиение множества $X$ на системы
импримитивности
#source(27, printed: 24)
группы $F Wr G$. В этом случае группа $G$ описывает то, как перемещает $F Wr G$
системы импримитивности, а $F$ — описывает действие $F Wr G$ внутри системы
импримитивности.

Следующая теорема показывает, что любая импримитивная группа подстановок
содержится в полном сплетении двух групп.

#theorem[
  Пусть $Gamma$ — импримитивная подгруппа группы $S(Y)$, $Y = union Y_alpha$,
  $alpha in I$, — разбиение множества $Y$ на системы импримитивности группы
  $Gamma$, $phi: Gamma -> S(I)$ — гомоморфизм, определяемый этим разбиением. Для
  фиксированного $alpha_1 in I$ положим
  $
    H = {h | h in Gamma, h(Y_(alpha_1)) = Y_(alpha_1)}, quad
    F = H | Y_(alpha_1), quad G = Im phi.
  $
  Тогда $Gamma$ является подгруппой полного сплетения $F Wr G$.
] <th:imprimitive-wreath-embedding>

#proof[
  Положим $A = Y_(alpha_1)$. Для каждого $alpha in I$ выберем в $Gamma$ одну
  такую подстановку $g_alpha$, что $g_(alpha)(Y_(alpha_1)) = Y_alpha$, а
  $g_(alpha_1) = e$. Каждое $y_alpha in Y_alpha$ представимо в виде
  $y_alpha = g_(alpha)(a)$, $a in A$. Положим $y_alpha = (a, alpha)$. Тогда
  $Y_alpha = A times alpha$. Следовательно, $Y = A times I$. Как мы видели выше
  (см. начало параграфа), ${g_alpha | alpha in I}$ — полная система
  представителей левых смежных классов группы $Gamma$ по подгруппе $H$. Для
  $y in Y$, $v in Gamma$ можно написать
  $
    v(y) = v(a, alpha) = v g_(alpha)(a, alpha_1)
    = g_beta h_(alpha)(a, alpha_1),
  $ <eq:wreath-embedding-coset-factor>
  где $h_alpha in H$. Положим $f_alpha = h_alpha | Y_(alpha_1)$. Тогда
  из~@eq:wreath-embedding-coset-factor получим
  $
    v(y) & = g_beta h_(alpha)(a, alpha_1)
           = g_beta f_(alpha)(a, alpha_1) = g_(beta)(f_(alpha)(a), alpha_1) \
         & = (f_(alpha)(a), beta) = (f_(alpha)(a), phi(v)(alpha)),
           quad phi(v) in G.
  $
  Следовательно, $v(a, alpha) = ⟨ g, pi ⟩(a, alpha)$, где $g = phi(v)$,
  $pi: I -> F$, $alpha arrow.r.bar f_alpha$. Таким образом,
  $v = ⟨ g, pi ⟩ in F Wr G$.
]

=== Нормальные делители транзитивных групп <ss:transitive-normal-subgroups>

#idx(
  "Нормальные делители транзитивных групп",
  target: <ss:transitive-normal-subgroups>,
)
#theorem[
  Пусть $Gamma$ — транзитивная группа подстановок множества $X$, а $H$ — ее
  отличный от $(e)$ интранзитивный нормальный делитель. Тогда разбиение
  множества $X$ на орбиты группы $H$ является его разбиением на системы
  импримитивности группы $Gamma$.
] <th:normal-subgroup-orbit-blocks>

#proof[
  Пусть $X = union X_alpha$, $alpha in I$, — разбиение множества $X$ на орбиты
  группы $H$. Так как $H != (e)$, то существует такое $alpha in I$, что
  $card X_alpha > 1$. Так
  #source(28, printed: 25)
  как группа $H$ интранзитивна, то $card I > 1$. Остается показать, что для
  $g in Gamma$
  $
    g(X_alpha) subset X_beta, quad alpha, beta in I.
  $ <eq:normal-orbit-block-inclusion>
  Если $a_1$, $b_1 in g(X_alpha)$, то $a_1 = g(a)$, $b_1 = g(b)$, где $a$,
  $b in X_alpha$; $b = h(a)$, где $h in H$. Далее, $h_1 = g h g^(-1) in H$,
  $h_(1)(a_1) = b_1$, $a_1$, $b_1 in X_beta$. Отсюда следует
  включение~@eq:normal-orbit-block-inclusion.
]

#corollary[
  Отличный от $(e)$ нормальный делитель примитивной группы подстановок
  транзитивен.
] <cor:primitive-normal-transitive>

#corollary[
  Отличный от $(e)$ абелев нормальный делитель $H$ примитивной группы
  подстановок — характеристически простая группа, т.~е. в $H$ нет нетривиальных
  характеристических подгрупп.
] <cor:primitive-abelian-characteristically-simple>

#proof[
  Пусть $F$ — нетривиальная характеристическая подгруппа группы $H$. Согласно
  предыдущему следствию $F$ — транзитивная абелева группа. В силу
  следствия~@cor:dedekind-transitive-maximal группа $F$ максимальна среди
  абелевых подгрупп симметрической группы. Последнее противоречит строгому
  включению $F subset H$.
]

#corollary[
  Аддитивная группа ассоциативного тела характеристически проста.
] <cor:division-ring-additive-characteristically-simple>

#proof[
  Пусть $T$ — ассоциативное тело. В симметрической группе $S(T)$ выделим
  подгруппу $Gamma$, состоящую из всех подстановок $f$ вида
  $f(x) = alpha x + beta$, $x$, $alpha$, $beta in T$, $alpha != 0$. Очевидно,
  $Gamma$ — дважды транзитивная группа. Согласно
  теореме~@th:doubly-transitive-primitive группа $Gamma$ примитивна. Все
  подстановки $h$ вида $h(x) = x + tau$, $x$, $tau in T$, составляют абелев
  нормальный делитель $H$ группы $Gamma$. По предыдущему следствию группа $H$
  характеристически проста. Очевидно, наконец, что аддитивная группа тела $T$ и
  группа $H$ изоморфны.
]

#theorem[
  Транзитивная группа подстановок $Gamma$, имеющая отличный от $(e)$ центр,
  почти всегда импримитивна. Исключение составляет случай, когда порядок и
  степень группы $Gamma$ есть одно и то же простое число.
] <th:primitive-nontrivial-center-prime>

#proof[
  Пусть $Gamma$ — примитивная группа, $Z$ — ее центр, $Z != (e)$. Согласно
  следствию~@cor:primitive-normal-transitive группа $Z$ транзитивна. Для любого
  $g in Gamma$ $(g) Z$ — транзитивная абелева группа. По
  следствию~@cor:dedekind-transitive-maximal $(g) Z = Z$, $g in Z$, $Gamma = Z$.
  В силу следствия~@cor:dedekind-primitive-prime-order порядок и степень группы
  $Gamma$ есть одно и то же простое число.
]

#corollary[
  #source(29, printed: 26)
  Если множество $X$ содержит не менее трех точек, то группа $S(X)$ — без
  центра.
] <cor:symmetric-group-centerless>

Пусть $Gamma$ — транзитивная подгруппа в $S(X)$, $H$ — интранзитивный нормальный
делитель в $Gamma$, а $X = union X_alpha$, $alpha in I$, — разбиение множества
$X$ на орбиты группы $H$. Введем транзитивные представления $r_alpha$ группы
$H$:
$
  r_alpha: H -> S(X_alpha), quad h arrow.r.bar h_alpha = h | X_alpha.
$ <eq:normal-orbit-representations>
Систему всех орбит $X_alpha$ группы $H$ разобьем на классы, относя $X_alpha$ и
$X_beta$ к одному и тому же классу тогда и только тогда, когда представления
$r_alpha$ и $r_beta$ эквивалентны. Объединяя орбиты каждого класса, получим
разбиение множества $X$:
$
  X = union Y_lambda, quad lambda in K,
$ <eq:equivalent-orbit-partition>
где $K$ — множество всех классов, $Y_lambda = union X_alpha$,
$alpha in I_lambda$, $I = union I_lambda$, $lambda in K$, а $r_alpha$ и $r_beta$
тогда и только тогда эквивалентны, когда индексы $alpha$ и $beta$ принадлежат
одному и тому же $I_lambda$. При этих обозначениях справедлива

#theorem[
  (i) Группы $H_alpha = H | X_alpha$, $alpha in I$, попарно подобны.

  (ii) Если $card K > 1$, то~@eq:equivalent-orbit-partition есть разбиение на
  системы импримитивности группы $Gamma$.
] <th:normal-orbit-representation-types>

#proof[
  Пусть $alpha$, $beta in I$. Докажем существование такой биекции
  $gamma: X_alpha -> X_beta$, что
  $
    H_beta = gamma H_alpha gamma^(-1).
  $ <eq:normal-orbit-group-similarity>
  Так как группа $Gamma$ транзитивна, то в ней есть такая подстановка $g$, что
  $g(X_alpha) = X_beta$. Построим отображение
  $
    gamma: X_alpha -> X_beta, quad x_alpha arrow.r.bar g(x_alpha) = x_beta.
  $
  Очевидно, $gamma$ — биекция. Любую точку $x_beta in X_beta$ запишем в виде
  $x_beta = gamma(x_alpha)$, $x_alpha in X_alpha$. Для $h_alpha in H_alpha$
  можно написать
  $
    gamma h_alpha gamma^(-1)(x_beta) = gamma h_(alpha)(x_alpha)
    = g h(x_alpha) = overline(h) gamma(x_alpha)
    = overline(h)(x_beta) = overline(h)_(beta)(x_beta),
  $
  где $overline(h) = g h g^(-1)$,
  $overline(h)_beta = overline(h) | X_beta in H_beta$. Следовательно,
  $
    gamma h_alpha gamma^(-1) in H_beta, quad
    gamma H_alpha gamma^(-1) subset H_beta.
  $
  Меняя местами $alpha$ с $beta$, $gamma$ с $gamma^(-1)$ и $g$ с $g^(-1)$,
  находим
  $
    gamma^(-1) H_beta gamma subset H_alpha.
  $
  #source(30, printed: 27)
  Отсюда вытекает~@eq:normal-orbit-group-similarity, а равенство
  @eq:normal-orbit-group-similarity означает подобие групп $H_alpha$ и $H_beta$.
  (i) доказано.

  Докажем (ii). Пусть два представления $r_alpha$ и $r_beta$ эквивалентны.
  Тогда, по определению эквивалентности, существует такая биекция
  $gamma: X_alpha -> X_beta$, что для любого $h in H$
  $
    r_(beta)(h) = gamma r_(alpha)(h) gamma^(-1),
  $
  т.~е.
  $
    h_beta = gamma h_alpha gamma^(-1),
  $ <eq:normal-orbit-equivalent-actions>
  где $h_alpha = h | X_alpha$, $h_beta = h | X_beta$. Пусть теперь $g in Gamma$,
  $g(X_alpha) = X_sigma$, $g(X_beta) = X_tau$. Покажем эквивалентность
  представлений $r_sigma$ и $r_tau$. С этой целью построим отображение
  $
    f: X_sigma -> X_tau, quad f: g(x_alpha) arrow.r.bar g(gamma(x_alpha)),
  $ <eq:transport-orbit-intertwiner>
  где $x_alpha$ — произвольная точка из $X_alpha$. Очевидно, что $f$ — биекция.
  Положим $x_sigma = g(x_alpha)$, $overline(h) = g^(-1) h g$ для любого
  $h in H$, $overline(h)_alpha = overline(h) | X_alpha$. Тогда из
  @eq:normal-orbit-equivalent-actions и @eq:transport-orbit-intertwiner получим
  следующие равенства, верные при любом $h in H$:
  $
    h_tau f(x_sigma) & = h_tau f(g(x_alpha))
    = h_tau g(gamma(x_alpha)) = h g(gamma(x_alpha))
    = g overline(h)(gamma(x_alpha)) \
    & = g overline(h)_(beta)(gamma(x_alpha))
    = g gamma overline(h)_alpha gamma^(-1)(gamma(x_alpha))
    = g gamma overline(h)_(alpha)(x_alpha) = g gamma overline(h)(x_alpha) \
    & = f(g(overline(h)(x_alpha))) = f(h g(x_alpha))
    = f h(x_sigma) = f h_(sigma)(x_sigma).
  $
  Отсюда
  $
    h_tau f = f h_sigma, quad h_tau = f h_sigma f^(-1)
  $
  для любого $h in H$. Следовательно, представления $r_sigma$ и $r_tau$
  эквивалентны. Отсюда вытекает, что для любых $lambda in K$ и $g in Gamma$
  $
    g(Y_lambda) subset Y_mu
  $ <eq:representation-class-blocks>
  при некотором $mu in K$. Из~@eq:representation-class-blocks следует,
  что~@eq:equivalent-orbit-partition — разбиение множества $X$ на системы
  импримитивности группы $Gamma$.
]

Так как группа $Gamma$ транзитивна, то вместо~@eq:representation-class-blocks
можно написать $g(Y_lambda) = Y_mu$. Если $Y_lambda = union X_alpha$,
$alpha in I_lambda$, то $Y_mu = union g(X_alpha)$, $alpha in I_lambda$. Таким
образом, справедливо

#corollary[
  Мощность множества орбит группы $H$, входящих в $Y_lambda$, одна и та же для
  всех $lambda in K$. Иными словами, все представления $r_alpha$ имеют одну и ту
  же кратность.
] <cor:normal-orbit-representation-multiplicity>

#source(31, printed: 28)
#corollary[
  Если $card I = m < infinity$, то число неэквивалентных представлений $r_alpha$
  делит число $m$.
] <cor:normal-orbit-type-divisibility>

#theorem[
  Примитивная группа подстановок имеет не более одного отличного от $(e)$
  абелева нормального делителя.
] <th:primitive-unique-abelian-normal>

#proof[
  Пусть $H$ и $F$ — отличные от $(e)$ абелевы нормальные делители примитивной
  группы подстановок. Согласно следствию~@cor:primitive-normal-transitive $H$ и
  $F$ — транзитивные группы. Рассмотрим пересечение $D = H ∩ F$. Возможны два
  случая: $D = (e)$ и $D != e$. Если $D = (e)$, то $H F$ — абелев нормальный
  делитель, содержащий группу $H$. В силу
  следствия~@cor:dedekind-transitive-maximal $H F = H$, $F subset H$, что
  противоречит равенству $D = (e)$. Если же $D != (e)$, то, по
  следствию~@cor:primitive-normal-transitive, $D$ — транзитивная группа. По
  следствию~@cor:dedekind-transitive-maximal $D = H$, $D = F$ и, значит,
  $H = F$.
]
