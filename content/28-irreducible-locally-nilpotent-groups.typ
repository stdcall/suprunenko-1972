#import "main-defs.typ": *
#import "statements.typ": *
#import "numbering.typ": *

== Неприводимые локально нильпотентные группы матриц
<sec:irreducible-locally-nilpotent-groups>

=== Редукция к абсолютно неприводимым группам. Фактор-группа по центру
<ss:locally-nilpotent-absolute-reduction>

Группа называется _локально нильпотентной_ #idx(
  "Группа",
  "локально нильпотентная",
), если каждое конечное множество ее элементов порождает нильпотентную группу.

Всюду в этом пункте $Delta$ — произвольное поле.

#source(309, printed: 306)
#theorem[
  Пусть $G$ — абсолютно неприводимая локально нильпотентная подгруппа группы
  $GL(n, Delta)$. Тогда фактор-группа $G slash Z_(1)(G)$ является периодической
  группой и $Pi(G slash Z_(1)(G)) = Pi(n)$.
] <th:locally-nilpotent-absolute-central-quotient>

#proof[
  Так как группа $G$ абсолютно неприводима, то $Z_(1)(G) subset Delta^* E_n$.
  Каждый элемент $g$ группы $G$ содержится в некоторой абсолютно неприводимой
  нильпотентной подгруппе $frak(H)$ группы $G$. Действительно, если
  $g, g_2, dots, g_(n^2)$ — линейно независимые матрицы из $G$, то порождаемая
  ими группа $frak(H)$ нильпотентна, абсолютно неприводима и содержится в группе
  $G$. Согласно следствию~@cor:nilpotent-absolutely-irreducible-primes
  $ Pi(frak(H) slash Z_(1)(frak(H))) = Pi(n). $
  С другой стороны,
  $ Z_(1)(frak(H)) subset Z_(1)(G) subset Delta^* E_n. $
  Следовательно, для любого $h in frak(H)$ порядок элемента $h Z_(1)(frak(H))$
  фактор-группы $frak(H) slash Z_(1)(frak(H))$ совпадает с порядком элемента
  $h Z_(1)(G)$ фактор-группы $G slash Z_(1)(G)$. Отсюда и вытекает теорема.
]

#theorem[
  Пусть $G$ — неприводимая локально нильпотентная подгруппа группы
  $GL(n, Delta)$. Тогда $G slash Z_(1)(G)$ — периодическая группа, причем
  $Pi(G slash Z_(1)(G)) subset Pi(n)$.
] <th:locally-nilpotent-irreducible-central-quotient>

#proof[
  Как и при доказательстве
  леммы~@lem:nilpotent-absolutely-irreducible-enlargement, можно установить, что
  группа $G$ содержится в локально нильпотентной подгруппе $frak(G)$ группы
  $GL(n, Delta)$, обладающей следующими свойствами:
  #enum(
    numbering: "(i)",
    [$frak(G)$ — абсолютно неприводимая подгруппа группы $GL(r, Sigma)$,
      $Sigma : Delta = m$, $m r = n$.],
    [$Z_(1)(frak(G)) = Sigma^* E_r supset Z_(1)(G)$.],
  )
  По теореме~@th:locally-nilpotent-absolute-central-quotient
  $ Pi(frak(G) slash Z_(1)(frak(G))) = Pi(r). $
  Далее,
  $
    G slash Z_(1)(G) = G slash (G inter Z_(1)(frak(G)))
    tilde.eq G Z_(1)(frak(G)) slash Z_(1)(frak(G)).
  $

  #source(310, printed: 307)
  Следовательно,
  $ Pi(G slash Z_(1)(G)) subset Pi(r) subset Pi(n). $
]

#theorem[
  Пусть $G$ — неприводимая локально нильпотентная подгруппа группы
  $GL(n, Delta)$, $[G]$ — линейная $Delta$-оболочка группы $G$, а $[Z_(1)(G)]$ —
  линейная $Delta$-оболочка группы $Z_(1)(G)$. Пусть центр алгебры $[G]$
  совпадает с $[Z_(1)(G)]$. Тогда $Pi(G slash Z_(1)(G)) = Pi(n mu^(-1))$, где
  $mu = [Z_(1)(G)] : Delta$.
] <th:locally-nilpotent-envelope-center-primes>

#proof[
  Положим $[Z_(1)(G)] = F E_(n mu^(-1))$, где поле $F$ есть образ неприводимой
  части $[Z_(1)(G)]$, $n_1 = n mu^(-1)$. Тогда $G subset GL(n_1, F)$, а центр
  алгебры $[G]$ совпадает с $F E_(n_1)$. С другой стороны, $[G] = T_l$, где $T$
  — тело, центр которого совпадает с $F E_(n_1 l^(-1))$, $n_1 = l (T : F)$.
  Централизатор алгебры $T_l$ в полной матричной алгебре $F_(n_1)$ совпадает с
  $D E_l$, где $D$ — тело, инверсно изоморфное телу $T$. Очевидно,
  $D inter T = F E_(n_1 l^(-1))$. Пусть теперь $Sigma$ — максимальное
  коммутативное подтело тела $D$. Тогда
  $ (Sigma : F)^2 = T : F = D : F = n_1 l^(-1) = m^2. $
  Группа $frak(G) = Sigma^* G$ локально нильпотентна. Рассмотрим линейную
  $F$-оболочку $[frak(G)]$ группы $frak(G)$. Очевидно, что
  $[frak(G)] = Sigma T_l$. Далее, $Sigma T_l$ — алгебра над $Sigma$,
  $Sigma T_l : Sigma = m^2 l^2$. С другой стороны, элементы алгебры $Sigma T_l$
  — матрицы порядка $m l$ над $Sigma$. Следовательно, $[frak(G)] = Sigma_(m l)$,
  т. е. $frak(G)$ — абсолютно неприводимая подгруппа группы $GL(m l, Sigma)$. По
  теореме~@th:locally-nilpotent-absolute-central-quotient
  $ Pi(frak(G) slash Sigma^* E_(m l)) = Pi(m l) = Pi(m^2 l) = Pi(n_1). $
  Далее,
  $
    G slash Z_(1)(G) tilde.eq G Z_(1)(frak(G)) slash Z_(1)(frak(G))
    = frak(G) slash Sigma^* E_(m l).
  $
  Следовательно,
  $ Pi(G slash Z_(1)(G)) = Pi(n_1) = Pi(n mu^(-1)). $
]

#theorem[
  Пусть $G$ — максимальная неприводимая локально нильпотентная подгруппа группы
  $GL(n, Delta)$, а $Sigma$ — линейная $Delta$-оболочка группы $Z_(1)(G)$. Тогда
  $G$ — максимальная абсолютно неприводимая локально нильпотентная подгруппа
  группы $GL(r, Sigma)$, где $r = n (Sigma : Delta)^(-1)$.
] <th:locally-nilpotent-maximal-absolute-reduction>

Эта теорема следует из
теоремы~@th:linear-representations-maximal-theta-subgroup.

#source(311, printed: 308)
#theorem[
  Пусть $G$ — максимальная неприводимая локально нильпотентная подгруппа группы
  $GL(n, Delta)$, а $Sigma$ — линейная $Delta$-оболочка группы $Z_(1)(G)$. Тогда
  $Pi(G slash Z_(1)(G)) = Pi(r)$, где $r = n (Sigma : Delta)^(-1)$.
] <th:locally-nilpotent-maximal-center-primes>

#proof[
  По теореме~@th:locally-nilpotent-maximal-absolute-reduction $G$ — абсолютно
  неприводимая подгруппа группы $GL(r, Sigma)$. Отсюда и из
  теоремы~@th:locally-nilpotent-absolute-central-quotient находим
  $Pi(G slash Z_(1)(G)) = Pi(r)$.
]

#theorem[
  Группа $GL(n, Delta)$ тогда и только тогда обладает абсолютно неприводимыми
  локально нильпотентными подгруппами, когда для любого $q in Pi(n)$ в $Delta^*$
  найдется элемент порядка $q$.
] <th:locally-nilpotent-absolute-existence>

#proof[
  Пусть в группе $GL(n, Delta)$ есть абсолютно неприводимая локально
  нильпотентная подгруппа. Тогда, очевидно, в $GL(n, Delta)$ есть абсолютно
  неприводимая нильпотентная подгруппа $G$. Согласно
  следствию~@cor:nilpotent-absolutely-irreducible-primes
  $ Pi(G slash Z_(1)(G)) = Pi(n). $
  В силу леммы~@lem:nilpotent-upper-central-exponents
  $ Pi(G slash Z_(1)(G)) = Pi(k), $
  где $k$ — экспонента фактор-группы $Z_(2)(G) slash Z_(1)(G)$. Следовательно,
  $ Pi(n) = Pi(k). $ <eq:locally-nilpotent-existence-primes>
  Так как $G$ — абсолютно неприводимая группа, то $Z_(1)(G) subset Delta^* E_n$.
  В силу леммы~@lem:nilpotent-central-commutator-order в группе $Delta^*$ есть
  элемент порядка $k$. Отсюда и из равенства
  @eq:locally-nilpotent-existence-primes следует, что для любого числа $q$ из
  $Pi(n)$ в группе $Delta^*$ найдется элемент порядка $q$.

  Обратно, пусть для любого простого делителя $q$ числа $n$ в группе $Delta^*$
  есть элемент порядка $q$. Покажем, что группа $GL(n, Delta)$ обладает
  абсолютно неприводимыми локально нильпотентными подгруппами. Пусть сперва
  $n = q^l$, где $q$ — простое число. Рассмотрим группу $G = Q wreath N_(q^l)$,
  где $Q$ — подгруппа порядка $q$ группы $Delta^*$, а $N_(q^l)$ — подгруппа
  Силова симметрической группы $S_(q^l)$. Если $Omega$ — любое поле, содержащее
  поле $Delta$, то в силу леммы~@lem:linear-imprimitivity-wreath-irreducibility
  $G$ — неприводимая подгруппа в $GL(q^l, Omega)$. Следовательно, $G$ —
  абсолютно неприводимая подгруппа группы $GL(q^l, Delta)$. Очевидно, $G$
  является
  #source(312, printed: 309)
  конечной $q$-группой. Следовательно, группа $G$ нильпотентна. Таким образом,
  для $n = q^l$ утверждение доказано. Пусть теперь
  $ n = q_1^(l_1) dots q_k^(l_k) $
  — каноническое разложение числа $n$, а $G_j$, $j = 1, dots, k$, — абсолютно
  неприводимая локально нильпотентная подгруппа группы $GL(q_j^(l_j), Delta)$.
  Тогда кронекерово произведение $G_1 dot(times) dots dot(times) G_k$ является
  локально нильпотентной абсолютно неприводимой подгруппой в $GL(n, Delta)$.
]

#theorem(part: "а", continuation: true)[
  В группе $GL(n, Delta)$ тогда и только тогда имеются неприводимые локально
  нильпотентные подгруппы, когда поле $Delta$ обладает таким расширением
  $Sigma$, что $Sigma : Delta$ делит число $n$, а для каждого
  $p in Pi(n slash (Sigma : Delta))$ в $Sigma^*$ есть элемент порядка $p$.
] <th:locally-nilpotent-irreducible-existence>

#proof[
  Пусть в группе $GL(n, Delta)$ есть неприводимые локально нильпотентные
  подгруппы. Тогда в ней есть неприводимые нильпотентные подгруппы.
  Следовательно, в силу леммы~@lem:nilpotent-absolutely-irreducible-enlargement,
  в $GL(r, Sigma)$, где $Sigma$ — такое расширение поля $Delta$, что
  $Sigma : Delta divides n$, а $r = n slash (Sigma : Delta)$, есть абсолютно
  неприводимая нильпотентная подгруппа $frak(G)$. По
  теореме~@th:locally-nilpotent-absolute-existence для любого $p in Pi(r)$ в
  группе $Sigma^*$ есть элемент порядка $p$. Следовательно, необходимость
  доказана.

  Докажем достаточность. Пусть поле $Delta$ обладает таким расширением $Sigma$,
  что для каждого $p in Pi(n slash (Sigma : Delta))$ в $Sigma^*$ есть элемент
  порядка $p$. Тогда, по теореме~@th:locally-nilpotent-absolute-existence, в
  группе $GL(r, Sigma)$, где $r = n slash (Sigma : Delta)$, существует абсолютно
  неприводимая локально нильпотентная подгруппа $G$ такая, что
  $Z_(1)(G) = Sigma^* E_r$. Изображая элементы $sigma$ поля $Sigma$ матрицами
  степени $Sigma : Delta$ над полем $Delta$, мы можем трактовать $G$ как
  подгруппу группы $GL(n, Delta)$. В силу
  леммы~@lem:linear-representations-extension-irreducibility $G$ — неприводимая
  подгруппа группы $GL(n, Delta)$.
]

#heading(level: 3)[
  Неприводимые локально нильпотентные подгруппы группы $GL(n, Omega)$ над
  алгебраически замкнутым полем $Omega$
]
<ss:locally-nilpotent-algebraically-closed-classification>

Пусть $Omega$ — алгебраически замкнутое поле. Из
теоремы~@th:locally-nilpotent-absolute-existence следует, что в группе
$GL(n, Omega)$ тогда и #source(313, printed: 310) только тогда имеются
неприводимые локально нильпотентные подгруппы, когда $char Omega in.not Pi(n)$.

#lemma[
  Пусть $G$ — неприводимая локально нильпотентная подгруппа группы
  $GL(n, Omega)$ такая, что $Z_(1)(G) = Omega^* E_n$. Тогда
  $G_0 = G inter SL(n, Omega)$ является локально конечной группой,
  $Pi(G_0) = Pi(n)$,
  $ G = G_0 Omega^*. $ <eq:locally-nilpotent-special-linear-decomposition>
] <lem:locally-nilpotent-special-linear-local-finiteness>

#proof[
  Равенство~@eq:locally-nilpotent-special-linear-decomposition очевидно. Из
  @eq:locally-nilpotent-special-linear-decomposition следует, что $G_0$ —
  неприводимая локально нильпотентная подгруппа группы $GL(n, Omega)$. Любое
  конечное множество элементов группы $G_0$ содержится в неприводимой
  нильпотентной подгруппе $H subset SL(n, Omega)$. По
  следствию~@cor:nilpotent-special-linear-primes $H$ — конечная группа и
  $Pi(H) = Pi(n)$. Отсюда и вытекает лемма.
]

#lemma[
  Локально нильпотентная неприводимая подгруппа $G$ группы $GL(n, Omega)$
  мономиальна.
] <lem:locally-nilpotent-algebraically-closed-monomial>

#proof[
  Из свойств непродолжаемых разложений пространства на системы импримитивности
  группы следует, что достаточно установить импримитивность группы $G$ при
  $n > 1$. Пусть группа $G$ примитивна. Мы можем считать, что
  $Z_(1)(G) = Omega^* E_n$. Из примитивности группы $G$ следует, что
  $Omega^* E_n$ — ее максимальный абелев нормальный делитель. Так как группа $G$
  разрешима, то $G : Omega^* E_n < infinity$, $G_0 = G inter SL(n, Omega)$ —
  конечная группа. Отсюда следует, что $G_0$ — нильпотентная примитивная
  подгруппа в $GL(n, Omega)$. В силу
  леммы~@lem:nilpotent-algebraically-closed-monomial $n = 1$.
]

Опишем теперь максимальные локально нильпотентные неприводимые подгруппы группы
$GL(n, Omega)$. Как уже отмечено выше, если $char Omega in Pi(n)$, то в группе
$GL(n, Omega)$ нет неприводимых локально нильпотентных подгрупп. Пусть
$char Omega in.not Pi(n)$. Сперва рассмотрим случай, когда $n = p^nu$, $nu
>= 1$, где $p$ — простое число. Введем одну неприводимую локально нильпотентную
подгруппу $Gamma_(p^nu)$ группы $GL(p^nu, Omega)$, положив
$ Gamma_(p^nu) = (P wreath N_(p^nu)) Omega^* E_n, $
где $n = p^nu$, $P$ есть $p$-подгруппа Силова группы $Omega^*$, а $N_(p^nu)$
есть $p$-подгруппа Силова симметрической группы $S_(p^nu)$. Как известно, группа
$N_(p^nu)$ транзитивна, а группа
#source(314, printed: 311)
$P wreath N_(p^nu)$ является $p$-подгруппой Силова $P_(p^nu)$ группы
$GL(p^nu, Omega)$. В силу леммы~@lem:linear-imprimitivity-wreath-irreducibility
группа $P_(p^nu)$ неприводима. Так как $P_(p^nu)$ — локально конечная
$p$-группа, то $Gamma_(p^nu) = P_(p^nu) Omega^* E_n$ является неприводимой
локально нильпотентной подгруппой группы $GL(p^nu, Omega)$.

#lemma[
  Всякая неприводимая локально нильпотентная подгруппа группы $GL(p^nu, Omega)$
  сопряжена в $GL(p^nu, Omega)$ с некоторой подгруппой группы $Gamma_(p^nu)$.
] <lem:locally-nilpotent-prime-power-degree-conjugacy>

#proof[
  Пусть $G$ — неприводимая локально нильпотентная подгруппа группы
  $GL(p^nu, Omega)$. Мы можем считать, что $G supset Omega^* E_(p^nu)$. Согласно
  лемме~@lem:locally-nilpotent-special-linear-local-finiteness
  $G = G_0 Omega^*$, где $G_0 = G inter SL(p^nu, Omega)$,
  $Pi(G_0) = Pi(p^nu) = {p}$. Таким образом, $G_0$ есть $p$-группа. $G_0$
  содержится в некоторой $p$-подгруппе Силова $Q$ группы $GL(p^nu, Omega)$.
  Согласно лемме~@lem:sylow-linear-conjugacy $t Q t^(-1) = P_(p^nu)$, где
  $t in GL(p^nu, Omega)$. Отсюда
  $
    t G t^(-1) = t G_0 t^(-1) Omega^* E_(p^nu)
    subset P_(p^nu) Omega^* E_(p^nu) = Gamma_(p^nu).
  $
]

#corollary(of: [@lem:locally-nilpotent-prime-power-degree-conjugacy])[
  $Gamma_(p^nu)$ — максимальная неприводимая локально нильпотентная подгруппа
  группы $GL(p^nu, Omega)$. Любые две максимальные неприводимые локально
  нильпотентные подгруппы группы $GL(p^nu, Omega)$ сопряжены в ней.
] <cor:locally-nilpotent-prime-power-maximal-conjugacy>

Построим теперь одну неприводимую локально нильпотентную подгруппу $Gamma_n$
группы $GL(n, Omega)$. Пусть
$ n = p_1^(nu_1) dots p_k^(nu_k) $
— каноническое разложение числа $n$. Положим
$
  frak(H)_n = P_(p_1^(nu_1)) dot(times) dots dot(times) P_(p_k^(nu_k)),
  quad Gamma_n = frak(H)_n Omega^* E_n.
$
Так как группы $P_(p_i^(nu_i))$ неприводимы и локально нильпотентны, то
$Gamma_n$ — неприводимая локально нильпотентная подгруппа группы $GL(n, Omega)$.

#theorem[
  Всякая неприводимая локально нильпотентная подгруппа группы $GL(n, Omega)$
  сопряжена в $GL(n, Omega)$ с некоторой подгруппой группы $Gamma_n$. Любая
  максимальная неприводимая локально нильпотентная подгруппа группы
  $GL(n, Omega)$ сопряжена в $GL(n, Omega)$ с группой $Gamma_n$.
] <th:locally-nilpotent-algebraically-closed-maximal-conjugacy>

#source(315, printed: 312)
#proof[
  Пусть $G$ — неприводимая локально нильпотентная подгруппа группы
  $GL(n, Omega)$. Мы можем считать, что $Omega^* E_n subset G$. Тогда
  $G = G_0 Omega^* E_n$, $G_0 = G inter SL(n, Omega)$. Согласно
  лемме~@lem:locally-nilpotent-special-linear-local-finiteness, $G_0$ —
  периодическая группа и $Pi(G_0) = Pi(n)$. Следовательно, $G_0$ — прямое
  произведение $G_0 = frak(P)_1 times dots times frak(P)_k$, где $frak(P)_j$
  есть $p_j$-подгруппа Силова группы $G_0$, $j = 1, 2, dots, k$. В силу
  леммы~@lem:normal-subgroups-commuting-isotypic, неприводимые части группы
  $frak(P)_j$ попарно эквивалентны. По
  теореме~@th:locally-nilpotent-irreducible-central-quotient степень
  неприводимой части группы $frak(P)_j$ делит число $p_j^(nu_j)$,
  $j = 1, 2, dots, k$. Отсюда, применив
  теорему~@th:normal-subgroups-kronecker-decomposition, получим:
  $G_0 = overline(frak(P))_1 dot(times) dots dot(times)
  overline(frak(P))_k$, где $overline(frak(P))_j$ — неприводимая подгруппа
  группы $GL(p_j^(nu_j), Omega)$, изоморфная $frak(P)_j$, $j = 1, 2, dots, k$, а
  $dot(times)$ есть знак кронекерова произведения групп. Подгруппа
  $overline(frak(P))_j$ сопряжена в $GL(p_j^(nu_j), Omega)$ с некоторой
  подгруппой группы $P_(p_j^(nu_j))$. Следовательно, $G_0$ сопряжена в
  $GL(n, Omega)$ с подгруппой группы $frak(H)$, а $G$ — с подгруппой группы
  $Gamma_n$.
]

#heading(level: 3)[
  Максимальные неприводимые локально нильпотентные группы матриц над
  произвольным полем $Delta$
]
<ss:locally-nilpotent-arbitrary-field-maximal>

В силу теоремы~@th:locally-nilpotent-maximal-absolute-reduction _при изучении
максимальных неприводимых локально нильпотентных матричных групп можно
ограничиться случаем абсолютно неприводимых групп_.

#theorem[
  Пусть $n > 1$, $n = p_1^(alpha_1) dots p_k^(alpha_k)$ — каноническое
  разложение числа $n$, $G$ — максимальная абсолютно неприводимая локально
  нильпотентная подгруппа группы $GL(n, Delta)$. Тогда
  $G = G_1 dot(times) dots dot(times) G_k$, где $G_j$ — максимальная локально
  нильпотентная абсолютно неприводимая подгруппа группы
  $GL(p_j^(alpha_j), Delta)$, $j = 1, dots, k$.
] <th:locally-nilpotent-maximal-prime-power-factors>

#proof[
  Так как группа $G$ абсолютно неприводима и максимальна среди локально
  нильпотентных подгрупп в $GL(n, Delta)$, то $Z_(1)(G) = Delta^* E_n$. По
  теореме~@th:locally-nilpotent-absolute-central-quotient
  $ Pi(G slash Delta^* E_n) = Pi(n) = {p_1, dots, p_k}. $
  Следовательно,
  $
    G slash Delta^* E_n = H_1 slash Delta^* E_n times dots times
    H_k slash Delta^* E_n,
  $ <eq:locally-nilpotent-central-sylow-product>
  где $H_j slash Delta^* E_n$ есть $p_j$-подгруппа Силова группы
  $G slash Delta^* E_n$. Для $i != j$ группы $H_i$ и $H_j$ перестановочны
  поэлементно.

  #source(316, printed: 313)
  Действительно, пусть $a in H_i$, $b in H_j$, $i != j$. Тогда
  $a b = lambda b a$, $lambda in Delta^*$, $a^(p_i^gamma) in Delta^* E_n$,
  $b^(p_j^delta) in Delta^* E_n$. Отсюда
  $
    lambda^(p_i^gamma) = lambda^(p_j^delta) = 1, quad lambda = 1,
    quad a b = b a.
  $
  Пусть теперь $frak(B)_i$ — линейная $Delta$-оболочка группы $H_i$. Докажем,
  что центр $C$ алгебры $frak(B)_i$ совпадает с $Delta E_n$. Очевидно,
  $C supset Delta E_n$. С другой стороны, элементы центра $C$ перестановочны с
  каждым элементом группы $G$. Следовательно, $C subset Delta E_n$,
  $C = Delta E_n$. Из @eq:locally-nilpotent-central-sylow-product находим
  $ G = H_1 U, $ <eq:locally-nilpotent-first-sylow-factor>
  где $U = H_2 dots H_k$, а взаимный коммутант $(H_1, U) = (E_n)$. Неприводимые
  части группы $H_1$ попарно эквивалентны
  (лемма~@lem:normal-subgroups-commuting-isotypic). Следовательно, в подходящем
  базисе пространства $Delta^n$ матрицы $h_1 in H_1$ можно записать в виде
  $ h_1 = g_1 dot(times) E_(n n_1^(-1)), $
  где $g_1$ пробегает неприводимую локально нильпотентную подгруппу $G_1$ группы
  $GL(n_1, Delta)$, когда $h_1$ пробегает $H_1$. Так как центр алгебры
  $frak(B)_1$ совпадает с $Delta E_n$, то центр линейной $Delta$-оболочки
  $[G_1]$ группы $G_1$ равен $Delta E_(n_1)$, а центр группы $G_1$ равен
  $Delta^* E_(n_1)$. Следовательно, к группе $G_1$ применима
  теорема~@th:locally-nilpotent-envelope-center-primes, т. е.
  $ Pi(G_1 slash Z_(1)(G_1)) = Pi(n_1). $
  Очевидно, что $G_1 slash Z_(1)(G_1) tilde.eq H_1 slash Delta^* E_n$. Так как
  $H_1 slash Delta^* E_n$ есть $p_1$-подгруппа Силова группы
  $G slash Delta^* E_n$, то
  $ n_1 = p_1^(beta_1), quad 0 < beta_1 <= alpha_1. $
  Рассмотрим теперь группу $U$ (см.
  формулу~@eq:locally-nilpotent-first-sylow-factor). Центр ее линейной
  $Delta$-оболочки $[U]$ совпадает с $Delta E_n$, неприводимые ее части попарно
  эквивалентны. Пусть $n_2$ — степень неприводимой части алгебры $[U]$. Тогда,
  применяя предыдущие рассуждения, находим
  $
    n_2 = p_2^(beta_2) dots p_k^(beta_k), quad
    0 < beta_j <= alpha_j, quad j = 2, dots, k.
  $
  Очевидно, $n_1 n_2 <= n$. К группам $G$, $H_1$, $U$ применима
  теорема~@th:normal-subgroups-kronecker-decomposition, следовательно,
  $ G = G_1 dot(times) U_1, $ <eq:locally-nilpotent-kronecker-first-factor>

  #source(317, printed: 314)
  где $G_1$ — абсолютно неприводимая локально нильпотентная подгруппа в
  $GL(p_1^(alpha_1), Delta)$, а $U_1 tilde.eq U$ — абсолютно неприводимая
  локально нильпотентная подгруппа в $GL(n p_1^(-alpha_1), Delta)$,
  $
    Z_(1)(G_1) = Delta^* E_(p_1^(alpha_1)), quad
    Z_(1)(U_1) = Delta^* E_(n p_1^(-alpha_1)).
  $
  Так как $G$ максимальна среди локально нильпотентных подгрупп группы
  $GL(n, Delta)$, то $G_1$ максимальна среди локально нильпотентных подгрупп
  группы $GL(p_1^(alpha_1), Delta)$, а $U_1$ — среди локально нильпотентных
  подгрупп группы $GL(n p_1^(-alpha_1), Delta)$. Применяя предыдущие рассуждения
  к группе $U_1$, с помощью формулы~@eq:locally-nilpotent-kronecker-first-factor
  получим требуемое.
]

_Доказанная теорема сводит описание максимальных абсолютно неприводимых локально
нильпотентных матричных групп степени $n$ к случаю, когда $n$ есть степень
простого числа._

Рассмотрим теперь максимальные абсолютно неприводимые локально нильпотентные
подгруппы группы $GL(p^alpha, Delta)$, где $p$ — простое число, $alpha >= 1$.

#theorem[
  #enum(
    numbering: "(i)",
    [Пусть $G$ — максимальная абсолютно неприводимая локально нильпотентная
      подгруппа группы $GL(p^alpha, Delta)$. Тогда фактор-группа
      $G slash Delta^* E_(p^alpha)$ является $p$-подгруппой Силова проективной
      группы
      $PGL(p^alpha, Delta) = GL(p^alpha, Delta) slash Delta^* E_(p^alpha)$.],
    [Пусть $H slash Delta^* E_(p^alpha)$ есть $p$-подгруппа Силова группы
      $PGL(p^alpha, Delta)$, а $H$ — абсолютно неприводимая подгруппа группы
      $GL(p^alpha, Delta)$. Тогда $H$ — максимальная локально нильпотентная
      подгруппа группы $GL(p^alpha, Delta)$.],
  )
] <th:locally-nilpotent-maximal-projective-sylow>

#proof[
  (ii) Пусть $Omega$ — алгебраически замкнутое поле, содержащее поле $Delta$.
  Очевидно, что
  $
    GL(p^alpha, Delta) slash Delta^* E_(p^alpha)
    tilde.eq GL(p^alpha, Delta) Omega^* E_(p^alpha) slash Omega^* E_(p^alpha)
    subset GL(p^alpha, Omega) slash Omega^* E_(p^alpha).
  $
  Следовательно, группа $H slash Delta^* E_(p^alpha)$ изоморфна некоторой
  $p$-подгруппе группы $GL(p^alpha, Omega) slash Omega^* E_(p^alpha)$. Любая
  $p$-подгруппа группы $GL(p^alpha, Omega) slash Omega^* E_(p^alpha)$ содержится
  в некоторой
  #source(318, printed: 315)
  $p$-подгруппе Силова $cal(P) slash Omega^* E_(p^alpha)$ группы
  $GL(p^alpha, Omega) slash Omega^* E_(p^alpha)$. Группу $cal(P)$ можно записать
  в виде
  $
    cal(P) = cal(P)_0 Omega^* E_(p^alpha), quad
    cal(P)_0 = SL(p^alpha, Omega) inter cal(P).
  $
  Так как
  $
    cal(P) slash Omega^* E_(p^alpha) tilde.eq cal(P)_0 slash (eta E_(p^alpha)),
  $
  где $eta$ — элемент порядка $p^alpha$ из $Omega^*$, то $cal(P)_0$ является
  $p$-подгруппой в $GL(p^alpha, Omega)$. Отсюда следует локальная конечность
  группы $cal(P)_0$ и локальная нильпотентность групп $cal(P)$ и $H$. Пусть
  теперь $H subset H_1$, где $H_1$ — локально нильпотентная подгруппа группы
  $GL(p^alpha, Delta)$. Тогда
  $
    Z_(1)(H_1) = Z_(1)(H) = Delta^* E_(p^alpha), quad
    Pi(H_1 slash Delta^* E_(p^alpha)) = {p}.
  $
  Следовательно, $H_1 slash Delta^* E_(p^alpha)$ есть $p$-подгруппа группы
  $GL(p^alpha, Delta) slash Delta^* E_(p^alpha)$ и
  $ H_1 slash Delta^* E_(p^alpha) supset H slash Delta^* E_(p^alpha). $
  Отсюда $H_1 = H$. (ii) доказано.

  Докажем (i). Из условий теоремы вытекает
  $ Pi(G slash Delta^* E_(p^alpha)) = {p}. $
  Следовательно, $G slash Delta^* E_(p^alpha)$ — подгруппа некоторой
  $p$-подгруппы Силова $H slash Delta^* E_(p^alpha)$ группы
  $PGL(p^alpha, Delta)$. В силу (ii) группа $H$ локально нильпотентна.
  Следовательно, $G = H$.
]

Максимальные неприводимые локально нильпотентные подгруппы группы $GL(n, R)$ над
полем вещественных чисел $R$ описаны Супруненко в статье @bib:Suprunenko1960a,
где установлены следующие теоремы:

#enum(
  [_Если нечетное число $n > 1$, то в $GL(n, R)$ нет неприводимых локально
  нильпотентных подгрупп._],
  [_Если $n$ — четное число, не являющееся степенью двойки, то в $GL(n, R)$ с
  точностью до сопряженности имеется только одна максимальная неприводимая
  локально нильпотентная подгруппа._],
  [#source(319, printed: 316)
    _Если $n = 2^alpha$ $(alpha >= 1)$, то множество всех максимальных
    неприводимых локально нильпотентных подгрупп группы $GL(n, R)$ разбивается
    на два класса сопряженных подгрупп._],
  [_Любая неприводимая локально нильпотентная подгруппа в $GL(n, R)$ при $n > 2$
  импримитивна._],
)
