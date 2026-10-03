#import "main-defs.typ": *
#import "statements.typ": *

== Линейные представления. Приводимость и неприводимость линейных групп
<sec:linear-representations>

=== Линейные представления <ss:linear-representations-definition>

Пусть $M$ — правый свободный модуль над кольцом $Delta$, а $Y$ — произвольное
непустое множество. Любое отображение
$ d: Y -> Hom(M, M) $ <eq:linear-representations-map>
называется _линейным представлением_ множества $Y$.#idx(
  "Представление",
  "линейное",
)

Для заданного представления @eq:linear-representations-map модуль $M$ будем
рассматривать как операторную абелеву аддитивную
#source(133, printed: 130)
группу $M(Omega)$ с областью операторов $Omega = Y union Delta$, где действие
оператора $omega in Omega$ на элемент $u in M$ задается следующим образом. Если
$omega = y in Y$, то положим $omega u = sigma u$, где $sigma = d(y)$. Если же
$omega = lambda in Delta$, то положим $omega u = u lambda$. Очевидно, каждая
допустимая подгруппа операторной группы $M(Omega)$ является подмодулем модуля
$M$. Пусть $M_1$ и $M_2$ — свободные правые модули над кольцом $Delta$. Два
представления
$ d_1: Y -> Hom(M_1, M_1), quad d_2: Y -> Hom(M_2, M_2) $
<eq:linear-representations-two-maps>
множества $Y$ называются _эквивалентными_, если группы $M_(1)(Omega)$ и
$M_(2)(Omega)$ операторно изоморфны.#idx(
  "Эквивалентность линейных представлений",
)

#lemma[
  Представления @eq:linear-representations-two-maps эквивалентны тогда и только
  тогда, когда существует такой изоморфизм модулей
  $ psi: M_1 -> M_2, $ <eq:linear-representations-intertwiner>
  что для любого $y in Y$ выполняется равенство
  $ d_(2)(y) = psi d_(1)(y) psi^(-1). $
  <eq:linear-representations-conjugacy>
] <lem:linear-representations-equivalence>

#proof[
  Пусть представления @eq:linear-representations-two-maps эквивалентны. Тогда
  существует операторный изоморфизм
  $ psi: M_(1)(Omega) -> M_(2)(Omega). $
  Очевидно, что $psi$ — изоморфизм модулей $M_1$ и $M_2$. Покажем справедливость
  формулы @eq:linear-representations-conjugacy. Пусть $x_1$ пробегает модуль
  $M_1$. Тогда $x_2 = psi(x_1)$ пробегает модуль $M_2$. Для любого $y in Y$
  можно написать
  $ d_(2)(y)(x_2) = y psi(x_1) = psi(y x_1) = psi(d_(1)(y)(x_1)). $
  Отсюда
  $
    (d_(2)(y) psi)(x_1) = (psi d_(1)(y))(x_1), \
    d_(2)(y) psi = psi d_(1)(y).
  $ <eq:linear-representations-intertwining>
  Из @eq:linear-representations-intertwining следует
  @eq:linear-representations-conjugacy. Необходимость доказана.

  Докажем достаточность. Пусть существует изоморфизм модулей
  @eq:linear-representations-intertwiner и верна формула
  @eq:linear-representations-conjugacy. Покажем, что $psi$ — операторный
  изоморфизм групп $M_(1)(Omega)$ и $M_(2)(Omega)$. Очевидно, из
  @eq:linear-representations-conjugacy вытекает
  @eq:linear-representations-intertwining. Для любого $x in M_1$ из
  @eq:linear-representations-intertwining находим
  $ psi d_(1)(y)(x) = d_(2)(y) psi(x), quad psi(y x) = y psi(x). $
  Следовательно, $psi$ — операторный изоморфизм.
]

#source(134, printed: 131)
В случае, когда модули $M_1$ и $M_2$ обладают конечными базисами,
лемму~@lem:linear-representations-equivalence можно сформулировать следующим
образом.

_Представления @eq:linear-representations-two-maps тогда и только тогда
эквивалентны, когда модули $M_1$ и $M_2$ обладают такими базисами $B_1$ и $B_2$
соответственно, что для любого $y in Y$ матрица эндоморфизма $d_(1)(y)$ в базисе
$B_1$ совпадает с матрицей эндоморфизма $d_(2)(y)$ в базисе $B_2$._

В случае, когда в @eq:linear-representations-map множество $Y$ является группой,
мы будем предполагать, что выполняются два условия:
$ d(y_1 y_2) = d(y_1) d(y_2) $
для любых $y_1, y_2 in Y$, а $Im d$ есть подгруппа группы $GL(M)$. Представление
$d: G -> Hom(M, M)$ группы $G$ называется _точным_, если отображение $d$
инъективно.

Пусть $M_1$, $M_2$ — свободные модули над кольцом $Delta$, $H_1$ — подгруппа
$GL(M_1)$, а $H_2$ — подгруппа $GL(M_2)$. Будем говорить, что $H_1$ и $H_2$
_подобны как линейные группы_, если существует изоморфизм модулей
$ phi: M_1 -> M_2, $
для которого
$ H_2 = phi H_1 phi^(-1). $

Если $d_1$ и $d_2$ — эквивалентные представления группы $G$, то, в силу
леммы~@lem:linear-representations-equivalence, $Im d_1$ и $Im d_2$ подобны как
линейные группы.

Будем теперь рассматривать частный случай представления
@eq:linear-representations-map, когда $M = V$, где $V$ — линейное пространство
над телом $T$,
$ d: Y -> Hom(V, V). $ <eq:linear-representations-vector-map>
Вместо $M(Omega)$ будем писать в этом случае $V(Omega)$. Представление
@eq:linear-representations-vector-map называется _неприводимым_, если группа
$V(Omega)$ операторно проста.#idx("Представление", "линейное", "неприводимое")
Если же $V(Omega)$ обладает нетривиальной допустимой подгруппой, то
представление @eq:linear-representations-vector-map называется _приводимым_.
Представление @eq:linear-representations-vector-map называется _вполне
приводимым_, если $V(Omega)$ — прямая сумма операторно простых допустимых
подгрупп.#idx("Представление", "линейное", "вполне приводимое") Представление
#idx("Представление", "линейное", "разложимое")
@eq:linear-representations-vector-map называется _разложимым (неразложимым)_,
если операторная группа $V(Omega)$ разложима (неразложима).

#source(135, printed: 132) Пусть теперь размерность $V$ над телом $T$ конечна и
равна $n$. Так как каждая допустимая подгруппа группы $V(Omega)$ является
подпространством пространства $V$, то операторная группа $V(Omega)$ обладает
композиционным рядом
$
  V(Omega) = V_(0)(Omega) supset V_(1)(Omega) supset dots
  supset V_(k)(Omega) = 0, quad k <= n.
$
<eq:linear-representations-composition-series>
Положим
$ U_(j)(Omega) = V_(j-1)(Omega) slash V_(j)(Omega), quad j = 1, dots, k. $
Группы $U_(j)(Omega)$ операторно просты и представление
@eq:linear-representations-vector-map вместе с композиционным рядом
@eq:linear-representations-composition-series определяет $k$ неприводимых
линейных представлений множества $Y$
$ d_j: Y -> Hom(U_j, U_j), quad j = 1, dots, k, $
где
$ d_(j)(y) = sigma_j, quad sigma_(j)(u) = y u, quad u in U_j, quad y in Y. $
<eq:linear-representations-composition-factors>
Представления @eq:linear-representations-composition-factors называются
_неприводимыми частями_ представления @eq:linear-representations-vector-map.
#idx("Неприводимые части линейного представления")
В силу теоремы Жордана — Гельдера неприводимые части заданного представления
@eq:linear-representations-vector-map определяются однозначно с точностью до
эквивалентности и нумерации.

Пусть теперь $H$ — какое-либо подмножество кольца $Hom(V, V)$. Введем
тривиальное линейное представление
$ D: H -> Hom(V, V), quad h arrow.r.bar h. $
Неприводимые части представления $D$ будем называть _неприводимыми частями
множества $H$_.#idx(
  "Неприводимые части линейного представления",
  "множества эндоморфизмов",
)

Если $Y$ — алгебра над полем $Delta$, а $V$ — линейное пространство над $Delta$,
то будем предполагать, что $d$ в @eq:linear-representations-vector-map является
гомоморфизмом алгебр $Y$ и $Hom(V, V)$.

=== Локальная теорема Мальцева <ss:linear-representations-local-theorem>

#idx("Локальная система группы")
Множество $Sigma$ подгрупп группы $G$ называется _локальной системой группы
$G$_, если выполняются два требования:

+ $G = union H_alpha$, $H_alpha in Sigma$;
+ для любых $H_alpha$ и $H_beta$ из $Sigma$ существует в $Sigma$ такая
  $H_gamma$, что
  $ H_alpha subset H_gamma, quad H_beta subset H_gamma. $

#source(136, printed: 133)
Например, совокупность всех подгрупп группы $G$, порождаемых конечными
подмножествами $G$, есть локальная система группы $G$.

Целью настоящего пункта является доказательство следующей теоремы Мальцева:

#idx(
  "Теорема",
  "Мальцева локальная",
  target: <th:linear-representations-malcev-local>,
)
#theorem[
  (Мальцев \[@bib:Malcev1940\].) Пусть $Sigma$ — локальная система группы $G$.
  Если каждая $H_alpha$ из $Sigma$ обладает точным линейным представлением
  степени $n$ над некоторым полем $Delta_alpha$, то и группа $G$ обладает точным
  линейным представлением степени $n$ над некоторым полем $Delta$.
] <th:linear-representations-malcev-local>

Доказательству теоремы предпошлем несколько определений и лемм, относящихся к
свойствам ультрапроизведений.

#idx("Фильтр над множеством")
Пусть $I$ — непустое множество. Совокупность $frak(F)$ подмножеств множества $I$
называется _фильтром над $I$_, если $frak(F)$ обладает следующими свойствами:

+ $emptyset in.not frak(F)$,
+ $X, Y in frak(F) => X inter Y in frak(F)$,
+ $(I supset Y supset X in frak(F)) => Y in frak(F)$.

#idx("Ультрафильтр")
Фильтр $frak(F)$ над $I$ называется _ультрафильтром над $I$_, если выполняется
условие

#enum(start: 4)[
  для каждого $X subset I$ либо $X in frak(F)$, либо $I without X in frak(F)$.
]

Из 1) и из 4) вытекает, что $I in frak(F)$ для любого ультрафильтра $frak(F)$
над $I$. Если совокупность $frak(F)$ подмножеств $I$ подчинена лишь условиям 1)
и 2), то $frak(F)$ называется _центрированной системой_ над $I$. Очевидно,
всякая центрированная система над $I$ содержится в некотором фильтре над $I$.
Нетрудно доказать, что _всякий фильтр над $I$ содержится в некотором
ультрафильтре над $I$_ (см. Мальцев \[@bib:Malcev1970b\], стр. 196).

Пусть $frak(F)$ — ультрафильтр над $I$, и пусть каждому $alpha in I$ поставлено
в соответствие множество $A_alpha$. Построим декартово произведение
$
  product A_alpha, quad alpha in I,
$ <eq:linear-representations-cartesian-product>
элементы которого будем записывать в виде
$ a = {a_alpha}, quad a_alpha in A_alpha. $
На множестве @eq:linear-representations-cartesian-product зададим бинарное
отношение $scripts(equiv)_(frak(F))$, положив
$
  a scripts(equiv)_(frak(F)) b <=>
  I_1 = {alpha in I | a_alpha = b_alpha} in frak(F).
$

#source(137, printed: 134)
Так как $I in frak(F)$, то отношение $scripts(equiv)_(frak(F))$ рефлексивно. Из
определения отношения $scripts(equiv)_(frak(F))$ вытекает его симметричность.
Покажем транзитивность $scripts(equiv)_(frak(F))$. Пусть
$a scripts(equiv)_(frak(F)) b$ и $b scripts(equiv)_(frak(F)) c$. Тогда
$ I_2 = {alpha in I | b_alpha = c_alpha} in frak(F). $
Далее, согласно 2), $I_1 inter I_2 in frak(F)$. С другой стороны,
$ I_1 inter I_2 subset {alpha in I | a_alpha = c_alpha} = I_3. $
Следовательно, $I_3 in frak(F)$ и
$ a scripts(equiv)_(frak(F)) c. $
Таким образом, $scripts(equiv)_(frak(F))$ есть отношение эквивалентности на
@eq:linear-representations-cartesian-product. Множество классов эквивалентных
элементов обозначим символом
$ product A_alpha slash frak(F) $ <eq:linear-representations-ultraproduct>
и назовем ультрапроизведением множеств $A_alpha$. Класс, содержащий элемент
$a = {a_alpha}$, будем обозначать символом $overline(a) = overline({a_alpha})$.
Если все $A_alpha$ являются группами (кольцами, модулями), то можно задать
естественным образом операцию на ультрапроизведении
@eq:linear-representations-ultraproduct и превратить его в группу (кольцо,
модуль). Пусть, например, $A_alpha = Delta_alpha$ — кольцо. Для
$
  lambda = {lambda_alpha}, quad mu = {mu_alpha}, quad
  lambda_alpha, mu_alpha in Delta_alpha,
$
положим
$
  overline(lambda) + overline(mu) = overline({lambda_alpha + mu_alpha}), quad
  overline(lambda) overline(mu) = overline({lambda_alpha mu_alpha}).
$
Классы $overline(lambda) + overline(mu)$ и $overline(lambda) overline(mu)$ не
зависят от выбора представителей $lambda$ и $mu$ классов $overline(lambda)$ и
$overline(mu)$. Действительно, пусть $overline(lambda) = overline(rho)$,
$overline(mu) = overline(sigma)$. Тогда
$
  X_1 = {alpha in I | lambda_alpha = rho_alpha} in frak(F), quad
  X_2 = {alpha in I | mu_alpha = sigma_alpha} in frak(F), \
  Y = X_1 inter X_2 in frak(F).
$
Для $alpha in Y$
$
  lambda_alpha + mu_alpha = rho_alpha + sigma_alpha, quad
  lambda_alpha mu_alpha = rho_alpha sigma_alpha.
$
Следовательно,
$
  Y subset {alpha in I | lambda_alpha + mu_alpha = rho_alpha + sigma_alpha}
  in frak(F), \
  Y subset {alpha in I | lambda_alpha mu_alpha = rho_alpha sigma_alpha}
  in frak(F),
$
#source(138, printed: 135)
т.~е. $overline(lambda) + overline(mu) = overline(rho) + overline(sigma)$,
$overline(lambda) overline(mu) = overline(rho) overline(sigma)$. Очевидно, что
$
  Delta = product Delta_alpha slash frak(F)
$ <eq:linear-representations-ultraproduct-ring>
— кольцо. Это кольцо называется _ультрапроизведением колец $Delta_alpha$_.
Совершенно аналогично определяются ультрапроизведения групп, модулей и других
алгебраических систем.

_Если каждое кольцо $Delta_alpha$, $alpha in I$, является полем, то и кольцо
@eq:linear-representations-ultraproduct-ring — тоже поле._
#proof(title: none)[
  Действительно, $Delta$ — кольцо с единицей и нулем
  $
    overline(1) = overline({1_alpha}) quad "и"
    quad overline(0) = overline({0_alpha}),
  $
  где $1_alpha$ и $0_alpha$ — единица и, соответственно, нуль поля
  $Delta_alpha$. Пусть
  $
    overline(lambda) = overline({lambda_alpha}) in Delta, quad
    overline(lambda) != overline(0).
  $
  Тогда
  $
    X = {alpha in I | lambda_alpha = 0_alpha} in.not frak(F), quad
    Y = I without X in frak(F).
  $
  Положим
  $ overline(mu) = overline({mu_alpha}), $
  где
  $
    mu_alpha = lambda_alpha^(-1), quad alpha in Y, \
    mu_alpha = 1_alpha, quad alpha in X.
  $
  Тогда
  $
    overline(lambda) overline(mu) = overline({lambda_alpha mu_alpha}), quad
    {alpha in I | lambda_alpha mu_alpha = 1_alpha} = Y in frak(F).
  $
  Следовательно,
  $ overline(lambda) overline(mu) = overline(1), $
  т.~е. $Delta$ — поле.
]

Пусть теперь каждому $alpha in I$ поставлены в соответствие: поле $Delta_alpha$,
$n$-мерное линейное пространство $V_alpha$ над $Delta_alpha$ и подгруппа
$G_alpha$ группы $GL(V_alpha)$. Построим ультрапроизведения
$
  Delta = product Delta_alpha slash frak(F), quad
  V = product V_alpha slash frak(F), quad G = product G_alpha slash frak(F).
$
Мы уже видели, что $Delta$ — поле. Покажем, что $V$ — линейное пространство
размерности $n$ над полем $Delta$.

Для $overline(lambda) = overline({lambda_alpha}) in Delta$,
$overline(u) = overline({u_alpha}) in V$,
$overline(v) = overline({v_alpha}) in V$ имеем
$
  overline(u) + overline(v) = overline({u_alpha + v_alpha}), quad
  overline(u) overline(lambda) = overline({u_alpha lambda_alpha}),
$

#source(139, printed: 136)
откуда видно, что $V$ — линейное пространство над $Delta$. Пусть
$ b_(alpha 1), dots, b_(alpha n) $ <eq:linear-representations-coordinate-bases>
— базис $V_alpha$ над $Delta_alpha$. Положим $b_1 = {b_(alpha 1)}$, $dots$,
$b_n = {b_(alpha n)}$. Тогда
$
  overline(b)_1, dots, overline(b)_n
$ <eq:linear-representations-ultraproduct-basis>
— базис пространства $V$ над $Delta$. В самом деле, для любого
$overline(v) in V$ можно написать
$
  overline(v) = overline(
    {b_(alpha 1) lambda_(alpha 1) + dots
      + b_(alpha n) lambda_(alpha n)}
  )
  = overline(b)_1 overline(lambda)_1 + dots + overline(b)_n overline(lambda)_n.
$
С другой стороны, система @eq:linear-representations-ultraproduct-basis линейно
независима над $Delta$, ибо из равенства
$
  overline(b)_1 overline(lambda)_1 + dots
  + overline(b)_n overline(lambda)_n = overline(0)
$
вытекает
$
  {alpha in I | b_(alpha 1) lambda_(alpha 1) + dots
    + b_(alpha n) lambda_(alpha n) = 0_alpha} in frak(F),
$
где $0_alpha$ — нулевой вектор пространства $V_alpha$. Так как
@eq:linear-representations-coordinate-bases — базис пространства $V_alpha$, то
для $j = 1, dots, n$
$ X_j = {alpha in I | lambda_(alpha j) = 0_alpha} in frak(F), $
где $0_alpha$ — нуль поля $Delta_alpha$. Следовательно,
$ overline(lambda)_j = overline({lambda_(alpha j)}) = overline(0). $
Таким образом, $V$ есть $n$-мерное линейное пространство над $Delta$.

Легко видеть, что
$ G = product G_alpha slash frak(F) $
— подгруппа группы $GL(V)$. Действительно, пусть
$overline(g) = overline({g_alpha}) in G$. Для $overline(lambda) in Delta$,
$overline(u)$, $overline(v) in V$ можно написать
$
  overline(g)(overline(u) overline(lambda))
  = overline({g_(alpha)(u_alpha lambda_alpha)})
  = overline({g_(alpha)(u_alpha) lambda_alpha})
  = overline({g_alpha}{u_alpha}) overline(lambda)
  = overline(g)(overline(u)) overline(lambda), \
  overline(g)(overline(u) + overline(v))
  = overline(g)(overline(u)) + overline(g)(overline(v)).
$
Следовательно, $G subset Hom(V, V)$. Так как $G$ — группа и единица группы $G$
совпадает с единицей $Hom(V, V)$, то $G$ — подгруппа в $GL(V)$. Итак, верна

#lemma[
  Ультрапроизведение линейных групп $G_alpha$ степени $n$ над полями
  $Delta_alpha$ есть линейная группа степени $n$ над некоторым полем $Delta$.
] <lem:linear-representations-ultraproduct-linear>

#source(140, printed: 137)
#lemma[
  Пусть $G$ — произвольная группа, а $Sigma$ — ее локальная система. Тогда $G$
  изоморфна некоторой подгруппе ультрапроизведения всех подгрупп системы $Sigma$
  при подходящем фильтре над $Sigma$.
] <lem:linear-representations-local-embedding>

#proof[
  Построим сперва одну центрированную систему подмножеств множества $Sigma$. Для
  каждого конечного подмножества $F$ группы $G$ положим
  $ Sigma_F = {H in Sigma | H supset F}. $
  <eq:linear-representations-finite-tails>
  Если $F_1$ и $F_2$ — два конечных подмножества группы $G$, то из
  @eq:linear-representations-finite-tails следует
  $ Sigma_(F_1 union F_2) = Sigma_(F_1) inter Sigma_(F_2). $
  <eq:linear-representations-tail-intersection>
  Так как $G = union H_alpha$, $H_alpha in Sigma$, то для одноэлементных
  множеств $F = {g}$
  $ Sigma_g = Sigma_F != emptyset. $
  Пусть теперь $card F = m > 1$ и для подмножеств $F_j$ группы $G$ мощности,
  меньшей $m$, неравенство
  $ Sigma_(F_j) != emptyset $
  доказано. Множество $F$ можно записать в виде
  $ F = F_1 union F_2, quad card F_j < m. $
  Тогда
  $ Sigma_F = Sigma_(F_1) inter Sigma_(F_2), quad Sigma_(F_j) != emptyset. $
  Пусть $R in Sigma_(F_1)$, $S in Sigma_(F_2)$. Так как $Sigma$ — локальная
  система, то в $Sigma$ есть группа $H$ такая, что $H supset R$, $H supset S$.
  Очевидно, что $H supset F = F_1 union F_2$. Следовательно,
  $ Sigma_F != emptyset. $ <eq:linear-representations-tail-nonempty>

  Пусть $Phi$ — совокупность всех $Sigma_F$, где $F$ — любое конечное
  подмножество группы $G$. Из @eq:linear-representations-tail-intersection и
  @eq:linear-representations-tail-nonempty следует, что $Phi$ — центрированная
  система подмножеств над $Sigma$. Как мы заметили выше, $Phi$ содержится в
  некотором ультрафильтре $frak(F)$ над $Sigma$. Покажем, что $G$ изоморфно
  вкладывается в ультрапроизведение
  $ product S_alpha slash frak(F), quad S_alpha in Sigma. $
  Введем отображение
  $
    phi: G -> product S_alpha slash frak(F), quad
    g arrow.r.bar overline({g_alpha}),
  $
  #source(141, printed: 138)
  где $g_alpha = g$, $g in S_alpha$; $g_alpha = 1$, $g in.not S_alpha$. Покажем,
  что $phi$ — гомоморфизм. Действительно,
  $ phi(g h) = overline({(g h)_alpha}). $
  Очевидно, для $g$ и $h$ из $G$
  $
    Sigma_({g, h}) subset {S_alpha in Sigma | (g h)_alpha
      = g_alpha h_alpha} = X.
  $
  Так как $Sigma_({g, h}) in frak(F)$, то $X in frak(F)$. Следовательно,
  $
    phi(g h) = overline({(g h)_alpha}) = overline({g_alpha}) overline({h_alpha})
    = phi(g) phi(h).
  $

  Остается доказать инъективность $phi$. Пусть $g in G$, $g != 1$, а
  $phi(g) = overline(1)$. Тогда
  $
    {S_alpha in Sigma | g_alpha = 1} in frak(F), quad
    X = {S_alpha in Sigma | g in.not S_alpha} in frak(F), \
    Sigma_g = Sigma without X in.not frak(F).
  $
  Однако по построению $frak(F)$ содержит все $Sigma_F$, где $F$ — конечное
  подмножество группы $G$.
]

Сформулированная выше теорема Мальцева вытекает из
лемм~@lem:linear-representations-ultraproduct-linear и
@lem:linear-representations-local-embedding (ср. Кегель \[@bib:Kegel1969\]).

=== Полупростота и полная приводимость
<ss:linear-representations-semisimplicity>

Пусть $A$ — алгебра конечной размерности над полем $Delta$ с единицей $e$, а $V$
— конечномерное линейное пространство над $Delta$. Мы будем рассматривать такие
линейные представления
$ d: A -> Hom(V, V), $
что $d(e)$ совпадает с единицей кольца $Hom(V, V)$. Примером представления
такого рода может служить _левое регулярное представление_ $rho$ алгебры $A$ с
единицей $e$:#idx("Представление", "алгебры", "регулярное левое")
$ rho: A -> Hom(W, W), $
где $W$ — линейное пространство алгебры $A$,
$ rho(a) = sigma_a, quad sigma_a: A -> A, quad sigma_(a)(x) = a x. $
Как легко проверить,
$
  rho(a + b) = sigma_(a+b) = sigma_a + sigma_b, \
  rho(a b) = sigma_(a b) = sigma_a sigma_b, \
  Ker rho = (0).
$

#source(142, printed: 139)
Следовательно, $rho$ — точное линейное представление алгебры $A$. Очевидно,
$rho(e)$ — единица $Hom(W, W)$. Операторную аддитивную группу, определяемую
представлением $rho$, будем обозначать $W(A)$. Ясно, что допустимыми подгруппами
группы $W(A)$ будут левые идеалы алгебры $A$. Из
теоремы~@th:operator-groups-semisimple-minimal-ideals вытекает, что
_представление $rho$ тогда и только тогда вполне приводимо, когда алгебра $A$
полупроста_.

В теории представлений хорошо известна

#theorem[
  Пусть алгебра $A$ полупроста. Тогда каждое представление вида $d$ вполне
  приводимо, а любая неприводимая часть представления $d$ эквивалентна некоторой
  неприводимой части левого регулярного представления $rho$ (см., например,
  Ван-дер-Варден \[@bib:VanDerWaerden1948\], стр. 197).
] <th:linear-representations-semisimple-modules>

Если, в частности, $A$ — простая алгебра над $Delta$, то минимальные левые
идеалы $A$ попарно операторно изоморфны. Отсюда и из
теоремы~@th:linear-representations-semisimple-modules вытекает

#corollary[
  Пусть $A$ — простая алгебра над полем $Delta$. Тогда $A$ обладает с точностью
  до эквивалентности единственным неприводимым представлением над $Delta$.
] <cor:linear-representations-simple-unique>

#theorem[
  Пусть $V$ — пространство конечной размерности над полем $Delta$, а $A$ —
  подалгебра алгебры $Hom(V, V)$, причем единица $e$ алгебры $A$ совпадает с
  единицей $Hom(V, V)$. Тогда из неприводимости $A$ следует простота $A$, а из
  полной приводимости $A$ полупростота $A$.
] <th:linear-representations-faithful-semisimplicity>

#proof[
  Пусть подалгебра $A$ алгебры $Hom(V, V)$ вполне приводима как множество
  эндоморфизмов пространства $V$. Пусть, далее, $W$ — линейное пространство
  алгебры $A$. Будем рассматривать две операторные группы: пространство $W(A)$
  левого регулярного представления $rho$ алгебры $A$ и пространство $V(A)$
  тривиального представления $D$ алгебры $A$. Так как $A$ имеет конечную
  размерность над $Delta$, то в $W(A)$ есть операторно простые допустимые
  подгруппы. Пусть $W_1$ — произвольная операторно простая допустимая подгруппа
  группы $W(A)$. Так как $V(A)$ — прямая сумма допустимых операторно простых
  подгрупп, то в $V(A)$ есть такая допустимая операторно простая подгруппа
  $V_1$, что $W_1 V_1 != (0)$. Следовательно, найдется такой вектор
  #source(143, printed: 140)
  $v_1 in V_1$, что
  $ W_1 v_1 != (0). $ <eq:linear-representations-nonzero-evaluation>
  Введем отображение
  $ gamma_1: W_1 -> V_1, quad x arrow.r.bar x v_1. $
  Для $x, y in W_1$, $a in A$ имеем
  $
    gamma_(1)(x + y) = gamma_(1)(x) + gamma_(1)(y), quad
    gamma_(1)(a x) = a gamma_(1)(x).
  $
  Следовательно, $gamma_1$ — операторный гомоморфизм. Так как $W_1$ и $V_1$
  операторно просты, то, в силу @eq:linear-representations-nonzero-evaluation,
  $gamma_1$ — операторный изоморфизм, причем
  $ V_1 = W_1 v_1. $ <eq:linear-representations-evaluation-image>
  Если $W_1 = W(A)$, то теорема доказана, ибо в этом случае алгебра $A$ проста
  (см. конец §~@sec:operator-groups).

  Пусть теперь
  $ W_1 != W(A). $ <eq:linear-representations-proper-minimal-ideal>
  В силу @eq:linear-representations-evaluation-image в $W_1$ найдется такой
  элемент $e_1$, что $e_1 v_1 = v_1$. Так как группа $W_1$ операторно проста, то
  $ W_1 = A e_1. $
  Отсюда и из @eq:linear-representations-proper-minimal-ideal следует, что
  $ e_1 != e. $
  Для любого $x$ из $W_1$ можно написать
  $ gamma_(1)(x e_1) = x e_1 v_1 = x v_1 = gamma_(1)(x). $
  Отсюда и из инъективности $gamma_1$ вытекает, что
  $ x e_1 = x $
  для любого $x in W_1$. В частности, $e_1^2 = e_1$. Следовательно, пространство
  $W(A) = W$ можно записать в виде
  $ W(A) = A = A e = A e_1 + A(e - e_1) = W_1 + A(e - e_1). $
  Ясно, что $A(e - e_1)$ — допустимая подгруппа группы $W(A)$. Итак, любая
  операторно простая допустимая подгруппа $W_1$ группы $W(A)$ прямо дополняема
  допустимой подгруппой. Согласно
  предложению~@prop:operator-groups-simple-complements $W(A)$ — прямая сумма
  операторно простых допустимых подгрупп, т.~е. алгебра $A$ полупроста. Если, в
  частности, $A$
  #source(144, printed: 141)
  неприводима, то в @eq:linear-representations-nonzero-evaluation $V_1 = V$, а
  любая операторно простая допустимая подгруппа $W_1$ операторно изоморфна
  группе $V(A)$, т.~е. алгебра $A$ проста.
]

=== Линейная оболочка вполне приводимой группы
<ss:linear-representations-linear-envelope>

Пусть $V$ есть $n$-мерное линейное пространство над полем $Delta$, а $G$ —
какое-либо множество эндоморфизмов из $Hom(V, V)$. _Линейной $Delta$-оболочкой_
$[G]_Delta$ множества $G$ называется множество всех линейных комбинаций вида
$ g_1 lambda_1 + dots + g_k lambda_k, quad g_j in G, quad lambda_j in Delta. $
_Если, в частности, $G$ — полугруппа относительно умножения, то, очевидно,
$[G]_Delta$ является алгеброй над $Delta$._ Пространство $V$ можно рассматривать
как аддитивную операторную группу $V(Omega)$ с областью операторов
$Omega = Delta union G$. Очевидно, в этом случае допустимыми подгруппами
$V(Omega)$ окажутся подпространства $V$, инвариантные относительно множества
эндоморфизмов $G$. Ясно, что система допустимых подгрупп $V(Omega)$ не
изменится, если заменить область операторов $Omega = Delta union G$ областью
$ Omega_1 = Delta union [G]_Delta, $
т.~е. всякая допустимая подгруппа операторной группы $V(Omega)$ является
допустимой подгруппой операторной группы $V(Omega_1)$ и наоборот. При переходе
от допустимых подгрупп группы $V(Omega)$ к допустимым подгруппам группы
$V(Omega_1)$ сохраняется также отношение операторного изоморфизма, т.~е. две
допустимые подгруппы операторной группы $V(Omega_1)$ тогда и только тогда
операторно изоморфны, когда они операторно изоморфны как подгруппы из
$V(Omega)$.

В частности, если $G$ — вполне приводимая группа из $GL(V)$, то $[G]_Delta$ —
вполне приводимая подалгебра алгебры $Hom(V, V)$.

#theorem[
  Пусть $G$ — вполне приводимая подгруппа группы $GL(V)$, где $V$ — линейное
  пространство над полем $Delta$, $n_1, dots, n_s$ — степени всех попарно
  неэквивалентных неприводимых частей $G$, а $A = [G]_Delta$. Тогда
  $ A = R_1 + dots + R_s, $
  где $R_j approx.eq T_(r_j)^j$, $T^j$ — тело, центр которого содержит $Delta$,
  $(T^j: Delta) r_j = n_j$, $R_i R_j = (0)$ при $i != j$. В частности, если
  #source(145, printed: 142)
  $G$ неприводима, то $A = T_r$, $(T: Delta) r = n$, где $T$ — тело, $n$ —
  размерность пространства $V$ над $Delta$.
] <th:linear-representations-envelope-structure>

#proof[
  Так как $A = [G]_Delta$ вполне приводима, то, по
  теореме~@th:linear-representations-faithful-semisimplicity, $A$ полупроста. В
  силу приведенных выше замечаний числа
  $ n_1, dots, n_s $ <eq:linear-representations-distinct-degrees>
  суть степени всех попарно неэквивалентных частей алгебры $A$. По
  теореме~@th:linear-representations-semisimple-modules каждая неприводимая
  часть $A$ эквивалентна некоторой неприводимой части левого регулярного
  представления алгебры $A$. Следовательно, в алгебре $A$ имеется по меньшей
  мере $s$ операторно неизоморфных операторно простых левых идеалов. С другой
  стороны, если $L$ — любой операторно простой левый идеал алгебры
  $ A = [G]_Delta subset Hom(V, V), $
  то среди допустимых подгрупп группы
  $ V(Omega_1) quad (Omega_1 = Delta union A) $
  есть подгруппа, операторно изоморфная $L$. Действительно, так как $L != (0)$,
  то в $V$ есть такой вектор $v$, что
  $ V_1 = L(v) != (0); $
  $V_1$ и есть искомая допустимая подгруппа. Таким образом, в $A$ имеется точно
  $s$ операторно неизоморфных операторно простых левых идеалов, размерности
  которых равны числам @eq:linear-representations-distinct-degrees. Отсюда и из
  теоремы~@th:operator-groups-wedderburn вытекает требуемое.
]

Очевидно, что в подходящем базисе пространства $V$ матрицы $g$ группы $G$ из
теоремы~@th:linear-representations-envelope-structure одновременно принимают
следующий вид:
$ g = diag[g_1, dots, g_1, dots, g_j, dots, g_j, dots, g_s, dots, g_s], $
где $gamma_j: g arrow.r.bar g_j$ — неприводимое представление группы $G$ степени
$n_j$, $n = n_1 k_1 + dots + n_s k_s$, $k_j$ — число повторений $g_j$. При
$i != j$ представления $gamma_i$ и $gamma_j$ не эквивалентны. Пусть
$ G_j = Im gamma_j, quad A_j = [G_j]_Delta, quad j = 1, dots, s. $
Тогда теорему~@th:linear-representations-envelope-structure можно сформулировать
так:

#source(146, printed: 143)
#theorem(part: "а", continuation: true)[
  Алгебра $A = [G]_Delta$ состоит из всех матриц вида
  $ diag[a_1, dots, a_1, dots, a_s, dots, a_s], $
  где $a_1, dots, a_s$ независимо друг от друга пробегают, соответственно,
  алгебры $A_1, dots, A_s$. Следовательно,
  $A: Delta = A_1: Delta + dots + A_s: Delta$.
] <th:linear-representations-envelope-blocks>

Как хорошо известно, тело конечной размерности над алгебраически замкнутым полем
$P$ совпадает с $P$. Следовательно, в
теореме~@th:linear-representations-envelope-structure для алгебраически
замкнутого поля $Delta$
$ T^i: Delta = 1, quad n_i = r_i. $
Если $G$ неприводима, то при алгебраически замкнутом $Delta$ имеем
$ A = [G]_Delta = Delta_n, quad A: Delta = n^2. $

Пусть $Delta$ — произвольное поле, а $Sigma$ — надполе поля $Delta$. Тогда,
очевидно, любая подгруппа группы $GL(n, Delta)$ является подгруппой группы
$GL(n, Sigma)$. Подгруппа $G$ группы $GL(n, Delta)$ называется _абсолютно
неприводимой_, если при любом расширении $Sigma$ поля $Delta$ $G$ является
неприводимой подгруппой группы $GL(n, Sigma)$.
#idx("Группа", "линейная", "абсолютно неприводимая")
#idx("Линейная Δ-оболочка множества эндоморфизмов")

#corollary[
  Подгруппа $G$ группы $GL(n, Delta)$ тогда и только тогда абсолютно
  неприводима, когда ее линейная $Delta$-оболочка совпадает с $Delta_n$.
] <cor:linear-representations-absolute-envelope>

#proof[
  Если $Sigma$ — надполе поля $Delta$, то
  $ [G]_Delta: Delta = [G]_Sigma: Sigma, $
  ибо система линейно независимых над $Delta$ матриц из $Delta_n$ остается
  линейно независимой и над $Sigma$. По известной теореме из теории полей поле
  $Delta$ является подполем некоторого алгебраически замкнутого поля $P$. Если
  теперь $G$ абсолютно неприводима, то
  $ n^2 = [G]_P: P = [G]_Delta: Delta. $
  Следовательно,
  $ [G]_Delta = Delta_n, $ <eq:linear-representations-full-envelope>
  т.~е. из абсолютной неприводимости группы $G$ вытекает равенство
  @eq:linear-representations-full-envelope. Обратное утверждение очевидно.
]

#source(147, printed: 144)
Доказанное следствие можно сформулировать еще так:

#corollary[
  Подгруппа $G$ группы $GL(n, Delta)$ тогда и только тогда абсолютно
  неприводима, когда в $G$ существует $n^2$ линейно независимых матриц над
  $Delta$.
] <cor:linear-representations-independent-matrices>

Приведем еще некоторые свойства неприводимых групп и алгебр.

#lemma[
  Пусть $G$ — неприводимая подгруппа группы $GL(l, Sigma)$, где $Sigma$ — такое
  расширение поля $Delta$, что $Sigma: Delta = m$, $Sigma subset
  Delta_m$. Положив $n = m l$ и заменив в матрицах группы $G$ элементы $sigma$
  поля $Sigma$ матрицами из $Delta_m$, группу $G$ будем трактовать как подгруппу
  группы $GL(n, Delta)$. Если теперь
  $ [G]_Delta supset Sigma E_l, $ <eq:linear-representations-extension-scalars>
  то $G$ — неприводимая подгруппа группы $GL(n, Delta)$.
] <lem:linear-representations-extension-irreducibility>

#proof[
  $n$-мерное пространство $Delta^n$ над $Delta$, где действует группа $G$, можно
  рассматривать как $l$-мерное пространство $Sigma^l$ над $Sigma$. Пусть
  $L != (0)$ — инвариантное относительно $[G]_Delta$ подпространство
  пространства $Delta^n$. В силу @eq:linear-representations-extension-scalars
  $L$ является подпространством пространства $Sigma^l$. По условию $G$ —
  неприводимая подгруппа $GL(l, Sigma)$. Следовательно,
  $ L = Sigma^l = Delta^n, $
  т.~е. $G$ — неприводимая подгруппа группы $GL(n, Delta)$.
]

#lemma(part: "а", continuation: true)[
  Пусть тело $T$ содержится в $Delta_m$, где $Delta$ — поле, центр тела $T$
  содержит $Delta E_m$, $T: Delta = m$,
  $ B = T_r. $ <eq:linear-representations-division-matrix-algebra>
  Положим $n = m r$ и будем трактовать $B$ как подалгебру алгебры $Delta_n$.
  Тогда $B$ — неприводимая подалгебра алгебры $Delta_n$.
] <lem:linear-representations-division-algebra-irreducibility>

#proof[
  Из @eq:linear-representations-division-matrix-algebra следует, согласно
  теореме~@th:operator-groups-wedderburn, что $B$ — простая алгебра над $Delta$
  и размерность операторно простого левого идеала над $Delta$ равна $r m = n$.
  Следовательно, по теореме~@th:linear-representations-semisimple-modules,
  степень неприводимого представления алгебры $B$ матрицами над полем $Delta$
  равна $n$. Но $B subset Delta_n$. Следовательно, тривиальное представление
  $D: B arrow B$, $x mapsto x$, степени $n$ неприводимо. Таким образом, $B$ —
  неприводимая подалгебра алгебры $Delta_n$.
]

#source(148, printed: 145)
Ниже нам понадобится еще правое регулярное представление алгебры $A$ над полем
$Delta$ с единицей $e$.

Пусть $W$ — пространство алгебры $A$. _Правым регулярным представлением_ $A$
называется отображение
#idx("Представление", "правое регулярное алгебры")
$ rho_1: A arrow Hom(W, W), $
$ rho_(1)(a) = tau_a, quad tau_a: A arrow A, quad tau_(a)(x) = x a. $
Как легко проверить,
$ rho_(1)(a + b) = tau_(a+b) = tau_a + tau_b, $
$ rho_(1)(a b) = tau_(a b) = tau_b tau_a, $
$ rho_(1)(a lambda) = tau_(a lambda) = tau_a lambda, quad lambda in Delta, $
$ Ker rho_1 = (0). $
Таким образом, $rho_1$ — инверсный инъективный гомоморфизм алгебры $A$ в алгебру
$Hom(W, W)$. В силу теоремы~@th:mappings-regular-centralizers, $Im rho_1$
является централизатором $Im rho$ в $Hom(W, W)$, а $Im rho$ — централизатором
$Im rho_1$ в $Hom(W, W)$. Отсюда вытекает, что
$
  Im rho inter Im rho_1 = Z(Im rho) = Z(Im rho_1),
$ <eq:linear-representations-regular-centers>
где $Z(Im rho)$, $Z(Im rho_1)$ — центры $Im rho$ и $Im rho_1$.

#theorem[
  Пусть $A$ — неприводимая подалгебра с единицей $E_n$ алгебры $Delta_n$, где
  $Delta$ — поле. Тогда в $GL(n, Delta)$ найдется такая матрица $g$, что
  $A = g T_r g^(-1)$, где $T$ — тело, причем
  $Delta_m supset T supset Delta E_m$, $T: Delta E_m = m$, $n = m r$. Далее,
  централизатор $A$ в $Delta_n$ совпадает с $g T' E_r g^(-1)$, где $T'$ — тело,
  инверсно изоморфное телу $T$, центр тела $T'$ совпадает с центром тела $T$ и
  равен $T' inter T$.
] <th:linear-representations-irreducible-algebra-centralizer>

#proof[
  По теореме~@th:linear-representations-faithful-semisimplicity $A$ — простая
  подалгебра алгебры $Delta_n$, следовательно, по
  теореме~@th:operator-groups-wedderburn, $A$ изоморфна алгебре $Phi_r$, где
  $Phi$ — тело конечной размерности $m$ над полем $Delta$. Введем левое и правое
  регулярные представления $rho$ и $rho_1$ тела $Phi$:
  $ rho: Phi arrow Delta_m, quad rho_1: Phi arrow Delta_m. $
  Положим
  $ T = Im rho, quad T' = Im rho_1. $
  Тогда тела $T$ и $T'$ инверсно изоморфны, центр тела $T'$ совпадает с центром
  тела $T$ и равен $T inter T'$ (см.
  @eq:linear-representations-regular-centers).

  #source(149, printed: 146)
  Заменив в матрицах алгебры $Phi_r$ элементы $phi$ тела $Phi$ элементами
  $rho(phi) in T$, получим алгебру $T_r$, изоморфную $A$. Очевидно, что $T_r$ —
  подалгебра алгебры $Delta_(m r)$. Согласно
  лемме~@lem:linear-representations-division-algebra-irreducibility, $T_r$ —
  неприводимая подалгебра алгебры $Delta_(m r)$. Так как простая алгебра $A$
  обладает единственным с точностью до эквивалентности неприводимым
  представлением, то $m r = n$,
  $ A = g T_r g^(-1), $
  где $g in GL(n, Delta)$. Первая часть доказана. Так как $T'$ — централизатор
  $T$ в $Delta_m$, то $T' E_r$ — централизатор $T_r$ в $Delta_n$, а
  $g T' E_r g^(-1)$ — централизатор $A$ в $Delta_n$.
]

#theorem[
  Пусть $G$ — неприводимая подгруппа группы $GL(n, Delta)$, $Z'$ — центр группы
  $G$. Тогда $[Z']_Delta = Sigma$ — расширение поля $Delta$, степень
  $Sigma: Delta$ делит число $n$.
] <th:linear-representations-center-field>

#proof[
  Пусть $V$ — линейное пространство над $Delta$, где действует $G$. Так как $G$
  неприводима, то аддитивная операторная группа $V(Omega)$ с областью операторов
  $Omega = G union Delta$ операторно проста. Элементы $sigma in Sigma$ являются
  эндоморфизмами операторной группы $V(Omega)$. В силу
  следствия~@cor:operator-groups-schur-division $Sigma$ содержится в некотором
  теле $T supset Delta$. Следовательно, $Sigma$ — коммутативная алгебра без
  делителей нуля конечной размерности над $Delta$. Отсюда вытекает, что $Sigma$
  — поле. Покажем, что степень $m = Sigma: Delta$ делит число $n$. Очевидно, $V$
  можно рассматривать как линейное пространство над $Sigma$. Если
  $k = V: Sigma$, то $m k = n$.
]

В связи с доказательством теоремы~@th:linear-representations-center-field
заметим, что для любых $sigma in Sigma$, $x in V$, $g in G$
$g(sigma(x)) = sigma g(x)$. Таким образом, $G$ можно рассматривать как подгруппу
группы $GL(k, Sigma)$.

=== $theta$-подгруппы <ss:linear-representations-theta-subgroups>
Пусть $theta$ — некоторое абстрактное групповое свойство, подчиненное следующему
условию: если подгруппа $Gamma$ группы $G$ обладает свойством $theta$, а $C$ —
абелева подгруппа из $G$, лежащая в централизаторе группы $Gamma$ в $G$, то
$Gamma C$ тоже обладает свойством $theta$. В качестве свойства $theta$ можно
взять, например, разрешимость, коммутативность, локальную нильпотентность,
нильпотентность заданного класса. Подгруппу $Gamma$ группы $G$, обладающую
свойством $theta$, назовем $theta$-подгруппой.

#theorem[
  Пусть $Delta$ — произвольное поле, а $G$ — максимальная неприводимая
  $theta$-подгруппа группы
  #source(150, printed: 147)
  $GL(n, Delta)$. Тогда существует такое расширение $Sigma$ степени $m$ поля
  $Delta$, что $m$ делит число $n$, $G$ — абсолютно неприводимая максимальная
  $theta$-подгруппа группы $GL(r, Sigma)$, $r = n m^(-1)$, а центр группы $G$
  совпадает с $Sigma^* E_r$.
] <th:linear-representations-maximal-theta-subgroup>

#proof[
  В силу теоремы~@th:linear-representations-irreducible-algebra-centralizer
  можно считать, что
  $ [G]_Delta = T_r, $
  где $T$ — тело, $(T: Delta) r = n$, а централизатор $T_r$ в $Delta_n$
  совпадает с $T' E_r$, где $T'$ — тело, инверсно изоморфное телу $T$, причем
  $T' = T$ тогда и только тогда, когда $T$ коммутативно. Покажем, что $T$
  коммутативно. Пусть $T$ и, значит, $T'$ некоммутативны. Если $a$ —
  нецентральный элемент из $T'$, то
  $ a in.not T, quad a E_r in.not G subset T_r. $
  С другой стороны, по определению $theta$-группы, $(a) E_r G$ есть
  $theta$-группа,
  $ (a) E_r G != G. $
  Последнее противоречит максимальности $G$ среди $theta$-подгрупп группы
  $GL(n, Delta)$. Следовательно, $T = Sigma$, где $Sigma$ — поле. В силу
  максимальности $G$
  $ Sigma^* E_r subset G. $
  Итак,
  $ [G]_Delta = Sigma_r, $
  $Sigma^* E_r$ — центр $G$. В силу
  следствия~@cor:linear-representations-absolute-envelope $G$ — абсолютно
  неприводимая подгруппа группы $GL(r, Sigma)$. Очевидно, что
  $ m = Sigma: Delta = n r^(-1). $
]
