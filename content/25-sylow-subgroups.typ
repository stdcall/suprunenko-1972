#import "main-defs.typ": *
#import "statements.typ": *

== Подгруппы Силова полной линейной группы <sec:sylow-subgroups>

#heading(level: 3)[
  Общие замечания. $p$-подгруппы Силова группы $GL(n, Delta)$ при $p=char Delta$
] <ss:sylow-characteristic-subgroups>

Пусть $Delta$ — произвольное поле, $Pi$ — непустое множество простых чисел, а
$G$ — какая-либо $Pi$-подгруппа Силова группы $GL(n, Delta)$. В частности,
#source(276, printed: 273)
когда $Pi$ — множество всех простых чисел, тогда, очевидно, $G$ — максимальная
периодическая подгруппа группы $GL(n, Delta)$. В подходящем базисе пространства
$Delta^n$ матрицы $g$ группы $G$ имеют вид
$
  g=mat(
    delim: "[", a_1 (g), a_(1 2)(g), dots, a_(1 k)(g);
    0, a_2 (g), dots, a_(2 k)(g);
    dots, dots, dots, dots; 0, 0, dots, a_k (g)
  ),
$
<eq:sylow-block-triangular>
где
$
  gamma_j:G arrow GL(n_j, Delta), quad g arrow.r.bar a_j (g), quad
  j=1,dots,k,
$
— неприводимые части группы $G$. Ясно, что $Im(gamma_j)$ суть $Pi$-группы. Если
$char Delta=0$ или $char Delta=p>0$, но $p in.not Pi$, то группа $G$ вполне
приводима (теорема~@th:finite-groups-periodic-complete-reducibility), и можно
считать, что $a_(i j)(g)=0$ при $i≠j$.

Введем еще представление $gamma$, положив
$ gamma:G arrow GL(n, Delta), quad g arrow.r.bar diag[a_1 (g),dots,a_k (g)]. $
<eq:sylow-diagonal-representation>
Если $char Delta in.not Pi$, то $gamma$ — точное представление, $Im(gamma_j)$
есть $Pi$-подгруппа Силова группы $GL(n_j, Delta)$, а $G$ — прямое произведение
групп $Im(gamma_1),dots,Im(gamma_k)$.

#lemma[
  Пусть $char Delta in Pi$. Тогда
  $ G=F N, quad F=Im gamma, quad N=Ker gamma, quad F inter N=(E_n), $
  подгруппа $F$ — прямое произведение групп $Im(gamma_1),dots,Im(gamma_k)$,
  группа $Im(gamma_j)$ есть $Pi$-подгруппа Силова группы $GL(n_j, Delta)$, а
  нормальный делитель $N$ есть множество всех матриц $c$ вида
  $
    c=mat(
      delim: "[", E_(n_1), x_(1 2), dots, x_(1 k);
      0, E_(n_2), dots, x_(2 k);
      dots, dots, dots, dots; 0, 0, dots, E_(n_k)
    ),
  $
  <eq:sylow-unipotent-radical>
  $x_(alpha beta)$ — произвольная $n_alpha times n_beta$-матрица над $Delta$.
] <lem:sylow-block-decomposition>

#proof[
  Из @eq:sylow-block-triangular, @eq:sylow-diagonal-representation и
  @eq:sylow-unipotent-radical вытекает равенство
  $ g=gamma(g)c, quad gamma(g) in F, quad c in N. $
  #source(277, printed: 274)
  Следовательно, $g in F N$. С другой стороны, $F N$ есть $Pi$-группа. Отсюда
  $G=F N$.
]

С самого начала выделим простой частный случай $Pi$-подгрупп Силова группы
$GL(n, Delta)$, когда $Pi={p}$, где $p=char Delta$.

#theorem[
  Пусть простое число $p$ совпадает с $char Delta$. Тогда $p$-подгруппы Силова
  группы $GL(n, Delta)$ попарно сопряжены в ней. Каждая $p$-подгруппа Силова
  группы $GL(n, Delta)$ сопряжена в $GL(n, Delta)$ с группой всех специальных
  треугольных матриц.
] <th:sylow-characteristic-conjugacy>

#proof[
  Множество всех унипотентных элементов группы $GL(n, Delta)$ совпадает с
  множеством всех ее $p$-элементов. Действительно, пусть $a in GL(n, Delta)$ и
  $a^(p^alpha)=1$. Тогда
  $ a^(p^alpha)-1=(a-1)^(p^alpha)=0. $
  Следовательно, $a$ — унипотентный элемент. Пусть теперь $u$ — унипотентный
  элемент группы $GL(n, Delta)$. Тогда $(u-1)^n=0$. Если число $nu$ таково, что
  $ p^(nu-1)<n≤p^nu, $ <eq:sylow-characteristic-exponent>
  то
  $ u^(p^nu)=1, $
  т. е. $u$ есть $p$-элемент. Отсюда вытекает, что класс всех $p$-подгрупп
  Силова группы $GL(n, Delta)$ и класс всех ее максимальных унипотентных
  подгрупп совпадают. Но максимальная унипотентная подгруппа группы
  $GL(n, Delta)$ сопряжена в $GL(n, Delta)$ с группой всех специальных
  треугольных матриц. Отсюда и следует теорема.
]

Заметим, что _$p^nu$, где $nu$ определяется неравенствами_
@eq:sylow-characteristic-exponent, _есть наибольшее число среди порядков
$p$-элементов группы $GL(n, Delta)$, когда $p=char Delta$._

Отметим некоторые свойства неприводимых и вполне приводимых $Pi$-подгрупп Силова
группы $GL(n, Delta)$.

#lemma[
  Пусть $G$ — неприводимая $Pi$-подгруппа Силова группы $GL(n, Delta)$. Тогда
  $G$ — либо примитивна, либо представима в виде сплетения $frak(G) ≀ Gamma$,
  где $frak(G)$ — примитивная $Pi$-подгруппа Силова в $GL(m, Delta)$, а $Gamma$
  — транзитивная $Pi$-подгруппа Силова симметрической группы $S_k$, $m k=n$.
] <lem:sylow-imprimitive-wreath-decomposition>

Лемма является частным случаем
теоремы~@th:linear-imprimitivity-maximal-wreath-decomposition.

#source(278, printed: 275)
Заметим, что утверждение, обратное
лемме~@lem:sylow-imprimitive-wreath-decomposition, не верно, т. е. сплетение
примитивной $Pi$-подгруппы Силова группы $GL(m, Delta)$ и транзитивной
$Pi$-подгруппы группы $S_k$ не обязательно является $Pi$-подгруппой Силова в
$GL(m k, Delta)$. Например, пусть
$ Pi={2}, quad Delta=GF(q), quad q=4t+3, quad frak(G)={±1} subset Delta^*. $
Тогда сплетение $frak(G) ≀ S_2$ — подгруппа группы $GL(2, Delta)$;
$card(frak(G) ≀ S_2)=8$. Но
$ 16 divides card GL(2, Delta)=(q^2-1)(q^2-q). $
Следовательно, $frak(G) ≀ S_2$ не есть $2$-подгруппа Силова группы
$GL(2, Delta)$.

Из леммы~@lem:sylow-imprimitive-wreath-decomposition и общих замечаний,
сделанных в начале параграфа, вытекает, что _в случае, когда
$char Delta in.not Pi$, $Pi$-подгруппа Силова группы $GL(n, Delta)$ сопряжена в
$GL(n, Delta)$ с группой $G$ матриц $g$ вида_
$ g=diag[g_1,dots,g_t], $ <eq:sylow-completely-reducible-blocks>
_где $g_1,dots,g_t$ независимо друг от друга пробегают, соответственно, группы
$G_1,dots,G_t$, $G_j=frak(G)_j ≀ Gamma_j$, $frak(G)_j$ — примитивная
$Pi$-подгруппа Силова в $GL(m_j, Delta)$, $Gamma_j$ — транзитивная
$Pi$-подгруппа Силова в $S_(k_j)$, $j=1,dots,t$, $sum_(j=1)^t m_j k_j=n$._

Группу $G$ матриц $g$ вида @eq:sylow-completely-reducible-blocks будем иногда
записывать еще так:
$ G=diag[frak(G)_1 ≀ Gamma_1,dots,frak(G)_t ≀ Gamma_t]. $
<eq:sylow-diagonal-wreath-groups>

#lemma[
  Пусть группа $G$ вида @eq:sylow-diagonal-wreath-groups является
  $Pi$-подгруппой Силова в $GL(n, Delta)$. Тогда справедливы два утверждения.

  (i) Если $Pi$ — множество всех простых чисел, то никакие две группы
  $frak(G)_mu$ и $frak(G)_nu$, $mu≠nu$, не сопряжены.

  (ii) Если $Pi={p}$, то любая группа $frak(G)_j ≀ Gamma_j$, $1≤j≤t$,
  повторяется на диагонали @eq:sylow-diagonal-wreath-groups меньше чем $p$ раз.
] <lem:sylow-wreath-block-multiplicities>

#proof[
  (i) Пусть $Pi$ — множество всех простых чисел. Тогда $G$ — максимальная
  периодическая подгруппа группы $GL(n, Delta)$. Если $frak(G)_1=frak(G)_2$, то
  группа
  $ diag[frak(G)_1 ≀ S_(k_1),frak(G)_2 ≀ S_(k_2)] $
  #source(279, printed: 276)
  — истинная подгруппа периодической группы $frak(G)_1 ≀ S_(k_1+k_2)$. Отсюда
  следует (i).

  (ii) Пусть $Pi={p}$. Тогда $k_j=p^(alpha_j)$. Если
  $ frak(G)_1 ≀ Gamma_1=dots=frak(G)_p ≀ Gamma_p, $
  то группа
  $ diag[frak(G)_1 ≀ Gamma_1,dots,frak(G)_p ≀ Gamma_p] $
  является истинной подгруппой в $frak(G)_1 ≀ Gamma$, где $Gamma$ есть
  $p$-подгруппа Силова группы $S_(p^(alpha_1+1))$.
]

#heading(level: 3)[
  $p$-подгруппы Силова группы $GL(n, Delta)$ при $p≠char Delta$ для случая
  алгебраически замкнутого поля $Delta$
] <ss:sylow-algebraically-closed-field>

#lemma[
  Пусть $Delta$ — алгебраически замкнутое поле, $p$ — простое число, отличное от
  $char Delta$, а $n>1$. Тогда в группе $GL(n, Delta)$ нет примитивных
  $p$-подгрупп.
] <lem:sylow-no-primitive-p-subgroups>

#proof[
  Пусть $Phi$ — примитивная $p$-подгруппа группы $GL(n, Delta)$. По
  теореме~@th:finite-groups-first-schur группа $Phi$ локально конечна. Так как
  конечная $p$-группа нильпотентна, то $Phi$ локально нильпотентна и,
  следовательно, согласно теореме~@th:zassenhaus-locally-solvable-linear,
  разрешима. По теореме~@th:primitive-solvable-uniform-abelian-index группа
  $Phi$ имеет абелев нормальный делитель $H$ конечного индекса $k$. В силу
  примитивности группы $Phi$ и теоремы~@th:clifford-second
  $H subset Delta^* E_n$. Можно считать, что $H=Delta^* E_n inter Phi$.
  Очевидно, группа $G=Phi Delta^*$ также примитивна;
  $
    G slash Delta^* E_n=Phi Delta^* slash Delta^* E_n
    ≃ Phi slash (Delta^* E_n inter Phi)=Phi slash H.
  $
  Следовательно,
  $ G:Delta^* E_n=k. $
  Рассмотрим отображение $det:G arrow Delta^*$;
  $ Ker(det)=G inter SL(n, Delta)=G_0. $
  Пусть $g in G$, $det g=lambda in Delta^*$. Так как поле $Delta$ алгебраически
  замкнуто, то в группе $Delta^*$ есть такой элемент $rho$, что $rho^n=lambda$.
  Очевидно,
  $ rho^(-1)g in G_0, quad g=rho g_0, quad g_0 in G_0; $
  $
    G=G_0 Delta^*, quad G slash Delta^* E_n
    ≃ G_0 slash (Delta^* E_n inter G_0).
  $
  Следовательно, $G_0$ — конечная группа. Так как группа $Phi$ локально
  нильпотентна, то $G_0$ нильпотентна. Следовательно, группа $G$ нильпотентна.
  Пусть $Z_1$ — центр
  #source(280, printed: 277)
  группы $G$, $Z_2 slash Z_1$ — центр в $G slash Z_1$, а $c in Z_2 without Z_1$.
  Тогда $(c)Z_1$ — абелев нормальный делитель в $G$, причем
  $(c)Z_1 subset.not Delta^* E_n$. Так как группа $G$ примитивна, то последнее
  противоречит теореме Клиффорда.
]

Из леммы~@lem:sylow-no-primitive-p-subgroups следует

#lemma[
  Пусть $Delta$ — алгебраически замкнутое поле, а $p$ — простое число, отличное
  от $char Delta$. Тогда любая $p$-подгруппа группы $GL(n, Delta)$ мономиальна.
] <lem:sylow-p-subgroups-monomial>

Из лемм~@lem:sylow-imprimitive-wreath-decomposition и
@lem:sylow-no-primitive-p-subgroups вытекает

#lemma[
  Пусть $Delta$ и $p$ удовлетворяют условиям
  леммы~@lem:sylow-no-primitive-p-subgroups и в группе $GL(m, Delta)$ есть
  неприводимые $p$-подгруппы. Тогда $m=p^alpha$, неприводимые $p$-подгруппы
  Силова группы $GL(p^alpha, Delta)$ сопряжены в ней с группой
  $ G_(p^alpha)=P ≀ N_(p^alpha), $
  где $P$ есть $p$-подгруппа Силова группы $Delta^*$, а $N_(p^alpha)$ есть
  $p$-подгруппа Силова симметрической группы $S_(p^alpha)$.
] <lem:sylow-linear-conjugacy>

#theorem[
  Пусть $Delta$ — алгебраически замкнутое поле, а $p$ — простое число, отличное
  от $char Delta$. Тогда $p$-подгруппы Силова группы $GL(n, Delta)$ попарно
  сопряжены в ней. Пусть, далее,
  $ n=a_0+a_1 p+dots+a_mu p^mu, $
  $ 0≤a_nu<p, quad nu=0,dots,mu, quad a_mu≠0. $
  Тогда всякая $p$-подгруппа Силова группы $GL(n, Delta)$ сопряжена в
  $GL(n, Delta)$ с группой
  $ diag[dots,G_(p^nu),dots], $ <eq:sylow-algebraically-closed-decomposition>
  где $G_(p^nu)=P ≀ N_(p^nu)$, $P$ есть $p$-подгруппа Силова группы $Delta^*$,
  $N_(p^nu)$ есть $p$-подгруппа Силова симметрической группы $S_(p^nu)$, причем
  группа $G_(p^nu)$ повторяется в @eq:sylow-algebraically-closed-decomposition
  $a_nu$ раз.
] <th:sylow-algebraically-closed-conjugacy>

#proof[
  Из полной приводимости $p$-подгруппы Силова в $GL(n, Delta)$ и из
  леммы~@lem:sylow-linear-conjugacy вытекает, что $p$-подгруппа Силова группы
  $GL(n, Delta)$ сопряжена в $GL(n, Delta)$ с группой вида
  @eq:sylow-algebraically-closed-decomposition, надо лишь показать, что группа
  $G_(p^nu)$ входит в @eq:sylow-algebraically-closed-decomposition $a_nu$ раз.
  Пусть она фигурирует в @eq:sylow-algebraically-closed-decomposition $b_nu$
  раз. Тогда
  $ n=b_0+b_1 p+dots+b_lambda p^lambda. $
  #source(281, printed: 278)
  Теорема будет доказана, если установить, что $b_nu<p$ для
  $nu=0,1,dots,lambda$. Пусть, напротив, для некоторого $nu$ $b_nu≥p$. Тогда
  группа $G$ содержит прямой множитель
  $ U=diag[G_(p^nu),dots,G_(p^nu)], $
  где $G_(p^nu)$ повторяется $p$ раз. Очевидно, что
  $ N_(p^(nu+1))=N_(p^nu) ≀ N_p. $
  Отсюда легко заключить, что $U$ есть истинная подгруппа группы
  $ G_(p^(nu+1))=P ≀ N_(p^(nu+1)). $
  Следовательно, группа, задаваемая формулой
  @eq:sylow-algebraically-closed-decomposition, не есть $p$-подгруппа Силова в
  $GL(n, Delta)$. Отсюда $b_nu=a_nu$.
]

Очевидно, что _для $p$ и $Delta$, удовлетворяющих условиям теоремы,
$p$-подгруппа Силова $P$ группы $Delta^*$ есть группа типа $p^infinity$._ Отсюда
и из теоремы~@th:sylow-algebraically-closed-conjugacy вытекает, что
_$p$-подгруппа Силова группы $GL(n, Delta)$ с точностью до изоморфизма задается
только двумя числами $n$ и $p$, т. е. если $Delta_1$ — другое алгебраически
замкнутое поле и $char Delta_1≠p$, то $p$-подгруппы Силова групп
$GL(n, Delta_1)$ и $GL(n, Delta)$ изоморфны._

#heading(level: 3)[
  $p$-подгруппы Силова группы $GL(n, Delta)$ при произвольном поле $Delta$
] <ss:sylow-arbitrary-field>

Такие группы изучены Вольвачевым [@bib:Volvachev1963]. Здесь мы приведем
результаты Р.~Т.~Вольвачева без доказательств.

#theorem[
  $p$-подгруппы Силова группы $GL(n, Delta)$, где $Delta$ — произвольное поле,
  почти всегда попарно сопряжены в $GL(n, Delta)$. Исключение составляет случай,
  когда одновременно $p=2$, поле $Delta$ подчинено трем следующим условиям: 1) в
  $Delta^*$ нет элемента $4$-го порядка, 2) $-1$ есть сумма двух квадратов в
  $Delta$, 3) всякий $2$-элемент $alpha+beta i$ из $Delta(i)$, где
  $alpha,beta in Delta$, $i^2=-1$, удовлетворяет соотношению
  $(alpha+beta i)(alpha-beta i)=1$. В этом исключительном случае множество всех
  $2$-подгрупп Силова группы $GL(n, Delta)$ разбивается на $floor(n/2)+1$
  классов сопряженных подгрупп.
] <th:sylow-arbitrary-field-conjugacy>

Строение $p$-подгрупп Силова группы $GL(n, Delta)$ зависит от определенных
свойств пары $(Delta,p)$. Пару $(Delta,2)$, где $Delta$ удовлетворяет условиям
1), 2), 3), назовем _исключительной_. Примером исключительной пары является
#source(282, printed: 279)
пара $(Delta,2)$ при $Delta=QQ(sqrt(-5))$, где $QQ$ — поле рациональных чисел.

Обозначим символом $P_p$ $p$-подгруппу Силова группы $Delta^*$. Множество всех
пар $(Delta,p)$, где $Delta$ — произвольное поле, а $p$ — простое число,
отличное от $char Delta$, разобьем следующим образом на классы
$frak(M)_1,dots,frak(M)_5$:

+ Если $P_p$ — группа типа $p^infinity$, то положим $(Delta,p) in frak(M)_1$.
+ Если порядок группы $P_p$ равен $p^t>2$, то положим $(Delta,p) in frak(M)_2$.
+ Если $p=2$, $P_2$ — группа порядка $2$, но $(Delta,2)$ не является
  исключительной парой, то положим $(Delta,2) in frak(M)_3$.
+ Если $(Delta,2)$ — исключительная пара, то положим $(Delta,2) in frak(M)_4$.
+ Если $p>2$, $P_p=(1)$, то положим $(Delta,p) in frak(M)_5$.

Пусть $(Delta,p)$ принадлежит либо $frak(M)_1$, либо $frak(M)_2$, а
$n=a_0+a_1 p+dots+a_mu p^mu$, $a_mu≠0$, $0≤a_nu<p$, $nu=0,dots,mu$. Тогда любая
$p$-подгруппа Силова группы $GL(n, Delta)$ сопряжена в $GL(n, Delta)$ с группой
$ G=diag[dots,G_(p^nu),dots], $
где прямой множитель $G_(p^nu)=P_p ≀ N_(p^nu)$ повторяется $a_nu$ раз. Различие
между первым случаем и вторым состоит в том, что при $(Delta,p) in frak(M)_1$
$p$-подгруппа Силова в $GL(n, Delta)$ бесконечна, а при $(Delta,p) in frak(M)_2$
— конечна.

Пусть $(Delta,2) in frak(M)_3$, а $n=a_0+a_1 2+dots+a_mu 2^mu$, $a_mu=1$,
$a_nu=0,1$, $nu=1,dots,mu$. Тогда любая $2$-подгруппа Силова группы
$GL(n, Delta)$ сопряжена в $GL(n, Delta)$ с группой
$ G=diag[dots,G_(2^nu),dots], $
где $G_(2^0)={±1}$, $G_(2^nu)=frak(G) ≀ N_(2^(nu-1))$ при $nu>0$; группа
$frak(G)$ является $2$-подгруппой Силова группы $GL(2, Delta)$, причем прямой
множитель $G_(2^nu)$ повторяется $a_nu$ раз.

Пусть $(Delta,2) in frak(M)_4$. Тогда любая $2$-подгруппа Силова группы
$GL(2, Delta)$ сопряжена в $GL(2, Delta)$ с одной из двух не сопряженных между
собой подгрупп $frak(G)_1$ и $frak(G)_2$. Представим теперь $floor(n/2)$ в виде
$ floor(n/2)=m+l, $ <eq:sylow-exceptional-dimension-split>
#source(283, printed: 280)
где $m$ и $l$ — целые неотрицательные числа. Очевидно, $n=a_0+2(m+l)$,
$a_0=0,1$. Запишем $m$ и $l$ в двоичной системе счисления
$
  m=b_0+b_1 2+dots+b_lambda 2^lambda, quad
  l=c_0+c_1 2+dots+c_mu 2^mu.
$
Каждому представлению числа $floor(n/2)$ в виде
@eq:sylow-exceptional-dimension-split поставим в соответствие группу
$ G_(m,l)=diag[dots,G_(2^(alpha+1))^1,dots,G_(2^(beta+1))^2,dots], $
<eq:sylow-exceptional-diagonal-groups>
где прямые множители $G_(2^(alpha+1))^1=frak(G)_1 ≀ N_(2^alpha)$ и
$G_(2^(beta+1))^2=frak(G)_2 ≀ N_(2^beta)$ повторяются, соответственно, $b_alpha$
и $c_beta$ раз, а при $a_0=1$ группа $G_(m,l)$ содержит еще прямой множитель
${±1}$. Тогда любая из $floor(n/2)+1$ групп $G_(m,l)$ вида
@eq:sylow-exceptional-diagonal-groups является $2$-подгруппой Силова в
$GL(n, Delta)$ и каждая $2$-подгруппа Силова группы $GL(n, Delta)$ сопряжена в
$GL(n, Delta)$ с одной и только одной группой вида $G_(m,l)$.

Пусть, наконец, $(Delta,p) in frak(M)_5$, а $Sigma=Delta(epsilon)$, где
$epsilon$ — первообразный корень степени $p$ из $1$. Положим $m=Sigma:Delta$ и
запишем число $n$ в виде
$ n=c+m n_0, quad 0≤c<m. $
В свою очередь, число $n_0$ запишем в виде
$ n_0=b_0+b_1 p+dots+b_mu p^mu, quad b_mu≠0, quad 0≤b_j<p, $
$ j=0,dots,mu. $
Тогда любая $p$-подгруппа Силова группы $GL(n, Delta)$ сопряжена в
$GL(n, Delta)$ с группой
$ G=diag[1,dots,1,dots,G_(m p^alpha),dots], $
где $1$ входит $c$ раз, $G_(m p^alpha)=P'_p ≀ N_(p^alpha)$, $P'_p$ есть
$p$-подгруппа Силова в $Sigma^*$, $Sigma^*$ трактуется как подгруппа в
$GL(m, Delta)$, группа $G_(m p^alpha)$ повторяется $b_alpha$ раз.

#heading(level: 3)[О $p$-подгруппах Силова группы $GL(n, T)$ над телом $T$]
<ss:sylow-division-ring>

Приведем без доказательств один результат из статьи Залесского
[@bib:Zalesskii1967].

#theorem[
  Пусть $T$ — тело, $C$ — его центр, $T:C=p^(2alpha)m^2$, $(m,p)=1$. Пусть,
  кроме того, при $p=2$ в группе $C^*$ есть элемент $4$-го порядка. Тогда
  множество всех $p$-подгрупп Силова группы $GL(n, T)$ разбивается, самое
  #source(284, printed: 281)
  большое, на $alpha+1$ классов сопряженных подгрупп. В частности, если
  $((T:C),p)=1$, то $p$-подгруппы Силова группы $GL(n, T)$ попарно сопряжены в
  ней.
] <th:sylow-division-ring-conjugacy-bound>

#heading(level: 3)[
  $Pi$-подгруппы Силова группы $GL(n, CC)$ над полем $CC$ комплексных чисел
] <ss:sylow-complex-field>

#lemma[
  В группе $GL(n, CC)$ тогда и только тогда есть неприводимые $Pi$-подгруппы,
  когда $Pi(n) subset Pi$.
] <lem:sylow-complex-irreducible-degrees>

#proof[
  Пусть $G$ — неприводимая $Pi$-подгруппа в $GL(n, CC)$. По
  теореме~@th:finite-groups-first-schur группа $G$ локально конечна и,
  следовательно, содержит конечную неприводимую группу $frak(G)$. По
  теореме~@th:complex-periodic-abelian-index-divisibility
  $n divides card frak(G)$, следовательно, $Pi(n) subset Pi(frak(G)) subset Pi$.
  Обратно, пусть $Pi(n) subset Pi$. Рассмотрим группу $G$, порожденную двумя
  матрицами $a$ и $b$:
  $ a=diag[1,epsilon,dots,epsilon^(n-1)], $
  $ b=e_(2 1)+e_(3 2)+dots+e_(n,n-1)+e_(1 n), $
  где $epsilon$ — элемент порядка $n$, принадлежащий группе $CC^*$. Как легко
  проверить, $a b=epsilon b a$, $card G=n^3$, т. е. $G$ есть $Pi$-группа.
  Очевидно, $G$ — неприводимая группа.
]

#lemma[
  Пусть $G$ — примитивная $Pi$-подгруппа Силова группы $GL(n, CC)$. Тогда
  порядок пересечения $G_0=G inter SL(n, CC)$ меньше некоторого числа $mu(n)$,
  зависящего лишь от $n$, а группа $G$ представима в виде
  $ G=G_0 P E_n, $ <eq:sylow-complex-primitive-decomposition>
  где $P$ есть $Pi$-подгруппа Силова группы $CC^*$, а $P E_n$ — единственный
  максимальный абелев нормальный делитель группы $G$.
] <lem:sylow-complex-primitive-finite-kernel>

#proof[
  Очевидно, $G supset P E_n$. С другой стороны, по теореме~@th:clifford-second,
  любой абелев нормальный делитель группы $G$ содержит только скалярные матрицы.
  Следовательно, $P E_n$ — единственный максимальный абелев нормальный делитель
  группы $G$. По теореме~@th:complex-periodic-second-schur
  $ G:P E_n<rho(n). $
  Докажем @eq:sylow-complex-primitive-decomposition. Так как $G$ является
  $Pi$-группой, то для $a in G$ $det a=alpha in P$. Пусть $gamma$ — корень
  уравнения $x^n=alpha$. Тогда $gamma in P$, ибо $Pi(n) subset Pi$. Очевидно,
  что
  $ det(gamma^(-1)a)=1, quad gamma^(-1)a in G_0. $
  #source(285, printed: 282)
  Отсюда следует @eq:sylow-complex-primitive-decomposition. Остается оценить
  $card G_0$. Ясно, что
  $ G_0 inter P E_n=SL(n, CC) inter P E_n. $
  Следовательно,
  $ card(G_0 inter P E_n)=n. $
  Далее,
  $
    G:P E_n<rho(n), quad G slash P E_n=G_0 P E_n slash P E_n
    ≃ G_0 slash (P E_n inter G_0).
  $
  Отсюда вытекает
  $ card G_0<mu(n)=n rho(n). $
]

#lemma[
  Пусть $G$ — неприводимая $Pi$-подгруппа Силова группы $GL(n, CC)$. Тогда либо
  группа $G$ примитивна, либо имеется только одно непродолжаемое разложение
  пространства $CC^n$ на ее системы импримитивности.
] <lem:sylow-complex-unique-imprimitivity>

#proof[
  Пусть пространство $CC^n$ допускает два непродолжаемых разложения
  $ CC^n=Q_1+dots+Q_nu quad "и" CC^n=L_1+dots+L_mu $
  <eq:sylow-complex-imprimitivity-decompositions>
  на системы импримитивности группы $G$. Тогда, согласно
  лемме~@lem:linear-imprimitivity-wreath-embedding, группа $G$ допускает два
  представления вида
  $ G=frak(G) ≀ Gamma quad "и" G=frak(G)_1 ≀ Gamma_1, $
  где $Gamma$ и $Gamma_1$ — транзитивные $Pi$-подгруппы Силова групп $S_nu$ и
  $S_mu$ соответственно, $frak(G)$ — примитивная $Pi$-подгруппа Силова в
  $GL(n nu^(-1), CC)$, а $frak(G)_1$ — примитивная $Pi$-подгруппа Силова в
  $GL(n mu^(-1), CC)$. Из равенства $G=frak(G) ≀ Gamma$ следует, что $G$
  обладает абелевым нормальным делителем $A$, матрицы которого $a$ в базисе,
  отнесенном к первому разложению
  @eq:sylow-complex-imprimitivity-decompositions, имеют вид
  $ a=diag[lambda_1 E_m,dots,lambda_nu E_m], quad m=n nu^(-1), $
  где $lambda_j$ независимо друг от друга пробегают группу $P$;
  $ G:A≤nu!(frak(G):P E_m)^nu<nu!rho(m)^nu. $
  В свою очередь, из второго разложения
  @eq:sylow-complex-imprimitivity-decompositions вытекает, что $G$ имеет другой
  абелев нормальный делитель $B$ конечного индекса. Представим группу $A$ в виде
  $A=A_1 dots A_nu$, где $A_j$ состоит из матриц вида
  $ diag[E_m,dots,E_m,lambda_j E_m,E_m,dots,E_m]. $
  #source(286, printed: 283)
  Так как
  $ A_j B slash B ≃ A_j slash (A_j inter B), $
  то для $D_j=A_j inter B$ $A_j:D_j<infinity$. Следовательно, $D_j≠(E_n)$.
  Произведение $D_1 dots D_nu=D$ является прямым и содержится в группе $B$.
  Отсюда вытекает, что каждое подпространство $Q_j$ инвариантно относительно
  группы $B$. Далее, ограничение $B|Q_j$ является нормальным делителем группы
  $frak(G)$. Так как $frak(G)$ — примитивная группа, а группа $B|Q_j$ абелева,
  то каждая матрица из группы $B|Q_j$ скалярна. С другой стороны, если
  пространство $CC^n$ трактовать как аддитивную операторную группу с областью
  операторов $CC union B$, то одномерные подпространства из $Q_i$ и $Q_j$ при
  $i≠j$ не изоморфны операторно. Следовательно, оба разложения
  @eq:sylow-complex-imprimitivity-decompositions получаются из разложения
  пространства $CC^n$ в прямую сумму операторно простых групп объединением всех
  операторно изоморфных друг другу слагаемых. Согласно
  предложению~@prop:operator-groups-isotypic-components такое разложение
  единственно. Следовательно, $nu=mu$ и при подходящей нумерации $L_j=Q_j$,
  $j=1,dots,nu$.
]

#theorem[
  $Pi$-подгруппа Силова группы $GL(n, CC)$ обладает единственным максимальным
  абелевым нормальным делителем.
] <th:sylow-complex-unique-abelian-normal>

#proof[
  Пусть $G$ есть $Pi$-подгруппа Силова группы $GL(n, CC)$. Легко видеть, что
  достаточно рассмотреть тот случай, когда группа $G$ неприводима. Для
  примитивных групп теорема уже доказана (см.
  лемму~@lem:sylow-complex-primitive-finite-kernel). Будем теперь считать, что
  $G$ — импримитивная группа, а
  $ CC^n=Q_1+dots+Q_k $ <eq:sylow-complex-maximal-imprimitivity>
  — непродолжаемое разложение пространства $CC^n$ на ее системы импримитивности.
  Разложение @eq:sylow-complex-maximal-imprimitivity определяет абелев
  нормальный делитель $A$ группы $G$, матрицы $a$ которого в базисе, отнесенном
  к этому разложению, имеют вид
  $
    a=diag[lambda_1 E_m,dots,lambda_k E_m], quad
    lambda_j in P, quad m=n k^(-1).
  $
  Группа $A$ — прямое произведение $k$ экземпляров группы $P$. Пусть теперь $B$
  — максимальный абелев нормальный делитель в $G$. Тогда $B$ содержит группу
  $P E_n$ в качестве истинной подгруппы. По теореме~@th:clifford-second
  существует
  #source(287, printed: 284)
  такое разложение
  $ CC^n=R_1+dots+R_t $
  пространства $CC^n$ на системы импримитивности группы $G$, что
  $ B|R_j=P E_(n t^(-1)). $
  Это разложение можно продлить до непродолжаемого разложения на системы
  импримитивности группы $G$, которое, в силу
  леммы~@lem:sylow-complex-unique-imprimitivity, совпадает с
  @eq:sylow-complex-maximal-imprimitivity. Отсюда вытекает, что $B subset A$.
  Так как $B$ — максимальный абелев нормальный делитель группы $G$, то $B=A$.
]

#lemma[
  Пусть $n=k m$, $frak(G)$ — примитивная $Pi$-подгруппа Силова группы
  $GL(m, CC)$, а $Gamma$ — транзитивная $Pi$-подгруппа Силова симметрической
  группы $S_k$. Тогда сплетение
  $ H=frak(G) ≀ Gamma $ <eq:sylow-complex-wreath-product>
  является неприводимой $Pi$-подгруппой Силова группы $GL(n, CC)$.
] <lem:sylow-complex-wreath-sylow>

#proof[
  Согласно лемме~@lem:linear-imprimitivity-wreath-irreducibility группа $H$
  неприводима. Остается, следовательно, доказать, что группа $H$ не содержится в
  другой $Pi$-подгруппе в $GL(n, CC)$. Пусть $G$ есть $Pi$-подгруппа Силова в
  $GL(n, CC)$, содержащая группу $H$. Группа $H$ имеет абелев нормальный
  делитель $A$, являющийся множеством всех матриц $a$ вида
  $ a=diag[a_1,dots,a_k], quad a_j in P E_m. $
  Представим группу $A$ в виде прямого произведения
  $A=A_1 times dots times A_k$, где $A_j$ состоит из элементов
  $diag[E_m,dots,a_j,dots,E_m]$, $A_j≃P$. Пусть $B$ — максимальный абелев
  нормальный делитель группы $G$. Тогда $G:B<infinity$,
  $A_j:(A_j inter B)<infinity$. Следовательно, $A_j inter B=D_j≠(E_n)$.
  Произведение $D_1 dots D_k=D$ является прямым и содержится в группе $B$. Если
  теперь
  $ CC^n=Q_1+dots+Q_k $ <eq:sylow-complex-wreath-imprimitivity>
  — непродолжаемое разложение пространства $CC^n$ на системы импримитивности
  группы $H$, определяемое равенством @eq:sylow-complex-wreath-product, то, в
  силу включения $D subset B$, каждое подпространство $Q_j$ инвариантно
  относительно группы $B$.
  #source(288, printed: 285)
  Отсюда же следует, что одномерные подпространства из $Q_i$ операторно не
  изоморфны одномерным подпространствам пространства $Q_j$ при $i≠j$ (область
  операторов $CC union B$). Следовательно, непродолжаемое разложение
  пространства $CC^n$ на системы импримитивности группы $G$ есть продолжение
  разложения @eq:sylow-complex-wreath-imprimitivity. В силу включения
  $G supset H$ оно совпадает с @eq:sylow-complex-wreath-imprimitivity. Отсюда
  вытекает равенство $G=H$.
]

#theorem[
  Для любого фиксированного множества простых чисел $Pi$ число классов
  сопряженных $Pi$-подгрупп Силова не превышает некоторой границы $tau(n)$,
  зависящей только от $n$.
] <th:sylow-complex-conjugacy-class-bound>

#proof[
  Очевидно, что достаточно доказать теорему для неприводимых $Pi$-подгрупп
  Силова. Для примитивных $Pi$-подгрупп теорема следует из
  леммы~@lem:sylow-complex-primitive-finite-kernel, ибо примитивная
  $Pi$-подгруппа Силова группы $GL(n, CC)$ задается однозначно конечной группой,
  порядок которой меньше $mu(n)$ (см.
  @eq:sylow-complex-primitive-decomposition). Импримитивная $Pi$-подгруппа
  Силова $G$ группы $GL(n, CC)$, в силу
  леммы~@lem:sylow-imprimitive-wreath-decomposition, сопряжена с группой вида
  $G=frak(G) ≀ Gamma$, где $frak(G)$ — примитивная $Pi$-подгруппа Силова в
  $GL(m, CC)$, а $Gamma$ — транзитивная $Pi$-подгруппа Силова группы $S_k$,
  $k m=n$. Отсюда следует теорема.
]

#heading(level: 3)[О максимальных периодических подгруппах группы $GL(n, CC)$]
<ss:sylow-maximal-periodic-groups>

Взяв в теоремах~@th:sylow-complex-unique-abelian-normal и
@th:sylow-complex-conjugacy-class-bound в качестве $Pi$ множество всех простых
чисел, получим следующие две теоремы
@th:sylow-maximal-periodic-unique-abelian-normal и
@th:sylow-maximal-periodic-conjugacy-class-bound.

#theorem(part: "а", continuation-of: [@th:sylow-complex-unique-abelian-normal])[
  Максимальная периодическая подгруппа группы $GL(n, CC)$ обладает единственным
  максимальным абелевым нормальным делителем.
] <th:sylow-maximal-periodic-unique-abelian-normal>

#theorem(part: "а", continuation-of: [@th:sylow-complex-conjugacy-class-bound])[
  Множество всех максимальных периодических подгрупп группы $GL(n, CC)$
  разбивается на конечное число классов сопряженных подгрупп. Число этих классов
  ограничено некоторым $tau(n)$, зависящим только от $n$.
] <th:sylow-maximal-periodic-conjugacy-class-bound>

Из леммы~@lem:sylow-complex-wreath-sylow следует

#lemma(part: "а", continuation-of: [@lem:sylow-complex-wreath-sylow])[
  Пусть $n=k m$, $frak(G)$ — максимальная периодическая примитивная подгруппа в
  $GL(m, CC)$. Тогда сплетение $frak(G) ≀ S_k$ является максимальной
  периодической подгруппой группы $GL(n, CC)$.
] <lem:sylow-maximal-periodic-wreath>

#corollary(of: [@lem:sylow-maximal-periodic-wreath])[
  Пусть $P$ — периодическая часть группы $CC^*$. Тогда группа всех мономиальных
  матриц,
  #source(289, printed: 286)
  отличные от нуля элементы которых принадлежат группе $P$, является
  максимальной периодической подгруппой в $GL(n, CC)$.
] <cor:sylow-maximal-periodic-monomial>

#theorem[
  (i) Всякая максимальная периодическая подгруппа группы $GL(n, CC)$ сопряжена в
  $GL(n, CC)$ с группой вида
  $ G=diag[G_1,dots,G_t], quad G_j=frak(G)_j ≀ S_(k_j), $
  <eq:sylow-maximal-periodic-decomposition>
  где $frak(G)_j$ — примитивная максимальная периодическая подгруппа в
  $GL(m_j, CC)$, $sum_(j=1)^t k_j m_j=n$, причем в системе групп
  $frak(G)_1,dots,frak(G)_t$ нет пары сопряженных.

  (ii) Любая группа вида @eq:sylow-maximal-periodic-decomposition является
  максимальной периодической подгруппой группы $GL(n, CC)$.
] <th:sylow-maximal-periodic-classification>

#proof[
  (i) следует из лемм~@lem:sylow-imprimitive-wreath-decomposition и
  @lem:sylow-wreath-block-multiplicities. Докажем (ii). Пусть группа $G$
  задается формулой @eq:sylow-maximal-periodic-decomposition и является истинной
  подгруппой максимальной периодической подгруппы $F$ из $GL(n, CC)$. Пусть,
  далее,
  $ CC^n=R_1+dots+R_t $ <eq:sylow-maximal-periodic-smaller-blocks>
  — разложение пространства $CC^n$ на инвариантные и неприводимые относительно
  $G$ подпространства $R_j$, а
  $ CC^n=U_1+dots+U_s $ <eq:sylow-maximal-periodic-larger-blocks>
  — разложение его на инвариантные и неприводимые относительно $F$
  подпространства $U_j$. Подпространства $R_1,dots,R_t$ — единственные
  инвариантные неприводимые относительно группы $G$ подпространства в $CC^n$.
  Следовательно, каждое подпространство $U_j$ из
  @eq:sylow-maximal-periodic-larger-blocks есть прямая сумма некоторых слагаемых
  из @eq:sylow-maximal-periodic-smaller-blocks. Так как $F≠G$, то, в силу
  леммы~@lem:sylow-maximal-periodic-wreath, некоторое $U_j$ содержит более
  одного слагаемого из @eq:sylow-maximal-periodic-smaller-blocks; пусть
  $ U_1=R_1+dots+R_gamma, quad gamma>1. $
  Рассмотрим теперь две группы:
  $ Phi=F|U_1 quad "и" Psi=G|U_1. $
  Так как
  $ Psi=diag[G_1,dots,G_gamma], quad G_alpha=frak(G)_alpha ≀ S_(k_alpha), $
  $ alpha=1,dots,gamma, $
  то группа $Psi$ имеет абелев нормальный делитель $A$ конечного индекса,
  который является прямым произведением
  #source(290, printed: 287)
  $k$ групп $A_1,dots,A_k$, $k=k_1+dots+k_gamma$, $A_j≅P$, где $P$ —
  периодическая часть группы $CC^*$. Если
  $ R_alpha=Q_(alpha 1)+dots+Q_(alpha k_alpha) $
  — непродолжаемое разложение пространства $R_alpha$ на системы импримитивности
  группы $G_alpha$, то $A|Q_(alpha beta)≅P$. Группа $Phi$ обладает абелевым
  нормальным делителем $B$ конечного индекса. Подгруппа $D_j=A_j inter B$ имеет
  конечный индекс в $A_j$. Так как группа $A_j$ бесконечна, то $D_j≠(E)$.
  Произведение $D=D_1 dots D_k$ является прямым и содержится в группе $B$.
  Следовательно, подпространства $Q_(alpha beta)$ инвариантны относительно
  группы $B$.
  $ U_1=sum Q_(alpha beta) $ <eq:sylow-maximal-periodic-common-blocks>
  — непродолжаемое разложение на системы импримитивности группы $Phi$.
  Действительно, $B supset D$, следовательно, в двух различных подпространствах
  вида $Q_(alpha beta)$ нет операторно изоморфных одномерных подпространств.
  Значит, непродолжаемое разложение пространства $U_1$ на системы
  импримитивности группы $Phi$ является продолжением разложения
  @eq:sylow-maximal-periodic-common-blocks. Так как $Phi supset Psi$, то отсюда
  следует, что @eq:sylow-maximal-periodic-common-blocks — непродолжаемое
  разложение пространства $U_1$ на системы импримитивности группы $Phi$. Так как
  $Phi$ — максимальная периодическая линейная группа, то $Phi=frak(G) ≀ S_k$,
  где $frak(G)$ — примитивная группа. Так как $Phi supset Psi$, то для
  $j=1,dots,gamma$ группа $frak(G)_j$ сопряжена с некоторой подгруппой группы
  $frak(G)$. Но $frak(G)_j$ — максимальная периодическая подгруппа в
  $GL(m_j, CC)$. Следовательно, $frak(G)_j$ сопряжена с $frak(G)$, т. е. группы
  $frak(G)_1,dots,frak(G)_gamma$ попарно сопряжены. Последнее противоречит
  построению групп вида @eq:sylow-maximal-periodic-decomposition.
]

Доказанные в этом пункте теоремы о максимальных периодических подгруппах группы
$GL(n, CC)$ остаются справедливыми для любого алгебраически замкнутого поля
нулевой характеристики. Если $Delta$ — алгебраически замкнутое поле,
характеристика которого не принадлежит множеству $Pi$, то
леммы~@lem:sylow-complex-irreducible-degrees,
@lem:sylow-complex-unique-imprimitivity,
теорема~@th:sylow-complex-unique-abelian-normal и
лемма~@lem:sylow-complex-wreath-sylow переносятся без изменений на
$Pi$-подгруппы Силова группы $GL(n, Delta)$.
Теорема~@th:sylow-complex-conjugacy-class-bound при переходе от $CC$ к полю
$Delta$ претерпевает некоторое изменение: границу $tau(n)$ надо заменить на
$tau(n, p)$, где $p=char Delta$.
