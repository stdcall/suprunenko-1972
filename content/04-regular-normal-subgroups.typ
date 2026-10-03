#import "main-defs.typ": *
#import "statements.typ": *

#heading(level: 2)[
  Группы подстановок, имеющие регулярный нормальный делитель. Примитивные
  разрешимые группы
] <sec:regular-normal-subgroups>

=== Регулярные группы <ss:regular-groups>

Пусть $F$ — регулярная подгруппа в $S(X)$, а $0$ — некоторая фиксированная точка
множества $X$. Зададим биекцию
$
  lambda: X -> F, quad a arrow.r.bar f_a, quad f_(a)(0) = a.
$ <eq:regular-group-identification>
С помощью этой биекции на множестве $X$ зададим операцию $+$, положив для
$a,b in X$
$ a+b = f_a f_(b)(0). $ <eq:regular-group-addition>
Тогда это множество станет аддитивной группой $⟨X,+⟩$, изоморфной группе $F$.
Полагая в~@eq:regular-group-addition $b=x$, найдем $f_(a)(x)=a+x$ для любого
$x in X$. Отсюда и из~@eq:regular-group-identification вытекает, что отображение
$lambda$ есть левое регулярное представление группы $⟨X,+⟩$. Следовательно,
доказана

#lemma[
  Всякая регулярная группа подстановок есть образ левого регулярного
  представления.
] <lem:regular-group-left-representation>

#lemma[
  (i) Изоморфные регулярные группы подстановок множества $X$ сопряжены в $S(X)$.

  (ii) Пусть $+$ и $+_1$ — групповые операции на множестве $X$,
  $gamma: ⟨X,+⟩ -> ⟨X,+_1⟩$ — изоморфизм, $lambda: ⟨X,+⟩ -> S(X)$ и
  $lambda_1: ⟨X,+_1⟩ -> S(X)$ — левые регулярные представления групп $⟨X,+⟩$ и
  $⟨X,+_1⟩$, $G=Im lambda$, $overline(G)=Im lambda_1$. Тогда
  $overline(G)=gamma G gamma^(-1)$.
] <lem:regular-group-conjugacy>

#proof[
  #source(32, printed: 29)
  В силу леммы~@lem:regular-group-left-representation из (ii) следует (i).
  Докажем (ii). Положим $lambda(a)=g_a$, $lambda_(1)(a)=overline(g)_a$. Для
  $overline(g)_a in overline(G)$ и $x in X$
  $
    overline(g)_a gamma(x)=a+_1 gamma(x)=gamma(gamma^(-1)(a)+x)
    =gamma(g_(gamma^(-1)(a))(x)).
  $
  Следовательно,
  $
    overline(g)_a gamma=gamma g_(gamma^(-1)(a)), quad
    overline(g)_a=gamma g_(gamma^(-1)(a)) gamma^(-1), quad
    overline(G)=gamma G gamma^(-1).
  $
]

Очевидно, образ регулярного представления любой группы — регулярная группа
подстановок. Поэтому, _если $A$ — такая абстрактная группа, что $card A=card X$,
то в группе $S(X)$ есть_, согласно лемме~@lem:regular-group-conjugacy,
_единственная с точностью до сопряженности регулярная подгруппа $F$, изоморфная
группе $A$_. С помощью формулы~@eq:regular-group-addition группа $F$ определяет
группу $⟨X,+⟩$, изоморфную $A$.

=== Теорема о централизаторе транзитивной группы <ss:transitive-centralizer>

#theorem[
  Пусть $B$ — транзитивная подгруппа группы $S(X)$, а $C$ — централизатор группы
  $B$ в $S(X)$.

  (i) Если группа $C$ транзитивна, то $B ≅ C$ и на множестве $X$ можно задать
  такую групповую операцию $+$, что группа $B$ окажется образом левого
  регулярного представления группы $⟨X,+⟩$, а $C$ — образом правого регулярного
  представления группы $⟨X,+⟩$.

  (ii) Если группа $C$ интранзитивна и
  $ X = union X_alpha, quad alpha in I, $ <eq:centralizer-orbit-partition>
  — разбиение множества $X$ на ее орбиты, то для любого $alpha in I$
  представление $r_alpha: C -> S(X_alpha)$, $f arrow.r.bar f | X_alpha$,
  является точным и для любых $alpha,beta in I$ представления $r_alpha$ и
  $r_beta$ эквивалентны.
] <th:transitive-centralizer>

#proof[
  Пусть группа $C$ транзитивна, $a in X$, $B_a$ — стационарная подгруппа группы
  $B$. Для любого $x in X$ в группе $C$ есть такая подстановка $f$, что
  $f(a)=x$. Если $g in B_a$, то $g f=f g$, $g f(a)=f g(a)$, $g(x)=f(a)=x$,
  $B_a=(e)$. Тогда $B$ — регулярная группа. Согласно
  лемме~@lem:regular-group-left-representation на множестве $X$ можно задать
  такую групповую операцию $+$, что группа $B$ окажется образом левого
  регулярного представления группы $⟨X,+⟩$. Тогда, по
  теореме~@th:mappings-regular-centralizers, $C$ — образ правого регулярного
  представления группы $⟨X,+⟩$. Отсюда следует, что группы $B$ и $C$ инверсно
  изоморфны. (i) доказано.

  #source(33, printed: 30)
  Пусть теперь группа $C$ интранзитивна. Тогда $C$ — интранзитивный нормальный
  делитель группы $Gamma=B C$. Если $C=(e)$, то утверждение (ii) тривиально.
  Пусть $C!=(e)$. Тогда, согласно теореме~@th:normal-subgroup-orbit-blocks,
  @eq:centralizer-orbit-partition — разбиение множества $X$ на системы
  импримитивности группы $Gamma$. Пусть $epsilon$ — фиксированный индекс из $I$.
  Так как группа $B$ транзитивна, то для любого $alpha in I$ можно выбрать в ней
  такую подстановку $g_alpha$, что $g_(alpha)(X_epsilon)=X_alpha$. В качестве
  $g_epsilon$ возьмем $e$. Пусть теперь $f in C$. Тогда $f(X_alpha)=X_alpha$.
  Положим $f_alpha=f | X_alpha=r_(alpha)(f)$, $gamma_alpha=g_alpha | X_epsilon$.
  Очевидно, $gamma_alpha: X_epsilon -> X_alpha$ — биекция. Для
  $x_alpha in X_alpha$ $x_alpha=g_(alpha)(x_epsilon)=gamma_(alpha)(x_epsilon)$.
  Далее,
  $
    r_(alpha)(f) gamma_(alpha)(x_epsilon)=f_alpha g_(alpha)(x_epsilon)
    =f g_(alpha)(x_epsilon)=g_alpha f(x_epsilon)
    =gamma_(alpha)(r_(epsilon)(f)(x_epsilon)).
  $
  Отсюда
  $r_(alpha)(f) gamma_(alpha)(x_epsilon)
  =gamma_(alpha)(r_(epsilon)(f)(x_epsilon))$
  для любого $x_epsilon in X_epsilon$. Следовательно, представления $r_alpha$ и
  $r_epsilon$ эквивалентны.

  Итак, представления $r_alpha$, $alpha in I$, попарно эквивалентны. В
  частности, если для каких-либо $alpha in I$ и $f in C$ $r_(alpha)(f)=f_alpha$
  совпадает с тождественной подстановкой $e_alpha in S(X_alpha)$, то и
  $r_(beta)(f)=e_beta$, т.~е. $f=e$. Следовательно, каждое представление
  $r_alpha$ точное.
]

#corollary[
  Централизатор $C$ примитивной подгруппы $B$ группы $S(X)$ в $S(X)$ почти
  всегда совпадает с $(e)$. Исключение составляет случай, когда $card X=p$ —
  простое число, а $B$ — группа порядка $p$.
] <cor:primitive-centralizer>

#proof[
  Пусть $C!=(e)$. $C$ — нормальный делитель примитивной группы $B C$, поэтому,
  согласно следствию~@cor:primitive-normal-transitive, $C$ — транзитивная
  группа. В силу теоремы~@th:transitive-centralizer группа $B$ регулярна. По
  следствию~@cor:regular-primitive-prime-order $B$ — группа простого порядка и
  простой степени $p$.
]

#corollary[
  Пусть $C$ — централизатор транзитивной подгруппы $B$ группы $S(X)$ в $S(X)$, а
  $H$ — подгруппа в $C$.

  (i) Если группа $H$ транзитивна, то $H=C$.

  (ii) Если группа $H$ интранзитивна и $X=union X_alpha$, $alpha in I$, —
  разбиение множества $X$ на ее орбиты, то представления
  $r_alpha: H -> S(X_alpha)$, $h arrow.r.bar h | X_alpha$, $alpha in I$, попарно
  эквивалентны и точны.
] <cor:centralizer-subgroup-orbits>

#proof[
  (i) непосредственно вытекает из теоремы~@th:transitive-centralizer, (ii)
  доказывается так же, как в теореме~@th:transitive-centralizer.
]

#corollary[
  Если $h$ — подстановка из группы $S(X)$, перестановочная с каждой подстановкой
  транзитивной группы $B$, то ее циклы имеют одну и ту же длину.
  #source(34, printed: 31)
  В частности, если $card X < infinity$, то порядок подстановки $h$ делит
  $card X$.
] <cor:centralizing-cycles-equal>

#lemma[
  Пусть транзитивная подгруппа $Gamma$ группы $S(X)$ представима в виде
  произведения $Gamma=H F$ таких своих подгрупп $H$ и $F$, что $H$ интранзитивна
  и взаимный коммутант $(H,F)$ равен $(e)$. Пусть, далее,
  $ X=union X_alpha, quad alpha in I, $ <eq:commuting-factor-orbits>
  — разбиение множества $X$ на орбиты группы $H$, а $r_alpha: H -> S(X_alpha)$,
  $r_(alpha)(h)=h | X_alpha$. Тогда представления $r_alpha$ попарно
  эквивалентны.
] <lem:commuting-factor-orbit-equivalence>

#proof[
  Так как группа $H$ инвариантна в $Gamma$, то~@eq:commuting-factor-orbits —
  разбиение множества $X$ на системы импримитивности группы $Gamma$. Пусть
  $alpha$ и $beta$ — произвольные индексы из $I$. Тогда в $F$ есть такая
  подстановка $f_beta$, что $f_(beta)(X_alpha)=X_beta$. Положим
  $phi=f_beta | X_alpha$. Очевидно, что $phi: X_alpha -> X_beta$ — биекция. Для
  $x_alpha in X_alpha$, $h in H$ можно написать
  $
    r_(beta)(h)(phi(x_alpha)) &= r_(beta)(h)(f_(beta)(x_alpha))
    =h_beta f_(beta)(x_alpha)=h f_(beta)(x_alpha) \
    &= f_beta h(x_alpha)=f_beta h_(alpha)(x_alpha)=phi(r_(alpha)(h)(x_alpha)).
  $
  Следовательно, $r_(beta)(h) phi=phi r_(alpha)(h)$. Эквивалентность $r_alpha$ и
  $r_beta$ доказана.
]

=== Группы, имеющие регулярный нормальный делитель <ss:regular-normal-subgroups>

Пусть $F$ — регулярная подгруппа группы $S(X)$, $N$ — нормализатор $F$ в $S(X)$,
$0$ — нуль группы $⟨X,+⟩$ (см. формулы~@eq:regular-group-identification,
@eq:regular-group-addition), а $N_0$ — стабилизатор точки $0$ в $N$. Тогда верна

#theorem(title: [теорема о голоморфе])[
  (i) $N=F N_0$.

  (ii) $N_0=Aut ⟨X,+⟩$ — группа всех автоморфизмов группы $⟨X,+⟩$.

  (iii) Для любого автоморфизма $psi$ группы $F$ в $N_0$ есть такой элемент
  $g_0$, что $psi(f)=g_0 f g_0^(-1)$ при всяком $f in F$.
] <th:permutation-holomorph>

#proof[
  (i) следует из теоремы~@th:orbit-stabilizer-cosets. Докажем (ii). Пусть
  $g_0 in N_0$. Тогда для $a,b in ⟨X,+⟩$
  $
    g_(0)(a)=g_0 f_(a)(0)=g_0 f_a g_0^(-1)(0)=f_(c)(0)=c, \
    g_(0)(b)=g_0 f_(b)(0)=f_(d)(0)=d,
  $
  где $f_c=g_0 f_a g_0^(-1)$, $f_d=g_0 f_b g_0^(-1)$. Далее,
  $
    g_(0)(a+b) & = g_0(f_a f_(b)(0))=g_0 f_a f_b g_0^(-1)(0) \
               & = f_c f_(d)(0)=c+d=g_(0)(a)+g_(0)(b).
  $
  #source(35, printed: 32)
  Следовательно, $g_0 in Aut ⟨X,+⟩$, $N_0 subset Aut ⟨X,+⟩$. Пусть теперь
  $phi in Aut ⟨X,+⟩$. Тогда
  $ phi(0)=0, quad phi(a)=phi f_a phi^(-1)(0)=b=f_(b)(0), $
  где $a,b in X$, $f_a,f_b in F$. Докажем, что для любого $x in X$
  $ phi f_a phi^(-1)(x)=f_(b)(x). $ <eq:automorphism-normalizes-translations>
  Положим $x=phi(y)$, $y in X$. Тогда
  $
    phi f_a phi^(-1)(x) & = phi f_(a)(y)=phi f_a f_(y)(0) \
                        & = phi(a+y)=phi(a)+phi(y)=b+x=f_(b)(x).
  $
  Равенство~@eq:automorphism-normalizes-translations доказано, следовательно,
  $phi f_a phi^(-1)=f_b in F$ при любом $phi$ из $Aut ⟨X,+⟩$, т.~е. $phi in N$.
  Так как $phi(0)=(0)$, то $phi in N_0$, $Aut ⟨X,+⟩ subset N_0$. Отсюда и из
  предыдущего включения следует $N_0=Aut ⟨X,+⟩$.

  Остается доказать (iii). Пусть $psi$ — автоморфизм группы $F$, а $x$ пробегает
  множество $X$. Если $psi(f_x)=f_(overline(x))$, то отображение
  $phi: x arrow.r.bar overline(x)$ — автоморфизм группы $⟨X,+⟩$,
  ибо~@eq:regular-group-identification — изоморфизм групп $⟨X,+⟩$ и $F$. В силу
  (ii) $phi in N_0$. Следовательно,
  $ psi(f_x)=f_(phi(x)), $ <eq:holomorph-induced-automorphism>
  где $phi in N_0$. Далее,
  $ phi f_x phi^(-1)(0)=phi(x)=f_(phi(x))(0). $ <eq:holomorph-equal-at-zero>
  Так как $f_(phi(x))$ и $phi f_x phi^(-1)$ — элементы регулярной группы $F$, то
  из~@eq:holomorph-equal-at-zero вытекает равенство
  $phi f_x phi^(-1)=f_(phi(x))$. Отсюда и из~@eq:holomorph-induced-automorphism
  следует
  $ psi(f_x)=phi f_x phi^(-1), quad phi in N_0. $
]

Из теоремы~@th:permutation-holomorph вытекает

#theorem[
  Пусть $Gamma$ — подгруппа группы $S(X)$, содержащая регулярный нормальный
  делитель $F$, а $⟨X,+⟩$ — группа, определяемая
  формулами~@eq:regular-group-addition. Тогда

  (i) $Gamma=Gamma_0 F$, $F ∩ Gamma_0=(e)$, где $Gamma_0$ — стабилизатор нуля
  $0$ группы $⟨X,+⟩$ в $Gamma$,

  (ii) $Gamma_0$ — подгруппа в $Aut ⟨X,+⟩$.
] <th:regular-normal-affine-decomposition>

Введем одно определение. Пусть $A$ — произвольная группа, а $H$ — подгруппа в
$Aut A$. Подгруппа $B$ группы $A$ называется _$H$-допустимой_, если $h(B)=B$ для
каждого $h$ из $H$. Подгруппа $H$ в $Aut A$ называется
#source(36, printed: 33)
_неприводимой_, если единственными $H$-допустимыми подгруппами группы $A$
являются $A$ и $(e)$.

#theorem[
  Подгруппа $Gamma$ группы $S(X)$, содержащая регулярный нормальный делитель
  $F$, тогда и только тогда примитивна, когда $Gamma_0$ (см.
  теорему~@th:regular-normal-affine-decomposition) — неприводимая подгруппа
  группы $Aut ⟨X,+⟩$. В частности, нормализатор $N$ регулярной подгруппы $F$ в
  $S(X)$ тогда и только тогда примитивен, когда $F$ характеристически проста.
] <th:regular-normal-primitivity>

#proof[
  Пусть $Gamma=F Gamma_0$ импримитивна. Тогда, по критерию примитивности, в
  $Gamma$ есть промежуточная подгруппа $U$, $Gamma supset U supset Gamma_0$,
  $Gamma != U != Gamma_0$. Положим $F_1=U ∩ F$. Тогда $F_1!=(e)$, $F_1!=F$ и для
  $g in Gamma_0$ $g U g^(-1)=U$. Следовательно, для любого $g in Gamma_0$
  $ g F_1 g^(-1)=F_1. $ <eq:stabilizer-invariant-regular-subgroup>
  Положим теперь $X_1=lambda^(-1)(F_1)$ (см.
  отображение~@eq:regular-group-identification) и покажем, что $X_1$ является
  $Gamma_0$-допустимой подгруппой в $⟨X,+⟩$. Для $x_1 in X_1$ и $g in Gamma_0$
  можно написать
  $ g(x_1)=g f_(x_1)(0)=g f_(x_1) g^(-1)(0)=f_(x_2)(0)=x_2, $
  где $f_(x_2)$, в силу~@eq:stabilizer-invariant-regular-subgroup, принадлежит
  подгруппе $F_1$. Следовательно, $x_2 in X_1$, а $X_1$ есть
  $Gamma_0$-допустимая подгруппа группы $⟨X,+⟩$.

  Обратно, пусть в группе $⟨X,+⟩$ есть нетривиальная $Gamma_0$-допустимая
  подгруппа $X_1$. Положим $F_1=lambda(X_1)$. Очевидно, что $F_1$ —
  промежуточная между $F$ и $(e)$ подгруппа. Для $y in X_1$, $g in Gamma_0$
  $ g f_y g^(-1)(0)=g f_(y)(0)=g(y)=y_1 in X_1. $
  Следовательно,
  $ g f_y g^(-1)=f_(y_1) in lambda(X_1)=F_1, $
  т.~е.
  $ g F_1 g^(-1)=F_1. $
  Значит, $F_1 Gamma_0$ — подгруппа в $Gamma$. Очевидно, $F_1 Gamma_0$ —
  промежуточная между $Gamma$ и $Gamma_0$ подгруппа. По критерию
  примитивности~@th:primitive-maximal-stabilizer группа $Gamma$ импримитивна.
]

Доказанную теорему можно сформулировать, не прибегая к группе $⟨X,+⟩$:

_Пусть $Gamma$ — группа подстановок, имеющая регулярный нормальный делитель $F$,
$Gamma_1$ — какая-либо ее стационарная
#source(37, printed: 34)
подгруппа, $H$ — группа всех автоморфизмов $h$ группы $F$ вида_
$ h(f)=g_1 f g_1^(-1), quad g_1 in Gamma_1, quad f in F. $
_Группа $Gamma$ тогда и только тогда примитивна, когда $H$ — неприводимая
подгруппа в $Aut F$._

=== Примитивные группы, имеющие абелев нормальный делитель
<ss:primitive-abelian-normal-subgroups>

#theorem[
  Пусть $F$ — отличная от $(e)$ абелева подгруппа группы $S(X)$, $N$ — ее
  нормализатор в $S(X)$, $A$ и $B$ — примитивные подгруппы в $N$, содержащие
  группу $F$, $A_0$, $B_0$, $N_0$ — стационарные подгруппы групп $A$, $B$, $N$,
  оставляющие неподвижной одну и ту же точку $0 in X$. Группы $A$ и $B$ тогда и
  только тогда сопряжены в $S(X)$, когда $A_0$ и $B_0$ сопряжены в $N_0$.
] <th:abelian-normal-conjugacy>

#proof[
  Из примитивности группы $A$ вытекает, в силу
  следствия~@cor:primitive-normal-transitive, транзитивность группы $F$. Отсюда
  и из коммутативности группы $F$ следует ее регулярность (см.
  следствие~@cor:dedekind-transitive-regular). Тогда, согласно
  теоремам~@th:permutation-holomorph и~@th:regular-normal-affine-decomposition,
  $ N=F N_0, quad A=F A_0, quad B=F B_0. $ <eq:abelian-normal-decompositions>
  Если в группе $N_0$ есть такой элемент $v$, что $v A_0 v^(-1)=B_0$, то,
  используя~@eq:abelian-normal-decompositions, получим
  $ v A v^(-1)=v F A_0 v^(-1)=v F v^(-1) v A_0 v^(-1)=F B_0=B. $
  Обратно, пусть в группе $S(X)$ есть такая подстановка $r$, что $r A r^(-1)=B$.
  Тогда $r F r^(-1)$ — абелев нормальный делитель в $B$. Согласно
  теореме~@th:primitive-unique-abelian-normal $r F r^(-1)=F$. Следовательно,
  $r in N$. В силу~@eq:abelian-normal-decompositions $r=v f$, где $v in N_0$,
  $f in F$. Тогда
  $ r A r^(-1)=v A v^(-1)=F B_0. $
  Очевидно, стационарная подгруппа группы $v A v^(-1)$, оставляющая на месте
  точку $0$, совпадает с группой $v A_0 v^(-1)$. Следовательно,
  $ B_0=v A_0 v^(-1). $
]

#theorem[
  Пусть $Gamma$ и $G$ — две такие примитивные подгруппы в $S(X)$, что каждая из
  них обладает отличным от $(e)$ абелевым нормальным делителем. Тогда изоморфизм
  групп $Gamma$ и $G$ влечет за собой их сопряженность в $S(X)$.
] <th:primitive-abelian-normal-isomorphism-conjugacy>

#proof[
  #source(38, printed: 35)
  Пусть $Phi!=(e)$ — абелев нормальный делитель группы $Gamma$, а $F!=(e)$ —
  абелев нормальный делитель в $G$. Так как $Gamma$ и $G$ — примитивные группы,
  а $Phi$ и $F$ — абелевы, то, согласно
  теореме~@th:normal-subgroup-orbit-blocks, $Phi$ и $F$ суть регулярные
  подгруппы в $S(X)$. В силу теоремы~@th:regular-normal-affine-decomposition
  $Gamma=Gamma_0 Phi$, $G=G_0 F$, где $Gamma_0$ и $G_0$ — стационарные подгруппы
  групп $Gamma$ и $G$. Пусть теперь $psi: Gamma -> G$ — изоморфизм. Тогда
  $psi(Phi)$ — абелев нормальный делитель в $G$, совпадающий, по
  теореме~@th:primitive-unique-abelian-normal, с группой $F$. Значит, $Phi ≅ F$.
  Согласно лемме~@lem:regular-group-conjugacy в группе $S(X)$ есть такая
  подстановка $t$, что $t Phi t^(-1)=F$. Положим $A=t Gamma t^(-1)$; $A$ —
  примитивная группа, изоморфная группе $G$. По
  теореме~@th:regular-normal-affine-decomposition $A=A_0 F$, где $A_0$ —
  стационарная подгруппа группы $A$. Если $phi: A -> G$ — изоморфизм, то,
  согласно теореме~@th:primitive-unique-abelian-normal, $phi(F)=F$.
  Следовательно, $phi | F$ — автоморфизм группы $F$. Пусть теперь $N$ —
  нормализатор группы $F$ в $S(X)$. Тогда $N=N_0 F$, где $N_0$ — стационарная
  подгруппа группы $N$. По теореме~@th:permutation-holomorph в группе $N_0$ есть
  такая подстановка $d$, что для любого $f in F$ $phi(f)=d f d^(-1)$. Построим
  теперь изоморфизм $gamma: A -> gamma(A)$, $x arrow.r.bar d^(-1) phi(x) d$. В
  силу выбора $d$ ограничение $gamma | F$ является единицей группы $Aut F$. Для
  любых $f in F$, $a in A$ имеем
  $ a f a^(-1) in F. $ <eq:abelian-normal-conjugation-invariant>
  Отсюда
  $
    gamma(a) f gamma(a)^(-1)=a f a^(-1).
  $ <eq:abelian-normal-isomorphism-conjugation>
  Следовательно, для любого $f in F$ $a^(-1) gamma(a) f=f a^(-1) gamma(a)$.
  Согласно следствию~@cor:dedekind-transitive-maximal $a^(-1) gamma(a) in F$.
  Далее, $gamma(a)=a f_1$, $f_1 in F$, $gamma(A)=gamma(A_0 F)=A_0 F=A$. С другой
  стороны, $gamma(A)=d^(-1) phi(A) d=d^(-1) G d$. Следовательно,
  $ t Gamma t^(-1)=A=d^(-1) G d. $
]

Если отличная от $(e)$ абелева группа $F$ является нормальным делителем
примитивной группы, то $F$ характеристически проста. Характеристически простые
абелевы группы легко обозримы.

#lemma[
  Аддитивные группы линейных пространств над простыми полями и только они
  являются характеристически простыми абелевыми группами#footnote[Очевидно, что
    простое поле здесь можно заменить любым. Но нам удобнее приведенная
    формулировка.].
] <lem:characteristically-simple-abelian-groups>

#proof[
  #source(39, printed: 36)
  Если $A$ — характеристически простая аддитивная абелева группа, то, очевидно,
  все отличные от нуля ее элементы имеют один и тот же простой порядок $p$, либо
  $A$ — группа без кручения. Ясно, что в первом случае $A$ — аддитивная группа
  линейного пространства над полем $GF(p)$, содержащим точно $p$ элементов.
  Рассмотрим второй случай. Очевидно, уравнение $m x=n a$, где $m$ и $n$ —
  произвольные целые числа, $m>0$, имеет в $A$ единственное решение. Положим
  $n/m a=x$. Прямые вычисления показывают, что $A$ с введенным таким образом
  умножением на рациональные числа — линейное пространство над полем
  рациональных чисел.

  С другой стороны, полная линейная группа $GL(V)$ всех обратимых линейных
  преобразований пространства $V$ над любым полем транзитивна на множестве
  $V without {0}$ (см. гл.~@ch:linear-groups, §~@sec:endomorphisms), так что
  аддитивная группа линейного пространства характеристически проста.
]

Известно также, что абелева группа тогда и только тогда характеристически
проста, когда она изоморфна аддитивной группе некоторого поля.

#lemma[
  Пусть $V$ — линейное пространство над простым полем $Delta$, а $A$ —
  аддитивная группа пространства $V$. Тогда $Aut A$ совпадает с полной линейной
  группой $GL(V)$.
] <lem:prime-field-additive-automorphisms>

#proof[
  $GL(V)$ состоит из всех таких биекций $g: V -> V$, что для любых $x,y in V$,
  $lambda in Delta$ $g(x+y)=g(x)+g(y)$, $g(lambda x)=lambda g(x)$.
  Следовательно, $GL(V) subset Aut A$.

  Верно и включение $Aut A subset GL(V)$. Действительно, пусть $x in A$,
  $lambda in Delta$, $phi in Aut A$. Если $Delta$ — простое поле простой
  характеристики, то $lambda x=l x$, где $l$ — целое число, зависящее только от
  $lambda$. Следовательно, $phi(lambda x)=phi(l x)=l phi(x)=lambda phi(x)$,
  $phi in GL(V)$. Пусть теперь $Delta$ — простое поле нулевой характеристики,
  т.~е. поле рациональных чисел, а $lambda != 0$. Тогда $lambda=k/l$, где $k$ и
  $l$ — целые числа. Положим $lambda x=y$. Ясно, что $k x=l y$,
  $phi(k x)=phi(l y)$, $k phi(x)=l phi(y)$, $phi(y)=lambda phi(x)$,
  $phi(lambda x)=lambda phi(x)$, $phi in GL(V)$.
]

#source(40, printed: 37)
Очевидно, что линейное пространство $V!=(0)$ над полем $Delta$ тогда и только
тогда не имеет подгрупп, не являющихся подпространствами, когда $Delta$ —
простое поле простой характеристики. Следовательно, _если $A$ — аддитивная
группа линейного пространства $V$ над $Delta$, то для $Delta=GF(p)$ класс всех
неприводимых подгрупп группы $Aut A$ совпадает с классом всех неприводимых
подгрупп группы $GL(V)$_#footnote[О неприводимых линейных группах см.
  §~@sec:linear-representations.], _а для $Delta=Q$, где $Q$ — поле рациональных
чисел, класс неприводимых подгрупп группы $Aut A$ строго включается в класс
неприводимых подгрупп группы $GL(V)$._

#theorem[
  Пусть $Gamma$ — примитивная подгруппа в $S(X)$, обладающая абелевым нормальным
  делителем $F!=(e)$. Тогда:

  (i) $F$ изоморфна аддитивной группе некоторого линейного пространства $V$ над
  простым полем $Delta$ и состоит из всех параллельных переносов $f_a$
  пространства $V$,
  $ f_(a)(x)=x+a, quad a,x in V=X, quad f_a in F; $

  (ii) $Gamma=Gamma_0 F$, $Gamma_0 ∩ F=(e)$, где $0$ — нуль аддитивной группы
  $⟨X,+⟩$ пространства $V$, а $Gamma_0$ — стабилизатор точки $0$ в $Gamma$;

  (iii) $Gamma_0$ — подгруппа в $GL(V)$, неприводимая#footnote[Как уже
    отмечалось, для $Delta=Q$ неприводимости $Gamma_0$ как подгруппы в $GL(V)$
    недостаточно.] как подгруппа в $Aut ⟨X,+⟩$.
] <th:primitive-abelian-normal-linear-model>

#proof[
  Из примитивности группы $Gamma$ следует транзитивность группы $F$. Отсюда и из
  коммутативности группы $F$ вытекает ее регулярность. В силу
  теоремы~@th:regular-normal-primitivity группа $F$ характеристически проста.
  Отсюда и из леммы~@lem:characteristically-simple-abelian-groups следует (i).
  (ii) вытекает из теоремы~@th:regular-normal-affine-decomposition, (iii)
  следует из теоремы~@th:regular-normal-affine-decomposition,
  теоремы~@th:regular-normal-primitivity и
  леммы~@lem:prime-field-additive-automorphisms.
]

=== Примитивные разрешимые группы <ss:primitive-solvable-groups>

#idx(
  "Группа",
  "подстановок примитивная разрешимая",
  target: <ss:primitive-solvable-groups>,
)

Применим теперь полученные результаты к разрешимым примитивным группам
подстановок. Пусть $Gamma$ — разрешимая примитивная подгруппа в $S(X)$. Тогда, в
силу разрешимости, $Gamma$ обладает отличным от $(e)$ абелевым нормальным
делителем $F$ (см. Курош [@bib:Kurosh1967], стр. 361). Следовательно, к группе
$Gamma$ применима теорема~@th:primitive-abelian-normal-linear-model, т.~е.
$ Gamma=Gamma_0 F, $ <eq:primitive-solvable-decomposition>
#source(41, printed: 38)
где $F$ — группа параллельных переносов некоторого линейного пространства $V$
над простым полем $Delta$, $Gamma_0$ — стабилизатор нуля $0$ аддитивной группы
$⟨X,+⟩$ пространства $V$ в группе $Gamma$. Согласно
теореме~@th:primitive-abelian-normal-linear-model $Gamma_0$ — подгруппа в
$GL(V)$, неприводимая как подгруппа группы $Aut ⟨X,+⟩$. Укажем один способ
задания всех примитивных разрешимых подгрупп группы $S(X)$.

Обозначим буквой $frak(A)={A_alpha}$, $alpha in I$, класс представителей всех
таких характеристически простых абелевых групп $A_alpha$, что
$card A_alpha=card X$, по одному из каждого класса изоморфизма. Для каждой
группы $A_alpha in frak(A)$ построим на базе $X$ аддитивную группу
$⟨X,+_alpha⟩ ≅ A_alpha$ и регулярное представление
$lambda_alpha: ⟨X,+_alpha⟩ -> S(X)$. Положим $F_alpha=Im lambda_alpha$. Пусть,
далее, $frak(G)_alpha$ — класс неприводимых разрешимых подгрупп группы
$Aut ⟨X,+_alpha⟩$ такой, что каждая неприводимая разрешимая подгруппа группы
$Aut ⟨X,+_alpha⟩$ сопряжена в $Aut ⟨X,+_alpha⟩$ с одной и только одной
подгруппой из класса $frak(G)_alpha$. Так как, по
теореме~@th:permutation-holomorph, $Aut ⟨X,+_alpha⟩$ содержится в нормализаторе
группы $F_alpha$ в $S(X)$, то для $Gamma_(0 alpha) in frak(G)_alpha$
$ Gamma=Gamma_(0 alpha) F_alpha $ <eq:primitive-solvable-class-member>
является группой. Пусть $frak(M)_alpha$ — класс всех групп
вида~@eq:primitive-solvable-class-member. Положим
$ frak(M)=union frak(M)_alpha, quad alpha in I. $ <eq:primitive-solvable-class>

#theorem[
  (i) Каждая группа из класса $frak(M)$ является примитивной разрешимой
  подгруппой в $S(X)$.

  (ii) Любая примитивная разрешимая подгруппа группы $S(X)$ сопряжена в $S(X)$ с
  одной и только одной группой из класса $frak(M)$.
] <th:primitive-solvable-classification>

#proof[
  Пусть $Gamma in frak(M)$. Тогда, согласно~@eq:primitive-solvable-class-member,
  $Gamma=Gamma_(0 alpha) F_alpha$, $Gamma_(0 alpha) in frak(G)_alpha$.
  $Gamma_(0 alpha)$ — разрешимая подгруппа группы $Gamma$, а $F_alpha$ — абелев
  нормальный делитель, поэтому $Gamma$ — разрешимая группа. По
  теореме~@th:regular-normal-primitivity группа $Gamma$ примитивна, ибо
  $Gamma_(0 alpha)$ — неприводимая подгруппа группы $Aut ⟨X,+_alpha⟩$. (i)
  доказано.

  Перейдем к (ii). Докажем сперва, что две различные группы $B$ и $C$ из класса
  $frak(M)$ не сопряжены в группе $S(X)$. В
  силу~@eq:primitive-solvable-class-member и~@eq:primitive-solvable-class
  $B=H_alpha F_alpha$, $C=G_beta F_beta$, где $H_alpha in frak(G)_alpha$,
  $G_beta in frak(G)_beta$ и для $alpha != beta$ $F_alpha ≇ F_beta$. Согласно
  теореме~@th:primitive-unique-abelian-normal сопряженность групп $B$ и $C$ в
  $S(X)$ влечет за собой сопряженность групп $F_alpha$ и $F_beta$. Поэтому при
  #source(42, printed: 39)
  $alpha != beta$ группы $B$ и $C$ не сопряжены в группе $S(X)$. Пусть теперь
  $alpha=beta$. Группы $H_alpha$ и $G_alpha$, по построению класса
  $frak(G)_alpha$, не сопряжены в группе $Aut ⟨X,+_alpha⟩$. Поэтому, по
  теореме~@th:abelian-normal-conjugacy, группы $B$ и $C$ не сопряжены в группе
  $S(X)$.

  Остается теперь доказать, что всякая примитивная разрешимая подгруппа $Gamma$
  группы $S(X)$ сопряжена в $S(X)$ с какой-нибудь группой из класса $frak(M)$.
  Согласно теореме~@th:primitive-abelian-normal-linear-model $Gamma=Gamma_0 F$,
  где $F$ — регулярная абелева подгруппа группы $S(X)$, $Gamma_0$ — неприводимая
  разрешимая подгруппа в $Aut ⟨X,+⟩$, а $⟨X,+⟩$ — группа, определяемая группой
  $F$ с помощью формулы~@eq:regular-group-addition. По построению класс
  $frak(A)$ содержит группу $A_alpha ≅ F ≅ ⟨X,+⟩$. Следовательно, для некоторого
  $alpha in I$ $⟨X,+⟩ ≅ ⟨X,+_alpha⟩$. В силу леммы~@lem:regular-group-conjugacy
  в группе $S(X)$ есть такая подстановка $u$, что $u: ⟨X,+⟩ -> ⟨X,+_alpha⟩$ —
  изоморфизм, а $F_alpha=u F u^(-1)$. Если теперь $N_0=Aut ⟨X,+⟩$, то
  $u N_0 u^(-1)=Aut ⟨X,+_alpha⟩$. Тогда
  $
    u Gamma u^(-1)=u Gamma_0 u^(-1) F_alpha, quad
    u Gamma_0 u^(-1) subset Aut ⟨X,+_alpha⟩.
  $
  $u Gamma_0 u^(-1)$ — разрешимая неприводимая подгруппа группы
  $Aut ⟨X,+_alpha⟩$. Следовательно, $u Gamma_0 u^(-1)$ сопряжена в
  $Aut ⟨X,+_alpha⟩$ с некоторой подгруппой из класса $frak(G)_alpha$. Тогда, по
  теореме~@th:abelian-normal-conjugacy, группа $u Gamma u^(-1)$ сопряжена в
  $S(X)$ с одной из групп класса $frak(M)_alpha$.
]

В связи с доказанной теоремой отметим, что для любого $alpha in I$
(см.~@eq:primitive-solvable-class) подкласс $frak(M)_alpha$ не пуст.
Действительно, характеристически простая группа $A_alpha$ изоморфна аддитивной
группе некоторого поля $Omega$ (см. замечание после
леммы~@lem:characteristically-simple-abelian-groups). Следовательно, в подклассе
$frak(M)_alpha$ есть группа $Gamma$ всех отображений вида
$
  g_(lambda,mu): Omega -> Omega, quad g_(lambda,mu)(x)=lambda x+mu, quad
  x,lambda,mu in Omega, quad lambda != 0.
$ <eq:field-affine-group>
Добавим, наконец, что в случае разрешимых групп
теорема~@th:primitive-abelian-normal-isomorphism-conjugacy принимает следующий
вид.

#theorem(
  part: "а",
  continuation-of: [@th:primitive-abelian-normal-isomorphism-conjugacy],
)[
  Если две разрешимые примитивные подгруппы группы $S(X)$ изоморфны, то они
  сопряжены в $S(X)$.
] <th:primitive-solvable-isomorphism-conjugacy>

=== Примитивные разрешимые группы конечной степени
<ss:finite-primitive-solvable-groups>

#theorem[
  Пусть $X$ — конечное множество. В группе $S(X)$ тогда и только тогда есть
  примитивные
  #source(43, printed: 40)
  разрешимые подгруппы, когда $card X$ — степень простого числа.
] <th:primitive-solvable-prime-power-degree>

#proof[
  Пусть $card X=m$, а $Gamma$ — примитивная разрешимая подгруппа в $S_m$.
  Согласно теоремам~@th:primitive-abelian-normal-linear-model
  и~@th:primitive-solvable-classification в группе $Gamma$ есть абелев
  нормальный делитель $F$ порядка $m$, являющийся аддитивной группой линейного
  пространства над простым полем $Sigma$. Следовательно, $Sigma=GF(p)$, где $p$
  — простое число, $m=p^n$.

  Обратно, пусть $card X=p^n$. Возьмем в качестве множества $X$ поле
  $Delta=GF(p^n)$. Тогда группа всех подстановок вида~@eq:field-affine-group —
  примитивная разрешимая подгруппа группы $S(X)$.
]

#lemma[
  Примитивная разрешимая группа $Gamma$ тогда и только тогда максимальна среди
  разрешимых подгрупп группы $S(X)$, когда $Gamma_0$
  (см.~@eq:primitive-solvable-decomposition) максимальна среди разрешимых
  подгрупп группы $GL(V)$. Если $Gamma$ и $G$ — примитивные разрешимые подгруппы
  группы $S(X)$ и $G supset Gamma$, то абелев нормальный делитель группы $Gamma$
  является нормальным делителем группы $G$.
] <lem:finite-primitive-solvable-maximality>

#proof[
  Докажем сначала второе утверждение леммы. Группы $Gamma$ и $G$ запишем в виде
  $Gamma=F Gamma_0$, $G=H G_0$, где $F$ и $H$ — регулярные абелевы нормальные
  делители, а $Gamma_0$ и $G_0$ — стабилизаторы точки $0$ в группах $Gamma$ и
  $G$ соответственно. Очевидно, $Gamma ∩ H$ — нормальный делитель группы
  $Gamma$. Следовательно, в силу теоремы~@th:primitive-unique-abelian-normal,
  либо $Gamma ∩ H=F$, либо $Gamma ∩ H=1$. В первом случае $H supset F$, а отсюда
  и из регулярности групп $H$ и $F$ и вытекает равенство $H=F$. Покажем
  невозможность второго случая. Пусть $Gamma ∩ H=1$. Тогда построим группу
  $U=H Gamma$ и запишем ее в виде $U=H U_0$, где $U_0$ — стабилизатор точки $0$
  в $U$. Так как $Gamma ∩ H=1$, то $U_0$ изоморфна группе $Gamma$.
  Следовательно, $U_0$ обладает абелевым нормальным делителем порядка
  $p^n=card X$. В силу примитивности $U$ группа $U_0$ — неприводимая подгруппа
  группы $GL(n, p) ≅ GL(V)$, где $V$ есть $n$-мерное линейное пространство над
  $GF(p)$. По первой теореме Клиффорда (теорема~@th:clifford-first) $U_0$ не
  может обладать нормальным делителем порядка $p^n$. Следовательно, второй
  случай невозможен.

  Теперь легко доказать первое утверждение леммы. Если $Gamma$ — максимальная
  примитивная разрешимая подгруппа
  #source(44, printed: 41)
  в $S(X)$, то, очевидно, $Gamma_0$ максимальна среди разрешимых подгрупп в
  $GL(V)$. Обратно, пусть $Gamma=F Gamma_0$, $Gamma_0$ — максимальная разрешимая
  подгруппа в $GL(V)$, а $Gamma subset G$, где $G$ — разрешимая подгруппа в
  $S(X)$. Тогда, согласно второму утверждению леммы, $G=F G_0$ и $F$ —
  нормальный делитель группы $G$. Следовательно,
  $GL(V) supset G_0 supset Gamma_0$. Из максимальности группы $Gamma_0$ вытекает
  $G_0=Gamma_0$, $G=Gamma$.
]

Если $Gamma$ — примитивная разрешимая подгруппа в $S(X)$, $card X=p^n$, $F!=(e)$
— абелев нормальный делитель в $Gamma$, то, как отмечалось выше, группу $⟨X,+⟩$
можно трактовать как аддитивную группу пространства $Sigma^n$ над полем
$Sigma=GF(p)$. Тогда группа $F$ становится группой всех параллельных переносов
$f_a$ вида
$ f_(a)(x)=a+x, quad a,x in Sigma^n, $
пространства $Sigma^n$. Согласно теореме~@th:primitive-solvable-classification
$Gamma=Gamma_0 F$, где $Gamma_0$ — разрешимая неприводимая подгруппа в группе
$GL(Sigma^n)$. Отсюда и из теорем~@th:primitive-abelian-normal-linear-model
и~@th:abelian-normal-conjugacy вытекает

#theorem[
  (i) Группа
  $ Gamma=A F, $ <eq:finite-primitive-solvable-affine-group>
  где $F$ — группа параллельных переносов пространства $Sigma^n$, $Sigma=GF(p)$,
  а $A$ — неприводимая разрешимая подгруппа группы $GL(Sigma^n)$, является
  примитивной разрешимой подгруппой симметрической группы $S_(p^n)$.

  (ii) Любая примитивная разрешимая подгруппа группы $S_(p^n)$ сопряжена в
  $S_(p^n)$ с одной из групп вида~@eq:finite-primitive-solvable-affine-group.

  (iii) Две примитивные разрешимые подгруппы $Gamma=A F$ и $Phi=B F$
  вида~@eq:finite-primitive-solvable-affine-group тогда и только тогда сопряжены
  в группе $S_(p^n)$, когда группы $A$ и $B$ сопряжены в $GL(Sigma^n)$.

  (iv) Группа~@eq:finite-primitive-solvable-affine-group тогда и только тогда
  максимальна среди разрешимых подгрупп группы $S_(p^n)$, когда группа $A$
  максимальна среди разрешимых подгрупп группы $GL(Sigma^n)$.
] <th:finite-primitive-solvable-classification>

Теорема~@th:finite-primitive-solvable-classification полностью редуцирует
проблему построения примитивных разрешимых подгрупп группы $S_(p^n)$ к
построению неприводимых разрешимых подгрупп группы $GL(Sigma^n)$.

#source(45, printed: 42)
В случае групп простой степени, т.~е. при $n=1$, вопрос полностью решает

#theorem[
  (i) В группе $S_p$ есть лишь одна, с точностью до сопряженности, максимальная
  разрешимая транзитивная подгруппа $Gamma_p$. Порядок группы $Gamma_p$ равен
  $p(p-1)$; она состоит из всех подстановок $h_(alpha beta)$ вида
  $ h_(alpha beta)(x)=beta x+alpha, quad alpha,beta,x in GF(p), quad beta!=0. $

  (ii) Пусть $tau=tau(p-1)$ — число всех положительных делителей числа $p-1$.
  Тогда система всех разрешимых транзитивных подгрупп группы $S_p$ разбивается
  на $tau$ классов сопряженных в $S_p$ подгрупп. Представителями этих классов
  служат группы $Gamma_(p,s)$, $s divides p-1$#footnote[Здесь и далее мы
    используем стандартное обозначение: запись $m divides n$ означает, что число
    $m$ делит число $n$; будем использовать также перечеркнутую вертикальную
    черту для обозначения отрицания отношения делимости.], $s>0$; порядок группы
  $Gamma_(p,s)$ равен $p s$, она состоит из всех подстановок $h_s$ вида
  $ h_(s)(x)=beta^((p-1)/s) x+alpha, quad alpha,beta,x in GF(p), quad beta!=0. $
] <th:prime-degree-solvable-classification>

#proof[
  Теорема следует из теоремы~@th:finite-primitive-solvable-classification, ибо
  при $n=1$ пространство $Sigma^n$ сводится к $Sigma=GF(p)$, а группа
  $GL(Sigma^n)$ — к группе подстановок вида $g(x)=beta x$, $beta,x in GF(p)$,
  $beta!=0$. Кроме того, согласно следствию леммы~@lem:block-equal-cardinality,
  транзитивная группа подстановок простой степени примитивна.
]

=== Импримитивные разрешимые группы конечной степени
<ss:finite-imprimitive-solvable-groups>

Пусть $theta$ — какое-либо абстрактное теоретико-групповое свойство,
удовлетворяющее следующим условиям:

+ Если группа обладает свойством $theta$, то ее подгруппы и гомоморфные образы
  также обладают этим свойством.
+ Если нормальный делитель $N$ группы $Gamma$ и факторгруппа $Gamma \/ N$
  обладают свойством $theta$, то и сама $Gamma$ обладает этим свойством.

Группы, обладающие свойством $theta$, будем называть здесь $theta$-группами.
$theta$-группами являются, в частности, разрешимые группы и $Pi$-группы.

#theorem[
  #source(46, printed: 43)
  Пусть $Gamma$ — транзитивная подгруппа группы $S_n$, максимальная среди ее
  $theta$-подгрупп (свойство $theta$ фиксировано). Тогда либо $Gamma$
  примитивна, либо $Gamma=F Wr G$, где $F$ — максимальная примитивная
  $theta$-подгруппа группы $S_m$, $G$ — максимальная транзитивная
  $theta$-подгруппа группы $S_l$, $l m=n$, $1<l<n$.
] <th:maximal-transitive-wreath-decomposition>

Утверждение теоремы следует из определения $theta$-группы и
теоремы~@th:imprimitive-wreath-embedding.

Выбирая в качестве свойства $theta$ разрешимость, получим, учитывая еще
теорему~@th:primitive-solvable-prime-power-degree

#corollary[
  Максимальная разрешимая транзитивная подгруппа $Gamma$ группы $S_n$ либо
  примитивна, либо $Gamma=F Wr G$, где $F$ — максимальная примитивная разрешимая
  подгруппа группы $S_(p^alpha)$, $G$ — максимальная транзитивная разрешимая
  подгруппа группы $S_l$, $p^alpha l=n$, $p$ — простое число, а $alpha$ —
  натуральное.
] <cor:maximal-solvable-wreath-decomposition>

Выбирая в качестве $theta$-групп $Pi$-группы, получим

#corollary[
  Транзитивная $Pi$-подгруппа Силова $Gamma$ группы $S_n$ либо примитивна, либо
  $Gamma=F Wr G$, где $F$ — примитивная $Pi$-подгруппа Силова группы $S_m$, $G$
  — транзитивная $Pi$-подгруппа Силова группы $S_l$, $m l=n$, $1<l<n$.
] <cor:sylow-wreath-decomposition>

Так как конечная $p$-группа, где $p$ — простое число, имеет нетривиальный центр,
то из теоремы~@th:maximal-transitive-wreath-decomposition и
теоремы~@th:primitive-nontrivial-center-prime вытекает

#corollary[
  $p$-подгруппа Силова $frak(P)_(p^alpha)$ группы $S_(p^alpha)$ представима в
  виде
  $
    frak(P)_(p^alpha)=frak(P)_p Wr frak(P)_(p^(alpha-1))
    =frak(P)_p Wr (frak(P)_p Wr frak(P)_p Wr dots.c Wr frak(P)_p).
  $
  Порядок группы $frak(P)_(p^alpha)$ равен $p^omega$, где
  $omega=(p^alpha-1)(p-1)^(-1)$.
] <cor:symmetric-sylow-p-group-order>
