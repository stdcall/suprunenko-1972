#import "main-defs.typ": *
#import "statements.typ": *

#source(269, printed: 266)
#heading(level: 2)[
  Существование абелева нормального делителя конечного индекса в периодической
  линейной группе над полем комплексных чисел
] <sec:complex-periodic-groups>

#heading(level: 3)[Унитарность периодической подгруппы группы $GL(n, CC)$]
<ss:complex-periodic-unitarity>

Пусть $CC$ — поле комплексных чисел, $V_n$ есть $n$-мерное векторное
пространство над этим полем, $U(n)$ — группа всех унитарных $n times n$-матриц.

#lemma[
  Пусть $frak(G)$ — конечная подгруппа группы $GL(V_n)$. Тогда в $V_n$ можно так
  задать скалярное произведение $tau=tau_(frak(G))$, что пространство
  $⟨ V_n,tau ⟩$ окажется унитарным, а каждый элемент группы $frak(G)$ —
  унитарным преобразованием пространства $⟨ V_n,tau ⟩$.
] <lem:complex-periodic-invariant-inner-product>

#proof[
  Пусть $sigma:V_n times V_n arrow CC$ — такое скалярное произведение, что
  пространство $⟨ V_n,sigma ⟩$ унитарно. Построим еще одно скалярное
  произведение $tau$, положив для $x,y in V_n$
  $ tau(x, y)=sum_(h in frak(G)) sigma(h x, h y). $
  Очевидно, $tau:V_n times V_n arrow CC$ удовлетворяет всем аксиомам скалярного
  произведения в унитарном пространстве. Для $g in frak(G)$ можно написать
  $
    tau(g x, g y)=sum_(h in frak(G)) sigma(h g x, h g y)
    =sum_(h in frak(G)) sigma(h x, h y)=tau(x, y).
  $
  Следовательно, каждый элемент $g$ группы $frak(G)$ есть унитарное
  преобразование унитарного пространства $⟨ V_n,tau ⟩$.
]

#lemma[
  Пусть $frak(G)$ — конечная неприводимая подгруппа в $GL(V_n)$. Тогда скалярное
  произведение $tau_(frak(G))$
  леммы~@lem:complex-periodic-invariant-inner-product определяется группой
  $frak(G)$ с точностью до множителя из $CC^*$.
] <lem:complex-periodic-inner-product-uniqueness>

#proof[
  Пусть $tau=tau_(frak(G))$. Выберем в унитарном пространстве $⟨ V_n,tau ⟩$
  ортонормированный базис $B$. Тогда в базисе $B$ матрица полуторалинейной формы
  $tau$ совпадает с $E_n$, а матрицы группы $frak(G)$ в базисе $B$ унитарны, т.
  е. для $g in frak(G)$ $g^*=g^(-1)$. Пусть теперь $phi$ — еще одно скалярное
  произведение такое, что $⟨ V_n,phi ⟩$ — унитарное пространство, а все элементы
  группы $frak(G)$ — унитарные преобразования пространства $⟨ V_n,phi ⟩$. Если
  теперь $Phi$ — матрица $phi$ в базисе $B$, то $g^* Phi g=Phi$ для любого
  #source(270, printed: 267)
  элемента $g$ группы $frak(G)$. Так как $g^(-1)=g^*$, то $Phi g=g Phi$. Отсюда
  и из неприводимости группы $frak(G)$ следует, что
  $ Phi=lambda E_n, quad phi=lambda tau, quad lambda in CC^*. $
]

#theorem[
  Всякая периодическая подгруппа $Gamma$ группы $GL(n, CC)$ сопряжена в
  $GL(n, CC)$ с некоторой подгруппой группы $U(n)$.
] <th:complex-periodic-unitarity>

#proof[
  Согласно теореме~@th:finite-groups-periodic-complete-reducibility
  периодические подгруппы группы $GL(n, CC)$ вполне приводимы. Следовательно, мы
  можем доказывать теорему для случая, когда группа $Gamma$ неприводима. Итак,
  пусть $Gamma$ — неприводимая периодическая подгруппа группы $GL(n, CC)$. Будем
  трактовать $Gamma$ как подгруппу в $GL(V_n)$. Теорема будет доказана, если мы
  зададим на $V_n$ такое скалярное произведение $tau$, что $⟨ V_n,tau ⟩$
  окажется унитарным пространством, а операторы группы $Gamma$ — его унитарными
  преобразованиями. Из неприводимости и локальной конечности группы $Gamma$
  следует, что она содержит неприводимую конечную подгруппу $frak(G)$. Согласно
  лемме~@lem:complex-periodic-invariant-inner-product в $V_n$ есть такое
  скалярное произведение $tau$, что операторы группы $frak(G)$ суть унитарные
  преобразования унитарного пространства $⟨ V_n,tau ⟩$. Если $Gamma=frak(G)$, то
  теорема доказана.

  Пусть теперь $Gamma≠frak(G)$ и $h_1 in Gamma without frak(G)$. Тогда для
  конечной группы $frak(H)$, порождаемой $h_1$ и $frak(G)$, существует такое
  скалярное произведение $tau_1(x,y)$, что для $h in frak(H)$,
  $ tau_1(h x,h y)=tau_1(x,y). $
  В частности, это равенство верно, если $h$ — произвольная матрица группы
  $frak(G)$. В силу леммы~@lem:complex-periodic-inner-product-uniqueness
  $tau=lambda tau_1$. Следовательно,
  $ tau(h_1 x, h_1 y)=tau(x, y), $
  элементы группы $Gamma$ суть унитарные операторы пространства $⟨ V_n,tau ⟩$.
]

=== Пространство матриц $CC_n$ <ss:complex-periodic-matrix-space>

В $n^2$-мерном пространстве матриц $CC_n$ введем скалярное произведение
$
  (a,b)=sum_(i=1)^n sum_(j=1)^n alpha_(i j) overline(beta)_(i j)
  =tr(a b^*), quad norm(alpha_(i j))=a, quad norm(beta_(i j))=b
$
<eq:complex-periodic-inner-product>
#source(271, printed: 268)
и положим
$ v(a)=tr(a a^*)=(a,a). $
Для $a in CC_n$ и $u in U(n)$
$ v(u a)=v(a u)=v(a). $ <eq:complex-periodic-unitary-norm-invariance>
Действительно,
$ v(a u)=tr(a u (a u)^*)=tr(a (u u^*) a^*)=v(a) $
и, аналогично, $v(u a)=v(a)$. В силу
@eq:complex-periodic-unitary-norm-invariance для $u in U(n)$
$ v(u)=v(u u^(-1))=v(E_n)=tr(E_n)=n. $
Следовательно, если $norm(a)=sqrt((a,a))$ — длина вектора $a in CC_n$, то
$ norm(u)=sqrt(n). $ <eq:complex-periodic-unitary-norm>

#lemma[
  Если $a$ и $b$ — унитарные матрицы, то
  $ v(E_n-a b a^(-1) b^(-1))≤2v(E_n-a)v(E_n-b). $
  <eq:complex-periodic-commutator-norm-bound>
] <lem:complex-periodic-commutator-norm-bound>

#proof[
  В силу @eq:complex-periodic-unitary-norm-invariance и унитарности матрицы $a$
  можно считать, что
  $ a=diag[alpha_(1 1),dots,alpha_(n n)]. $
  Далее,
  $
    v(E_n-a b a^(-1) b^(-1)) &=v(b a-a b) \
    &=v((b-E_n)a+a(E_n-b)) \
    &=sum_(i=1)^n sum_(j=1)^n
    abs(
      (beta_(i j)-delta_i^j)alpha_(j j)
      +alpha_(i i)(delta_i^j-beta_(i j))
    )^2 \
    &=sum_(i=1)^n sum_(j=1)^n
    abs(alpha_(i i)-alpha_(j j))^2 abs(delta_i^j-beta_(i j))^2;
  $
  $
    abs(alpha_(i i)-alpha_(j j))^2 & =abs((1-alpha_(i i))-(1-alpha_(j j)))^2 \
                                   & ≤(
                                       abs(1-alpha_(i i))+abs(1-alpha_(j j))
                                     )^2 \
                                   & ≤2(
                                       abs(1-alpha_(i i))^2+abs(1-alpha_(j j))^2
                                     ) \
                                   & ≤2v(E_n-a).
  $
  Отсюда и из предыдущего равенства вытекает
  @eq:complex-periodic-commutator-norm-bound.
]

#lemma[
  Пусть
  $ a,b in U(n), quad c=a b a^(-1) b^(-1), quad a c=c a, quad v(E_n-b)<4. $
  Тогда $a b=b a$.
] <lem:complex-periodic-central-small-commutator>

#source(272, printed: 269)
#proof[
  Из условия леммы вытекает перестановочность матриц $a$ и $b a b^(-1)$,
  следовательно, можно считать обе эти матрицы диагональными. Пусть
  $
    a=diag[lambda_1 E_(n_1),dots,lambda_r E_(n_r)], quad
    lambda_i≠lambda_j quad "при" i≠j.
  $
  Матрицы $b a b^(-1)$ и $a$ различаются лишь расположением диагональных
  элементов, следовательно, $b a b^(-1)=p^(-1) a p$, где $p$ — подстановка
  степени $n$, записанная в виде матрицы. Матрица $q=p b$ перестановочна с
  матрицей $a$ и имеет, следовательно, вид $q=diag[q_1,dots,q_r]$. Матрицу $p$
  запишем в виде
  $
    p=mat(
      delim: "[", l_(1 1), dots, l_(1 r);
      dots, dots, dots; l_(r 1), dots, l_(r r)
    ),
  $
  где $l_(i j)$ есть $n_i times n_j$-матрица. Пусть теперь матрицы $b$ и $a$
  неперестановочны. Тогда для каких-либо $mu$ и $nu$, $mu≠nu$, $l_(mu nu)≠0$,
  ибо $b=p^(-1) q$. Так как $p$ — мономиальная матрица, то $det l_(mu mu)=0$.
  Следовательно, найдется еще такая пара $i,j$, $i≠j$, что $l_(i j)≠0$. Ясно,
  что одна из строк матрицы $l_(mu mu)$ и один из столбцов матрицы $l_(nu nu)$
  нулевые. Отсюда следует, что
  $ v(p-q)≥1+1+(u_1,u_1)+(u_2,u_2)=4, $
  где $u_1$ — некоторая строка матрицы $q_mu$, $u_2$ — столбец матрицы $q_nu$,
  $(u_i,u_i)$ — скалярный квадрат. Но
  $ v(p-q)=v(p^(-1)(p-q))=v(E_n-b). $
  Следовательно, $v(E_n-b)≥4$, что противоречит условию леммы.
]

#lemma[
  Пусть $a$ и $b$ — такие унитарные матрицы, принадлежащие некоторой
  периодической подгруппе группы $GL(n, CC)$, что $v(E_n-a)<1/2$, $v(E_n-b)<4$.
  Тогда $a b=b a$.
] <lem:complex-periodic-small-elements-commute>

#proof[
  Матрицы $a$ и $b$, в силу локальной конечности периодической линейной группы,
  порождают конечную группу $frak(G)$. Рассмотрим последовательность матриц из
  $frak(G)$:
  $ b_0,b_1,dots,b_k,dots, $ <eq:complex-periodic-iterated-commutators>
  #source(273, printed: 270)
  где $b_0=b$, $b_k=a b_(k-1) a^(-1) b_(k-1)^(-1)$, $k>0$. Положим
  $alpha=v(E_n-a)$. Тогда с помощью
  леммы~@lem:complex-periodic-commutator-norm-bound получим
  $ v(E_n-b_k)≤2v(E_n-a)v(E_n-b_(k-1))=2alpha v(E_n-b_(k-1)). $
  Отсюда
  $ v(E_n-b_k)≤(2alpha)^k v(E_n-b), quad k>0. $
  <eq:complex-periodic-geometric-contraction>
  Так как число различных матриц последовательности
  @eq:complex-periodic-iterated-commutators не больше порядка группы $frak(G)$,
  а в силу @eq:complex-periodic-geometric-contraction для любого $epsilon>0$
  можно найти такое $k=k(epsilon)$, что $v(E_n-b_k)<epsilon$, то для некоторого
  натурального $l$
  $ v(E_n-b_l)=0, quad b_l=E_n. $ <eq:complex-periodic-commutator-termination>
  С другой стороны, из @eq:complex-periodic-geometric-contraction получим
  $ v(E_n-b_k)<4 quad "при" k>0. $
  Отсюда и из @eq:complex-periodic-commutator-termination, применяя
  лемму~@lem:complex-periodic-central-small-commutator, найдем
  $ b_(l-1)=b_(l-2)=dots=b_1=E_n. $
]

=== Основная теорема <ss:complex-periodic-second-schur>

#theorem(title: [Вторая теорема Шура])[
  Периодическая подгруппа $Gamma$ группы $GL(n, CC)$ имеет абелев нормальный
  делитель $A$, индекс которого не больше некоторого числа $rho(n)$, зависящего
  лишь от $n$.
] <th:complex-periodic-second-schur>

#proof[
  Согласно теореме~@th:complex-periodic-unitarity можно считать, что
  $Gamma subset U(n)$. Положим теперь
  $ D={d | d in Gamma, v(E_n-d)<1/2}. $
  По лемме~@lem:complex-periodic-small-elements-commute элементы множества $D$
  попарно перестановочны. Следовательно, оно порождает абелеву подгруппу $A$
  группы $Gamma$. Если $d in D$, то, согласно формуле
  @eq:complex-periodic-unitary-norm-invariance, $g d g^(-1) in D$ для
  $g in Gamma$. Следовательно, $A$ — абелев нормальный делитель группы $Gamma$.
  Пусть $b$ и $c$ — представители двух различных смежных классов группы $Gamma$
  по $A$. Тогда
  $ v(b-c)≥1/2. $ <eq:complex-periodic-coset-separation>
  Действительно, пусть $v(b-c)<1/2$. Тогда
  $ v(E_n-b^(-1)c)=v(b(E_n-b^(-1)c))=v(b-c)<1/2, $
  #source(274, printed: 271)
  $b^(-1)c in D$, $b^(-1)c in A$. Последнее включение противоречит выбору матриц
  $b$ и $c$. Неравенство @eq:complex-periodic-coset-separation доказано.

  Будем теперь трактовать пространство матриц $CC_n$ как $2n^2$-мерное евклидово
  пространство $RR^(2n^2)$. Если $a,b in CC_n$,
  $ a=norm(alpha_(mu nu)), quad b=norm(beta_(mu nu)), $
  $
    alpha_(mu nu)=lambda_(mu nu)+i rho_(mu nu), quad
    beta_(mu nu)=sigma_(mu nu)+i tau_(mu nu),
  $
  то будем рассматривать матрицу $a$ как вектор пространства $RR^(2n^2)$ с
  координатами
  $
    lambda_(1 1),rho_(1 1),dots,lambda_(mu nu),rho_(mu nu),dots,
    lambda_(n n),rho_(n n),
  $
  а скалярное произведение векторов $a$ и $b$ зададим формулой
  $
    sum_(mu=1)^n sum_(nu=1)^n
    (lambda_(mu nu)sigma_(mu nu)+rho_(mu nu)tau_(mu nu)).
  $
  <eq:complex-periodic-real-inner-product>
  Из @eq:complex-periodic-real-inner-product следует, что скалярный квадрат
  матрицы $a$ в пространстве $CC_n$ совпадает с ее скалярным квадратом в
  пространстве $RR^(2n^2)$ и равен $v(a)$.

  Пусть теперь $B$ — полная система представителей смежных классов группы
  $Gamma$ по $A$. Так как $Gamma subset U(n)$, то, в силу формулы
  @eq:complex-periodic-unitary-norm, все точки множества $B$ лежат на сфере $S$
  радиуса $sqrt(n)$ в пространстве $RR^(2n^2)$. В силу неравенства
  @eq:complex-periodic-coset-separation для двух различных точек $b,c in B$
  $norm(b-c)≥1/2$. Отсюда вытекает, что $card B<rho(n)$, где $rho(n)$ — число,
  зависящее лишь от $n$, и значит,
  $ Gamma:A<rho(n). $
]

Из теоремы Шура вытекает следующая

#theorem(title: [Теорема Жордана])[
  Конечная подгруппа группы $GL(n, CC)$ обладает абелевым нормальным делителем,
  индекс которого меньше некоторого числа $rho(n)$, зависящего лишь от $n$.
] <th:complex-periodic-jordan>

Отметим еще очевидное следствие теоремы Шура:

_Периодическая неабелева простая подгруппа группы $GL(n, CC)$ конечна, ее
порядок меньше числа $rho(n)$._

Теорема Шура остается верной для периодических линейных групп над произвольным
полем нулевой характеристики. Но на случай полей простой характеристики теорема
Шура не распространяется. Существуют даже простые бесконечные периодические
линейные
#source(275, printed: 272)
группы. Например, пусть $Delta$ — бесконечное поле характеристики $2$,
алгебраическое над $GF(2)$. Тогда $G=SL(2, Delta)$ — периодическая бесконечная
простая группа. Действительно, группа $G$ — периодическая, ибо $Delta^*$ —
периодическая группа. Группа $G$ проста, так как
$ Z(G)=(E_2), quad G slash Z(G)=PSL(2, Delta). $
Можно привести столь же простой пример разрешимой периодической группы матриц, у
которой нет инвариантной абелевой подгруппы конечного индекса. Пусть $Delta$ —
бесконечное поле, алгебраическое над своим простым подполем $GF(p)$, а $G$ —
группа всех матриц вида
$ mat(delim: "[", alpha, beta; 0, gamma), $
где $alpha,gamma in Delta^*$, $beta in Delta$. Тогда, очевидно, $G$ — разрешимая
периодическая подгруппа группы $GL(2, Delta)$. Однако, как легко проверить, в
$G$ нет абелева нормального делителя конечного индекса.

Для полей простой характеристики Брауэр и Фейт [@bib:Brauer1966] доказали
следующий аналог теоремы Жордана:

_Пусть $p$ — простое число. Тогда существует целозначная функция $f_(p)(m,n)$
такая, что если $Delta$ — поле характеристики $p$, а $G$ — конечная подгруппа в
$GL(n, Delta)$, $p$-подгруппа Силова которой имеет порядок не больше $p^m$, то
$G$ обладает абелевым нормальным делителем $A$ с индексом_
$ G:A<f_(p)(m,n). $

В дальнейшем нам понадобится следующая

#theorem[
  Пусть $G$ — неприводимая конечная подгруппа группы $GL(n, CC)$, где $CC$ —
  поле комплексных чисел, а $A$ — абелев нормальный делитель группы $G$. Тогда
  индекс $G:A$ делится на $n$.
] <th:complex-periodic-abelian-index-divisibility>

Доказательство см., например, в книге Серра [@bib:Serre1970], стр. 62.
