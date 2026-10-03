#import "main-defs.typ": *
#import "statements.typ": *

#heading(level: 2)[Примитивные разрешимые группы. Ограниченность длины ряда
  коммутантов разрешимой линейной группы] <sec:primitive-solvable-linear-groups>

#heading(level: 3)[Абелев нормальный делитель примитивной разрешимой группы]
<ss:primitive-solvable-abelian-normal>

#source(189, printed: 186)
Пусть $Delta$ — произвольное поле, $G$ — примитивная разрешимая подгруппа группы
$GL(n, Delta)$, а $H$ — абелев нормальный делитель группы $G$.

#lemma[
  В $GL(n, Delta)$ есть разрешимая группа $frak(G)$, обладающая максимальным
  абелевым нормальным делителем $F$, такая, что $frak(G) supset G$,
  $F supset H$, $F$ является мультипликативной группой поля $K$, $K$ —
  расширение поля $Delta E_n$, $Delta E_n subset K subset Delta_n$, $K:Delta$
  делит число $n$.
] <lem:primitive-solvable-maximal-abelian-field>

#proof[
  Согласно теоремам Клиффорда (§~@sec:normal-subgroups-reducibility), $H$ вполне
  приводима и ее неприводимые части попарно эквивалентны. Если $m_1$ — степень
  неприводимой части группы $H$, то $m_1$ делит $n$, а линейная $Delta$-оболочка
  $[H]=Sigma_1$ есть поле, степень которого над $Delta$ равна $m_1$.

  Положим $H_1=Sigma_1^*$. Тогда для $g in G$
  $ g H_1 g^(-1)=H_1. $
  Следовательно,
  $ G_1=H_1 G $
  — разрешимая группа, а $H_1$ — ее абелев нормальный делитель. Если $H_1$ —
  максимальный абелев нормальный делитель в $G_1$, то лемма доказана, ибо в
  качестве $frak(G)$ можно взять $G_1$, в качестве $F$ — группу $H_1$. Если же
  $H_1$ содержится в другом абелевом нормальном делителе $H_1^prime$ группы
  $G_1$, то строим разрешимую группу
  $ G_2=H_2 G_1, $
  где
  $
    H_2=Sigma_2^*, quad Sigma_2=[H_1^prime], quad Sigma_2 supset Sigma_1,
    quad Sigma_2!=Sigma_1.
  $
  Если $H_2$ — максимальный абелев нормальный делитель группы $G_2$, то лемма
  доказана. Если же $H_2 subset H_2^prime$, где $H_2^prime$ — другой абелев
  нормальный делитель группы $G_2$, то строим группу
  $
    G_3=H_3 G_2, quad H_3=Sigma_3^*, quad Sigma_3=[H_2^prime],
    quad Sigma_3 supset Sigma_2, quad Sigma_3!=Sigma_2
  $
  #source(190, printed: 187)
  и т.~д. Так как степени полей $Sigma_1,Sigma_2,Sigma_3,dots.c$ суть делители
  числа $n$ и включения
  $ Sigma_1 subset Sigma_2 subset Sigma_3 subset dots.c $
  строгие, то процесс построения полей $Sigma_j$ конечен и для некоторого $j$
  группа
  $ H_j=Sigma_j^* $
  есть максимальный абелев нормальный делитель группы
  $ G_j=H_j G_(j-1). $
  Полагая
  $ frak(G)=G_j, quad F=H_j, $
  получим требуемое.
]

Пусть теперь $G$ — примитивная разрешимая подгруппа в $GL(n, Delta)$, обладающая
таким максимальным абелевым нормальным делителем $F$, что
$ F=K^*, quad Delta E_n subset K subset Delta_n, $
<eq:primitive-solvable-abelian-field>
$K$ — расширение поля $Delta E_n$, $K:Delta=m$, $m divides n$. Обозначим буквой
$V$ централизатор группы $F$ в $G$, а символом $cal(G)(K \/ Delta)$ — группу
всех автоморфизмов поля $K$, оставляющих неподвижным каждый элемент поля
$Delta E_n$. Тогда верна

#theorem[
  Фактор-группа $G \/ V$ изоморфна некоторой разрешимой подгруппе группы
  $cal(G)(K \/ Delta)$.
] <th:primitive-solvable-galois-quotient>

#proof[
  Рассмотрим отображение
  $ f:G->cal(G)(K \/ Delta), quad g arrow.r.bar sigma_g, $
  <eq:primitive-solvable-galois-map>
  где $sigma_g:K->K$, $sigma_(g)(x)=g x g^(-1)$, $x in K$. Так как $F=K^*$, то
  $Ker f=V$. Отсюда
  $ G \/ V ≅ Im f subset cal(G)(K \/ Delta). $
]

#corollary[
  $G:V<=K:Delta=m$.
] <cor:primitive-solvable-centralizer-index>

При рассмотрении группы $V$ пространство $Delta^n$, где она действует, удобно
трактовать как пространство размерности $r=n\/m$ над полем $K$. Так как каждый
элемент $v$ из $V$ перестановочен с каждым элементом $lambda$ из $K$, то
$V subset GL(r, K)$. Ясно, что $GL(r, K)$ есть централизатор группы $F$ в
$GL(n, Delta)$. В частности, если
$ K:Delta=n, $
#source(191, printed: 188)
то
$ F=K^*=GL(1, K)=V. $
Отсюда и из теоремы~@th:primitive-solvable-galois-quotient вытекает

#corollary[
  Если $K:Delta=n$, то $V=F$, а группа $G \/ F$ изоморфна разрешимой подгруппе
  группы $cal(G)(K \/ Delta)$, $G:F<=n$.
] <cor:primitive-solvable-full-field-centralizer>

#heading(level: 3)[Абелев нормальный делитель фактор-группы $G \/ F$]
<ss:primitive-solvable-abelian-quotient>

Здесь мы сохраняем обозначения первого пункта. Будем предполагать, что
$ V!=F. $ <eq:primitive-solvable-centralizer-nontrivial>
При условии @eq:primitive-solvable-centralizer-nontrivial фактор-группа $G \/ F$
обладает отличным от единицы абелевым нормальным делителем $A \/ F$,
содержащимся в $V \/ F$. Таким, например, будет предпоследний член ряда
коммутантов фактор-группы $V \/ F$.

Итак, пусть $A \/ F$ — неединичный абелев нормальный делитель фактор-группы
$G \/ F$, содержащийся в группе $V \/ F$.

#lemma[
  Центр группы $A$ совпадает с $F$.
] <lem:primitive-solvable-quotient-center>

#proof[
  $F subset A subset V$. Следовательно, $F$ содержится в центре $Z_1(A)$ группы
  $A$. С другой стороны, $Z_1(A)$ — абелев нормальный делитель в $G$. Так как
  $F$ — максимальный абелев нормальный делитель группы $G$, то $Z_1(A)=F$.
]

#lemma[
  (i) Порядок каждого элемента фактор-группы $A \/ F$ конечен и является
  делителем числа $r=n\/m$.

  (ii) Пусть $nu$ — порядок элемента $a F$ из $A \/ F$. Тогда классом элементов,
  сопряженных с $a$ в группе $A$, является следующая совокупность:
  $ a, gamma a, gamma^2 a, dots.c, gamma^(nu-1) a, $
  где $gamma$ — элемент порядка $nu$ из $K^*$. В группе $A$ найдется такой
  элемент $b$, что порядок коммутатора $(a,b)=a b a^(-1) b^(-1)$ равен $nu$.

  (iii) Коммутант $A'$ группы $A$ есть конечная циклическая группа, порядок
  которой совпадает с экспонентой группы $A \/ F$.
] <lem:primitive-solvable-quotient-commutators>

#proof[
  Для любых $a$ и $b$ из $A$
  $ a b=lambda b a, quad lambda in K^*, quad a^t b=lambda^t b a^t. $
  #source(192, printed: 189)
  Далее, $a b in GL(r, K)$,
  $ det(a b)=det(lambda b a)=lambda^r det(a b). $
  Следовательно,
  $ lambda^r=1, quad a^r b=b a^r. $
  <eq:primitive-solvable-commutator-exponent>
  Из @eq:primitive-solvable-commutator-exponent, в силу
  леммы~@lem:primitive-solvable-quotient-center, получаем
  $ a^r in F, quad (a F)^r=F. $
  Следовательно, порядок $nu$ элемента $a F$ является делителем числа $r$. (i)
  доказано.

  Если теперь $c,d in A$, то, очевидно,
  $ (a,c)(a,d)=(a,c d), quad (a,c)^r=1, quad (a,c) in K^*. $
  Следовательно, множество всех коммутаторов вида $(a,c)$, где $c$ пробегает
  группу $A$, а элемент $a$ фиксирован, есть конечная циклическая группа
  $(gamma)$. Пусть $tau$ — порядок группы $(gamma)$. Тогда для любого
  $c in A$
  $ (a^tau,c)=(a,c)^tau=1. $
  Следовательно,
  $ a^tau in F, quad (a F)^tau=F, quad nu divides tau. $
  С другой стороны,
  $ (a,c)^nu=(a^nu,c)=1, $
  значит, $tau divides nu$, $nu=tau$, т.~е. порядок элемента $gamma$ равен $nu$.
  Отсюда следует (ii). Действительно,
  $ c a c^(-1)=(c,a)a=gamma^t a. $
  С другой стороны, $(a,b)=gamma$ при некотором $b$.

  Остается доказать (iii). Из @eq:primitive-solvable-commutator-exponent
  следует, что $A'$ — конечная циклическая подгруппа группы $K^*$. Пусть теперь
  $nu_1$ — экспонента группы $A \/ F$. Тогда в $A$ есть такой элемент $a_1$, что
  порядок $a_1 F$ из $A \/ F$ равен $nu_1$. Для любого $a in A$ порядок $nu$
  элемента $a F in A \/ F$ делит число $nu_1$. Согласно (ii) для любого $c in A$
  порядок элемента $(a,c)=gamma^t$ делит число $nu$. Следовательно, для любой
  пары $u$ и $v$ из $A$
  $ (u,v)^(nu_1)=1. $
  #source(193, printed: 190)
  С другой стороны, в группе $A$ есть такой элемент $b_1$, что порядок элемента
  $gamma_1=(a_1,b_1)$ равен $nu_1$. Значит,
  $ gamma_1 in A', quad (u,v) in (gamma_1), quad A'=(gamma_1), $
  т.~е. порядок группы $A'$ равен $nu_1$.
]

Рассмотрим теперь линейную $K$-оболочку $[A]$ группы $A$.

#lemma[
  $A:F=[A]:K$.
] <lem:primitive-solvable-quotient-span-dimension>

#proof[
  Если $c_1,dots.c,c_k$ — линейно независимые над $K$ элементы группы $A$, то,
  очевидно, они принадлежат различным смежным классам $A$ по $F$. Пусть,
  обратно,
  $ d_1,dots.c,d_mu $ <eq:primitive-solvable-coset-representatives>
  — представители $mu$ различных смежных классов группы $A$ по $F$. Покажем, что
  они линейно независимы над $K$. Для любого элемента $a$ группы
  $A$
  $ a d_j a^(-1)=f_j d_j, quad f_j in F, $
  <eq:primitive-solvable-conjugation-characters>
  причем при $i!=j$ найдется такой элемент $a in A$, что в
  @eq:primitive-solvable-conjugation-characters $f_i!=f_j$. Действительно, пусть
  $f_i=f_j$ для каждого $a in A$, т.~е.
  $
    a d_i a^(-1) d_i^(-1)=a d_j a^(-1) d_j^(-1),
    quad (a,d_j^(-1) d_i)=1.
  $
  Отсюда следует, что $d_j^(-1) d_i in F$, $d_i in d_j F$, ибо $F$ — центр
  группы $A$. Последнее противоречит выбору элементов
  @eq:primitive-solvable-coset-representatives. Пусть теперь система
  @eq:primitive-solvable-coset-representatives линейно зависима над $K$ и
  $ lambda_1 d_1+dots.c+lambda_mu d_mu=0, quad lambda_i in K, $
  <eq:primitive-solvable-minimal-linear-relation>
  — нетривиальное соотношение с наименьшим из возможных количеством ненулевых
  коэффициентов. Можно считать, что $lambda_1,lambda_2!=0$. Пусть $a$ — такой
  элемент группы $A$, что
  $ a d_1 a^(-1) d_1^(-1)=f_1!=f_2=a d_2 a^(-1) d_2^(-1). $
  Тогда из @eq:primitive-solvable-minimal-linear-relation получим
  $
    f_1(lambda_1 d_1+dots.c+lambda_mu d_mu)
    -a(lambda_1 d_1+dots.c+lambda_mu d_mu)a^(-1)=0, \
    lambda_2(f_1-f_2)d_2+dots.c+lambda_(mu)(f_1-f_mu)d_mu=0, \
    lambda_2(f_1-f_2)!=0.
  $
  #source(194, printed: 191)
  Последнее противоречит выбору соотношения
  @eq:primitive-solvable-minimal-linear-relation. Теперь уже легко доказать
  лемму. Пусть
  $ u_1,dots.c,u_k $ <eq:primitive-solvable-span-basis>
  — максимальная линейно независимая над $K$ система элементов группы $A$. Тогда
  @eq:primitive-solvable-span-basis есть $K$-базис алгебры $[A]$, все элементы
  @eq:primitive-solvable-span-basis принадлежат различным классам группы $A$ по
  $F$. С другой стороны, в силу предыдущего замечания,
  @eq:primitive-solvable-span-basis — полная система представителей смежных
  классов группы $A$ по $F$.
]

Так как $A subset GL(r, K)$, $[A] subset K_r$, то из
леммы~@lem:primitive-solvable-quotient-span-dimension вытекает
$ A:F=[A]:K<=r^2=n^2/m^2. $ <eq:primitive-solvable-abelian-quotient-bound>

#theorem[
  В группе $A$ есть пары элементов $a_1,b_1,a_2,b_2,dots.c,a_t,b_t$, обладающие
  следующими свойствами:

  (i) $(a_i,b_i)=epsilon_i$ — элемент группы $F$ порядка $nu_i$,
  $nu_(i+1) divides nu_i$;

  (ii) элементы, принадлежащие двум разным парам, перестановочны;

  (iii) каждый элемент $a$ группы $A$ единственным образом представляется в виде
  $a=f a_1^(alpha_1) b_1^(beta_1) dots.c a_t^(alpha_t) b_t^(beta_t)$, $f in F$,
  $0<=alpha_i<nu_i$, $0<=beta_i<nu_i$.
] <th:primitive-solvable-symplectic-pairs>

#proof[
  Пусть $nu_1$ — наибольшее число среди порядков элементов группы $A \/ F$.
  Тогда, согласно лемме~@lem:primitive-solvable-quotient-commutators, в группе
  $A$ есть такая пара элементов $a_1,b_1$, что $(a_1,b_1)=epsilon_1$ — элемент
  порядка $nu_1$. Группу $A$ можно представить в виде
  $ A=(a_1)(b_1)A_1, $ <eq:primitive-solvable-first-pair-decomposition>
  где $A_1$ — централизатор множества ${a_1,b_1}$ в $A$. В самом деле, число
  элементов группы $A$, сопряженных с $a_1$, равно $nu_1$. Следовательно,
  $ A:A_1<=nu_1^2. $
  С другой стороны, $nu_1^2$ произведений $a_1^(alpha_1) b_1^(beta_1)$,
  $0<=alpha_1<nu_1$, $0<=beta_1<nu_1$, принадлежат различным смежным классам
  группы $A$ по $A_1$, поскольку
  $
    (a_1^(alpha_1) b_1^(beta_1),b_1)=epsilon_1^(alpha_1),
    quad (a_1,a_1^(alpha_1) b_1^(beta_1))=epsilon_1^(beta_1).
  $
  #source(195, printed: 192)
  Следовательно,
  $ A:A_1=nu_1^2 $
  и верно @eq:primitive-solvable-first-pair-decomposition.

  Если группа $A_1$ абелева, то
  $ A_1=F, quad A=(a_1)(b_1)F $
  и теорема доказана. Пусть $A_1!=F$, а $nu_2$ — наибольшее число среди порядков
  элементов фактор-группы $A_1 \/ F$. В силу выбора числа $nu_1$ имеем
  $nu_2 divides nu_1$. Согласно
  лемме~@lem:primitive-solvable-quotient-commutators и равенству
  @eq:primitive-solvable-first-pair-decomposition в группе $A_1$ есть такая пара
  элементов $a_2,b_2$, что $(a_2,b_2)=epsilon_2$, $epsilon_2$ — элемент группы
  $F$ порядка $nu_2$. Тогда
  $ A_1=(a_2)(b_2)A_2, $
  где $A_2$ — централизатор множества ${a_1,b_1,a_2,b_2}$ в группе $A$. Отсюда
  $ A=(a_1)(b_1)(a_2)(b_2)A_2, $
  причем элементы $a_1^(alpha_1) b_1^(beta_1) a_2^(alpha_2) b_2^(beta_2)$,
  $0<=alpha_i<nu_i$, $0<=beta_i<nu_i$, $i=1,2$, принадлежат различным смежным
  классам группы $A$ по $A_2$. Так как $A \/ F$ — конечная группа, то после
  конечного числа шагов мы придем к равенству
  $ A=(a_1)(b_1)dots.c(a_t)(b_t)F, $
  где элементы $a_1^(alpha_1) b_1^(beta_1) dots.c a_t^(alpha_t) b_t^(beta_t)$,
  $0<=alpha_i<nu_i$, $0<=beta_i<nu_i$, $i=1,dots.c,t$, лежат в разных смежных
  классах группы $A$ по $F$.
]

#corollary[
  $A:F=nu_1^2 dots.c nu_t^2$.
] <cor:primitive-solvable-abelian-quotient-square-order>

#heading(level: 3)[Конечность индекса максимального абелева нормального
  делителя]
<ss:primitive-solvable-abelian-index>

До сих пор мы считали, что $A \/ F$ — произвольный отличный от единицы абелев
нормальный делитель группы $G \/ F$, содержащийся в $V \/ F$. Пусть теперь
$A \/ F$ — такая подгруппа в $G \/ F$, что выполняются три следующих условия:

+ $A \/ F$ — абелев нормальный делитель группы $G \/ F$;
+ $A \/ F subset V \/ F$;
+ группа $A \/ F$ максимальна среди подгрупп группы $G \/ F$, обладающих
  свойствами 1) и 2).

Тогда справедлива

#theorem[
  Группа $A \/ F$ совпадает со своим централизатором в группе $V \/ F$.
] <th:primitive-solvable-quotient-self-centralizing>

#proof[
  #source(196, printed: 193)
  Пусть $B \/ F$ — централизатор $A \/ F$ в $V \/ F$, а $C$ — централизатор $A$
  в $V$. Так как $A \/ F$ — нормальный делитель в $G \/ F$, то $B$ — нормальный
  делитель группы $G$. Очевидно, выполняются следующие включения:
  $B supset C supset F$. Покажем сперва, что
  $ B=A C. $ <eq:primitive-solvable-quotient-centralizer-factorization>
  Для $a in A$ и $b in B$, очевидно, $(a,b) in F$. В частности, $(a_j,b) in F$,
  $(b,b_j) in F$, где $a_j,b_j$ — элементы $A$, обладающие свойствами (i), (ii),
  (iii), сформулированными в теореме~@th:primitive-solvable-symplectic-pairs.
  Далее, так как $a_j^(nu_j),b_j^(nu_j) in F$, то
  $
    (a_j^(nu_j),b)=(a_j,b)^(nu_j)=1,
    quad (b,b_j^(nu_j))=(b,b_j)^(nu_j)=1.
  $
  Следовательно,
  $ (a_j,b)=epsilon_j^(beta_j), quad (b,b_j)=epsilon_j^(alpha_j), $
  где $j=1,dots.c,t$, $0<=beta_j<nu_j$, $0<=alpha_j<nu_j$. С другой стороны,
  элемент
  $a=a_1^(alpha_1) b_1^(beta_1) dots.c a_t^(alpha_t) b_t^(beta_t)$
  удовлетворяет условиям
  $
    (a_j,a)=epsilon_j^(beta_j), quad (a,b_j)=epsilon_j^(alpha_j),
    quad j=1,dots.c,t.
  $
  Отсюда
  $ (a_j,a^(-1)b)=(a^(-1)b,b_j)=1, $
  где $j=1,dots.c,t$; следовательно, $a^(-1)b in C$, $b in a C$, $B subset A C$,
  что влечет @eq:primitive-solvable-quotient-centralizer-factorization.

  Пусть теперь $B \/ F!=A \/ F$. Тогда предпоследний член $D \/ A$ ряда
  коммутантов группы $B \/ A$ отличен от единицы. $D \/ A$ — абелев нормальный
  делитель в $G \/ A$, но группа $D \/ F$ не может быть абелевой в силу
  максимальности группы $A \/ F$. Следовательно, группа $D$ содержит такие
  элементы $d,d_1$, что
  $ (d,d_1) in.not F. $ <eq:primitive-solvable-centralizer-contradiction>
  Согласно @eq:primitive-solvable-quotient-centralizer-factorization
  $ d=a c, quad d_1=a'c', quad a,a' in A, quad c,c' in C. $
  Следовательно, $(d,d_1)=(a,a')(c,c') in C$. Так как $(d,d_1) in A$, то
  $ (d,d_1) in A inter C=F, $
  что противоречит @eq:primitive-solvable-centralizer-contradiction.
]

#source(197, printed: 194)
#corollary[
  Централизатор группы $A$ в группе $V$ совпадает с $F$.
] <cor:primitive-solvable-a-centralizer-in-v>

#corollary[
  Централизатор группы $A$ в $G$ совпадает с $F$.
] <cor:primitive-solvable-a-centralizer-in-g>

#theorem[
  $ G:F<=rho(n)=n^2(n^2-1)(n^2-2)dots.c(n^2-2^(l-1)), $
  <eq:primitive-solvable-abelian-index-bound>
  где $l=[2 log_2 n]$.
] <th:primitive-solvable-abelian-index-bound>

#proof[
  Возможны два случая: $V=F$ и $V!=F$. В первом случае, в силу
  теоремы~@th:primitive-solvable-galois-quotient,
  $ G:F<=m<=n<=rho(n). $
  Во втором случае
  $ G:F=(G:V)(V:A)(A:F). $ <eq:primitive-solvable-index-factorization>
  Оценим индекс $V:A=(V:F):(A:F)$. Согласно
  теореме~@th:primitive-solvable-quotient-self-centralizing группа $A \/ F$
  совпадает со своим централизатором в $V \/ F$. Следовательно, фактор-группа
  $(V \/ F) \/ (A \/ F)$ изоморфна некоторой разрешимой подгруппе группы
  $Aut(A \/ F)$. Так как $card(A \/ F)<=r^2=n^2/m^2$, то
  $ card Aut(A \/ F)<=(r^2-1)(r^2-2)dots.c(r^2-2^(k-1)), $
  где $k=[2 log_2 r]$. Отсюда и из @eq:primitive-solvable-index-factorization
  получим
  $
    G:F<=m(r^2-1)(r^2-2)dots.c(r^2-2^(k-1)) n^2/m^2= \
    =n^2/m (r^2-1)dots.c(r^2-2^(k-1))<=rho(n).
  $
]

#theorem[
  Всякая примитивная разрешимая подгруппа $frak(G)$ группы $GL(n, Delta)$
  обладает абелевым нормальным делителем, индекс которого не больше числа
  $rho(n)$ (см. @eq:primitive-solvable-abelian-index-bound). Индекс
  максимального абелева нормального делителя группы $frak(G)$ не больше
  $rho(n)$.
] <th:primitive-solvable-uniform-abelian-index>

#proof[
  Пусть $frak(H)$ — максимальный абелев нормальный делитель группы $frak(G)$.
  Согласно лемме~@lem:primitive-solvable-maximal-abelian-field, группа $frak(G)$
  содержится в разрешимой группе $G$, максимальный абелев нормальный делитель
  $F$ которой есть мультипликативная группа поля $K$, а $frak(H) subset F$. Так
  как
  $
    frak(G)F:F<=G:F<=rho(n), quad
    frak(G)F:F=frak(G):(frak(G) inter F),
  $
  то
  $ frak(G):(frak(G) inter F)<=rho(n). $
  #source(198, printed: 195)
  Очевидно, $frak(G) inter F$ — абелев нормальный делитель группы $frak(G)$. Так
  как $frak(H) subset F$, то $frak(G) inter F supset frak(H)$. Из максимальности
  $frak(H)$ тогда следует $frak(G) inter F=frak(H)$. Значит,
  $frak(G):frak(H)<=rho(n)$.
]

#theorem[
  Неприводимая разрешимая подгруппа группы $GL(n, Delta)$ обладает абелевым
  нормальным делителем, индекс которого не больше числа $rho_1(n)$, зависящего
  только от $n$.
] <th:irreducible-solvable-uniform-abelian-index>

#proof[
  В силу теоремы~@th:primitive-solvable-uniform-abelian-index надо рассматривать
  лишь импримитивные неприводимые разрешимые подгруппы группы $GL(n, Delta)$.
  Пусть $frak(G)$ — импримитивная неприводимая разрешимая подгруппа в
  $GL(n, Delta)$. Тогда, согласно
  теореме~@th:solvable-imprimitive-wreath-reduction, мы можем считать, что
  $frak(G)$ — подгруппа сплетения $overline(G) Wr Gamma$, где $overline(G)$ —
  примитивная разрешимая подгруппа группы $GL(m_1, Delta)$, а $Gamma$ —
  транзитивная разрешимая подгруппа в $S_(k_1)$, $k_1 m_1=n$. Ввиду
  теоремы~@th:primitive-solvable-uniform-abelian-index $overline(G)$ обладает
  абелевым нормальным делителем, индекс которого не превышает числа $rho(m_1)$.
  Следовательно, прямое произведение $k_1$ экземпляров группы $overline(G)$
  обладает абелевым нормальным делителем, индекс которого не больше числа
  $(rho(m_1))^(k_1)$. Отсюда следует, что $overline(G) Wr Gamma$ обладает
  абелевым нормальным делителем, индекс которого не превышает числа
  $ k_1! (rho(m_1))^(k_1)<n!rho(n)^n=rho_1(n). $
  Так как $frak(G)$ — подгруппа в $overline(G) Wr Gamma$, то $frak(G)$ тоже
  обладает абелевым нормальным делителем, индекс которого не больше $rho_1(n)$.
]

#theorem(title: [Мальцев @bib:Malcev1951, Колчин @bib:Kolchin1948])[
  Разрешимая подгруппа группы $GL(n, Sigma)$, где $Sigma$ — алгебраически
  замкнутое поле, обладает таким нормальным делителем $N$, что индекс $N$ не
  больше числа $rho_2(n)$, зависящего только от $n$, а матрицы из $N$
  одновременным трансформированием приводятся к треугольному виду.
] <th:solvable-linear-finite-index-triangularization>

#proof[
  В силу теоремы~@th:irreducible-solvable-uniform-abelian-index, алгебраической
  замкнутости поля $Sigma$ и теоремы~@th:clifford-second неприводимая разрешимая
  подгруппа группы $GL(n, Sigma)$ обладает нормальным делителем, индекс которого
  не больше $rho_1(n)$, а матрицы которого одновременно трансформируются к
  диагональному виду. Отсюда и вытекает
  теорема~@th:solvable-linear-finite-index-triangularization.
]

#heading(level: 3)[Ограниченность длины ряда коммутантов]
<ss:solvable-linear-derived-length-bound>

#source(199, printed: 196)
#theorem(title: [Цассенхауз @bib:Zassenhaus1938])[
  Пусть $Delta$ — произвольное поле. Длина ряда коммутантов любой разрешимой
  подгруппы $frak(G)$ группы $GL(n, Delta)$ не превышает некоторого числа
  $l(n)$, зависящего только от $n$.
] <th:zassenhaus-solvable-linear-derived-bound>

#proof[
  Пусть $lambda(frak(G))$ — длина ряда коммутантов группы $frak(G)$. Если группа
  $frak(G)$ примитивна, то, в силу
  теоремы~@th:primitive-solvable-uniform-abelian-index, в $frak(G)$ есть абелев
  нормальный делитель $frak(H)$ такой, что $frak(G):frak(H)<=rho(n)$.
  Следовательно,
  $ lambda(frak(G))<=[log_2 rho(n)]+1=l_1(n). $
  <eq:primitive-solvable-length-bound>
  Пусть теперь $frak(G)$ — неприводимая импримитивная подгруппа в
  $GL(n, Delta)$. Тогда, согласно
  теореме~@th:solvable-imprimitive-wreath-reduction, $frak(G)$ — подгруппа
  сплетения $overline(G) Wr Gamma$, где $overline(G)$ — примитивная разрешимая
  подгруппа в $GL(n k_1^(-1), Delta)$, а $Gamma$ — транзитивная разрешимая
  подгруппа симметрической группы $S_(k_1)$. Следовательно,
  $
    lambda(frak(G))<=lambda(overline(G) Wr Gamma)
    <=lambda(overline(G))+lambda(Gamma) \
    <=[log_2 k_1!]+[log_2 rho(n/k_1)]+1.
  $
  Отсюда
  $ lambda(frak(G))<=[log_2 n!]+[log_2 rho(n)]+1=l_2(n). $
  <eq:irreducible-solvable-derived-length-bound>
  Пусть, наконец, $frak(G)$ — приводимая разрешимая подгруппа группы
  $GL(n, Delta)$. Тогда матрицы из $frak(G)$ можно одновременно привести к виду
  @eq:solvable-reducible-block-form из §~@sec:reducible-solvable-groups. В силу
  теоремы~@th:block-unitriangular-derived-length можно написать
  $ lambda(frak(G))<=[log_2(k-1)]+1+lambda(Im gamma_j), $
  где $gamma_j$ — некоторая неприводимая часть группы $frak(G)$, степень
  $gamma_j$ равна $n_j<n$. В силу
  @eq:irreducible-solvable-derived-length-bound
  $ lambda(Im gamma_j)<=l_2(n_j)<=l_2(n). $
  Следовательно,
  $
    lambda(frak(G))<=[log_2(k-1)]+1+l_2(n)
    <=[log_2(n-1)]+1+l_2(n)= \
    =[log_2(n-1)]+[log_2 n!]+[log_2 rho(n)]+2=l(n).
  $
  <eq:solvable-linear-derived-length-bound>
  при $n>1$; полагаем $l(1)=1$. Из
  @eq:primitive-solvable-length-bound–@eq:solvable-linear-derived-length-bound
  для любой разрешимой подгруппы $frak(G)$ группы $GL(n, Delta)$ имеем
  $lambda(frak(G))<=l(n)$.
]

Заметим, что формула @eq:solvable-linear-derived-length-bound дает весьма грубую
оценку $lambda(frak(G))$ разрешимой подгруппы $frak(G)$ группы $GL(n, Delta)$.
#source(200, printed: 197)
Дж.~Диксон в @bib:Dixon1968 доказывает, что
$ lambda(frak(G))<=n+2. $ <eq:dixon-solvable-derived-length-bound>

Группа $G$ называется _локально разрешимой_, если любое ее конечное подмножество
элементов порождает разрешимую подгруппу группы $G$.

#theorem(title: [Цассенхауз @bib:Zassenhaus1938])[
  Пусть $Delta$ — произвольное поле. Тогда любая локально разрешимая подгруппа
  $frak(G)$ группы $GL(n, Delta)$ разрешима.
] <th:zassenhaus-locally-solvable-linear>

#proof[
  Для произвольной группы $G$ индуктивно введем коммутаторы $D^j$, положив
  $
    D^1 (g_1,g_2)=g_1 g_2 g_1^(-1) g_2^(-1), \
    D^j=D^j (g_1,dots.c,g_(2^j))= \
    =D^1 (D^(j-1)(g_1,dots.c,g_(2^(j-1))),
      D^(j-1)(g_(2^(j-1)+1),dots.c,g_(2^j))),
  $
  $j>1$, $g_i in G$. Пусть $k$ — натуральное число. _Группа $G$ тогда и только
  тогда разрешима и $lambda(G)<=k$, когда_
  $ D^k=1 $ <eq:solvable-derived-commutator-identity>
  _для любых $2^k$ элементов из $G$._ Действительно, если $lambda(G)<=k$, то,
  очевидно, равенство @eq:solvable-derived-commutator-identity верно. Пусть
  теперь для любых $2^k$ элементов группы $G$ имеет место
  @eq:solvable-derived-commutator-identity. При $k=1$ группа $G$ абелева и
  $lambda(G)<=1$. Пусть $k>1$ и для $k-1$ утверждение доказано. Рассмотрим
  подгруппу $N$ группы $G$, порождаемую всеми $D^(k-1)$. Очевидно, $N$ — абелев
  нормальный делитель группы $G$. Для любых $2^(k-1)$ элементов фактор-группы
  $G \/ N$ имеем $D^(k-1)=1$. Следовательно,
  $ lambda(G \/ N)<=k-1, quad lambda(G)<=k. $
  Теперь нетрудно доказать теорему.

  По условию любая подгруппа $frak(H)$ группы $frak(G)$, порожденная конечным
  множеством ее элементов, разрешима. По
  теореме~@th:zassenhaus-solvable-linear-derived-bound
  $lambda(frak(H))<=l(n)=l$. Следовательно, для любых $2^l$ элементов группы
  $frak(G)$
  $ D^l=1. $
  Отсюда $lambda(frak(G))<=l$.
]

#theorem[
  Любая разрешимая подгруппа $frak(G)$ группы $GL(n, Delta)$ содержится в
  некоторой максимальной разрешимой подгруппе группы $GL(n, Delta)$.
] <th:solvable-linear-maximal-overgroup>

#proof[
  #source(201, printed: 198)
  $frak(G)$ содержится в максимальной локально разрешимой подгруппе $frak(G)_1$
  группы $GL(n, Delta)$. По теореме~@th:zassenhaus-locally-solvable-linear
  $frak(G)_1$ разрешима.
]

_Разрешимым радикалом_ группы $G$ называется ее максимальный разрешимый
нормальный делитель.

Так как произведение двух разрешимых нормальных делителей группы есть разрешимый
нормальный делитель, то группа либо вовсе не имеет радикала, либо имеет
единственный радикал.

#theorem[
  Подгруппа $frak(G)$ группы $GL(n, Delta)$ имеет разрешимый радикал.
] <th:linear-solvable-radical-existence>

#proof[
  Пусть $frak(M)$ — класс всех разрешимых нормальных делителей группы $frak(G)$.
  Совокупность $frak(N)$ всех произведений вида
  $ a_1 a_2 dots.c a_r, quad a_j in H_j in frak(M) $
  является, очевидно, нормальным делителем группы $frak(G)$. Каждое конечное
  множество элементов из $frak(N)$ содержится в произведении конечного множества
  групп $H in frak(M)$. Следовательно, $frak(N)$ — локально разрешимая подгруппа
  в $GL(n, Delta)$. По теореме~@th:zassenhaus-locally-solvable-linear $frak(N)$
  — разрешимый нормальный делитель в $frak(G)$. Очевидно, для $H in frak(M)$,
  $H subset frak(N)$. Следовательно, $frak(N)$ — разрешимый радикал группы
  $frak(G)$.
]
