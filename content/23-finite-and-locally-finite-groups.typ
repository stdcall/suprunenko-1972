#import "main-defs.typ": *
#import "statements.typ": *

#source(256, printed: 253)

#heading(level: 2)[
  Условия конечности линейной группы. Локальная конечность группы матриц над
  полем
] <sec:finite-and-locally-finite-groups>

=== След матрицы <ss:finite-groups-matrix-trace>

Пусть $Delta$ — произвольное поле. Рассмотрим отображение
$
  tr: Delta_n arrow Delta, quad
  a = norm(a_(i j)) arrow.r.bar sum_(nu=1)^n a_(nu nu).
$
<eq:finite-groups-trace-definition>
Элемент $tr a in Delta$ называется _следом матрицы_ $a$.

Как видно из @eq:finite-groups-trace-definition, _отображение_ $tr$ _линейно_,
т. е. для $a,b in Delta_n$, $lambda,mu in Delta$
$ tr(lambda a + mu b) = lambda tr(a) + mu tr(b). $
Очевидно, что
$ tr(a b) = tr(b a), $
следовательно, для $c in GL(n, Delta)$
$ tr(c b c^(-1)) = tr b. $

Заметим, в частности, что _в $n^2$-мерном унитарном пространстве матриц_ $CC_n$
_со скалярным умножением_
$
  (a,b) = sum_(i,j=1)^n alpha_(i j) overline(beta)_(i j), quad
  a = norm(alpha_(i j)), quad b = norm(beta_(i j))
$
_имеет место равенство_
$ (a,b) = tr(a b^*), $ <eq:finite-groups-trace-inner-product>
_где $b^* = norm(beta_(i j)^*)$, $beta_(i j)^* = overline(beta)_(j i)$._
#source(257, printed: 254) _Если $u$ — унитарная матрица,_
$ a_1 = u a u^(-1), quad b_1 = u b u^(-1), $
_то, в силу формулы_ @eq:finite-groups-trace-inner-product,
$ (a_1,b_1) = (a,b). $

#heading(level: 3)[Критерий Бернсайда конечности линейной группы]
<ss:finite-groups-burnside-criterion>
#idx(
  "Критерий Бернсайда конечности линейной группы",
  target: <ss:finite-groups-burnside-criterion>,
)

#lemma(title: [Бернсайд [@bib:Burnside1905]])[
  Пусть $Delta$ — произвольное поле, $frak(G)$ — абсолютно неприводимая
  подгруппа группы $GL(n, Delta)$, а $tr(frak(G))$ — конечное множество мощности
  $m$. Тогда $frak(G)$ — конечная группа,
  $ card frak(G) ≤ m^(n^2). $ <eq:finite-groups-trace-order-bound>
] <lem:finite-groups-finite-traces>

#proof[
  Группа $frak(G)$ абсолютно неприводима, поэтому в ней есть $n^2$ линейно
  независимых матриц
  (следствие~@cor:linear-representations-independent-matrices)
  $
    a_nu = norm(a_(i j)^nu), quad a_(i j)^nu in Delta, quad
    nu = 1,2,dots,n^2.
  $ <eq:finite-groups-independent-matrices>
  Для $x = norm(x_(i j)) in frak(G)$ имеем
  $
    tr(a_nu x) = sum_(i,j=1)^n a_(i j)^nu x_(j i)
    = tau_nu in tr(frak(G)).
  $ <eq:finite-groups-trace-system>
  Так как матрицы @eq:finite-groups-independent-matrices линейно независимы, то
  при фиксированных $tau_1,dots,tau_(n^2)$ система
  @eq:finite-groups-trace-system имеет единственное решение $x = norm(x_(i j))$.
  Следовательно, верно неравенство @eq:finite-groups-trace-order-bound.
]

Из леммы~@lem:finite-groups-finite-traces следует

#lemma[
  Если порядки всех элементов абсолютно неприводимой подгруппы $frak(G)$ группы
  $GL(n, Delta)$ ограничены некоторым числом $mu$, то $frak(G)$ — конечная
  группа, порядок которой меньше некоторого числа $nu(mu, n)$, зависящего лишь
  от $mu$ и $n$.
] <lem:finite-groups-bounded-exponents-irreducible>

#proof[
  Корни характеристических полиномов матриц из группы $frak(G)$ суть корни
  некоторой фиксированной, зависящей от числа $mu$, степени из единицы. Поэтому
  $tr frak(G)$ — конечное множество, число элементов которого ограничено числом,
  зависящим от $n$ и $mu$.
]

#theorem(title: [Критерий Бернсайда конечности линейной группы])[
  Если $frak(G)$ — подгруппа группы $GL(n, Delta)$ над произвольным полем
  $Delta$, порядки элементов которой
  #source(258, printed: 255)
  не делятся на $char Delta$ и ограничены некоторым числом $mu$, то $frak(G)$ —
  конечная группа, порядок которой меньше некоторого числа $N(mu,n)$, зависящего
  лишь от $n$ и $mu$.
] <th:finite-groups-burnside-criterion>

#proof[
  Пусть $Omega$ — алгебраически замкнутое расширение поля $Delta$. Будем
  трактовать группу $frak(G)$ как подгруппу группы $GL(n, Omega)$. В подходящем
  базисе пространства $V$ над полем $Omega$ матрицы группы $frak(G)$ имеют вид
  $
    g = mat(
      delim: "[",
      a_1 (g), a_(1 2)(g), dots, a_(1 k)(g);
      0, a_2 (g), dots, a_(2 k)(g);
      dots, dots, dots, dots;
      0, 0, dots, a_k (g)
    ) = mat(delim: "[", a_1 (g), *; 0, A_2(g)),
  $ <eq:finite-groups-block-triangular>
  где $gamma_nu: g arrow.r.bar a_nu (g)$, $nu=1,dots,k$, — неприводимые
  представления группы $frak(G)$. Введем гомоморфизм
  $
    gamma: frak(G) arrow overline(frak(G)), quad
    g arrow.r.bar diag[a_1 (g),dots,a_k (g)]
  $ <eq:finite-groups-diagonal-map>
  и рассмотрим $Ker gamma$. Если отличная от $E_n$ матрица имеет специальную
  треугольную форму, то порядок ее либо бесконечен, либо равен $p^alpha$, где
  $p=char Delta$. Поэтому $Ker gamma=(E_n)$, $gamma$ — изоморфизм. Отсюда и из
  леммы~@lem:finite-groups-bounded-exponents-irreducible вытекает критерий.
]

Простым обобщением критерия Бернсайда является следующая

#theorem[
  Пусть $Delta$ — произвольное поле, $Gamma$ — подгруппа группы $GL(n, Delta)$,
  и пусть есть такое натуральное число $k$, что $char Delta divides.not k$ и для
  всякого элемента $a$ группы $Gamma$ $a^k in Delta^* E_n$. Тогда порядок
  фактор-группы $Gamma slash (Gamma inter Delta^* E_n)$ не превышает некоторого
  числа $mu(k, n)$, зависящего лишь от $k$ и $n$.
] <th:finite-groups-projective-bounded-exponent>

#proof[
  Будем трактовать группу $Gamma$ как подгруппу группы $GL(n, Omega)$, где
  $Omega$ — алгебраически замкнутое расширение поля $Delta$.
  $ Omega^* E_n inter Gamma = Delta^* E_n inter Gamma. $
  <eq:finite-groups-scalar-intersection>
  Пусть теперь $G=Gamma Omega^* E_n$, $H$ — ядро гомоморфизма
  $det: G arrow Omega^*$. Так как поле $Omega$ алгебраически замкнуто, то для
  любого элемента $g$ группы $G$ в группе $Omega^*$ есть такое $rho$, что
  $rho^(-1) g in H$. Следовательно, $G=H Omega^* E_n$. Если $h in H$, то
  $ h^k = lambda E_n, quad lambda in Omega^*, quad lambda^n = 1. $
  #source(259, printed: 256)
  Положим
  $ nu=n, quad "если" char Delta=0, $
  $ nu=n p^(-alpha), quad (nu,p)=1, quad "если" char Delta=p>0. $
  Тогда $h^(k nu)=E_n$. Согласно критерию Бернсайда $card H<N(k nu,n)$. Далее,
  $
    G slash Omega^* E_n = H Omega^* E_n slash Omega^* E_n
    ≃ H slash (H inter Omega^* E_n).
  $
  Следовательно,
  $ G:Omega^* E_n ≤ n N(k nu,n)=mu(k, n). $
  Так как
  $
    Gamma slash (Gamma inter Omega^* E_n)
    ≃ Gamma Omega^* E_n slash Omega^* E_n = G slash Omega^* E_n,
  $
  то, в силу @eq:finite-groups-scalar-intersection,
  $ Gamma:(Gamma inter Delta^* E_n) ≤ mu(k, n). $
]

#theorem(
  part: "а",
  continuation-of: [@th:finite-groups-projective-bounded-exponent],
)[
  Пусть $Delta$ — произвольное поле, $Gamma$ — неприводимая подгруппа группы
  $GL(n, Delta)$, пусть, далее, существует такое натуральное число $k$, что
  $char Delta divides.not k$ и для любого элемента $a$ группы $Gamma$ элемент
  $a^k$ принадлежит ее центру $Z$. Тогда
  $ Gamma:Z ≤ mu(k, n). $ <eq:finite-groups-center-index-bound>
] <th:finite-groups-central-bounded-exponent>

#proof[
  Так как группа $Gamma$ неприводима, то $Z subset Sigma^*$, где
  $Sigma=[Z]_Delta$ — расширение поля $Delta$, $Sigma:Delta=m$, $m divides n$.
  Следовательно, группу $Gamma$ можно трактовать как подгруппу в $GL(r, Sigma)$,
  $r=n m^(-1)$. Согласно теореме~@th:finite-groups-projective-bounded-exponent
  $ Gamma:(Gamma inter Sigma^* E_r) ≤ mu(k, r) ≤ mu(k, n). $
  Очевидно, $Gamma inter Sigma^* E_r=Z$, значит, верно
  @eq:finite-groups-center-index-bound.
]

#theorem(title: [Второй критерий Бернсайда])[
  Пусть $Delta$ — произвольное поле, а $frak(G)$ — подгруппа группы
  $GL(n, Delta)$, имеющая лишь конечное число классов сопряженных элементов.
  Тогда группа $frak(G)$ конечна.
] <th:finite-groups-finitely-many-conjugacy-classes>

#proof[
  Будем трактовать группу $frak(G)$ как подгруппу в $GL(n, Omega)$, где $Omega$
  — алгебраически замкнутое расширение поля $Delta$, и запишем матрицы
  $g in frak(G)$ в виде @eq:finite-groups-block-triangular. Число классов
  сопряженных элементов группы $gamma_nu (frak(G)) = frak(G)_nu$ конечно,
  следовательно, множество $tr(frak(G)_nu)$ также конечно и $frak(G)_nu$ —
  конечная группа. Далее
  #source(260, printed: 257)
  воспользуемся индукцией по числу $k$ неприводимых частей группы $frak(G)$. При
  $k=1$ критерий уже доказан, будем считать его верным для групп с $k-1$
  неприводимыми частями, $k>1$. Рассмотрим представление
  $ phi(g) = diag[a_1 (g),A_2(g)], $
  где $g in frak(G)$ — матрицы вида @eq:finite-groups-block-triangular. По
  индуктивному предположению $A_2(g)$ пробегает конечную группу, когда $g$
  пробегает группу $frak(G)$, следовательно, $phi(frak(G))$ — конечная группа.
  $Ker phi=frak(N)$ состоит из матриц вида
  $ mat(delim: "[", E_s, b; 0, E_t). $
  Таким образом, $frak(N)$ — абелев нормальный делитель группы $frak(G)$
  конечного индекса. Легко видеть, что и $frak(N)$ — конечная группа. В самом
  деле, пусть $n$ пробегает группу $frak(N)$, а $overline(n)$ — класс
  сопряженных с $n$ элементов группы $frak(G)$. Так как группа $frak(N)$
  содержится в централизаторе элемента $n$ в $frak(G)$, то класс $overline(n)$
  конечен. Множество всех $overline(n)$ также конечно, следовательно, $frak(N)$
  и, значит, $frak(G)$ — конечные группы.
]

В связи с доказанной выше
теоремой~@th:finite-groups-finitely-many-conjugacy-classes отметим для сравнения
еще одно утверждение.

#theorem[
  Подгруппа $Gamma$ группы $GL(n, Delta)$ над произвольным полем $Delta$, каждый
  класс сопряженных элементов которой конечен, имеет центр конечного индекса.
] <th:finite-groups-finite-conjugacy-classes>

#proof[
  Пусть $g_1,g_2,dots,g_m$ — максимальная система линейно независимых над
  $Delta$ элементов группы $Gamma$, а $Z_j$ — централизатор элемента $g_j$ в
  $Gamma$. Тогда $m≤n^2$, а $Gamma:Z_j=r_j$. Центр $Z$ группы $Gamma$ есть
  пересечение всех $Z_j$. Следовательно, $Gamma:Z≤r_1 r_2 dots r_m$.
]

Очевидно, обратное утверждение также справедливо.

=== Первая теорема Шура <ss:finite-groups-first-schur-theorem>

#lemma[
  Пусть $Pi$ — простое подполе поля $Delta$, $Phi$ — поле всех алгебраических
  над $Pi$ элементов из $K=Pi(theta_1, dots, theta_t)$, где
  $theta_1,dots,theta_t in Delta$. Тогда степень $Phi:Pi$ конечна.
] <lem:finite-groups-algebraic-subfield-degree>

#proof[
  Если каждое $theta_i$ — алгебраический элемент относительно поля $Pi$, то
  лемма очевидна. Пусть среди $theta_i$ есть трансцендентные над полем
  #source(261, printed: 258)
  $Pi$ элементы и $Sigma=Pi(theta_1, dots, theta_r)$ — такое чисто
  трансцендентное расширение поля $Pi$, что $theta_j$ при $j>r$ алгебраично над
  $Sigma$. Тогда, очевидно, $K:Sigma=m<infinity$. Следовательно, для любой
  системы
  $ alpha_1,dots,alpha_(m+1) $ <eq:finite-groups-algebraic-elements>
  $m+1$ элементов поля $K$ выполняется соотношение вида
  $ sigma_1 alpha_1 + dots + sigma_(m+1) alpha_(m+1) = 0, $
  <eq:finite-groups-polynomial-dependence>
  где $sigma_nu$, $nu=1,dots,m+1$, — полином от
  $ theta_1,dots,theta_r $ <eq:finite-groups-transcendence-basis>
  с коэффициентами из поля $Pi$, причем не все $sigma_nu$ равны нулю. Левую
  часть равенства @eq:finite-groups-polynomial-dependence представим как полином
  от @eq:finite-groups-transcendence-basis, коэффициенты $k_rho$ которого имеют
  вид
  $
    k_rho = a_1^rho alpha_1 + dots + a_(m+1)^rho alpha_(m+1), quad
    a_j^rho in Pi.
  $
  Если теперь @eq:finite-groups-algebraic-elements — элементы поля $Phi$, то
  элементы @eq:finite-groups-transcendence-basis алгебраически независимы над
  $Pi(alpha_1, dots, alpha_(m+1))$, так как они алгебраически независимы над
  $Pi$. Следовательно, все коэффициенты $k_rho$ — нули. Но $a_j^rho$ не все
  равны нулю, ибо среди $sigma_nu$ есть отличные от нуля. Следовательно,
  элементы @eq:finite-groups-algebraic-elements линейно зависимы над $Pi$, т. е.
  $Phi:Pi≤m$.
]

В обозначениях леммы~@lem:finite-groups-algebraic-subfield-degree справедлива

#lemma[
  В группе $Delta^*$ имеется лишь конечное множество элементов конечного
  порядка, являющихся корнями полиномов из $K[x]$ заданной степени $n$.
] <lem:finite-groups-finitely-many-roots-of-unity>

#proof[
  Пусть элемент $epsilon$ группы $Delta^*$ имеет порядок $mu$ и является корнем
  неприводимого в $K[x]$ полинома $f(x)$, степень которого не выше $n$. Тогда
  $f(x) in Phi[x]$ и, в силу леммы~@lem:finite-groups-algebraic-subfield-degree,
  $Pi(epsilon):Pi≤m n$. С другой стороны, если $char Pi=0$, то
  $Pi(epsilon):Pi=phi(mu)$, где $phi$ — функция Эйлера. Поэтому
  $ phi(mu)≤m n. $ <eq:finite-groups-euler-bound>
  Существует, очевидно, лишь конечное множество чисел $mu$, удовлетворяющих
  условию @eq:finite-groups-euler-bound. Если же $char Pi=p>0$, то
  $mu≤p^(m n)-1$.
]

#source(262, printed: 259)
#lemma[
  Пусть $frak(G)$ — абсолютно неприводимая подгруппа группы $GL(n, Delta)$ над
  произвольным полем $Delta$. Если все корни характеристического полинома каждой
  матрицы из $frak(G)$ суть корни из единицы, то группа $frak(G)$ локально
  конечна.
] <lem:finite-groups-roots-of-unity-locally-finite>

#proof[
  Пусть подгруппа $frak(H)_1$ группы $frak(G)$ порождается конечным множеством
  матриц $M_1$. Очевидно, $M_1$ содержится в конечном абсолютно неприводимом
  множестве $M$. Множество $M$ порождает абсолютно неприводимую подгруппу
  $frak(H)$ группы $frak(G)$. Докажем, что группа $frak(H)$ конечна. Обозначим
  буквой $K$ поле, получающееся присоединением к простому подполю $Pi$ поля
  $Delta$ элементов всех матриц из $M$. Группа $frak(H)$ — подгруппа группы
  $GL(n, K)$. Корни характеристических полиномов матриц из $frak(H)$ суть
  элементы конечного порядка, являющиеся корнями полиномов над $K$ степени $n$.
  В силу леммы~@lem:finite-groups-finitely-many-roots-of-unity множество корней
  характеристических полиномов матриц из $frak(H)$ конечно. Тогда $tr(frak(H))$
  — конечное множество и, в силу леммы~@lem:finite-groups-finite-traces,
  $frak(H)$ — конечная группа.
]

#theorem(title: [Первая теорема Шура])[
  Периодическая подгруппа группы $GL(n, Delta)$ над произвольным полем $Delta$
  локально конечна.
] <th:finite-groups-first-schur>
#idx(
  "Теорема",
  "Шура о локальной конечности периодических линейных групп",
  target: <th:finite-groups-first-schur>,
)

#proof[
  Пусть $frak(G)$ — периодическая подгруппа группы $GL(n, Delta)$. Будем
  рассматривать ее как подгруппу группы $GL(n, Omega)$, где $Omega$ —
  алгебраически замкнутое расширение поля $Delta$. Пусть, далее, $frak(H)$ —
  конечно порожденная подгруппа группы $frak(G)$. Очевидно, любой ее гомоморфный
  образ также имеет конечную систему образующих. В частности, $gamma(frak(H))$,
  где $gamma$ — гомоморфизм @eq:finite-groups-diagonal-map, введенный в
  доказательстве первого критерия конечности, — конечно порожденная группа.
  Тогда, в силу леммы~@lem:finite-groups-roots-of-unity-locally-finite,
  $gamma(frak(H))$ — конечная группа. Если $char Delta=0$, то $Ker gamma=(E_n)$
  и $frak(H)$ — конечная группа. Если же $char Delta=p>0$, то $Ker gamma$ —
  нильпотентная $p$-группа. Нильпотентная $p$-группа локально конечна (см. Курош
  [@bib:Kurosh1967], стр. 401). $frak(H)$ — конечное расширение локально
  конечной группы, т. е. тоже локально конечная группа. Но группа $frak(H)$
  конечно порожденная и, значит, конечна.
]

Для периодической группы $G$ символом $Pi(G)$ мы обозначили множество всех
простых делителей порядков ее элементов.

#source(263, printed: 260)
Из теоремы Шура и следствия~@cor:complete-reducibility-finite-diagonalizable
вытекает

#theorem[
  Пусть $G$ — периодическая подгруппа группы $GL(n, Delta)$. Если
  $char Delta in.not Pi(G)$, то группа $G$ вполне приводима.
] <th:finite-groups-periodic-complete-reducibility>

Теорема о локальной конечности сохраняется и для периодических групп, обладающих
полной (достаточной) системой линейных представлений ограниченных степеней
(Платонов [@bib:Platonov1962]).

В связи с теоремой Шура приведем без доказательства для сравнения один результат
Сельберга [@bib:Selberg1962].

_Пусть $char Delta=0$. Тогда конечно порожденная подгруппа группы $GL(n, Delta)$
имеет нормальный делитель без кручения конечного индекса._

Известно, что теорема о локальной конечности не переносится на произвольные
периодические группы. Новиков и Адян [@bib:Novikov1968] установили существование
бесконечной группы, порядки элементов которой ограничены, с конечным числом
образующих. Голод [@bib:Golod1964] построил бесконечную $p$-группу $frak(G)$ с
конечным числом образующих. Порядки элементов группы $frak(G)$ не ограничены.
Она финитно аппроксимируема и потому обладает достаточной системой линейных
представлений (степени представлений не ограничены).

Вопрос о локальной конечности периодической группы полностью решается следующей
теоремой Просесси [@bib:Procesi1966]:

_Периодическая группа тогда и только тогда локально конечна, когда она изоморфна
подгруппе мультипликативной группы некоторого кольца $R$, локально
удовлетворяющего полиномиальному тождеству_ (каждое конечно порожденное
подкольцо кольца $R$ удовлетворяет некоторому полиномиальному тождеству).

#heading(level: 3)[
  Свойства линейной группы, связанные со свойствами характеристических полиномов
  ее матриц
] <ss:finite-groups-characteristic-polynomials>

Пусть $Delta$ — произвольное поле, а $Gamma$ — подгруппа группы $GL(n, Delta)$.
Введем множество $F(Gamma)$ всех различных характеристических полиномов матриц
группы $Gamma$.

#lemma[
  Пусть поле $Delta$ алгебраически замкнуто, $n>1$, а множество $F(Gamma)$
  состоит из единственного полинома $(x-1)^n$. Тогда группа $Gamma$ приводима.
] <lem:finite-groups-unipotent-reducibility>

#proof[
  Пусть, вопреки лемме, $Gamma$ неприводима. Так как для каждого $g in Gamma$
  $tr g=n$, то
  #source(264, printed: 261)
  в силу леммы~@lem:finite-groups-finite-traces порядок $Gamma$ равен $1$, т. е.
  $Gamma=(E_n)$. Последнее противоречит неприводимости $Gamma$.
]

При произвольном поле $Delta$ верна

#theorem(title: [Супруненко [@bib:Suprunenko1964b]])[
  Пусть $Gamma$ — подгруппа группы $GL(n, Delta)$, а $F(Gamma)$ состоит из
  полиномов вида $(x-lambda)^n$, где $lambda in Delta$. Тогда в $GL(n, Delta)$
  есть такой элемент $t$, что матрицы группы $t^(-1) Gamma t$ имеют вид
  $
    mat(
      delim: "[",
      lambda, lambda_(1 2), dots, lambda_(1 n);
      0, lambda, dots, lambda_(2 n);
      dots, dots, dots, dots;
      0, 0, dots, lambda
    ).
  $ <eq:finite-groups-single-eigenvalue-triangular>
] <th:finite-groups-single-eigenvalue-triangularization>

#proof[
  Сначала заметим, что теорему достаточно доказать для случая, когда поле
  $Delta$ алгебраически замкнуто. Действительно, пусть в $GL(n, Omega)$, где
  $Omega$ — алгебраически замкнутое расширение поля $Delta$, есть такая матрица
  $t_1$, что матрицы группы $t_1^(-1) Gamma t_1$ имеют вид
  @eq:finite-groups-single-eigenvalue-triangular. Тогда, очевидно, все матрицы
  $g-lambda(g) E_n$, где $g in Gamma$, $lambda(g)$ — единственное собственное
  значение матрицы $g$, принадлежат некоторой нильпотентной подалгебре $A$
  алгебры $Delta_n$, т. е.
  $ Gamma subset Delta^* E_n + A, quad A^n=0. $
  <eq:finite-groups-nilpotent-algebra>
  Согласно теореме~@th:operator-groups-nilpotent-triangularization в
  $GL(n, Delta)$ есть такая матрица $t$, что матрицы $t^(-1) A t$ имеют вид
  $
    mat(
      delim: "[",
      0, alpha_(1 2), dots, alpha_(1 n);
      0, 0, dots, alpha_(2 n);
      dots, dots, dots, dots;
      0, 0, dots, 0
    ).
  $
  В силу @eq:finite-groups-nilpotent-algebra матрицы $t^(-1) Gamma t$ имеют вид
  @eq:finite-groups-single-eigenvalue-triangular.

  Будем теперь считать, что поле $Delta$ алгебраически замкнуто. Положим
  $G=Gamma Delta^*$. Теорема будет доказана, если мы установим, что степень
  любой неприводимой части $gamma$ группы $G$ равна $1$. Пусть $H=Im gamma$, $m$
  — степень $H$, а $H_0$ — ядро гомоморфизма $det:H arrow Delta^*$,
  $h arrow.r.bar det h$. Так как $G=Gamma Delta^*$, а поле $Delta$ алгебраически
  замкнуто, то $H=H_0 Delta^*$. Характеристический полином матрицы $h_0$ из
  $H_0$ имеет вид $(x-epsilon)^m$, где $epsilon^m=det h_0=1$. Следовательно,
  $tr h_0$ принимает самое большое $m$
  #source(265, printed: 262)
  значений. Следовательно, по лемме~@lem:finite-groups-finite-traces, группа
  $H_0$ конечна. Возможны два случая: 1) $char Delta=0$, 2) $char Delta=p>0$.
  Так как для любой матрицы $h_0 in H_0$ характеристический полином имеет вид
  $(x-epsilon)^m$, то из конечности $H_0$ следует скалярность каждой матрицы из
  $H_0$ и равенство $m=1$. Пусть теперь $char Delta=p>0$. Тогда запишем порядок
  группы $H_0$ в виде $d p^tau$, где $(d,p)=1$. Если $q$ — простой делитель
  числа $d$, то $q$-подгруппа Силова группы $H_0$ состоит из скалярных матриц,
  ибо характеристический полином матрицы $h_0$ из $H_0$ имеет вид
  $(x-epsilon)^m$, а $q≠p$. Следовательно, $H_0=D P$, где $D$ — подгруппа
  скалярных матриц из $H_0$, а $P$ есть $p$-подгруппа Силова группы $H_0$. Если
  $h_0 in P$, то $epsilon=1$ и характеристический полином матрицы $h_0$ равен
  $(x-1)^m$. Следовательно, согласно
  лемме~@lem:finite-groups-unipotent-reducibility, $P$ при $m>1$ приводима. Так
  как $H_0$ неприводима, то последнее невозможно. Значит, $m=1$.
]

#corollary(title: [Мальцев [@bib:Malcev1951], Колчин [@bib:Kolchin1948]])[
  Любая унипотентная подгруппа группы $GL(n, Delta)$ сопряжена в $GL(n, Delta)$
  с некоторой подгруппой группы специальных треугольных матриц. Любые две
  максимальные унипотентные подгруппы группы $GL(n, Delta)$ сопряжены в
  $GL(n, Delta)$.
] <cor:finite-groups-unipotent-triangularization>

#corollary[
  Пусть $Gamma$ — подгруппа группы $GL(n, Delta)$, а $F(Gamma)$ состоит из
  полиномов вида $(x-lambda)^n$, $lambda in Delta$. Тогда группа $Gamma$
  нильпотентна.
] <cor:finite-groups-single-eigenvalue-nilpotency>

Пусть теперь $Delta$ — алгебраически замкнутое поле, $Gamma$ — подгруппа группы
$GL(n, Delta)$, $f in F(Gamma)$, $lambda_1,dots,lambda_r$ — попарно различные
корни полинома $f$,
$
  Sigma_f = {lambda_1 lambda_1^(-1),lambda_2 lambda_1^(-1),dots,
    lambda_r lambda_1^(-1)}, quad
  Sigma = union.big Sigma_f, quad f in F(Gamma).
$
Обозначим символом $Phi(Gamma)$ подгруппу группы $Delta^*$, порожденную
множеством $Sigma$. Например, для группы $Gamma$ из
теоремы~@th:finite-groups-single-eigenvalue-triangularization $Phi(Gamma)=(1)$.
Ниже рассматриваются такие группы $Gamma$, что $Phi(Gamma)$ — периодическая
группа.

#lemma[
  Пусть $H$ — неприводимая подгруппа группы $GL(n, Delta)$, а $C$ — центр группы
  $H$. Если $Phi(H)$ — периодическая группа, то:
  + фактор-группа $H slash C$ локально конечна, причем если $char Delta=0$, то
    $Pi(H slash C)=Pi(Phi(H))$, если $char Delta=p>0$, то
    $Pi(Phi(H)) subset Pi(H slash C) subset Pi(Phi(H)) union {p}$;
  #source(266, printed: 263)
  + из конечности группы $Phi(H)$ следует конечность индекса $H:C$.
] <lem:finite-groups-periodic-eigenvalue-ratios>

#proof[
  Пусть $frak(H)=H Delta^* E_n$. Тогда
  $ Phi(frak(H))=Phi(H), quad H slash C ≃ frak(H) slash Delta^* E_n, $
  где $Delta^* E_n$ — центр группы $frak(H)$. Поэтому достаточно доказать
  утверждение леммы для группы $frak(H)$. Обозначим символом $frak(H)_0$ ядро
  гомоморфизма $det:frak(H) arrow Delta^*$. Так как поле $Delta$ алгебраически
  замкнуто и $Delta^* E_n subset frak(H)$, то $frak(H)=frak(H)_0 Delta^* E_n$.
  Пусть $lambda_1,lambda_2,dots,lambda_n$ — собственные значения матрицы
  $h in frak(H)_0$. Тогда
  $ lambda_j lambda_1^(-1)=epsilon_j in Phi(frak(H)_0)=Phi(frak(H)), $
  $ det h=epsilon_1 dots epsilon_n lambda_1^n=1. $
  <eq:finite-groups-eigenvalue-determinant>
  В силу равенства @eq:finite-groups-eigenvalue-determinant все собственные
  значения матрицы $h$ суть корни из единицы. Согласно
  лемме~@lem:finite-groups-roots-of-unity-locally-finite группа $frak(H)_0$
  локально конечна. Если же $Phi(frak(H))$ — конечная группа, то $tr(frak(H)_0)$
  — конечное множество и группа $frak(H)_0$ конечна в силу
  леммы~@lem:finite-groups-finite-traces. Группа $frak(H) slash Delta^* E_n$
  также, соответственно, локально конечна или конечна, ибо
  $
    frak(H) slash Delta^* E_n
    ≃ frak(H)_0 slash (frak(H)_0 inter Delta^* E_n).
  $
  Остается рассмотреть множество $Pi(frak(H) slash Delta^* E_n)$. Если
  $h in frak(H)_0$, то, так как $Phi(frak(H))$ — периодическая группа, есть
  такое натуральное $k$, что $Pi(k) subset Pi Phi(frak(H))$, а
  характеристический полином матрицы $h^k$ имеет вид
  $ (x-eta)^n, quad eta^n=1. $
  Если $char Delta=0$, то из периодичности группы $frak(H)_0$ следует
  $h^k=eta E_n$. Если же $char Delta=p$, $h^k$ — элемент порядка $d p^tau$,
  $(d,p)=1$,
  $ h^(k p^tau)=eta^(p^tau) E_n, $
  $
    Pi(Phi(frak(H))) union {p}
    supset Pi(frak(H)_0 slash (Delta^* E_n inter frak(H)_0))
    =Pi(frak(H) slash Delta^* E_n).
  $
  С другой стороны, очевидно,
  $ Pi(frak(H) slash Delta^* E_n) supset Pi(Phi(frak(H))). $
]

#theorem[
  Если $Phi(Gamma)$ — периодическая группа, то в $Gamma$ есть нильпотентный
  нормальный делитель $N$, обладающий следующими свойствами:
  + $Phi(N)=(1)$;
  #source(267, printed: 264)
  + фактор-группа $Gamma slash N$ локально конечна, причем если $char Delta=0$,
    то $Pi(Gamma slash N)=Pi(Phi(Gamma))$, если $char Delta=p>0$, то
    $Pi(Phi(Gamma)) union {p} supset Pi(Gamma slash N)
    supset Pi(Phi(Gamma))$;
  + если группа $Phi(Gamma)$ конечна, то конечна и фактор-группа
    $Gamma slash N$.
] <th:finite-groups-periodic-projective-structure>

#proof[
  Как и при доказательстве предыдущей леммы, можно считать, что
  $Delta^* E_n subset Gamma$. Пусть $gamma$ — гомоморфизм
  @eq:finite-groups-diagonal-map, $K=Ker gamma$, $N=K Delta^* E_n$. Очевидно,
  $N triangle.l Gamma$ и $Phi(N)=(1)$. Обратимся к группе
  $Im gamma=overline(Gamma) ≃ Gamma slash K$. Матрицы центра $Z$ группы
  $overline(Gamma)$ имеют вид $diag[lambda_1 E_(n_1),dots,lambda_k E_(n_k)]$.
  Так как $Phi(overline(Gamma))=Phi(Gamma)$, то
  $lambda_j lambda_1^(-1) in Phi(Gamma)$, $j=1,2,dots,k$. Следовательно,
  $ Pi(Z slash Delta^* E_n) subset Pi(Phi(Gamma)). $
  <eq:finite-groups-block-center-primes>
  Докажем локальную конечность группы $Gamma slash N$. Так как
  $gamma^(-1)(Delta^* E_n)=N$, то
  $
    Gamma slash N ≃ gamma(Gamma) slash Delta^* E_n
    =overline(Gamma) slash Delta^* E_n.
  $
  Если $overline(Gamma)_0$ — ядро гомоморфизма
  $det:overline(Gamma) arrow Delta^*$, то
  $
    Gamma slash N ≃ overline(Gamma)_0 Delta^* E_n slash Delta^* E_n
    ≃ overline(Gamma)_0 slash (Delta^* E_n inter overline(Gamma)_0).
  $
  Следовательно, достаточно установить локальную конечность группы
  $overline(Gamma)_0$. Пусть $g in overline(Gamma)_0$, $lambda_1,dots,lambda_n$
  — собственные значения матрицы $g$. Тогда
  $
    lambda_j lambda_1^(-1)=epsilon_j in Phi(Gamma), quad
    epsilon_1 dots epsilon_n lambda_1^n=1.
  $
  Таким образом, все $lambda_j$ — корни из единицы. Группа $overline(Gamma)_0$
  вполне приводима, каждый ее неприводимый блок локально конечен. Поэтому
  $overline(Gamma)_0$ — локально конечная группа. Локальная конечность группы
  $Gamma slash N$ установлена.

  Если теперь $Phi(Gamma)$ — конечная группа, то каждый неприводимый блок группы
  $overline(Gamma)_0$ конечен и, значит, $overline(Gamma)_0$ — конечная группа.
  Тогда конечна и фактор-группа $Gamma slash N$.

  Рассмотрим
  $ Pi(Gamma slash N)=Pi(overline(Gamma) slash Delta^* E_n). $
  Пусть $char Delta=p>0$. Согласно
  лемме~@lem:finite-groups-periodic-eigenvalue-ratios
  $ Pi(Phi(Gamma)) union {p} supset Pi(overline(Gamma) slash Z). $
  #source(268, printed: 265)
  Отсюда и из @eq:finite-groups-block-center-primes следует
  $
    Pi(Phi(Gamma)) union {p}
    supset Pi(overline(Gamma) slash Delta^* E_n).
  $
  С другой стороны, очевидно,
  $ Pi(Gamma slash N) supset Pi(Phi(Gamma)). $
  Если же $char Delta=0$, то, в силу
  леммы~@lem:finite-groups-periodic-eigenvalue-ratios и
  @eq:finite-groups-block-center-primes,
  $ Pi(Phi(Gamma))=Pi(overline(Gamma) slash Delta^* E_n). $
]

#corollary[
  Если $Delta$ — алгебраически замкнутое поле нулевой характеристики, $Gamma$ —
  подгруппа группы $GL(n, Delta)$, $Phi(Gamma)$ — периодическая группа, то
  множество всех унипотентных матриц группы $Gamma$ является в ней нормальным
  делителем.
] <cor:finite-groups-unipotent-radical>

#proof[
  Пусть $u in Gamma$ — унипотентная матрица, $K$ — ядро гомоморфизма $gamma$,
  определяемого формулой @eq:finite-groups-diagonal-map,
  $gamma(u) in overline(Gamma)$. Очевидно, что $gamma(u)$ — также унипотентная
  матрица. Следовательно,
  $ det gamma(u)=1, quad gamma(u) in overline(Gamma)_0. $
  Так как $overline(Gamma)_0$ — периодическая группа, то $gamma(u)=E_n$,
  $u in K$.
]

#corollary[
  Пусть $Delta$ — алгебраически замкнутое поле нулевой характеристики, $Gamma$ —
  подгруппа в $GL(n, Delta)$, $Phi(Gamma)$ — периодическая группа, причем
  $2 in.not Pi(Phi(Gamma))$ или $card Pi(Phi(Gamma))≤2$. Тогда группа $Gamma$
  разрешима.
] <cor:finite-groups-projective-solvability>

#proof[
  Согласно теореме~@th:finite-groups-periodic-projective-structure
  $ Pi(Gamma slash N)=Pi(Phi(Gamma)), $
  причем фактор-группа $Gamma slash N$ локально конечна. Если
  $2 in.not Pi(Phi(Gamma))$, то, в силу теоремы Фейта — Томпсона
  [@bib:Feit1963], $Gamma slash N$ — локально разрешимая группа. Если же
  $card Pi(Phi(Gamma))≤2$, то группа $Gamma slash N$ локально разрешима по
  известной теореме Бернсайда. С другой стороны,
  $
    Gamma slash N ≃ overline(Gamma)_0 slash
    (overline(Gamma)_0 inter Delta^* E_n).
  $
  Следовательно, группа $overline(Gamma)_0$ локально разрешима. Согласно
  теореме~@th:zassenhaus-locally-solvable-linear, локально разрешимая группа
  матриц разрешима. Отсюда вытекает разрешимость группы $Gamma$.
]
