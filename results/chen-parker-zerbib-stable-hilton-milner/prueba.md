# Teorema tipo Hilton–Milner para conjuntos $s$-estables: prueba de la versión asintótica

**Qué se demuestra.** Se prueba la conjetura en la lectura «para $n$ suficientemente grande»
(lectura (a) de la auditoría), con un umbral **explícito**
$$N_0(s,k)=2+(k-2)\Big(k^3+\tfrac{k(k-1)}{2}+2k(k-1)(s-1)\Big)\ \le\ k^3(k+2s),$$
para **todo** $s\ge 1$ (en particular para todo $s\ge 2$) y todo $k\ge 4$. También se caracterizan los casos de igualdad.

**Qué no se demuestra.** La lectura (b), con el umbral tentativo $n\ge k(2s-1)+1$, queda abierta para
$k(2s-1)+1\le n<N_0(s,k)$. Para $(s,k)=(2,4)$, por ejemplo, la prueba cubre $n\ge 190$ y, con conteos
exactos por ordenador, $n\ge 150$ (§5). El umbral tentativo es $13$. Véase §5.

---

## 0. Convenciones y notación

* Identificamos $[n]=\{1,\dots,n\}$ con $\mathbb Z_n=\{0,1,\dots,n-1\}$ mediante $n\mapsto 0$. Para
  $a,b\in\{0,\dots,n-1\}$ la **distancia cíclica** es $d(a,b)=\min(|a-b|,\,n-|a-b|)$. Si $i<j$ en $[n]$,
  coincide con $\min\{j-i,n+i-j\}$, y el cambio de etiqueta $n\mapsto 0$ la conserva.
  Todas las nociones del enunciado (estable, intersecante, estrella, $\mathcal F_{s,k}(x,Y)$) son
  invariantes por este cambio de etiqueta.
* Un conjunto $P\subseteq\mathbb Z_n$ es **$s$-estable** si $d(a,b)\ge s$ para todo par de elementos distintos $a,b\in P$.
  $\mathcal S$ denota la familia de todos los $k$-subconjuntos $s$-estables de $\mathbb Z_n$.
* Para $T\subseteq \mathbb Z_n$: $\mathcal S(T)=\{G\in\mathcal S: T\subseteq G\}$ y $N(T)=|\mathcal S(T)|$.
* $B_2=\binom{n-2}{k-2}$, $B_3=\binom{n-3}{k-3}$, $B_4=\binom{n-4}{k-4}$. Con $k\ge4$ y $n\ge k$ son enteros positivos.
* **Bola**: $\mathrm{Bo}(v)=\{w\in\mathbb Z_n: d(v,w)\le s-1\}=\{v+t \bmod n: -(s-1)\le t\le s-1\}$.
  Tiene **a lo sumo $2s-1$ elementos**.
  La igualdad de ambas descripciones es inmediata. Si $r=(w-v)\bmod n$, entonces $d(v,w)=\min(r,n-r)$,
  y $d\le s-1$ equivale a $r\le s-1$ (tomamos $t=r$) o a $n-r\le s-1$ (tomamos $t=r-n$).
* Un par $\{a,b\}$ con $a\neq b$ es **útil** si $d(a,b)\ge s$. Un par no útil no está contenido en
  ningún conjunto estable, así que $N(\{a,b\})=0$.
* Una **cubierta** de una familia $\mathcal F$ es un conjunto $T\subseteq\mathbb Z_n$ con $T\cap G\ne\emptyset$ para todo
  $G\in\mathcal F$. Una **2-cubierta útil** de $\mathcal F$ es un par útil que es cubierta. Llamamos
  $U(\mathcal F)$ al conjunto de las 2-cubiertas útiles de $\mathcal F$.
* $\mathcal F$ es **estrella** si existe $x$ contenido en todos sus miembros. Por vacuidad, la familia vacía es
  estrella, así que una familia no estrella es no vacía y no tiene cubiertas de un elemento, es decir, $\tau(\mathcal F)\ge2$.
  Para familias intersecantes no vacías, «no estrella» equivale a «$\tau\ge 2$».
* $\mathcal F_{s,k}(x,Y)=\{Y\}\cup\{G\in\mathcal S: x\in G,\ G\cap Y\neq\emptyset\}$ para $Y\in\mathcal S$ y $x\notin Y$.
  Leemos «$F\in$» donde la fuente dice «$F\subseteq$». $\mathcal G_{s,k}$ es el conjunto de estas familias y
  $M:=\max\{|\mathcal G|:\mathcal G\in\mathcal G_{s,k}\}$. Si $n\ge (k+1)s$ el conjunto es no vacío (Lema 5),
  así que $M$ está bien definido.

## 1. Enunciado

> **Teorema.** Sean $s\ge1$ y $k\ge4$ enteros, y $n\ge N_0(s,k)$. Toda familia intersecante no estrella
> $\mathcal F\subseteq\mathcal S$ cumple $|\mathcal F|\le M$. Si además $|\mathcal F|=M$, entonces
> $\mathcal F=\mathcal F_{s,k}(x,Y)$ para ciertos $x$ e $Y$.

Como $N_0(s,k)$ es finito para cada par $(s,k)$, el Teorema implica la conjetura en la forma «para $n$
suficientemente grande en función de $s$ y $k$».

## 2. Lemas auxiliares

**Lema 0 (extensión voraz).** Sea $m\ge0$ y supongamos $n\ge (2s-1)(k-1)+m+1$. Sean $P\subseteq\mathbb Z_n$
$s$-estable con $|P|\le k$ y $X\subseteq\mathbb Z_n$ con $|X|\le m$ y $X\cap P=\emptyset$. Entonces existe
$G\in\mathcal S$ con $P\subseteq G$ y $G\cap X=\emptyset$.

*Prueba.* Partimos de $G:=P$. Mientras $|G|\le k-1$, el conjunto prohibido
$\bigcup_{g\in G}\mathrm{Bo}(g)\cup X$ tiene a lo sumo $(2s-1)(k-1)+m<n$ elementos. Elegimos $v$ fuera de él
y lo añadimos a $G$. Como $d(v,g)\ge s$ para todo $g\in G$, el nuevo $G$ sigue siendo $s$-estable, y como $v\notin X$, sigue
siendo disjunto de $X$. Tras $k-|P|$ pasos se tiene $|G|=k$. $\square$

**Lema 1 (árbol de cubiertas).** Sea $\mathcal F\subseteq\mathcal S$ intersecante y no estrella. Existe un
conjunto $Q$ de a lo sumo $k^3$ subconjuntos de $\mathbb Z_n$ de tamaño $3$ tal que todo $G\in\mathcal F$ contiene
una 2-cubierta útil de $\mathcal F$ o algún elemento de $Q$. En consecuencia,
$$|\mathcal F|\ \le\ \sum_{T\in U(\mathcal F)}N(T)+\sum_{R\in Q}N(R)\ \le\ |U(\mathcal F)|\,B_2+k^3B_3 .$$

*Prueba.* $\mathcal F\neq\emptyset$; fijamos $A\in\mathcal F$. Para cada $a\in A$, $\{a\}$ no es cubierta
(porque $\mathcal F$ no es estrella), así que fijamos $B_a\in\mathcal F$ con $a\notin B_a$. Para cada $a\in A$ y
$b\in B_a$ tales que $\{a,b\}$ no es cubierta, fijamos $C_{a,b}\in\mathcal F$ con $C_{a,b}\cap\{a,b\}=\emptyset$.
Definimos
$$Q=\big\{\{a,b,c\}: a\in A,\ b\in B_a,\ \{a,b\}\text{ no es cubierta},\ c\in C_{a,b}\big\}.$$
Se tiene $b\ne a$ (pues $a\notin B_a$) y $c\notin\{a,b\}$, así que son conjuntos de tamaño 3. Como hay a lo
sumo $k$ elecciones de $a$, $k$ de $b$ y $k$ de $c$, se tiene $|Q|\le k\cdot k\cdot k=k^3$.

Sea $G\in\mathcal F$. Como $\mathcal F$ es intersecante, $G$ corta a $A$: tomamos $a\in G\cap A$. Del mismo modo
$G$ corta a $B_a$: tomamos $b\in G\cap B_a$. Si $\{a,b\}$ es cubierta, es un par contenido en el conjunto estable
$G$, luego es útil y pertenece a $U(\mathcal F)$. Si no lo es, $G$ corta a $C_{a,b}$: tomamos $c$ y entonces
$\{a,b,c\}\subseteq G$ con $\{a,b,c\}\in Q$.

Por tanto $\mathcal F\subseteq\bigcup_{T\in U(\mathcal F)}\mathcal S(T)\cup\bigcup_{R\in Q}\mathcal S(R)$.
Las cotas $N(T)\le\binom{n-2}{k-2}$ y $N(R)\le\binom{n-3}{k-3}$ son triviales: $\mathcal S(T)$ está contenida en la
familia de todos los $k$-conjuntos que contienen a $T$. $\square$

**Lema 2 (las 2-cubiertas útiles de una familia maximal se cortan).** Sea $n\ge 2sk-2s+2$ y sea
$\mathcal F\subseteq\mathcal S$ intersecante y **maximal**, es decir, no existe $G\in\mathcal S\setminus\mathcal F$ tal que
$\mathcal F\cup\{G\}$ sea intersecante. Entonces dos elementos cualesquiera de $U(\mathcal F)$ se cortan.

*Prueba.* (i) Si $T$ es cubierta de $\mathcal F$ y $G\in\mathcal S(T)$, entonces $G$ corta a todos los miembros de $\mathcal F$,
porque ya los corta $T\subseteq G$. Así $\mathcal F\cup\{G\}$ es intersecante y, por maximalidad, $G\in\mathcal F$.
(ii) Supongamos que $\{a,b\},\{c,d\}\in U(\mathcal F)$ son disjuntos. Aplicamos el Lema 0 con $P=\{a,b\}$,
que es estable porque el par es útil, $X=\{c,d\}$ y $m=2$. Hace falta $n\ge(2s-1)(k-1)+3$, que se cumple, y obtenemos
$G\in\mathcal S(\{a,b\})$ con $c,d\notin G$. Aplicamos de nuevo el Lema 0 con $P=\{c,d\}$, $X=G$ y $m=k$.
Hace falta $n\ge (2s-1)(k-1)+k+1=2sk-2s+2$, y obtenemos $G'\in\mathcal S(\{c,d\})$ con $G\cap G'=\emptyset$.
Por (i), $G$ y $G'$ pertenecen a $\mathcal F$, lo que contradice que $\mathcal F$ sea intersecante. $\square$

**Lema 3 (caso Hilton–Milner).** Sea $\mathcal F\subseteq\mathcal S$ intersecante y no estrella. Supongamos que un
elemento $x$ pertenece a al menos $k$ elementos de $U(\mathcal F)$, entre ellos $\{x,y_1\},\dots,\{x,y_k\}$ con los
$y_i$ distintos. Entonces $x$ está en exactamente $k$ elementos de $U(\mathcal F)$. Además, $Y:=\{y_1,\dots,y_k\}$
pertenece a $\mathcal F\subseteq\mathcal S$, $x\notin Y$ y $\mathcal F\subseteq\mathcal F_{s,k}(x,Y)$.

*Prueba.* Sea $G\in\mathcal F$ con $x\notin G$; existe porque $\mathcal F$ no es estrella. Cada $\{x,y_i\}$ es
cubierta y $x\notin G$, así que $y_i\in G$ para todo $i$. Como $|G|=k$ y los $y_i$ son distintos, $G=Y$.
Si $x$ estuviera en un $(k+1)$-ésimo elemento $\{x,y_{k+1}\}$, también $y_{k+1}\in G$ y entonces $|G|\ge k+1$,
lo cual es absurdo. Por tanto $Y$ es el único miembro de $\mathcal F$ que no contiene a $x$. Todo otro miembro
contiene a $x$ y corta a $Y$, porque $\mathcal F$ es intersecante. Así $\mathcal F\subseteq\{Y\}\cup\{G\in\mathcal S:x\in G,\ G\cap Y\ne\emptyset\}=\mathcal F_{s,k}(x,Y)$.
Finalmente, $Y\in\mathcal S$ y $x\notin Y$. $\square$

**Lema 4 (cota inferior para pares útiles).** Supongamos $k\ge4$. Para todo par útil $\{x,y\}$,
$$N(\{x,y\})\ \ge\ B_2-4(s-1)B_3-n(s-1)B_4 .$$

*Prueba.* La aplicación $R\mapsto\{x,y\}\cup R$ es una biyección entre los $(k-2)$-subconjuntos $R$ de
$\mathbb Z_n\setminus\{x,y\}$, que son $B_2$, y los $k$-conjuntos que contienen a $\{x,y\}$. Llamamos *malo* a un $R$
si $\{x,y\}\cup R$ no es $s$-estable. Entonces hay dos elementos distintos a distancia $\le s-1$, y no pueden ser
$x,y$ porque $d(x,y)\ge s$. Quedan dos casos.
(1) Algún $r\in R$ cumple $1\le d(r,x)\le s-1$ o $1\le d(r,y)\le s-1$. Hay a lo sumo $2(s-1)+2(s-1)$ elementos así,
todos en $\mathbb Z_n\setminus\{x,y\}$, y cada uno está en $\binom{n-3}{k-3}=B_3$ conjuntos $R$. Esto da a lo sumo
$4(s-1)B_3$ conjuntos malos.
(2) $R$ contiene un par $\{u,v\}$ con $1\le d(u,v)\le s-1$. Todo par así se escribe $\{u,u+t\}$ con $u\in\mathbb Z_n$
y $1\le t\le s-1$, así que hay a lo sumo $n(s-1)$ pares. Cada uno está en $\binom{n-4}{k-4}=B_4$ conjuntos $R$.
Esto da a lo sumo $n(s-1)B_4$ conjuntos malos.
Los $R$ que no son malos dan elementos distintos de $\mathcal S(\{x,y\})$. $\square$

**Lema 5 (cota inferior para $M$).** Supongamos $k\ge 4$ y $n\ge (k+1)s$. Sean $x_0=0$ e
$Y_0=\{s,2s,\dots,ks\}$. Entonces $Y_0\in\mathcal S$, $x_0\notin Y_0$, y
$$M\ \ge\ |\mathcal F_{s,k}(x_0,Y_0)|\ \ge\ 1+k\big(B_2-4(s-1)B_3-n(s-1)B_4\big)-\tbinom k2 B_3 .$$

*Prueba.* Primero, $Y_0$ es $s$-estable. Si $1\le i<j\le k$, entonces $|js-is|=(j-i)s\ge s$ y
$n-(j-i)s\ge n-(k-1)s\ge 2s$. Además $d(0,js)=\min(js,\,n-js)\ge s$, porque $js\ge s$ y $n-js\ge n-ks\ge s$.
Así, cada par $\{0,y\}$ con $y\in Y_0$ es útil y $0\notin Y_0$.

Sea $\mathcal A_y=\mathcal S(\{0,y\})$. Entonces $\mathcal F_{s,k}(0,Y_0)=\{Y_0\}\,\dot\cup\,\bigcup_{y\in Y_0}\mathcal A_y$.
La unión es disjunta de $\{Y_0\}$ porque $0\notin Y_0$.
Por la desigualdad de Bonferroni, $|\bigcup_y\mathcal A_y|\ge\sum_y|\mathcal A_y|-\sum_{y<y'}|\mathcal A_y\cap\mathcal A_{y'}|$.
Un elemento que está en exactamente $m\ge1$ de los conjuntos contribuye $m-\binom m2\le 1$ al lado derecho.
Además $\mathcal A_y\cap\mathcal A_{y'}=\mathcal S(\{0,y,y'\})$ tiene a lo sumo $B_3$ elementos. Aplicando el
Lema 4 a cada $|\mathcal A_y|=N(\{0,y\})$ se obtiene la cota. $\square$

**Lema 6 (desigualdad numérica).** Sean $s\ge1$, $k\ge4$ y $n\ge N_0(s,k)$. Entonces
$$1+k\big(B_2-4(s-1)B_3-n(s-1)B_4\big)-\tbinom k2B_3\ >\ (k-1)B_2+k^3B_3. \tag{I}$$
Además $N_0(s,k)\ge \max\{6,\ (k+1)s,\ 2sk-2s+2\}$ y $N_0(s,k)\le k^3(k+2s)$.

*Prueba.* Sea $C=k^3+\frac{k(k-1)}2+2k(k-1)(s-1)$, que es un entero, de modo que $N_0=2+(k-2)C$.
Usamos las identidades de absorción
$B_2=\frac{n-2}{k-2}B_3$ y $B_4=\frac{k-3}{n-3}B_3$, válidas para $k\ge4$ y $n\ge4$.
Como $n\ge N_0$, se tiene $\frac{n-2}{k-2}\ge C$ y por tanto $B_2\ge C\,B_3$. Como $n\ge 6$, se tiene
$\frac{n}{n-3}\le 2$, y por tanto $k(s-1)\,nB_4\le 2k(k-3)(s-1)B_3$. La diferencia entre el lado izquierdo y el
derecho de (I) vale
$$1+B_2-\Big(k^3+\tbinom k2+4k(s-1)\Big)B_3-k(s-1)nB_4\ \ge\ 1+\Big(C-k^3-\tfrac{k(k-1)}2-4k(s-1)-2k(k-3)(s-1)\Big)B_3 .$$
Como $4k(s-1)+2k(k-3)(s-1)=2k(k-1)(s-1)$, el paréntesis es $0$ y la diferencia es al menos $1>0$.

Para las condiciones sobre $N_0$: $N_0-2\ge (k-2)k^3+2(k-2)k(k-1)(s-1)$. Para $k\ge4$ se tiene
$(k-2)k^3\ge 2k^3> 2(k-1)$ y $2(k-2)k(k-1)(s-1)\ge 2(k-1)(s-1)$, porque $(k-2)k\ge1$.
De ahí $N_0\ge 2+2(k-1)+2(k-1)(s-1)=2sk-2s+2$, y además $2sk-2s+2\ge(k+1)s$ porque $(k-3)s+2\ge0$.
También $N_0\ge 2+(k-2)k^3\ge 2+2\cdot 64>6$.
Para la cota superior: $(k-2)k^3=k^4-2k^3$, $(k-2)\frac{k(k-1)}2<\frac{k^3}{2}$ y
$2(k-2)k(k-1)(s-1)\le 2k^3(s-1)$. Sumando, $N_0< k^4-2k^3+\frac{k^3}2+2k^3s-2k^3+2\le k^4+2sk^3$. $\square$

**Lema 7 (familias intersecantes de pares).** Sea $\mathcal U$ una familia de pares (2-conjuntos) que se cortan dos a dos,
y en la que cada elemento está en a lo sumo $k-1$ pares, con $k\ge4$. Entonces $|\mathcal U|\le k-1$.

*Prueba.* Si $|\mathcal U|\le1$ no hay nada que probar. Si todos los pares contienen un mismo elemento $v$, entonces
$|\mathcal U|\le k-1$. Si no, tomamos dos pares, que se cortan y por tanto son $\{a,b\},\{a,c\}$ con $b\ne c$, y un
par $e\not\ni a$. Este $e$ corta a ambos fuera de $a$, luego $e=\{b,c\}$. Cualquier otro par corta a
$\{a,b\},\{a,c\},\{b,c\}$ y contiene dos de los elementos $a,b,c$, así que es uno de esos tres. Por tanto
$|\mathcal U|=3\le k-1$. $\square$

## 3. Demostración del Teorema

Sean $s\ge1$, $k\ge4$, $n\ge N_0(s,k)$ y $\mathcal F\subseteq\mathcal S$ intersecante y no estrella. Como $\mathcal S$ es
finita, existe una familia intersecante maximal $\mathcal F^*$ con $\mathcal F\subseteq\mathcal F^*\subseteq\mathcal S$.
Esta $\mathcal F^*$ también es no estrella, porque un elemento que estuviera en todos los miembros de $\mathcal F^*$
estaría en todos los de $\mathcal F$. Sea $U=U(\mathcal F^*)$.

*Caso A: algún $x$ está en al menos $k$ elementos de $U$.* Por el Lema 3,
$\mathcal F\subseteq\mathcal F^*\subseteq\mathcal F_{s,k}(x,Y)\in\mathcal G_{s,k}$, y así $|\mathcal F|\le M$.

*Caso B: todo elemento está en a lo sumo $k-1$ elementos de $U$.* Por el Lema 6, $n\ge 2sk-2s+2$. Por el
Lema 2, los elementos de $U$ se cortan dos a dos, y por el Lema 7, $|U|\le k-1$. El Lema 1 da
$|\mathcal F^*|\le (k-1)B_2+k^3B_3$. Por el Lema 6 tenemos (I) y $n\ge (k+1)s$, así que por el Lema 5
$$|\mathcal F|\le|\mathcal F^*|\le (k-1)B_2+k^3B_3\ <\ 1+k\big(B_2-4(s-1)B_3-n(s-1)B_4\big)-\tbinom k2B_3\ \le\ M .$$

En ambos casos $|\mathcal F|\le M$.

*Igualdad.* Supongamos $|\mathcal F|=M$. Entonces $|\mathcal F^*|\ge M$, y el razonamiento del caso B
aplicado a $\mathcal F^*$ daría $|\mathcal F^*|<M$. Luego $\mathcal F^*$ está en el caso A y
$\mathcal F\subseteq\mathcal F^*\subseteq\mathcal F_{s,k}(x,Y)$ con $|\mathcal F_{s,k}(x,Y)|\le M=|\mathcal F|$.
Por tanto $\mathcal F=\mathcal F_{s,k}(x,Y)$. $\blacksquare$

## 4. Observaciones

1. **La cota se alcanza.** Para $n\ge 2sk-2s+2$, toda $\mathcal F_{s,k}(x,Y)$ es intersecante y no estrella.
   Es intersecante porque sus conjuntos que contienen a $x$ se cortan en $x$ y cortan a $Y$ por definición.
   Para ver que no es estrella, tomemos $z$. Si $z\notin Y$, el propio $Y$ evita a $z$. Si $z\in Y$, observamos
   que $\mathrm{Bo}(x)$ es el arco $x-(s-1),\dots,x+(s-1)$ y contiene a lo sumo $2$ elementos de un conjunto
   $s$-estable. En efecto, si tres posiciones $p_1<p_2<p_3$ del arco (medidas desde su extremo) fueran del conjunto,
   tendríamos $p_3-p_1\le 2s-2$. Pero como $p_2-p_1\le 2s-2<n$, la condición $d\ge s$ obliga a $p_2-p_1\ge s$, y
   del mismo modo $p_3-p_2\ge s$, lo que da $p_3-p_1\ge 2s$. Por eso $Y$ tiene al menos
   $k-2\ge2$ elementos a distancia $\ge s$ de $x$, y alguno de ellos, $y'$, es distinto de $z$. El Lema 0 con
   $P=\{x,y'\}$ y $X=\{z\}$ da un $G\in\mathcal F_{s,k}(x,Y)$ con $z\notin G$.
   Así, $M$ es exactamente el máximo de $|\mathcal F|$ sobre las familias intersecantes no estrella cuando $n\ge N_0$.
2. **El papel de $k\ge4$.** Sólo se usa en el Lema 7, para que el «triángulo» $|U|=3$ quede por debajo de $k-1$,
   y en la existencia de $B_4$. Para $k=3$ la familia $\{G:|G\cap T|\ge2\}$ con $|T|=3$ compite con
   $\mathcal F_{s,3}(x,Y)$ al primer orden, igual que en el caso clásico.
3. **El caso $s=1$** es el teorema de Hilton–Milner, y la prueba anterior lo da para $n\ge N_0(1,k)$. Para $s=1$,
   en cambio, el umbral tentativo $n\ge k(2s-1)+1=k+1$ es **falso**. Con $n=k+2$, la familia de *todos* los
   $k$-subconjuntos de $[k+2]$ es intersecante (porque $2k>k+2$), no estrella y tiene $\binom{k+2}{2}$ miembros.
   En cambio, $M=1+\binom{k+1}{2}<\binom{k+2}{2}$. Por tanto la lectura (b), si se aplica a $s=1$, falla.
   Para $s\ge2$, que es el contexto del artículo, la lectura (b) sigue abierta.
4. **Por qué no llega al umbral tentativo.** La pérdida principal es el término $k^3B_3$ del Lema 1, que cuenta
   los miembros que no contienen ninguna 2-cubierta, junto con las correcciones de estabilidad de orden
   $s\,k^2B_3$. Todas ellas son $O(n^{k-3})$ frente a la brecha $B_2=\Theta(n^{k-2})$, y por eso hace falta
   $n\gtrsim k^4+sk^3$. Para bajar hasta $n\approx 2sk$ habría que controlar exactamente las familias con
   $|U|\le k-1$, lo que exigiría un argumento cualitativamente distinto.

## 5. Comprobaciones por ordenador (aritmética entera exacta)

Las comprobaciones no forman parte de la prueba, que es puramente humana. Sirven de contraste y aportan un
pequeño refinamiento del umbral. Se reproducen con:

```
uv run python guardar_salidas.py     # ejecuta los dos scripts siguientes y guarda su salida literal en
                                     # salida_comprobaciones.txt y salida_verificar_umbral.txt (unos 10 min)
uv run python comprobaciones.py
uv run python verificar_umbral.py
```

* `comprobaciones.py` trata $(s,k)=(2,4)$ con $9\le n\le22$, $(2,5)$ con $11\le n\le20$, $(3,4)$ con $13\le n\le26$,
  $(4,4)$ con $17\le n\le30$, $(3,5)$ con $16\le n\le26$ y $(2,6)$ con $13\le n\le20$. En cada caso:
  * comprueba la fórmula $\frac{n}{n-k(s-1)}\binom{n-k(s-1)}{k}$ para $|\mathcal S|$;
  * comprueba el Lema 4 para todos los pares útiles y el Lema 5 con su cota de Bonferroni;
  * calcula $M$ exactamente, recorriendo todos los $Y$ con $x=0$, que basta por simetría cíclica;
  * cuando $n\ge 2sk-2s+2$, genera $60$ familias intersecantes maximales aleatorias por inserción voraz en orden
    aleatorio y se queda con las que no son estrella. En ellas comprueba los Lemas 1, 2 y 3 y que $|\mathcal F|\le M$.
  
  Todas las aserciones se cumplen. Algunos valores de $M$: $(2,4,13)\mapsto49$, $(2,4,16)\mapsto121$,
  $(2,5,16)\mapsto195$, $(3,4,21)\mapsto145$. Una observación que no se usa en la prueba: en los $n$ mayores de cada
  rango, el $Y$ óptimo que devuelve el programa tiene un elemento a distancia exactamente $s$ de $x$ a cada lado, y
  el resto separados por $2s-1$. Por ejemplo, $(2,5,8,20)$ para $(2,4,22)$ y $(4,11,18,26)$ para $(4,4,30)$.
* `verificar_umbral.py` contrasta (I) con enteros exactos para $1\le s\le30$, $4\le k\le30$, todos los
  $n\in[N_0,N_0+59]$ y $n\in\{2N_0,5N_0,37N_0+11,1000N_0\}$, sin ningún fallo. Además comprueba las
  condiciones auxiliares sobre $N_0$.

  También recalcula el argumento con conteos exactos. $N(T)$ se obtiene con la fórmula por huecos
  $N(T)=\sum_{j_1+\dots+j_r=k-r}\prod_i\binom{g_i-(j_i+1)s+j_i}{j_i}$, contrastada con fuerza bruta. Se usa
  $\max N_2$ sobre pares útiles, $\max N_3$ sobre ternas y una cota inferior exacta de $M$ obtenida con un $Y$
  concreto. Con estos datos, para todo $n\in[n_e,N_0)$ se cumple
  $M\ge|\mathcal F_{s,k}(0,Y^*)|>(k-1)\max N_2+k^3\max N_3$.
  La demostración del caso B vale palabra por palabra con estos valores, así que, junto con el Teorema, se
  obtiene la conjetura para todo $n\ge n_e$:

  | $(s,k)$ | $N_0$ | $n_e$ | umbral tentativo $k(2s-1)+1$ |
  |---|---|---|---|
  | (2,4) | 190 | 150 | 13 |
  | (3,4) | 238 | 158 | 21 |
  | (4,4) | 286 | 166 | 29 |
  | (2,5) | 527 | 421 | 16 |
