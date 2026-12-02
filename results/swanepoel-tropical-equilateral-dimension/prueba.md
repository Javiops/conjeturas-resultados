# Prueba: la dimensión equilátera tropical de $\mathbb{R}^n$ es $\binom{n+1}{\lfloor (n+1)/2\rfloor}$

**Teorema.** Para todo $n\ge 1$,
$$e_{\mathrm{tr}}(\mathbb{R}^n)=\binom{n+1}{\lfloor (n+1)/2\rfloor}.$$
Más en concreto: todo conjunto equilátero de $(\mathbb{R}^n,\|\cdot\|_{\mathrm{tr}})$ es finito y tiene a lo sumo $\binom{n+1}{\lfloor (n+1)/2\rfloor}$ puntos, y existe uno con exactamente ese número de puntos.

La cota inferior ya se conoce (§1). La aportación nueva es la cota superior (§2–§6). El argumento consta de dos piezas:

1. Un lema elemental sobre ternas equiláteras, el "lema de conflicto" (§3).
2. Con él se asigna a cada punto un par de subconjuntos disjuntos de las $n+1$ coordenadas, que forman un sistema de pares de Bollobás (§4).

Después basta la desigualdad de Bollobás, que se demuestra aquí entera (§5).

---

## 0. Notación y reducciones

Sea $N=n+1$ y escribamos las coordenadas como $[N]=\{0,1,\dots,n\}$. Para $y\in\mathbb{R}^N$,
$$\operatorname{osc}(y)=\max_{t\in[N]}y_t-\min_{t\in[N]}y_t .$$
Para $p\in\mathbb{R}^n$ escribimos $\hat p=(0,p_1,\dots,p_n)\in\mathbb{R}^N$. Por definición (con el convenio $x_0:=0$ del enunciado), $\|p-q\|_{\mathrm{tr}}=\operatorname{osc}(\widehat{p-q})=\operatorname{osc}(\hat p-\hat q)$, porque $\widehat{p-q}=\hat p-\hat q$.

Propiedades inmediatas, para $y\in\mathbb{R}^N$, $s\in\mathbb{R}$ y $\lambda>0$:
- (O1) $\operatorname{osc}(y+s\mathbf 1)=\operatorname{osc}(y)$, donde $\mathbf 1=(1,\dots,1)$;
- (O2) $\operatorname{osc}(\lambda y)=\lambda\operatorname{osc}(y)$;
- (O3) si $y\ge 0$ componente a componente y $y_c=0$ para algún $c$, entonces $\min y=0$ y $\max y=\operatorname{osc}(y)$; si $y\le 0$ y $y_c=0$, entonces $\max y=0$.

**Reducción.** Sea $S\subset\mathbb{R}^n$ equilátero con distancia común $d>0$. Todo subconjunto finito de $S$ es equilátero (o tiene $\le 1$ punto). Si demostramos que todo conjunto equilátero **finito** tiene a lo sumo $B_N:=\binom{N}{\lfloor N/2\rfloor}$ puntos, entonces $S$ no puede contener $B_N+1$ puntos distintos y, por tanto, es finito con $|S|\le B_N$. En particular el máximo de la definición de $e_{\mathrm{tr}}$ existe.

Sea pues $S=\{p^1,\dots,p^m\}$ con $m\ge 2$ puntos distintos y distancia común $d>0$. Ponemos
$$x^i:=\tfrac1d\,\hat p^{\,i}\in\mathbb{R}^N\qquad(i=1,\dots,m).$$
Por (O2), para $i\ne j$:
$$\operatorname{osc}(x^i-x^j)=1. \tag{E}$$
Desde aquí solo se usa (E). Hay que demostrar $m\le B_N$.

## 1. Cota inferior (conocida; se verifica aquí)

Sea $k=\lfloor N/2\rfloor$. Como $n\ge1$, se tiene $1\le k\le N-1$. Para cada $T\subseteq[N]$ con $|T|=k$, sea $\chi_T\in\{0,1\}^N$ su indicador y sea $p_T\in\mathbb{R}^n$ el punto con $(p_T)_t=(\chi_T)_t-(\chi_T)_0$ para $t=1,\dots,n$. Así $\hat p_T=\chi_T-(\chi_T)_0\mathbf 1$.

Si $T\ne T'$ y $|T|=|T'|=k$, entonces $T\setminus T'\neq\emptyset$ y $T'\setminus T\ne\emptyset$, y el vector $\chi_T-\chi_{T'}$ vale $1$ en $T\setminus T'$, $-1$ en $T'\setminus T$ y $0$ en el resto. Por (O1), $\|p_T-p_{T'}\|_{\mathrm{tr}}=\operatorname{osc}(\chi_T-\chi_{T'})=2$. En particular los $p_T$ son distintos dos a dos. Esto da un conjunto equilátero de $\binom{N}{k}$ puntos, luego $e_{\mathrm{tr}}(\mathbb{R}^n)\ge B_N$.

## 2. Los conjuntos $P_{ij}$

Para $i\ne j$ definimos
$$P_{ij}:=\{t\in[N]:\ x^i_t-x^j_t=\max_{s\in[N]}(x^i_s-x^j_s)\}\subseteq[N].$$

**Hecho 1.** $P_{ij}\neq\emptyset$ y $P_{ij}\cap P_{ji}=\emptyset$.

*Prueba.* $P_{ij}$ es el conjunto de maximizadores de una función sobre el conjunto finito no vacío $[N]$, así que no es vacío. Además, $P_{ji}$ es el conjunto de maximizadores de $x^j-x^i=-(x^i-x^j)$, es decir, el de **minimizadores** de $x^i-x^j$. Si $t$ estuviera en ambos, el máximo y el mínimo de $x^i-x^j$ coincidirían y $\operatorname{osc}(x^i-x^j)=0$, en contra de (E). $\square$

**Hecho 2.** Para reales cualesquiera $s_1,\dots,s_m$, sustituir cada $x^i$ por $x^i+s_i\mathbf 1$ no cambia ningún $P_{ij}$ ni la validez de (E).

*Prueba.* $x^i-x^j$ cambia en la constante $(s_i-s_j)\mathbf 1$, lo que no altera el conjunto de sus maximizadores; para (E) se aplica (O1). $\square$

## 3. Lema de conflicto

**Lema 2.** Sean $a,b,e\in\{1,\dots,m\}$ distintos dos a dos. Si $P_{ab}\cap P_{be}\neq\emptyset$, entonces $P_{ba}\subseteq P_{be}$.

*Prueba.* Tomamos $c\in P_{ab}\cap P_{be}$. Por el Hecho 2 podemos trasladar $x^a,x^b,x^e$ por múltiplos de $\mathbf 1$ y suponer $x^a_c=x^b_c=x^e_c=0$.

1. Como $c\in P_{ab}$, para todo $t$ se tiene $x^a_t-x^b_t\le x^a_c-x^b_c=0$; es decir, $x^a\le x^b$ componente a componente.
2. Como $c\in P_{be}$, del mismo modo $x^b\le x^e$.
3. El vector $x^b-x^a$ es $\ge0$ (por 1) y se anula en $c$. Por (O3) y (E), $\max(x^b-x^a)=1$.
4. El vector $x^e-x^a$ es $\ge0$ (por 1 y 2) y se anula en $c$. Por (O3) y (E), $\max(x^e-x^a)=1$, así que $x^e_t-x^a_t\le 1$ para todo $t$.
5. El vector $x^b-x^e$ es $\le 0$ (por 2) y se anula en $c$. Por (O3), $\max(x^b-x^e)=0$.

Sea ahora $t\in P_{ba}$. Por 3, $x^b_t-x^a_t=1$. Por 4,
$$x^e_t-x^b_t=(x^e_t-x^a_t)-(x^b_t-x^a_t)\le 1-1=0,$$
y por 2, $x^e_t-x^b_t\ge0$. Por tanto $x^b_t-x^e_t=0=\max(x^b-x^e)$ (por 5), es decir, $t\in P_{be}$. $\square$

(Solo se usan las igualdades $\operatorname{osc}(x^b-x^a)=\operatorname{osc}(x^e-x^a)=1$; de hecho bastaría $\operatorname{osc}(x^e-x^a)\le\operatorname{osc}(x^b-x^a)$.)

## 4. Un sistema de pares de Bollobás

Para cada $i$ consideramos la familia finita de subconjuntos de $[N]$
$$\mathcal U_i:=\{P_{ij}:\ j\ne i\}.$$
Un **miembro minimal** de $\mathcal U_i$ es un $M\in\mathcal U_i$ tal que ningún $T\in\mathcal U_i$ cumple $T\subsetneq M$. Como $\mathcal U_i$ es finita, todo miembro de $\mathcal U_i$ contiene algún miembro minimal; basta descender por inclusiones estrictas, lo que termina porque el cardinal decrece. Definimos
$$U_i:=\bigcup\{M:\ M\text{ miembro minimal de }\mathcal U_i\},\qquad D_i:=\Big(\bigcup_{k\ne i}P_{ki}\Big)\setminus U_i .$$

**Lema 3.** (a) $U_i\cap D_i=\emptyset$ para todo $i$. (b) $U_i\cap D_j\neq\emptyset$ para todo $i\ne j$.

*Prueba.* (a) se sigue directamente de la definición de $D_i$.

(b) Fijemos $i\ne j$. Como $P_{ij}\in\mathcal U_i$, existe un miembro minimal $M$ de $\mathcal U_i$ con $M\subseteq P_{ij}$. Por el Hecho 1, $M\ne\emptyset$. Tomamos $c\in M$. Entonces:
- $c\in U_i$, porque $M\subseteq U_i$;
- $c\in P_{ij}$, y $P_{ij}$ es uno de los conjuntos $P_{kj}$ ($k=i\neq j$) de la unión que define $D_j$. Por tanto $c\in\bigcup_{k\ne j}P_{kj}$.

Falta ver que $c\notin U_j$. Supongamos lo contrario. Existe entonces un miembro minimal $M'$ de $\mathcal U_j$ con $c\in M'$, y $M'=P_{jl}$ para algún $l\ne j$.
- Si $l=i$, entonces $c\in P_{ji}\cap P_{ij}$, lo que contradice el Hecho 1.
- Si $l\ne i$, los índices $i,j,l$ son distintos dos a dos y $c\in P_{ij}\cap P_{jl}$. El Lema 2 con $(a,b,e)=(i,j,l)$ da $P_{ji}\subseteq P_{jl}=M'$. Como $P_{ji}\in\mathcal U_j$ y $M'$ es minimal en $\mathcal U_j$, se tiene $P_{ji}=M'$. Entonces $c\in P_{ji}$ y $c\in P_{ij}$, lo que de nuevo contradice el Hecho 1.

Por tanto $c\notin U_j$, luego $c\in D_j$ y $c\in U_i\cap D_j$. $\square$

## 5. Desigualdad de Bollobás (con prueba completa)

**Lema 4** (Bollobás, 1965). Sea $X$ un conjunto finito con $|X|=N$ y sean $A_1,\dots,A_m,B_1,\dots,B_m\subseteq X$ con $A_i\cap B_i=\emptyset$ para todo $i$ y $A_i\cap B_j\ne\emptyset$ para todo $i\ne j$. Entonces
$$\sum_{i=1}^m\binom{|A_i|+|B_i|}{|A_i|}^{-1}\le 1 .$$

*Prueba.* Sea $\Pi$ el conjunto de las biyecciones $\pi:X\to\{1,\dots,N\}$, con $|\Pi|=N!$. Para cada $i$ sea
$$E_i:=\{\pi\in\Pi:\ \pi(u)<\pi(v)\ \text{para todo }u\in A_i,\ v\in B_i\}.$$

*Cardinal de $E_i$.* Sean $a=|A_i|$, $b=|B_i|$ y $C=A_i\cup B_i$; como la unión es disjunta, $|C|=a+b$. Agrupamos las $\pi\in\Pi$ según el par $(\pi|_{X\setminus C},\ \pi(C))$. Dentro de cada grupo, $\pi|_C$ recorre las $(a+b)!$ biyecciones $C\to\pi(C)$, y $\pi\in E_i$ si y solo si $\pi|_C$ envía $A_i$ sobre los $a$ menores elementos de $\pi(C)$, y entonces $B_i$ va a los $b$ mayores. Hay exactamente $a!\,b!$ biyecciones así. Por tanto
$$|E_i|=N!\cdot\frac{a!\,b!}{(a+b)!}=N!\binom{a+b}{a}^{-1}.$$
(Si $a=0$ o $b=0$, entonces $E_i=\Pi$ y la fórmula sigue valiendo.)

*Disjunción.* Sean $i\ne j$ y supongamos que $\pi\in E_i\cap E_j$. Tomamos $u\in A_i\cap B_j$ y $v\in A_j\cap B_i$, que existen por hipótesis. De $\pi\in E_i$, con $u\in A_i$ y $v\in B_i$, sale $\pi(u)<\pi(v)$. De $\pi\in E_j$, con $v\in A_j$ y $u\in B_j$, sale $\pi(v)<\pi(u)$. Esto es una contradicción.

Así $\sum_i|E_i|\le|\Pi|=N!$. Dividiendo por $N!$ se obtiene la desigualdad. $\square$

## 6. Estimación binomial y conclusión

**Lema 5.** Si $a,b\ge0$ y $a+b\le N$, entonces $\binom{a+b}{a}\le\binom{N}{\lfloor N/2\rfloor}$.

*Prueba.* Sea $s=a+b$. Para $0\le t<s$ se cumple $\binom{s}{t+1}/\binom{s}{t}=\frac{s-t}{t+1}$, que es $\ge1$ si y solo si $t\le\frac{s-1}{2}$. Así la sucesión $t\mapsto\binom st$ crece hasta $t=\lfloor s/2\rfloor$ y decrece después, y por tanto $\binom{s}{a}\le\binom{s}{\lfloor s/2\rfloor}$.

Además, $\binom{s}{\lfloor s/2\rfloor}\le\binom{s+1}{\lfloor (s+1)/2\rfloor}$. Por Pascal, $\binom{s+1}{r}=\binom{s}{r}+\binom{s}{r-1}$ con $r=\lfloor (s+1)/2\rfloor\ge1$ (si $s\ge1$), y uno de los dos índices $r$ o $r-1$ es igual a $\lfloor s/2\rfloor$: si $s$ es par, $r=s/2$; si $s$ es impar, $r-1=(s-1)/2$. Para $s=0$ la desigualdad es $1\le1$.

Iterando desde $s$ hasta $N$ queda $\binom{a+b}{a}\le\binom{N}{\lfloor N/2\rfloor}$. $\square$

**Conclusión.** Aplicamos el Lema 4 con $X=[N]$, $A_i=U_i$ y $B_i=D_i$; las hipótesis son el Lema 3. Como $U_i$ y $D_i$ son subconjuntos disjuntos de $[N]$, se tiene $|U_i|+|D_i|\le N$, y por el Lema 5 cada sumando es $\ge B_N^{-1}$. Por tanto
$$\frac{m}{B_N}\le\sum_{i=1}^m\binom{|U_i|+|D_i|}{|U_i|}^{-1}\le1,$$
es decir, $m\le B_N=\binom{n+1}{\lfloor (n+1)/2\rfloor}$.

Junto con la reducción del §0, todo conjunto equilátero de $(\mathbb{R}^n,\|\cdot\|_{\mathrm{tr}})$ tiene a lo sumo $B_N$ puntos. Con el §1 queda $e_{\mathrm{tr}}(\mathbb{R}^n)=\binom{n+1}{\lfloor (n+1)/2\rfloor}$ para todo $n\ge1$. $\blacksquare$

---

## 7. Observaciones

- La prueba da de hecho una desigualdad de tipo LYM: $\sum_{i}\binom{|U_i|+|D_i|}{|U_i|}^{-1}\le 1$.
- La hipótesis de equilateralidad solo interviene en el Lema 2 (y en el Hecho 1). En ternas no equiláteras el Lema 2 es falso: en el control aleatorio de `verificar.py` falla en el 74 % de las ternas.
- En ninguna parte se usan propiedades métricas finas (radio circunscrito, etc.). Antes de llegar a esta construcción se probaron variantes más ingenuas que fallan:
  - la anticadena de los "tipos" $\operatorname{argmax}(x^i-g)$ para un único $g$, que falla en dos configuraciones de 6 puntos en $\mathbb{R}^4$ (ver `check_fail.py`);
  - elegir los testigos con un orden fijo de coordenadas, que falla ya en la cadena $\{(0,0,0),(0,1,0),(0,1,1)\}$.

## 8. Comprobaciones por computadora (no forman parte de la prueba)

Son solo controles de cordura; la prueba anterior no depende de ellos. Todos usan aritmética entera exacta y se ejecutan con `uv run python <script>.py` en esta carpeta.

- `verificar.py nuevas 40`:
  - Parte A: comprueba el Lema 2 (en la forma equivalente "si $P_{ki}\cap P_{ij}\ne\emptyset$ entonces $P_{ji}\subseteq P_{ki}$ y $P_{ik}\subseteq P_{ij}$") en **todas** las ternas equiláteras $\{0,p,q\}$ con $p,q\in\{-D..D\}^n$, para $(n,D)\in\{(2,1..4),(2,6),(3,1..4),(4,1..3),(5,2)\}$, en las 6 ordenaciones de cada terna: 69 636 ternas, 0 fallos.
  - Parte B: construye $(U_i,D_i)$ y verifica el Lema 3, la suma de Bollobás $\le1$ y $m\le B_N$ en 179 configuraciones guardadas más 34 nuevas generadas con CP-SAT ($n=2..5$, hasta 10 puntos en $\mathbb{R}^4$, anticadenas de Sperner con $N=2..7$, cadenas). 0 fallos.
  - Parte C (control): en 19 560 ternas aleatorias no necesariamente equiláteras, el Lema 2 falla en 14 557, así que el test no es vacío.
- `verificar_cliques.py`: para rejillas $\{0..L\}^N/\mathbb{R}\mathbf 1$ pequeñas y distancia $d$, aplica la construcción a **todos** los cliques maximales del grafo "distancia $=d$" (todos los conjuntos equiláteros maximales de la rejilla). Comprueba el Lema 3 y que el tamaño máximo no supera $B_N$. La salida está en `verificar_cliques_salida.txt`.
- `test_lemma*.py`, `lemma2.py`, `lemma3.py`, `analyze.py` son los experimentos exploratorios (CP-SAT) que llevaron a la construcción.
