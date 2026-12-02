# Contraejemplo: $m_{6,25}(3,3)=25$ es impar

**Teorema.** $m_{6,25}(3,3)=25$.

**Corolario (la conjetura es falsa).** Tomemos $k=6$, $a=3$ y $n=25$. Se cumple $k\ge 2$, $0\le a\le k-1$, $n\ge k$ y $n\ge k+a=9$. Sin embargo, $m_{k,n}(a,a)=25$ es impar.

Recordatorio. Una familia $(3,3)$-town (mod 6) en $[25]$ es una familia $\mathcal F$ de subconjuntos distintos de $[25]$ con dos condiciones: $|F|\equiv 3 \pmod 6$ para todo $F\in\mathcal F$, y $|F\cap F'|\equiv 3\pmod 6$ para todos $F\neq F'$ de $\mathcal F$. $m_{6,25}(3,3)$ es el tamaño máximo de una familia así.

---

## 1. Cota inferior: $m_{6,25}(3,3)\ge 25$

`contraejemplo.json` contiene una familia explícita $\mathcal D$ de 25 subconjuntos de $\{1,\dots,25\}$. Cumple:

* los 25 conjuntos son distintos y todos tienen tamaño $9$;
* dos conjuntos distintos se cortan en **exactamente** $3$ puntos (300 pares).

Como $9\equiv 3$ y $3\equiv 3 \pmod 6$, $\mathcal D$ es $(3,3)$-town (mod 6), así que $m_{6,25}(3,3)\ge 25$.

`verificar_contraejemplo.py` lo comprueba con aritmética entera. Calcula además la matriz de incidencia $N$ ($25\times 25$) y obtiene $NN^{T}=N^{T}N=6I+3J$. Por tanto $\mathcal D$ es un diseño simétrico 2-(25,9,3); se sabe que existen 78 no isomorfos (Denniston, 1982), pero la prueba no usa ese dato porque la familia es explícita. El diseño lo encontró `buscar_diseno.py` (SAT con pysat/glucose4, unos 5 s).

---

## 2. Cota superior: $m_{6,25}(3,3)\le 25$

### 2.0 Notación

Escribimos $1_S\in\mathbb Z^{25}$ para el vector característico de $S\subseteq[25]$ y $\mathbf 1=1_{[25]}$. Con el producto escalar usual, $\langle 1_S,1_T\rangle=|S\cap T|$. Para una familia $\mathcal F$, llamamos $\mathcal F_s$ a sus miembros de tamaño $s$.

### 2.1 Dos lemas elementales

**Lema A (conteo y Cauchy–Schwarz).** Sea $Z$ un conjunto de $N$ elementos y sean $G_1,\dots,G_q$ ($q\ge 1$) subconjuntos distintos de $Z$, todos de tamaño $s$, con $|G_i\cap G_j|=\lambda$ para todo $i\ne j$. Entonces
$$q\,(s^2-N\lambda)\;\le\;N\,(s-\lambda).$$

*Prueba.* Para $x\in Z$ sea $r_x=\#\{i: x\in G_i\}$. Contando pares $(x,i)$ con $x\in G_i$ se obtiene $\sum_x r_x=sq$. Contando ternas $(x,i,j)$ con $i\neq j$ y $x\in G_i\cap G_j$ se obtiene $\sum_x r_x(r_x-1)=\lambda q(q-1)$. Por tanto $\sum_x r_x^2=\lambda q(q-1)+sq$. Además
$$N\textstyle\sum_x r_x^2-\big(\sum_x r_x\big)^2=\tfrac12\sum_{x,y\in Z}(r_x-r_y)^2\ge 0 .$$
Sustituyendo queda $s^2q^2\le N(\lambda q(q-1)+sq)$, y basta dividir por $q>0$. $\square$

Usaremos estos tres casos (comprobados también en el script):

| | $N$ | $s$ | $\lambda$ | desigualdad | cota |
|---|---|---|---|---|---|
| (A1) | 25 | 9 | 3 | $6q\le 150$ | $q\le 25$ |
| (A2) | 21 | 9 | 3 | $18q\le 126$ | $q\le 7$ |
| (A3) | 22 | 12 | 6 | $12q\le 132$ | $q\le 11$ |

**Lema B (Bessel).** Sean $w_1,\dots,w_p\in\mathbb Q^N$ vectores no nulos y ortogonales dos a dos. Para todo $u\in\mathbb Q^N$,
$$\sum_{j=1}^{p}\frac{\langle u,w_j\rangle^2}{\|w_j\|^2}\;\le\;\|u\|^2 .$$
*Prueba.* Desarrollando y usando la ortogonalidad,
$0\le\big\|u-\sum_j\frac{\langle u,w_j\rangle}{\|w_j\|^2}w_j\big\|^2=\|u\|^2-\sum_j\frac{\langle u,w_j\rangle^2}{\|w_j\|^2}$. $\square$
(Con $p=1$ es la desigualdad de Cauchy–Schwarz.)

### 2.2 Tamaños e intersecciones posibles

Sea $\mathcal F$ una familia $(3,3)$-town (mod 6) en $[25]$. Los tamaños posibles son $3, 9, 15, 21$. Si $F\ne F'$ con $|F|=s$ y $|F'|=t$, entonces $\max(0,s+t-25)\le|F\cap F'|\le\min(s,t)$, y el máximo baja a $s-1$ cuando $s=t$. Además $|F\cap F'|\equiv 3\pmod 6$. Los únicos valores posibles son:

| $|F|$ \ $|F'|$ | 3 | 9 | 15 | 21 |
|---|---|---|---|---|
| 3  | ninguno (rango $[0,2]$) | 3 | 3 | 3 |
| 9  | | 3 (rango $[0,8]$) | 3 o 9 | 9 (rango $[5,9]$) |
| 15 | | | 9 (rango $[5,14]$) | 15 (rango $[11,15]$) |
| 21 | | | | ninguno (rango $[17,20]$) |

De la tabla salen estas consecuencias:

* **(T1)** $|\mathcal F_3|\le 1$ y $|\mathcal F_{21}|\le 1$.
* **(T2)** Si $T\in\mathcal F_3$, todo otro miembro contiene a $T$: $|T\cap F|=3=|T|$.
* **(T3)** Si $X\in\mathcal F_{21}$, todo miembro de tamaño 9 o 15 está contenido en $X$: $|F\cap X|=|F|$.
* **(T4)** Dos miembros de tamaño 9 se cortan en exactamente 3 puntos. Dos de tamaño 15 se cortan en exactamente 9. Si $|A|=9$ y $|B|=15$, entonces $|A\cap B|\in\{3,9\}$, y vale 9 si y solo si $A\subseteq B$.

### 2.3 Caso 1: $\mathcal F_3\neq\emptyset$. Entonces $|\mathcal F|\le 13$.

Por (T1) y (T2), $\mathcal F_3=\{T\}$ y todo miembro contiene a $T$. Sea $Y=[25]\setminus T$, con $|Y|=22$, y sea $\mathcal E=\{F\setminus T: F\in\mathcal F\}$. La aplicación $F\mapsto F\setminus T$ es inyectiva, luego $|\mathcal E|=|\mathcal F|$. Además $|F\setminus T|=|F|-3\equiv 0$ y $|(F\setminus T)\cap(F'\setminus T)|=|F\cap F'|-3\equiv 0 \pmod 6$. Así, $\mathcal E$ es una familia de subconjuntos distintos de $Y$ con tamaños en $\{0,6,12,18\}$ e intersecciones dos a dos $\equiv 0\pmod 6$. El mismo razonamiento de rangos, ahora en 22 puntos, da:

* dos 6-conjuntos distintos son disjuntos (rango $[0,5]$);
* un 6-conjunto y un 12-conjunto son disjuntos o el primero está contenido en el segundo;
* un 6-conjunto está contenido en cualquier 18-conjunto (rango $[2,6]$);
* dos 12-conjuntos se cortan en exactamente 6 (rango $[2,11]$);
* un 12-conjunto está contenido en cualquier 18-conjunto (rango $[8,12]$);
* no puede haber dos 18-conjuntos (rango $[14,17]$).

*Subcaso 1a: $\mathcal E$ contiene un 6-conjunto $S$.* Por la lista anterior, todo $E\in\mathcal E$ cumple $E\cap S\in\{\emptyset,S\}$. Sea $\phi(E)=E\setminus S\subseteq Y\setminus S$, que tiene 16 puntos. Si $\phi(E_1)=\phi(E_2)$ con $E_1\neq E_2$, entonces $\{E_1,E_2\}=\{E',E'\cup S\}$, así que cada fibra de $\phi$ tiene a lo sumo 2 elementos.

La imagen $\phi(\mathcal E)$ es otra familia del mismo tipo. Los tamaños cumplen $|\phi(E)|=|E|-|E\cap S|\equiv 0$. Si $\phi(E_1)\ne\phi(E_2)$, entonces $|\phi(E_1)\cap\phi(E_2)|=|E_1\cap E_2|-|E_1\cap E_2\cap S|$ con $E_1\cap E_2\cap S\in\{\emptyset,S\}$, que también es $\equiv 0 \pmod 6$.

En 16 puntos los tamaños posibles son $0, 6, 12$. Dos 6-conjuntos distintos son disjuntos, luego hay a lo sumo 2 ($3\cdot 6>16$). Dos 12-conjuntos se cortarían en el rango $[8,11]$, que no contiene múltiplos de 6, luego hay a lo sumo 1. Por tanto $|\phi(\mathcal E)|\le 1+2+1=4$ y $|\mathcal E|\le 8$.

*Subcaso 1b: $\mathcal E$ no contiene 6-conjuntos.* Entonces $\mathcal E$ está formado como mucho por $\emptyset$, un 18-conjunto y 12-conjuntos que se cortan dos a dos en exactamente 6. Por (A3) hay a lo sumo 11 de estos. Por tanto $|\mathcal E|\le 1+1+11=13$.

### 2.4 Caso 2: $\mathcal F_3=\emptyset$ y $\mathcal F_{21}\neq\emptyset$. Entonces $|\mathcal F|\le 11$.

Por (T1) y (T3), $\mathcal F_{21}=\{X\}$ y los demás miembros, de tamaño 9 o 15, están contenidos en $X$, que tiene 21 puntos.

* Los miembros de tamaño 9 se cortan dos a dos en exactamente 3 (T4). Por (A2) con $Z=X$ hay a lo sumo 7.
* Si $B\ne B'$ son miembros de tamaño 15, entonces $|(X\setminus B)\cap(X\setminus B')|=21-15-15+9=0$. Los $X\setminus B$ son 6-subconjuntos disjuntos de $X$, así que hay a lo sumo $\lfloor 21/6\rfloor=3$.

En total, $|\mathcal F|\le 1+7+3=11$.

### 2.5 Caso 3: $\mathcal F_3=\mathcal F_{21}=\emptyset$

Sean $\mathcal A=\mathcal F_9$ con $q=|\mathcal A|$ y $\mathcal B=\mathcal F_{15}$ con $p=|\mathcal B|$, de modo que $|\mathcal F|=q+p$. Definimos los vectores enteros (centrados)
$$\alpha_A=25\cdot 1_A-9\cdot\mathbf 1\quad(A\in\mathcal A),\qquad \beta_B=25\cdot 1_{[25]\setminus B}-10\cdot\mathbf 1\quad(B\in\mathcal B).$$
Si $|X|=s_X$, $|Y|=s_Y$ y $|X\cap Y|=i$, entonces
$\langle 25\cdot 1_X-c_X\mathbf 1,\;25\cdot 1_Y-c_Y\mathbf 1\rangle=625\,i-25c_Y s_X-25c_X s_Y+25c_Xc_Y$. Con (T4), y usando $|([25]\setminus B)\cap([25]\setminus B')|=25-30+9=4$ y $|A\cap([25]\setminus B)|=9-|A\cap B|\in\{6,0\}$, se obtiene:

* $\|\alpha_A\|^2=625\cdot 9-2025=3600$, y $\langle\alpha_A,\alpha_{A'}\rangle=625\cdot 3-2025=-150$ para $A\ne A'$;
* $\|\beta_B\|^2=6250-2500=3750$, y $\langle\beta_B,\beta_{B'}\rangle=625\cdot 4-2500=0$ para $B\neq B'$;
* $\langle\alpha_A,\beta_B\rangle=625\,|A\setminus B|-2250$, que vale $1500$ si $|A\cap B|=3$ y $-2250$ si $A\subseteq B$;
* $\langle\beta_B,\mathbf 1\rangle=25\cdot 10-10\cdot 25=0$.

Así, $\{\beta_B\}_{B\in\mathcal B}$ es un sistema ortogonal de vectores no nulos, ortogonales también a $\mathbf 1$.

*Subcaso 3a: $p=0$.* Los $q$ miembros son 9-conjuntos que se cortan dos a dos en exactamente 3. Por (A1), $|\mathcal F|=q\le 25$.

*Subcaso 3b: $q=0$.* Aplicamos el Lema B al sistema ortogonal $\{\beta_B\}_{B\in\mathcal B}\cup\{\mathbf 1\}$ con $u=e_x$ (vector canónico), para cada $x\in[25]$, y sumamos sobre $x$. Como $\sum_x\langle e_x,w\rangle^2=\|w\|^2$, se obtiene $p+1\le\sum_x\|e_x\|^2=25$. Por tanto $|\mathcal F|=p\le 24$.

*Subcaso 3c: $p\ge 1$ y $q\ge 1$.*

1. **$p\le 6$.** Fijamos $A\in\mathcal A$ y aplicamos el Lema B con $u=\alpha_A$ y $w_B=\beta_B$: $\sum_{B}\langle\alpha_A,\beta_B\rangle^2\le 3750\cdot 3600$. Cada término vale al menos $1500^2$, luego $2\,250\,000\,p\le 13\,500\,000$, es decir, $p\le 6$.
2. **Un $B$ contiene a lo sumo dos miembros de $\mathcal A$.** Supongamos $A_1,A_2,A_3\in\mathcal A$ distintos contenidos en $B$. Por (T4) y por inclusión–exclusión (Bonferroni), $|A_1\cup A_2\cup A_3|\ge 27-3\cdot 3=18>15=|B|$, contradicción.
3. **$q\le 11$.** Fijamos $B_0\in\mathcal B$ y sea $f=\#\{A\in\mathcal A: A\subseteq B_0\}\in\{0,1,2\}$. Sea $u=\sum_{A\in\mathcal A}\alpha_A$. Entonces $\|u\|^2=3600q-150q(q-1)=3750q-150q^2$ y $\langle u,\beta_{B_0}\rangle=1500(q-f)-2250f=1500q-3750f$. Por Cauchy–Schwarz (Lema B con $p=1$), $(1500q-3750f)^2\le 3750\,(3750q-150q^2)$. Dividiendo por $750^2$ queda
$$(2q-5f)^2+q^2\le 25q .$$
Supongamos $q\ge 12$. Como $f\le 2$, se tiene $2q-5f\ge 2q-10>0$, luego $(2q-10)^2+q^2\le 25q$, es decir, $5(q^2-13q+20)\le 0$. Pero $q^2-13q+20=q(q-13)+20$ vale $8$ en $q=12$ y es $\ge 20$ para $q\ge 13$: contradicción. Por tanto $q\le 11$.

Así, $|\mathcal F|=q+p\le 11+6=17$.

### 2.6 Conclusión

Los casos 1, 2 y 3 (3a, 3b, 3c) cubren todas las posibilidades. En ellos, $|\mathcal F|\le 13$, $11$, $25$, $24$ y $17$ respectivamente. Por tanto $m_{6,25}(3,3)\le 25$ y, con la §1, $m_{6,25}(3,3)=25$. $\blacksquare$

**Observación (caso de igualdad).** Solo el subcaso 3a alcanza 25. Ahí la igualdad en el Lema A obliga a que $r_x=9$ para todo $x$. Por tanto las familias máximas son exactamente 25 nueve-conjuntos de $[25]$ que se cortan dos a dos en 3 puntos y cubren cada punto 9 veces; es decir, los diseños simétricos 2-(25,9,3).

Como comprobación independiente (no necesaria para la prueba), `verificar_contraejemplo.py` recorre los $2^{25}$ subconjuntos de $[25]$. Confirma que los únicos $S$ con $|S|\equiv 3$ y $|S\cap D|\equiv 3\pmod 6$ para todo $D\in\mathcal D$ son los 25 miembros de $\mathcal D$, es decir, que $\mathcal D$ es maximal.

---

## 3. Comentarios

* El argumento de complementos del artículo no se aplica aquí porque $25\not\equiv 0\pmod 6$. Tampoco se puede añadir $[25]$, pues $25\not\equiv 3\pmod 6$.
* El mecanismo general es el siguiente. Un diseño simétrico $(v,r,\lambda)$ con $r\equiv\lambda\equiv a\pmod k$ da una familia $(a,a)$-town de $v$ miembros. Como $r(r-1)=\lambda(v-1)$, se tiene $a(a-v)\equiv 0\pmod k$. Si $\gcd(a,k)=1$, entonces $v\equiv a\pmod k$, se puede añadir $[v]$ y el tamaño pasa a ser par. Con $k=6$ y $a=3$ solo se obtiene que $v$ es impar. El caso más pequeño es $(25,9,3)$.
* Si se leyera $a$ como cualquier representante de su clase módulo 6, el resultado no cambia mientras $n\ge k+a$: para $a=9$ hace falta $n\ge 15$ y para $a=15$, $n\ge 21$, y en ambos casos se tiene $m_{6,25}(9,9)=m_{6,25}(15,15)=m_{6,25}(3,3)=25$. La cuestión del conjunto vacío no interviene, porque $a=3\neq 0$.

## 4. Reproducibilidad

```
uv run python buscar_diseno.py 540 glucose4   # (opcional) regenera un diseño 2-(25,9,3)
uv run python verificar_contraejemplo.py      # verifica contraejemplo.json y la aritmética de §2
```
Salida relevante de `verificar_contraejemplo.py`:
```
familia: 25 conjuntos distintos de [25]; tamanos [9]; intersecciones [3]
N N^T = N^T N = 6I + 3J: es un diseno simetrico 2-(25,9,3)
=> m_{6,25}(3,3) >= 25  (k=6, a=3, n=25 >= k+a=9)
maximalidad: de los 2^25 subconjuntos, los compatibles con toda la familia son exactamente sus 25 miembros (ninguno se puede anadir)
...
<alpha,alpha'> = -150  |alpha|^2 = 3600  <beta,beta'> = 0  |beta|^2 = 3750  <alpha,beta> en [-2250, 1500]
Bessel con un A: p <= 6
Bessel con la suma: pares (q,f) factibles con q maximo: 11
Lema A con N=25, s=9, lambda=3: q <= 25
Lema A con N=21, s=9, lambda=3: q <= 7
Lema A con N=22, s=12, lambda=6: q <= 11
Cotas por casos: Caso 1 <= 13, Caso 2 <= 11, Caso 3a <= 25, Caso 3b <= 24, Caso 3c <= 17  =>  m_{6,25}(3,3) <= 25
CONCLUSION: m_{6,25}(3,3) = 25, que es IMPAR, y n = 25 >= k + a = 9.
```
