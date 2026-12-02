# Contraejemplo: $m_{6,20}(3,3)=5$ es impar

Parámetros: $k=6$, $a=b=3$, $n=20$. Se cumple $0\le a\le k-1$ y $n=20\ge k+a=9$, así que la
conjetura afirmaría que $m_{6,20}(3,3)$ es par. Vale $5$.

Más en general, $m_{6t,20t}(3t,3t)=5$ para todo $t\ge1$, lo que da infinitos contraejemplos.

## 1. Lema de estructura

**Lema.** Sean $1\le a\le k-1$ y $2k+a\le n\le 3k+a-1$. Sea $E=E(n,a+k,a)$ el máximo número
de subconjuntos de $[n]$ de tamaño $a+k$ que se cortan dos a dos en **exactamente** $a$
elementos. Entonces $m_{k,n}(a,a)=\max(4,E)$.

*Prueba.* Sea $\mathcal F$ una familia $(a,a)$-town mod $k$ en $[n]$. Como $a+3k>n$, todo
$F\in\mathcal F$ tiene tamaño $a$, $a+k$ o $a+2k$. Para dos miembros distintos $X,Y$ se tiene
$\max(0,|X|+|Y|-n)\le|X\cap Y|\le\min(|X|,|Y|)$, con $|X\cap Y|<|X|$ si $|X|=|Y|$, y
$|X\cap Y|\equiv a\pmod k$.

1. Dos $(a+2k)$-conjuntos: $|X\cap Y|\in[2a+4k-n,\;a+2k-1]\subseteq[a+k+1,\;a+2k-1]$, intervalo
   sin enteros $\equiv a$. Hay como mucho uno, que llamamos $L$.
2. $L$ y un $(a+k)$-conjunto $B$: $|L\cap B|\in[2a+3k-n,\;a+k]\subseteq[a+1,\;a+k]$, luego
   $|L\cap B|=a+k$ y $B\subseteq L$.
3. Dos $(a+k)$-conjuntos: $|X\cap Y|\in[0,\;a+k-1]$ y $\equiv a$, luego vale exactamente $a$
   (porque $a-k<0$).
4. Dos $a$-conjuntos: $|X\cap Y|\in[0,a-1]$, sin valores $\equiv a$. Hay como mucho uno, $A$.
   Para cualquier otro miembro $X$, $|A\cap X|\in[0,a]$ y $\equiv a$, luego $A\subseteq X$.

*Caso $L\in\mathcal F$.* Los $(a+k)$-conjuntos están en $L$ y se cortan en $a$, así que
$|B\cup B'|=2(a+k)-a=|L|$, es decir $B\cup B'=L$. Los complementos $L\setminus B$, de tamaño
$k$, son disjuntos dos a dos dentro de $L$, que tiene $a+2k<3k$ elementos, así que hay como
mucho 2. Por tanto $|\mathcal F|\le 1+2+1=4$.

*Caso $L\notin\mathcal F$, $A\in\mathcal F$.* Los $(a+k)$-conjuntos contienen a $A$ y se cortan
en exactamente $a=|A|$ elementos, así que $B\cap B'=A$. Los pétalos $B\setminus A$, de tamaño
$k$, son disjuntos dentro de $[n]\setminus A$, que tiene $n-a\le 3k-1$ elementos. Hay como
mucho 2, y $|\mathcal F|\le3$.

*Caso restante.* $\mathcal F$ consta solo de $(a+k)$-conjuntos que se cortan en exactamente
$a$, así que $|\mathcal F|\le E$.

En el otro sentido, el valor $4$ se alcanza con $L=[a+2k]$, $B_1=[a+k]$,
$B_2=[a]\cup[a+k+1,a+2k]$ y $A=[a]$ (requiere $n\ge 2k+a$). Una familia de $E$ conjuntos
equidistantes es $(a,a)$-town. Luego $m_{k,n}(a,a)=\max(4,E)$. $\square$

## 2. Construcción con 5 conjuntos ($t=1$)

Cada punto de $[20]$ representa un bloque sobre $\mathbb Z_5=\{0,\dots,4\}$:

* puntos 1–5: triples $T_i=\{i,i+1,i+3\}$;
* puntos 6–10 y 11–15: pares $\{i,i+1\}$, dos copias;
* puntos 16–20: pares $\{i,i+2\}$.

$B_j$ ($j\in\mathbb Z_5$) es el conjunto de puntos cuyo bloque contiene a $j$. Explícitamente:

```
B_0 = {1, 3, 5, 6, 10, 11, 15, 16, 19}
B_1 = {1, 2, 4, 6, 7, 11, 12, 17, 20}
B_2 = {2, 3, 5, 7, 8, 12, 13, 16, 18}
B_3 = {1, 3, 4, 8, 9, 13, 14, 17, 19}
B_4 = {2, 4, 5, 9, 10, 14, 15, 18, 20}
```

$|B_j|=3+4+2=9\equiv3\pmod 6$: $j$ está en 3 triples, en 4 pares de diferencia $\pm1$ contando
las dos copias, y en 2 pares de diferencia $\pm2$.

$|B_j\cap B_{j\pm1}|=1+2=3$: un triple más los dos pares repetidos.

$|B_j\cap B_{j\pm2}|=2+1=3$: dos triples más un par.

Así que $\{B_0,\dots,B_4\}$ es una familia $(3,3)$-town mod 6 con 5 miembros, y $E(20,9,3)\ge5$.

## 3. No hay 6 ($E(20,9,3)\le5$)

Sean $B_1,\dots,B_6\subseteq[20]$ con $|B_i|=9$ y $|B_i\cap B_j|=3$ para $i\ne j$. Definimos
$r_x=\#\{i:x\in B_i\}$. Entonces:

* $\sum_x r_x=6\cdot 9=54$;
* $\sum_x r_x(r_x-1)=\sum_{i\ne j}|B_i\cap B_j|=6\cdot5\cdot3=90$, luego $\sum_x r_x^2=144$.

Por Cauchy–Schwarz, $54^2=2916\le 20\cdot144=2880$, lo cual es falso. Por tanto no existen 6
conjuntos así, y tampoco más de 6, porque bastaría tomar 6 de ellos. Luego $E(20,9,3)=5$.

## 4. Conclusión

Con $k=6$, $a=3$ y $n=20$ se tiene $2k+a=15\le20\le 3k+a-1=20$, así que el Lema da
$m_{6,20}(3,3)=\max(4,5)=5$, que es **impar**. La conjetura de Zou es falsa.

**Familia infinita.** Sustituyendo cada punto por $t$ copias, los conjuntos $B_j^{(t)}$ tienen
tamaño $9t\equiv3t\pmod{6t}$ y se cortan en $3t$. Con $k=6t$, $a=3t$ y $n=20t$ se cumple
$15t\le20t\le21t-1$. Para 6 conjuntos, Cauchy–Schwarz exigiría $(54t)^2\le 20t\cdot144t$, es
decir $2916\le2880$, que es falso. Luego $m_{6t,20t}(3t,3t)=5$ para todo $t\ge1$.

## 5. Verificación por ordenador (independiente de la prueba)

* `verificar.py`: comprueba con aritmética entera la familia, los tamaños posibles
  $\{3,9,15\}$, cada paso de la cota y la desigualdad $2916>2880$. Genera `contraejemplo.json`.
* `fuerza_bruta_6_20.py`: calcula el clique máximo **exacto** del grafo completo (184604
  vértices: subconjuntos de tamaño 3, 9 y 15 de $[20]$). Reduce por la simetría $S_{20}$
  fijando el primer vértice, y para tamaño 9 también el segundo, usando la transitividad del
  estabilizador. Resultado: **5**. Con un 3-conjunto o un 15-conjunto el máximo es 4. El
  registro está en `fuerza_bruta_6_20.log`.
* `dual.py`: el modelo dual en CP-SAT (multiconjunto de 20 subconjuntos de $[6]$) es
  INFACTIBLE para 6 conjuntos de tamaño 9 con intersección 3 en $[20]$.
* `otros.py` → `otros_contraejemplos.json`: testigos verificados de la familia inflada
  ($t=1..4$) y de otros contraejemplos del mismo tipo: $m_{6,21}(4,4)=7$, $m_{6,20}(5,5)=5$,
  $m_{6,21}(5,5)=7$, $m_{8,27}(4,4)=5$, $m_{10,36}(7,7)=9$ y $m_{9,33}(7,7)=11$. En todos se
  usa el Lema con la exclusión de $m+1$ por Cauchy–Schwarz entero.
