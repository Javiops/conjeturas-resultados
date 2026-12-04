# Prueba de la conjetura (a) + (b) (lectura coherente del centro)

## 0. Enunciado probado y convenciones

Sea $H$ un grafo **conexo** con $V(H)=[n]$, $n\ge 3$, y sean $i\ne j$ vértices **no adyacentes** en $H$; sea $G=H+ij$.
(Si $G$ es 2-conexo y $ij\in E(G)$, entonces $H=G\setminus ij$ es conexo; solo se usa esto.)
Se prueba, para cualquier triangulación unimodular $\Gamma$ del complejo de facetas de $P_H$ visibles desde $e_{ij}=e_i-e_j$:

* **(a)** $h^*_{P_G}(t)-h^*_{P_H}(t)=2t\sum_{s=1}^k q_s(t)$, con $q_s=(h_{\Gamma_s}-h_{\Gamma_{s-1}})\,[h_s]_t$, $[h]_t=1+t+\dots+t^{h-1}$.
* **(b)** Cada $q_s$ tiene coeficientes $\ge 0$ y $q_s(t)=t^{\,n-3}q_s(1/t)$, es decir, $t\,q_s$ (el sumando tal como aparece en (a)) es palindrómico con el mismo centro $(n-1)/2$ que el lado izquierdo. De hecho se prueba más: $A_s:=h_{\Gamma_s}-h_{\Gamma_{s-1}}$ tiene coeficientes $\ge0$ y $A_s(t)=t^{\,n-2-h_s}A_s(1/t)$.

Convenciones (las del enunciado): $h_\Delta(t)=\sum_{i=0}^{n-1} f_{i-1}(\Delta)t^i(1-t)^{n-1-i}$; visibilidad estricta; altura $h_F=f(i)-f(j)-1$. La lectura literal "$q_s$ con centro $(n-1)/2$" es falsa en todos los casos (p. ej. $K_3$: $q_1=1$), pues un polinomio no nulo tiene un único centro; es una errata evidente (véase `ambiguedades`).

**Notación.** $L=\{y\in\mathbb Z^n:\sum y_k=0\}$, $L_\mathbb R$ su span. $A(H)$ = conjunto de arcos: cada arista $uw$ da los arcos $(u,w)$ y $(w,u)$; el arco $a=(u,w)$ tiene vector $v_a=e_w-e_u$. $P_H=\mathrm{conv}\{v_a\}$. $\varphi(f):=f(i)-f(j)$. $D:=d_H(i,j)\ge 2$.

## 1. La norma $N=N_H$ y la serie de Ehrhart

**Lema 1.** Para $y\in L_\mathbb R$ sea $N_H(y)=\min\{\lambda\ge0: y\in\lambda P_H\}$. Entonces
(i) $N_H(y)=\min\{\sum_a x_a : x\in\mathbb R_{\ge0}^{A(H)},\ \sum_a x_a v_a=y\}$ (flujo de coste mínimo, costes 1);
(ii) $N_H(y)=\max\{\langle f,y\rangle : f\in \mathrm{Lip}(H)\}$, $\mathrm{Lip}(H)=\{f\in\mathbb R^n:|f(u)-f(w)|\le1\ \forall uw\in E(H)\}$;
(iii) si $y\in L$, $N_H(y)\in\mathbb Z_{\ge0}$ y hay un flujo óptimo entero;
(iv) $\sum_{m\ge0}|mP_H\cap\mathbb Z^n|t^m=\frac{1}{1-t}\sum_{y\in L}t^{N_H(y)}$.

*Prueba.* (i) $0=\tfrac12(v_a+v_{\bar a})\in P_H$. Si $y=\sum x_av_a$ con $x\ge0$, $\sum x_a=\lambda>0$, entonces $y/\lambda\in P_H$; recíprocamente $y\in\lambda P_H$ da tal representación con $\sum x_a=\lambda$; y $\lambda'\ge\lambda\Rightarrow \lambda P_H\subseteq\lambda'P_H$ porque $0\in P_H$. (ii) Dualidad de PL: el dual de $\min\{\mathbf 1^Tx: Mx=y, x\ge0\}$ ($M$ = matriz de incidencia del digrafo $A(H)$, columnas $v_a$) es $\max\{y^Tf: M^Tf\le\mathbf1\}$, y $M^Tf\le\mathbf 1$ equivale a $f\in\mathrm{Lip}(H)$; el primal es factible para $y\in L_\mathbb R$ porque $H$ es conexo, y acotado inferiormente por 0. (iii) $M$ es totalmente unimodular (matriz de incidencia de un digrafo), luego el poliedro $\{x\ge0:Mx=y\}$ tiene vértices enteros para $y$ entero (Hoffman–Kruskal) y el mínimo se alcanza en un vértice. (iv) $mP_H\cap\mathbb Z^n=\{y\in L:N_H(y)\le m\}$ (los puntos de $mP_H$ suman 0); cada coeficiente es finito y $\sum_m\#\{N\le m\}t^m=\sum_y t^{N(y)}/(1-t)$. $\square$

Lo mismo vale para $G$. **Lema 1′.** $N_G(y)=\min_{l\in\mathbb Z}\bigl(|l|+N_H(y-l\,e_{ij})\bigr)$.
*Prueba.* En un flujo entero óptimo de $G$ sea $l$ el flujo neto por la arista $ij$ (el arco $(j,i)$ tiene vector $e_{ij}$); un flujo óptimo no usa ambos sentidos, cuesta $|l|$ en esa arista y lo demás es un flujo de $H$ de divergencia $y-le_{ij}$. Recíprocamente, cada $l$ y un flujo óptimo de $H$ para $y-le_{ij}$ dan un flujo de $G$. $\square$

**Potenciales óptimos.** Sea $Q=\mathrm{Lip}(H)\cap\{f(1)=0\}$ (politopo: $|f(w)|\le d_H(1,w)$). Como $\langle f+c\mathbf 1,y\rangle=\langle f,y\rangle$ en $L$, $N_H(y)=\max_{Q}\langle f,y\rangle$. Para $y\in L$ sea $\mathrm{Opt}(y)=\{f\in Q:\langle f,y\rangle=N_H(y)\}$, cara no vacía de $Q$ ($\mathrm{Opt}(0)=Q$), y
$$\eta(y)=\max_{f\in\mathrm{Opt}(y)}\varphi(f),\qquad \zeta(y)=\min_{f\in\mathrm{Opt}(y)}\varphi(f).$$
Polaridad: $P_H=\{x\in L_\mathbb R:\langle f,x\rangle\le1\ \forall f\in Q\}$ (Lema 1(ii)); $Q$ es el polar de $P_H$ (módulo constantes), sus vértices son las normales $f_F$ de las facetas $F$ de $P_H$ (Ziegler, *Lectures on Polytopes*, §2.3), y son enteros (descripción del enunciado). Un vértice $f_F$ está en $\mathrm{Opt}(y)$, $y\neq0$, sii $y/N(y)\in F$. Como el máximo/mínimo de $\varphi$ sobre la cara $\mathrm{Opt}(y)$ se alcanza en vértices:
$$\eta(y)=\max\{\varphi(f_F): F\ni y/N(y)\},\quad \zeta(y)=\min\{\varphi(f_F):F\ni y/N(y)\}\quad(y\ne0),$$
enteros, y $\eta(\lambda y)=\eta(y)$ para $\lambda>0$. Además $\max_Q\varphi=D$ (cota de Lipschitz a lo largo de un camino mínimo; se alcanza en $d_H(j,\cdot)-d_H(j,1)$), luego $\eta(0)=D$, $\zeta(0)=-D$. Como $N(-y)=N(y)$ y $\mathrm{Opt}(-y)=-\mathrm{Opt}(y)$: $\zeta(-y)=-\eta(y)$.

**Lema 2 (paso completo).** Para todo $y\in L$: $N_H(y+e_{ij})=N_H(y)+\eta(y)$ y $N_H(y-e_{ij})=N_H(y)-\zeta(y)$.

*Prueba.* ($\ge$) Si $f\in\mathrm{Opt}(y)$ con $\varphi(f)=\eta(y)$: $N(y+e_{ij})\ge\langle f,y+e_{ij}\rangle=N(y)+\eta(y)$.
($\le$) Sea $x^*$ un flujo entero óptimo para $y$ (Lema 1(iii)). Red residual $R$: todos los arcos de $A(H)$ con coste $+1$ y, para cada arco $(u,w)$ con $x^*_{(u,w)}\ge1$, un arco $(w,u)$ de coste $-1$. Para $f\in\mathrm{Opt}(y)$, la holgura complementaria da $f(w)-f(u)=1$ si $x^*_{(u,w)}>0$, luego todos los costes reducidos $c(u,w)-(f(w)-f(u))$ son $\ge0$: $R$ no tiene ciclos negativos. Sea $d$ la distancia de $j$ a $i$ en $R$ (finita, $H$ conexo) y $P$ un camino mínimo simple. Aumentar $x^*$ en una unidad a lo largo de $P$ (sumar 1 en los arcos directos; restar 1 al arco original de cada arco inverso, posible porque su flujo es $\ge1$ y $P$ es simple) da un flujo $\ge0$ de divergencia $y+e_{ij}$ y coste $N(y)+d$. Así $N(y+e_{ij})\le N(y)+d$. Por último, $\pi:=\mathrm{dist}_R(j,\cdot)$ es un potencial factible de $R$; las restricciones de factibilidad de $R$ son exactamente "$\pi\in\mathrm{Lip}(H)$ y $\pi(w)-\pi(u)=1$ en los arcos con flujo", es decir $\pi\in\mathrm{Opt}(y)$ (módulo constante) por holgura complementaria. Luego $d=\pi(i)-\pi(j)\le\eta(y)$.
La segunda igualdad: $N(y-e_{ij})=N(-y+e_{ij})=N(-y)+\eta(-y)=N(y)-\zeta(y)$. $\square$

## 2. Las series $G_c$ y los polinomios $A_s$

**Triangulaciones.** Los únicos puntos de $P_H\cap L$ son $0$ y los $v_a$ (si $N(y)\le1$, $y\neq 0$, un flujo entero de coste 1 es un solo arco). Si $F$ es una faceta, $n-1$ vértices afínmente independientes de $F$ son linealmente independientes ($0\notin\mathrm{aff}F$), luego sus aristas forman un árbol generador y los $v_a$ son una base de $L$. Por tanto: (1) **toda** triangulación de $\partial P_H$ sin vértices nuevos es unimodular y los vértices de cada símplice maximal forman una base de $L$; (2) en cualquier triangulación unimodular $\Gamma$ del enunciado, los vértices de un símplice maximal $\sigma\subset F$ forman una base de $L$ ($\mathrm{aff}F\cap L$ está a distancia reticular 1 de 0 porque $\langle f_F,v_a\rangle=1$ en los arcos tensos). Existe una triangulación $\Delta$ del complejo frontera de $P_H$ con vértices $\mathrm{vert}(P_H)$: la triangulación *pulling* respecto a un orden de los vértices, que induce triangulaciones en todas las caras (De Loera–Rambau–Santos, *Triangulations*, §4.3).

**Independencia.** Si $T$ es una triangulación unimodular de un subcomplejo $C$ de $\partial P_H$, $|mC\cap L|=\sum_{\tau\in T}|\mathrm{relint}(m\tau)\cap L|=\sum_k f_{k-1}(T)\binom{m-1}{k-1}$ ($m\ge1$), que determina $f(T)$. Luego cada $h_{\Gamma_s}$ solo depende de $|\Gamma_s|=\bigcup\{F:h_F\ge h_s\}$, y podemos tomar $\Gamma=\Delta|_{\text{visible}}$.

**Lema 3.** Para $c\ge2$ sea $G_c(t)=\sum_{y\in L,\ \eta(y)=c}t^{N(y)}$. Entonces $G_c=0$ si $c-1\notin\{h_1,\dots,h_k\}$, y si $c=h_s+1$:
$$A_s(t):=h_{\Gamma_s}(t)-h_{\Gamma_{s-1}}(t)=(1-t)^{n-1}G_c(t).$$
*Prueba.* Cada $y\in L\setminus0$ está en el cono abierto sobre $\mathrm{relint}\,\tau$ de un único $\tau\in\Delta$, y como los vértices de $\tau$ son parte de una base de $L$ y $N$ es lineal ($=\langle f_F,\cdot\rangle$, valor 1 en los vértices) sobre el cono de una faceta $F\supseteq\tau$, $\sum_{y\in\mathrm{cono}^\circ(\tau)}t^{N(y)}=(t/(1-t))^{|\tau|}$. Además $\eta(y)=\eta(\tau):=\max\{\varphi(f_F):F\supseteq\tau\}$ (las facetas que contienen $y/N(y)\in\mathrm{relint}\tau$ son las que contienen $\tau$), y si $\eta(\tau)\ge 2$ ese máximo se alcanza en una faceta visible que contiene un símplice maximal $\sigma\supseteq\tau$ de $\Gamma$, así $\eta(\tau)=H(\tau)+1$ con $H(\tau)=\max_{\sigma\supseteq\tau}h_\sigma$. Las caras de $\Gamma_s$ que no están en $\Gamma_{s-1}$ son las $\tau$ con $H(\tau)=h_s$ (no hay alturas entre $h_s$ y $h_{s-1}$), incluida $\tau=\emptyset$ cuando $s=1$ (convenio $h_{\Gamma_0}=0$), que corresponde a $y=0$ con $\eta(0)=D=h_1+1$ (las facetas con $\varphi=D$ son visibles, $D\ge2$). Por tanto $G_c=\sum_{H(\tau)=c-1}(t/(1-t))^{|\tau|}$ y $(1-t)^{n-1}G_c=\sum_{H(\tau)=h_s}t^{|\tau|}(1-t)^{n-1-|\tau|}=A_s$. Si $\eta(y)=c\ge2$, $y/N(y)$ está en una faceta de altura $c-1$, luego $c-1$ es una de las $h_s$. $\square$

## 3. Prueba de (a)

Sea $\Phi(t)=\sum_{y\in L}(t^{N_G(y)}-t^{N_H(y)})$ (cada coeficiente es una suma finita). Por el Lema 1(iv) para $G$ y $H$:
$h^*_{P_G}-h^*_{P_H}=(1-t)^n(\mathrm{Ehr}_{P_G}-\mathrm{Ehr}_{P_H})=(1-t)^{n-1}\Phi(t).$

**Afirmación.** $\Phi(t)=2\sum_{y\in L:\ \eta(y)\ge2}t^{N_H(y)}\,(t+t^2+\dots+t^{\eta(y)-1})$.

Con ella y el Lema 3: $h^*_{P_G}-h^*_{P_H}=2(1-t)^{n-1}\sum_{s}G_{h_s+1}(t)\,t[h_s]_t=2t\sum_s A_s[h_s]_t=2t\sum_sq_s$, que es (a).

*Prueba de la afirmación.* Partimos $L$ en rectas $\ell=\{x_k=y_0+ke_{ij}:k\in\mathbb Z\}$ (la suma por rectas converge coeficiente a coeficiente: el coeficiente de $t^m$ solo recibe aportes de los finitos $y$ con $N_H(y)\le m$ o $N_G(y)\le m$). Sea $a_k=N_H(x_k)$ y $d_k=a_{k+1}-a_k$. Por el Lema 2, $d_k=\eta(x_k)$ y $d_{k-1}=\zeta(x_k)$; como $\zeta\le\eta$, $(d_k)$ es no decreciente, entera, con $|d_k|\le D$. Además $d_k=D$ para $k\gg0$: si fuese $d_k\le D-1$ para todo $k$, sería $a_k\le a_0+k(D-1)$, contra $a_k\ge\langle f^*,x_k\rangle=\langle f^*,y_0\rangle+kD$ con $\varphi(f^*)=D$. Análogamente $d_k=-D$ para $k\ll0$. Como $D\ge2$ existen
$k_0=\min\{k:d_k\ge2\}$ y $k_1=\max\{k:d_{k-1}\le-2\}$, y $k_1\le k_0$.

Por el Lema 1′, $b_k:=N_G(x_k)=\min_{k'}(a_{k'}+|k-k'|)$. Sea $B_k=a_k$ si $k_1\le k\le k_0$, $B_k=a_{k_0}+(k-k_0)$ si $k\ge k_0$, $B_k=a_{k_1}+(k_1-k)$ si $k\le k_1$. Entonces $B$ es 1-Lipschitz (en $[k_1,k_0]$ se tiene $-1\le d_k\le1$) y $B\le a$ (a la derecha de $k_0$ las pendientes de $a$ son $\ge2$; a la izquierda de $k_1$ son $\le-2$). Así $a_{k'}+|k-k'|\ge B_{k'}+|k-k'|\ge B_k$, y tomando $k'\in\{k,k_0,k_1\}$ se alcanza: $b=B$.

Los puntos de $\ell$ con $\eta\ge2$ son los $x_k$, $k\ge k_0$, y los de $\zeta\le-2$ son los $x_k$, $k\le k_1$. Parte derecha: sea $a'_m=a_{k_0+m}$, $\eta_m=a'_{m+1}-a'_m\ge2$. Entonces
$(1-t)\sum_{m\ge0}(t^{a'_0+m}-t^{a'_m})=t^{a'_0}-\sum_m t^{a'_m}+\sum_m t^{a'_m+1}$ y
$(1-t)\sum_{m\ge0}t^{a'_m}(t+\dots+t^{\eta_m-1})=\sum_m(t^{a'_m+1}-t^{a'_{m+1}})$, que es lo mismo. Como $1-t$ no es divisor de cero en $\mathbb Z[[t]]$:
$\sum_{k\ge k_0}(t^{b_k}-t^{a_k})=\sum_{k\ge k_0}t^{a_k}(t+\dots+t^{\eta(x_k)-1})$.
Aplicando lo mismo a la sucesión invertida $a_{k_1-m}$ (pendientes $-d_{k_1-m-1}\ge2$):
$\sum_{k\le k_1}(t^{b_k}-t^{a_k})=\sum_{k\le k_1}t^{a_k}(t+\dots+t^{-\zeta(x_k)-1})$. En $[k_1,k_0]$, $b=a$ (si $k_0=k_1$ el término común es 0 en ambos lados). Sumando sobre las rectas:
$\Phi=\sum_{\eta(y)\ge2}t^{N(y)}(t+\dots+t^{\eta(y)-1})+\sum_{\zeta(y)\le-2}t^{N(y)}(t+\dots+t^{-\zeta(y)-1})$, y la segunda suma es la primera vía $y\mapsto-y$. $\square$

## 4. Prueba de (b): palindromía

**Lema 4 (traslación).** Para $c\ge2$, $T(y)=y+e_{ij}$ es una biyección $\{y\in L:\eta(y)=c\}\to\{x\in L:\zeta(x)=c\}$ con $N(T y)=N(y)+c$.
*Prueba.* Si $\eta(y)=c$: $N(y+e_{ij})=N(y)+c$ (Lema 2). Para $g\in\mathrm{Opt}(y+e_{ij})$: $\langle g,y\rangle+\varphi(g)=N(y)+c$ y $\langle g,y\rangle\le N(y)$, luego $\varphi(g)\ge c$; y el $f\in\mathrm{Opt}(y)$ con $\varphi(f)=c$ cumple $\langle f,y+e_{ij}\rangle=N(y+e_{ij})$. Así $\zeta(y+e_{ij})=c$. Recíprocamente, si $\zeta(x)=c$: $N(x-e_{ij})=N(x)-c$ (Lema 2), y el mismo argumento da $\eta(x-e_{ij})=c$. Las dos aplicaciones son inversas. $\square$

Por tanto $\sum_{\zeta(x)=c}t^{N(x)}=t^cG_c(t)$.

**Lema 5 (reciprocidad).** Para $c\ge2$: $G_c(1/t)=(-1)^{n-1}\sum_{x\in L:\zeta(x)=c}t^{N(x)}$.

*Prueba.* Escribimos (Lema 3, con $\Delta$ triangulación de toda la frontera y el convenio $\eta(\emptyset)=D$, $\zeta(\emptyset)=-D$): $G_c=\sum_{\tau\in\Delta\cup\{\emptyset\},\ \eta(\tau)=c}(t/(1-t))^{|\tau|}$ y, análogamente, $\sum_{\zeta(x)=c}t^{N(x)}=\sum_{\zeta(\rho)=c}(t/(1-t))^{|\rho|}$ ($x=0$ no cuenta: $\zeta(0)=-D<2$). Como $\frac{1/t}{1-1/t}=\frac{-1}{1-t}$ y $(1-t)^{-k}=\sum_{\rho\subseteq\tau}(t/(1-t))^{|\rho|}$,
$$G_c(1/t)=\sum_{\rho}\Bigl(\tfrac{t}{1-t}\Bigr)^{|\rho|}S(\rho),\qquad S(\rho)=\sum_{\tau\supseteq\rho,\ \eta(\tau)=c}(-1)^{|\tau|}.$$
Sea $K_c$ el subcomplejo de $\Delta$ generado por los símplices maximales contenidos en facetas con $\varphi\ge c$. Entonces $\{\sigma\in\mathrm{lk}_\Delta\rho:\eta(\rho\cup\sigma)\ge c\}=\mathrm{lk}_{K_c}\rho$ (vacío, sin siquiera $\emptyset$, si $\rho\notin K_c$) y
$S(\rho)=(-1)^{|\rho|}\bigl[-\tilde\chi(\mathrm{lk}_{K_c}\rho)+\tilde\chi(\mathrm{lk}_{K_{c+1}}\rho)\bigr]$, con $\tilde\chi(K)=\sum_{\sigma\in K}(-1)^{|\sigma|-1}$.

*Topología.* $|\Delta|=\partial P_H$ es una $(n-2)$-esfera. Para $2\le c\le D$, $|K_c|$ es la unión de las facetas visibles desde $p_c=e_{ij}/(c-\tfrac12)$ (pues $\langle f,p_c\rangle>1\iff\varphi(f)\ge c$), punto exterior ($N(p_c)=D/(c-\frac12)>1$) que no está en ningún hiperplano de faceta. La proyección central desde $p_c$ sobre un hiperplano que separa estrictamente $p_c$ de $P_H$ lleva $|K_c|$ biyectiva y continuamente sobre la proyección de $P_H$, un politopo convexo de dimensión $n-2$: cada rayo desde $p_c$ que corta $P_H$ lo hace por primera vez en un punto de una faceta visible, y el segmento abierto entre $p_c$ y un punto de una faceta visible no toca $P_H$. Como $|K_c|$ es compacto, es una $(n-2)$-bola. $K_{D+1}$ es vacío. En una triangulación de una variedad topológica (con borde), el enlace de una cara $\rho\neq\emptyset$ es una esfera de homología de dimensión $n-2-|\rho|$ si $\rho$ es interior y acíclico si está en el borde (homología local; Munkres, *Elements of Algebraic Topology*, §63). Si todas las facetas de $\Delta$ que contienen $\rho$ tienen $\varphi\ge c$, entonces $\mathrm{lk}_{K_c}\rho=\mathrm{lk}_\Delta\rho$ y $\tilde\chi=(-1)^{n-2-|\rho|}$. Si solo algunas, entonces $\mathrm{lk}_{K_c}\rho$ es un subcomplejo puro propio, de la misma dimensión, de la esfera de homología $\mathrm{lk}_\Delta\rho$. Ese subcomplejo no puede ser una esfera de homología: su clase fundamental sería un ciclo de grado máximo de $\mathrm{lk}_\Delta\rho$ con soporte propio, y en ese grado los ciclos son múltiplos de la clase fundamental, que usa todas las facetas. Luego es acíclico y $\tilde\chi=0$. Si ninguna, el enlace es vacío y $\tilde\chi=0$. Para $\rho=\emptyset$: $\tilde\chi(K_c)=0$ (bola) y $\tilde\chi(K_{c+1})=0$ (bola o vacío). En resumen, $\tilde\chi(\mathrm{lk}_{K_c}\rho)=(-1)^{n-2-|\rho|}[\zeta(\rho)\ge c]$, con $\zeta(\rho)=\min\{\varphi(f_F):F\supseteq\rho\}$. De ahí
$S(\rho)=(-1)^{|\rho|}(-1)^{n-2-|\rho|}\bigl(-[\zeta(\rho)\ge c]+[\zeta(\rho)\ge c+1]\bigr)=(-1)^{n-1}[\zeta(\rho)=c]$. $\square$

**Conclusión (palindromía).** Por los Lemas 4 y 5, $G_c(1/t)=(-1)^{n-1}t^cG_c(t)$. Con $c=h_s+1$ y $A_s=(1-t)^{n-1}G_c$:
$A_s(1/t)=\bigl(\tfrac{t-1}{t}\bigr)^{n-1}(-1)^{n-1}t^cG_c(t)=t^{\,c-n+1}A_s(t)$, es decir $A_s(t)=t^{\,n-2-h_s}A_s(1/t)$. Así los coeficientes de $A_s$ cumplen $a_m=a_{n-2-h_s-m}$ y se anulan para $m>n-2-h_s$. Como $[h_s]_t=t^{h_s-1}[h_s]_{1/t}$, resulta $q_s(t)=t^{\,n-3}q_s(1/t)$.

## 5. Prueba de (b): no negatividad

Sea $u$ un vector genérico próximo a $e_{ij}$ y $\ell=\mathbb Ru$. *Line shelling* de Bruggesser–Mani del complejo frontera de $P_H$ (Ziegler, Thm. 8.12 y su prueba): primero las facetas con $\langle f_F,u\rangle>0$, por orden decreciente de $\langle f_F,u\rangle$ (orden en que la semirrecta $\lambda u$, $\lambda>0$, cruza sus hiperplanos en $x_F=u/\langle f_F,u\rangle$). Si $u$ está bastante cerca de $e_{ij}$, $\varphi(F)>\varphi(F')$ implica $\langle f_F,u\rangle>\langle f_{F'},u\rangle$. Así, para cada $c\ge2$, las facetas con $\varphi\ge c$ forman un segmento inicial, y $|K_c|\setminus|K_{c+1}|=\bigsqcup_{\varphi(F)=c}(F\setminus R_F)$, con $R_F=F\cap\bigcup\{F' \text{ anterior}\}$.

*$R_F$ = facetas de $F$ visibles desde $x_F$ (en $\mathrm{aff}F$).* Las facetas anteriores a $F$ son exactamente las visibles desde $x_F$, pues $\langle f_{F'},x_F\rangle>1\iff\langle f_{F'},u\rangle>\langle f_F,u\rangle$.
(⊇) Sea $G'$ una faceta de $F$ visible desde $x_F$ en $\mathrm{aff}F$ y $F'$ la otra faceta de $P_H$ que contiene a $G'$. Como $\{\langle f_{F'},\cdot\rangle\le1\}\cap\mathrm{aff}F$ es el semiespacio de $\mathrm{aff}F$ limitado por $\mathrm{aff}G'$ que contiene a $F$, se tiene $\langle f_{F'},x_F\rangle>1$.
(⊆) Sea $z\in F\cap F'$ con $F'$ visible. Entonces $z+\epsilon(x_F-z)\notin P_H\supseteq F$ para $\epsilon>0$, luego la dirección $x_F-z$ no está en el cono tangente de $F$ en $z$. Por tanto alguna faceta $G'$ de $F$ con $z\in G'$ cumple que $x_F$ está más allá de $G'$.
Para $u$ genérico, $x_F$ no está en ningún hiperplano de faceta de $F$. Para la primera faceta $F_1$ se tiene $R_{F_1}=\emptyset$.

*Descomposición semiabierta* (Köppe–Verdoolaege, Electron. J. Combin. 15 (2008) R16, Thm. 3). Sea $q\in\mathrm{aff}F$ genérico (no está en ningún hiperplano generado por caras de $\Delta|_F$), cercano a $x_F$ (si $F\ne F_1$) o interior a $F_1$. Entonces $F\setminus R_F=\bigsqcup_{\sigma}H_q\sigma$, donde $\sigma$ recorre los símplices maximales de $\Delta|_F$ y $H_q\sigma=\sigma\setminus\bigcup\{\text{facetas de }\sigma\text{ visibles desde }q\}$.
Prueba breve: $z\in H_q\sigma$ sii $z\in\sigma$ y $z+\epsilon(q-z)\in\sigma$ para $\epsilon>0$ pequeño. Por genericidad, esos puntos están en el interior de un único $\sigma$. El mismo criterio aplicado a $F$ caracteriza $F\setminus R_F$ (las facetas de $F$ visibles desde $q$ coinciden con las visibles desde $x_F$).
Si $r(\sigma)$ es el número de facetas quitadas, como los vértices de $\sigma$ son base de $L$: $\sum_{y\ne0,\ y/N(y)\in H_q\sigma}t^{N(y)}=t^{r(\sigma)}/(1-t)^{n-1}$ si $r(\sigma)\ge1$ (y $1/(1-t)^{n-1}-1$ si $r=0$). El caso $r=0$ solo ocurre para el único símplice de $F_1$ que contiene $q$, y su $-1$ se compensa con $y=0$, que pertenece a $\eta=D$. Si $q\notin F$, todo $\sigma$ tiene $r(\sigma)\ge1$. Luego
$$G_c(t)=\sum_{\varphi(F)=c}\ \sum_{\sigma\in\Delta|_F}\frac{t^{r(\sigma)}}{(1-t)^{n-1}},\qquad A_s(t)=\sum_{\varphi(F)=h_s+1}\ \sum_{\sigma}t^{r(\sigma)}\ \ (\text{coeficientes}\ge0).$$
Por tanto $q_s=A_s[h_s]_t$ tiene coeficientes $\ge0$. $\blacksquare$

## 6. Comprobaciones numéricas de cada paso (aritmética entera exacta)

* `lemmas.py`: Lemas 2, 4 (ambas direcciones), igualdad de cardinales de $\{\zeta=c\}$ y $\{\eta=c\}$ desplazados, la Afirmación de §3 y el Lema 3, en 337 pares $(G,ij)$ aleatorios con $n=4..7$ hasta grado 3. Sin fallos.
* `run_list.py` (triangulación *pulling* + conteo de caras; $h^*$ por BFS): (a) y (b) en **todos** los grafos 2-conexos con $n\le7$ (538 grafos, 3702 órbitas de aristas) y con $n=8$ (7123 grafos, 81 214 órbitas de aristas). Sin fallos.
* `families.py`, `randsearch.py`, `targeted.py`: theta, subdivisiones de $K_4$, Petersen, prismas, Möbius, rejillas, $K_{a,b}$, cúbicos, aleatorios y graduados con $n=9..12$ (más de 1100 pares, hasta 9 alturas distintas). Sin fallos.
