# Prueba de la conjetura (Liao–Precup–Shareshian, `maincon`) para todo $J\subseteq\Delta$

**Resultado.** La conjetura es cierta en su forma general: para todo grupo reductivo complejo conexo $G$,
todo $s\in\mathfrak t$ regular semisimple, todo espacio de Hessenberg $H$, todo $J\subseteq\Delta$ (sin
restricción de tipo) y todo $j\ge 0$,
$$H^{2j}(\mathrm{Hess}(s,H))\big\downarrow^W_{W_J}\;\cong\;\bigoplus_{v\in{}^JW}H^{2(j-\ell_H(v))}(\mathrm{Hess}(s,H_v))$$
como representaciones de $W_J$ (acciones punto de Tymoczko).

**Idea.** Trabajamos en el anillo GKM $R_H\subseteq\bigoplus_{x\in W}S$, que es $H_T^*(\mathrm{Hess}(s,H))$.
Ordenamos las coclases $W_Jv$ con un funcional lineal y filtramos $R_H$ por "anularse en las primeras
coclases". La acción punto de $W_J$ conserva cada coclase y, por tanto, la filtración. Cada graduado se
identifica, de forma $W_J$-equivariante, con el anillo GKM de $\mathrm{Hess}(s,H_v)$ desplazado en
$\ell_H(v)$. La identificación consiste en dividir por una "clase de Euler" explícita
$e_v(uv)=u(\varepsilon_v)$, que es $W_J$-equivariante. La inyectividad es combinatoria. La
sobreyectividad sale de comparar series de Hilbert. Por último se pasa de cohomología equivariante a
ordinaria dividiendo los caracteres graduados por $\det(1-tw)^{-1}$.

Es la versión algebraica (GKM) de la descomposición de Białynicki-Birula para un cocarácter $\lambda$
de $Z(L_J)^\circ$, que conmuta con $N_{L_J}(T)$; sus componentes fijas son los
$\mathrm{Hess}(s,H_v)\cong \mathrm{Hess}(s,H)\cap L_J\dot vB/B$, y la fibra de cada celda atractora
tiene dimensión $\ell_H(v)$. Toda la parte nueva es elemental. Lo único externo es el Hecho A (§1), que el propio enunciado
presupone: sin él no estaría definida la acción punto sobre $H^*$.

---

## 0. Notación y convenciones

* Coeficientes $\mathbb C$. $r=\dim\mathfrak t$. $S=\mathrm{Sym}(\mathfrak t^*)=\mathbb C[\mathfrak t]=H_T^*(\mathrm{pt})$,
  graduado con $\mathfrak t^*$ en grado $1$ (el grado polinomial $d$ corresponde al grado cohomológico $2d$).
  $S^+=\bigoplus_{d>0}S_d$.
* $W=N_G(T)/T$ actúa linealmente en $\mathfrak t^*$, y por tanto en $S$ mediante automorfismos de
  álgebra graduada. Escribimos $w(f)$.
* $\Phi\subseteq\mathfrak t^*$ es reducido: si $\alpha,\beta\in\Phi$ son proporcionales, entonces
  $\beta=\pm\alpha$. Toda raíz es $\mathbb Z$-combinación de $\Delta$ con coeficientes todos $\ge0$
  ($\Phi^+$) o todos $\le0$ ($\Phi^-$). Para $\beta\in\Phi$, $s_\beta\in W$ y
  $x s_\beta x^{-1}=s_{x(\beta)}$ para $x\in W$.
* $M_H:=\{\alpha\in\Phi^+:-\alpha\in\Phi_H^-\}=-\Phi_H^-$. Con esta notación
  $\ell_H(w)=|\{\alpha\in\Phi_H^-:w(\alpha)\in\Phi^+\}|$.
* Para un espacio graduado $V=\bigoplus_{d\ge0}V_d$ con $\dim V_d<\infty$ y un grupo $\Gamma$ que actúa
  preservando el grado: $\mathrm{ch}_V(\gamma;t):=\sum_d\mathrm{tr}(\gamma\mid V_d)\,t^d\in\mathbb C[[t]]$.
  La serie de Hilbert es $\mathrm{HS}(V)=\mathrm{ch}_V(1;t)$.
* $\Phi_J=\mathbb ZJ\cap\Phi$, $\Phi_J^\pm=\Phi_J\cap\Phi^\pm$. Hechos estándar sobre el Levi
  (Springer, *Linear Algebraic Groups*, 2ª ed., §8.4 y §9.2; Humphreys, *Linear Algebraic Groups*, §30.2):
  $L_J$ es reductivo conexo con toro maximal $T$ y sistema de raíces $\Phi_J$;
  $B_J:=B\cap L_J$ es un Borel de $L_J$ con raíces positivas $\Phi_J^+$ y raíces simples $J$;
  $N_{L_J}(T)/T=W_J\subseteq W$ (con la acción restringida sobre $\mathfrak t^*$, que es la identificación
  que da el enunciado).

### Anillo GKM y acción punto

Para un grupo reductivo conexo $G'$ con $T\subseteq B'$, grupo de Weyl $W'$, raíces positivas
$\Phi'^+$, y un espacio de Hessenberg $H'$ (con $M_{H'}=-\Phi_{H'}^-\subseteq\Phi'^+$), definimos
$$R_{H'}:=\Big\{p=(p(x))_{x\in W'}\in\textstyle\bigoplus_{x\in W'}S\;:\;p(x)-p(xs_\beta)\in x(\beta)\,S\ \ \forall x\in W',\ \forall\beta\in M_{H'}\Big\},$$
$$(w\cdot p)(x):=w\big(p(w^{-1}x)\big)\qquad(w\in W').$$
$R_{H'}$ es un $S$-submódulo graduado (producto componente a componente). La acción punto lo conserva:
si $p\in R_{H'}$, entonces
$(w\cdot p)(x)-(w\cdot p)(xs_\beta)=w\big(p(w^{-1}x)-p(w^{-1}xs_\beta)\big)\in w\big(w^{-1}x(\beta)S\big)=x(\beta)S$.
Además es **$S$-semilineal**: $w\cdot(fp)=w(f)\,(w\cdot p)$.

---

## 1. Hecho A (resultados externos, presupuestos por el enunciado)

**Hecho A.** Sea $G'$ un grupo reductivo complejo conexo con $T\subseteq B'$, sea $H'$ un espacio de
Hessenberg y sea $s\in\mathfrak t$ regular semisimple para $G'$ ($\alpha(s)\neq0$ para toda raíz $\alpha$
de $G'$). Sea $X=\mathrm{Hess}(s,H')\subseteq G'/B'$ y $P_{H'}(t):=\sum_{x\in W'}t^{\ell_{H'}(x)}$.

* **(A1)** $X$ es una variedad proyectiva lisa y $T$-estable de dimensión $|\Phi^-_{H'}|$. Sus puntos
  $T$-fijos son los $xB'$ ($x\in W'$). La restricción a los puntos fijos
  $H_T^*(X)\to\bigoplus_{x\in W'}S$ es inyectiva y tiene imagen exactamente $R_{H'}$.
* **(A2)** $H^{\mathrm{impar}}(X)=0$, $H_T^*(X)$ es un $S$-módulo libre y
  $H_T^*(X)\otimes_S\mathbb C\cong H^*(X)$. Por tanto la acción punto desciende a
  $R_{H'}/S^+R_{H'}\cong H^*(X)$. **Esta es, por definición, la acción punto sobre la cohomología
  ordinaria** del enunciado.
* **(A3)** $\sum_j\dim H^{2j}(X)\,t^j=P_{H'}(t)$. En consecuencia,
  $\mathrm{HS}(R_{H'})=P_{H'}(t)/(1-t)^r$ y $\mathrm{HS}(R_{H'}/S^+R_{H'})=P_{H'}(t)$.

*Referencias y comprobación de hipótesis.*

* La lisura y la dimensión son de De Mari–Procesi–Shayman, *Hessenberg varieties*, Trans. AMS 332 (1992)
  529–534 (para $s$ regular semisimple).
* $X$ es cerrado en $G'/B'$ y $T$-estable, porque $\mathrm{Ad}((tg)^{-1})s=\mathrm{Ad}(g^{-1})s$ para
  $t\in T$.
* $(G'/B')^T=\{xB'\}$, y todos esos puntos están en $X$ porque $\mathrm{Ad}(\dot x^{-1})s\in\mathfrak t\subseteq H'$.
* **Espacio tangente.** Con la carta $g=\exp(Y)\dot x$, $Y\in\bigoplus_{\gamma\in x(\Phi^-)}\mathfrak g_\gamma$,
  la condición a primer orden es
  $\sum_\gamma\gamma(s)\,\mathrm{Ad}(\dot x^{-1})Y_\gamma\in H'$. Por tanto
  $T_{xB'}X=\bigoplus_{\gamma\in x(\Phi^-_{H'})}\mathfrak g_\gamma$.
* **Curvas $T$-invariantes.** Las curvas $T$-invariantes de $G'/B'$ por $xB'$ son
  $\overline{U_\gamma xB'}$, con $\gamma\in x(\Phi^-)$, que une $xB'$ con $s_\gamma xB'$ y tiene peso
  $\gamma$. Como
  $\mathrm{Ad}(\dot x^{-1})\mathrm{Ad}(\exp(-cE_\gamma))s=\mathrm{Ad}(\dot x^{-1})s+c\,\gamma(s)\,\mathrm{Ad}(\dot x^{-1})E_\gamma\in\mathfrak t+\mathfrak g_{x^{-1}\gamma}$,
  la curva está en $X$ si y solo si $x^{-1}\gamma\in\Phi^-_{H'}$, es decir, $\gamma=-x(\beta)$ con
  $\beta\in M_{H'}$, y en ese caso $s_\gamma x=xs_\beta$. Son finitas.
* **(A2) y (A3).** Sea $\lambda_0$ un cocarácter de $T$ con $\langle\beta,\lambda_0\rangle>0$ para todo
  $\beta\in\Phi'^+$. Por el teorema de Białynicki-Birula (Ann. of Math. 98 (1973) 480–497, Thm. 4.3,
  aplicado a la variedad proyectiva lisa $X$ con puntos fijos aislados $xB'$), $X$ admite una
  descomposición filtrable en celdas afines de dimensiones
  $|x(\Phi^-_{H'})\cap\Phi'^+|=\ell_{H'}(x)$. Por tanto $H^{\mathrm{impar}}(X)=0$ y el polinomio de
  Poincaré es $\sum_x t^{\ell_{H'}(x)}$. Este polinomio es palíndromo, porque
  $\ell_{H'}(w_0x)=|\Phi^-_{H'}|-\ell_{H'}(x)$, así que da igual contar dimensiones o codimensiones de
  celdas. Véase también Tymoczko, *Paving Hessenberg varieties by affines*, Selecta Math. 13 (2007).
* **Formalidad equivariante.** Con $H^{\mathrm{impar}}(X)=0$, la sucesión espectral de
  $X_T\to BT$ degenera: $H_T^*(X)$ es libre y $H_T^*(X)\otimes_S\mathbb C\cong H^*(X)$
  (Goresky–Kottwitz–MacPherson, Invent. Math. 131 (1998) 25–83, §1.2; Brion, *Equivariant cohomology
  and equivariant intersection theory*, 1998, §1).
* **Localización e imagen GKM.** Las hipótesis son formalidad equivariante y un número finito de puntos
  fijos y de órbitas de dimensión 1, y se cumplen. La restricción es inyectiva y su imagen está dada por
  las aristas anteriores: es exactamente $R_{H'}$ (GKM 1998, Thm. 1.2.2).
* **Acción punto.** Tymoczko (*Permutation actions on equivariant cohomology of flag varieties*,
  Contemp. Math. 460 (2008)) la define con la fórmula de §0 a través de (A1).
* **Series de Hilbert.** De (A2) y (A3), un $S$-módulo libre graduado con
  $R/S^+R$ de serie $P_{H'}$ tiene serie $P_{H'}(t)/(1-t)^r$.

Aplicaremos el Hecho A dos veces. Primero, a $(G,B,H)$. Segundo, a $(L_J,B_J,H_v)$: $L_J$ es reductivo
conexo con el **mismo** toro $T$ (así que también $r=\dim\mathfrak t$ y $S$ es el mismo), y $s$ es
regular para $L_J$ porque $\Phi_J\subseteq\Phi$.

---

## 2. Lemas algebraicos

**Lema 2.1 (aditividad de trazas).** Si $\Gamma$ actúa linealmente en un espacio de dimensión finita
$V$ y $V=F^1\supseteq F^2\supseteq\cdots\supseteq F^{m+1}=0$ son subespacios $\Gamma$-estables, entonces
$\mathrm{tr}(\gamma\mid V)=\sum_k\mathrm{tr}(\gamma\mid F^k/F^{k+1})$.
*Prueba:* en una base adaptada a la filtración, la matriz de $\gamma$ es triangular por bloques. $\square$

**Lema 2.2 (carácter de un módulo libre semilineal).** Sea $\Gamma$ un grupo finito que actúa en
$\mathfrak t^*$ (y por tanto en $S$). Sea $R$ un $S$-módulo graduado libre de rango finito, con
$\dim R_d<\infty$, sobre el que $\Gamma$ actúa preservando el grado, $\mathbb C$-linealmente y
semilinealmente ($\gamma(fp)=\gamma(f)\gamma(p)$). Sea $V=R/S^+R$ con la acción inducida. Entonces
$$\mathrm{ch}_R(\gamma;t)=\mathrm{ch}_S(\gamma;t)\cdot\mathrm{ch}_V(\gamma;t),\qquad \mathrm{ch}_S(\gamma;t)=\det(1-t\gamma\mid\mathfrak t^*)^{-1}.$$
*Prueba.*

1. $S^+R$ es $\Gamma$-estable por la semilinealidad. Por Maschke, en cada grado existe un complemento
   graduado $\Gamma$-estable $U$, con $R_d=U_d\oplus(S^+R)_d$. La proyección da $U\cong V$ como
   $\Gamma$-espacios graduados.
2. La multiplicación $m:S\otimes_{\mathbb C}U\to R$ es $\Gamma$-equivariante para la acción diagonal,
   porque $m(\gamma f\otimes\gamma u)=\gamma(f)\gamma(u)=\gamma(fu)$.
3. $m$ es sobreyectiva, por inducción en $d$: $R_d=U_d+\sum_{a\ge1}S_aR_{d-a}$.
4. $m$ es inyectiva. Un módulo graduado libre finitamente generado sobre $S$ tiene base homogénea
   $\{b_i\}$, de grados $d_i$ (Nakayama graduado). Entonces
   $\dim V_e=\#\{i:d_i=e\}$ y $\dim R_d=\sum_i\dim S_{d-d_i}=\dim(S\otimes U)_d$. Una sobreyección
   entre espacios de igual dimensión finita es biyectiva.
5. $\mathrm{tr}(\gamma\mid(S\otimes U)_d)=\sum_{a+e=d}\mathrm{tr}(\gamma\mid S_a)\,\mathrm{tr}(\gamma\mid U_e)$.
6. Como $\gamma$ tiene orden finito, diagonaliza en $\mathfrak t^*$ con autovalores $\zeta_i$. Los
   monomios en una base propia son vectores propios, de donde
   $\sum_a\mathrm{tr}(\gamma|S_a)t^a=\prod_i(1-\zeta_it)^{-1}$. $\square$

**Lema 2.3.** Para $\delta\in\Phi$ y $g\in S$, $s_\delta(g)-g\in\delta S$.
*Prueba:* para $y\in\mathfrak t^*$, $s_\delta(y)=y-\langle y,\delta^\vee\rangle\delta\equiv y\pmod{\delta S}$.
Como $s_\delta$ es un homomorfismo de anillos y $\delta S$ es un ideal, la congruencia vale para
productos y sumas de elementos de $\mathfrak t^*$, es decir, para todo $g\in S$. $\square$

**Lema 2.4.** Las raíces son formas lineales no nulas, y por tanto primos de grado 1 en el DFU $S$. Dos
raíces no proporcionales son primos no asociados. En particular, si $\gamma_1,\dots,\gamma_k$ son raíces
distintas dos a dos y no opuestas dos a dos (por ejemplo, raíces positivas distintas) y cada una divide
a $g$, entonces $\prod\gamma_i$ divide a $g$. Además, si $\delta\in\Phi$ no es $\pm\gamma_i$ para ningún
$i$, entonces $\delta\nmid\prod\gamma_i$. $\square$

---

## 3. Combinatoria de las coclases $W_Jv$

**Lema 3.1.**

* (a) Para $v\in{}^JW$: $v^{-1}(\Phi_J^+)\subseteq\Phi^+$ y $v^{-1}(\Phi_J^-)\subseteq\Phi^-$.
* (b) Todo $x\in W$ se escribe de forma única como $x=uv$ con $u\in W_J$ y $v\in{}^JW$.
* (c) Todo $u\in W_J$ permuta $\Phi_J$, $\Phi^+\setminus\Phi_J$ y $\Phi^-\setminus\Phi_J$.
* (d) Si $\delta\in\Phi_J$, entonces $s_\delta\in W_J$.

*Prueba.*

* (a) Para $\alpha$ simple: $\ell(s_\alpha v)=\ell(v^{-1}s_\alpha)>\ell(v^{-1})$ si y solo si
  $v^{-1}(\alpha)\in\Phi^+$ (Humphreys, *Reflection Groups and Coxeter Groups*, §1.6–1.7). Así,
  $v^{-1}(\alpha)>0$ para todo $\alpha\in J$. Todo $\beta\in\Phi_J^+$ es combinación entera no negativa
  de $J$, luego $v^{-1}\beta$ es una raíz que es combinación no negativa de raíces positivas, y por tanto
  es positiva. Para $\Phi_J^-=-\Phi_J^+$ basta cambiar el signo.
* (b) Es Humphreys §1.10(c) para coclases a izquierda $wW_J$ y representantes de longitud mínima
  $W^J$, aplicado a $x^{-1}$. Nótese que $v\in{}^JW\iff v^{-1}\in W^J$.
* (c) Para $\alpha\in J$, $s_\alpha$ permuta $\Phi^+\setminus\{\alpha\}$ (Humphreys §1.4). Además
  conserva $\mathbb ZJ$ y su complemento, porque $s_\alpha\beta=\beta-\langle\beta,\alpha^\vee\rangle\alpha$.
  Luego $s_\alpha$ permuta $\Phi_J$ y $\Phi^\pm\setminus\Phi_J$, y los $s_\alpha$ generan $W_J$.
* (d) $\Phi_J$ es un sistema de raíces con base $J$ y grupo de Weyl $W_J$, así que
  $\delta=u'(\alpha)$ con $u'\in W_J$ y $\alpha\in J$ (Humphreys §1.5 aplicado a $\Phi_J$). Entonces
  $s_\delta=u's_\alpha u'^{-1}\in W_J$. $\square$

**Lema 3.2 ($H_v$).** Para $v\in{}^JW$,
$$H_v=\mathfrak b_J\oplus\bigoplus_{\gamma\in\Phi^-_{H_v}}\mathfrak g_\gamma,\qquad \Phi^-_{H_v}=\{\gamma\in\Phi_J^-:\ v^{-1}\gamma\in\Phi_H^-\},$$
es decir, $M_{H_v}=\{\delta\in\Phi_J^+: v^{-1}\delta\in M_H\}$. Además $H_v$ es un espacio de
Hessenberg de $(L_J,B_J)$.

*Prueba.*

* Tenemos $\mathrm{Ad}(\dot v)\mathfrak t=\mathfrak t$ y $\mathrm{Ad}(\dot v)\mathfrak g_\beta=\mathfrak g_{v\beta}$.
  Por tanto $\mathrm{Ad}(\dot v)H=\mathfrak t\oplus\bigoplus_{\beta\in\Phi^+\cup\Phi_H^-}\mathfrak g_{v\beta}$.
* Al cortar con $\mathfrak l_J$ quedan las $\gamma\in\Phi_J$ con $v^{-1}\gamma\in\Phi^+\cup\Phi_H^-$.
  Por el Lema 3.1(a), esto incluye todo $\Phi_J^+$ y, dentro de $\Phi_J^-$, exactamente las $\gamma$
  con $v^{-1}\gamma\in\Phi_H^-$.
* **$B_J$-estabilidad.** $B_J$ es conexo y está generado por $T$ y los $U_\gamma$ con
  $\gamma\in\Phi_J^+$. Cada uno de ellos está en $\dot vB\dot v^{-1}$, porque
  $v^{-1}\gamma\in\Phi^+$. Como $\dot vB\dot v^{-1}$ conserva $\mathrm{Ad}(\dot v)H$ y $L_J$ conserva
  $\mathfrak l_J$, $B_J$ conserva $H_v$. Este es el hecho citado de Precup. $\square$

En $L_J$ definimos $\ell_{H_v}(u):=|\{\gamma\in\Phi^-_{H_v}:u(\gamma)\in\Phi_J^+\}|$ para $u\in W_J$
(la definición del enunciado aplicada a $L_J$), y $P_{H_v}(t)=\sum_{u\in W_J}t^{\ell_{H_v}(u)}$.

**Lema 3.3.** Sea $v\in{}^JW$ y sea $E_v:=v(\Phi_H^-)\cap(\Phi^+\setminus\Phi_J)$. Entonces:

* (a) $|E_v|=\ell_H(v)$.
* (b) $uv(\Phi_H^-)\cap(\Phi^+\setminus\Phi_J)=u(E_v)$ para todo $u\in W_J$.
* (c) $\ell_H(uv)=\ell_H(v)+\ell_{H_v}(u)$.
* (d) $P_H(t)=\sum_{v\in{}^JW}t^{\ell_H(v)}P_{H_v}(t)$.

*Prueba.* Sea $\beta\in\Phi_H^-\subseteq\Phi^-$.

* Si $v\beta\notin\Phi_J$, entonces $uv\beta\notin\Phi_J$ y $uv\beta\in\Phi^+\iff v\beta\in\Phi^+$,
  por el Lema 3.1(c).
* Si $v\beta\in\Phi_J$, entonces $v\beta\in\Phi_J^-$. En efecto, si fuera $v\beta\in\Phi_J^+$, el
  Lema 3.1(a) daría $\beta\in\Phi^+$, lo cual es absurdo.
* Por el Lema 3.2, $\beta\mapsto v\beta$ es una biyección de $\{\beta\in\Phi_H^-:v\beta\in\Phi_J\}$
  sobre $\Phi^-_{H_v}$.

En consecuencia,
$$\ell_H(uv)=\#\{\beta\in\Phi_H^-:v\beta\in\Phi^+\setminus\Phi_J\}+\#\{\gamma\in\Phi^-_{H_v}:u\gamma\in\Phi_J^+\}.$$
Con $u=1$ el segundo sumando es $0$, porque $\Phi^-_{H_v}\subseteq\Phi_J^-$. Esto da (a) y (c). (b) se
sigue de que $u$ permuta $\Phi^+\setminus\Phi_J$. (d) se sigue de (c) y del Lema 3.1(b). $\square$

**Lema 3.4 (orden de las coclases).** Sea $E$ el $\mathbb R$-espacio generado por $\Phi$, con un producto
escalar $W$-invariante $(\,,\,)$ (se obtiene promediando). Cada $s_\gamma$ es la reflexión ortogonal
respecto de $\gamma^\perp$: es una isometría involutiva con $s_\gamma\gamma=-\gamma$ que fija un
hiperplano punto a punto, y ese hiperplano es $\gamma^\perp$. Como $\Delta$ es base de $E$, existen
$\mu,\lambda\in E$ con $(\mu,\alpha)=1$ para todo $\alpha\in\Delta$, $(\lambda,\alpha)=0$ si
$\alpha\in J$ y $(\lambda,\alpha)=1$ si $\alpha\in\Delta\setminus J$. Sea $f(x):=(x\mu,\lambda)$ para
$x\in W$. Entonces:

* (i) $f(ux)=f(x)$ para todo $u\in W_J$.
* (ii) Si $x\in W$ y $\gamma\in\Phi^+\setminus\Phi_J$ con $x^{-1}\gamma\in\Phi^-$, entonces
  $f(s_\gamma x)>f(x)$.

*Prueba.*

* (i) Para $\alpha\in J$, $s_\alpha\lambda=\lambda-\tfrac{2(\lambda,\alpha)}{(\alpha,\alpha)}\alpha=\lambda$,
  luego $u^{-1}\lambda=\lambda$ y $f(ux)=(x\mu,u^{-1}\lambda)=f(x)$.
* (ii) $f(s_\gamma x)=(x\mu,s_\gamma\lambda)=f(x)-\tfrac{2(\lambda,\gamma)}{(\gamma,\gamma)}(\mu,x^{-1}\gamma)$.
  * Escribimos $\gamma=\sum_{\alpha\in\Delta}c_\alpha\alpha$ con $c_\alpha\ge0$. Como $\gamma\notin\mathbb ZJ$,
    algún $c_\alpha>0$ tiene $\alpha\notin J$, luego $(\lambda,\gamma)=\sum_{\alpha\notin J}c_\alpha>0$.
  * Escribimos $x^{-1}\gamma=-\sum d_\alpha\alpha$ con $d_\alpha\ge0$ no todos nulos, luego
    $(\mu,x^{-1}\gamma)=-\sum d_\alpha<0$.
  * Por tanto $f(s_\gamma x)-f(x)>0$. $\square$

---

## 4. La filtración del anillo GKM

Fijamos $J$ y numeramos ${}^JW=\{v_1,\dots,v_m\}$ de modo que $f(v_1)\ge f(v_2)\ge\cdots\ge f(v_m)$
(los empates, en cualquier orden). Escribimos $\ell_k:=\ell_H(v_k)$,
$\varepsilon_k:=\prod_{\gamma\in E_{v_k}}\gamma\in S_{\ell_k}$ y $e_k(u):=u(\varepsilon_k)$ para
$u\in W_J$. Por el Lema 3.3(b), $e_k(u)=\prod_{\gamma\in uv_k(\Phi_H^-)\cap(\Phi^+\setminus\Phi_J)}\gamma$.
Para $1\le k\le m+1$ definimos
$$F^k:=\{p\in R_H:\ p(x)=0\ \text{ para todo }x\in W_Jv_i,\ i<k\}.$$
Son $S$-submódulos graduados, con $F^1=R_H\supseteq F^2\supseteq\cdots\supseteq F^{m+1}=0$.

**Lema 4.1.** Cada $F^k$ es estable por la acción punto de $W_J$.
*Prueba:* para $w\in W_J$, $(w\cdot p)(x)=w(p(w^{-1}x))$ y $w^{-1}x\in W_Jv_i$ si y solo si
$x\in W_Jv_i$. $\square$

**Lema 4.2 (divisibilidad).** Si $p\in F^k$ y $u\in W_J$, entonces $e_k(u)$ divide a $p(uv_k)$ en $S$.

*Prueba.*

1. Sea $x=uv_k$ y sea $\gamma\in x(\Phi_H^-)\cap(\Phi^+\setminus\Phi_J)$. Ponemos
   $\beta:=-x^{-1}\gamma\in M_H$. La condición GKM en la arista $(x,\beta)$ dice
   $p(x)-p(xs_\beta)\in x(\beta)S=\gamma S$, y además $xs_\beta=s_{x\beta}x=s_\gamma x$.
2. Como $x^{-1}\gamma=-\beta\in\Phi^-$, el Lema 3.4(ii) da $f(s_\gamma x)>f(x)$. Si
   $s_\gamma x\in W_Jv_i$, el Lema 3.4(i) da $f(v_i)=f(s_\gamma x)>f(x)=f(v_k)$, luego $i<k$ por la
   elección del orden.
3. Por tanto $p(s_\gamma x)=0$ y $\gamma\mid p(x)$.
4. Estas $\gamma$ son raíces positivas distintas, luego, por el Lema 2.4, su producto $e_k(u)$ divide a
   $p(x)$. $\square$

Definimos $\psi_k(p)(u):=p(uv_k)/e_k(u)\in S$ para $p\in F^k$ y $u\in W_J$.

**Lema 4.3.** $\psi_k(p)\in R_{H_{v_k}}$, el anillo GKM de $(L_J,B_J,H_{v_k})$, con vértices $W_J$ y
aristas $(u,\delta)$, $\delta\in M_{H_{v_k}}$.

*Prueba.* Sean $u\in W_J$, $\delta\in M_{H_{v_k}}$ y $q=\psi_k(p)$.

1. Por el Lema 3.2, $\beta:=v_k^{-1}\delta\in M_H$. Para $x=uv_k$ se tiene
   $xs_\beta=us_{v_k\beta}v_k=us_\delta v_k$, con $us_\delta\in W_J$ por el Lema 3.1(d), y
   $x(\beta)=u(\delta)$.
2. La condición GKM de $p$ da $e_k(u)q(u)-e_k(us_\delta)q(us_\delta)\in u(\delta)S$.
3. Por el Lema 2.3, $e_k(us_\delta)-e_k(u)=u\big(s_\delta(\varepsilon_k)-\varepsilon_k\big)\in u(\delta S)=u(\delta)S$.
4. Restando, $e_k(u)\,\big(q(u)-q(us_\delta)\big)\in u(\delta)S$.
5. $u(\delta)\in\Phi_J$, mientras que todos los factores de $e_k(u)$ están en $\Phi^+\setminus\Phi_J$.
   Por el Lema 2.4, el primo $u(\delta)$ no divide a $e_k(u)$, y por tanto
   $u(\delta)\mid q(u)-q(us_\delta)$. $\square$

**Lema 4.4.** $\psi_k:F^k\to R_{H_{v_k}}$ cumple:

* lleva $(F^k)_d$ a $(R_{H_{v_k}})_{d-\ell_k}$ (a $0$ si $d<\ell_k$);
* $\ker\psi_k=F^{k+1}$;
* $\psi_k(w\cdot p)=w\cdot\psi_k(p)$ para $w\in W_J$, con la acción punto de $W_J$ sobre $R_{H_{v_k}}$.

Por tanto induce una inyección graduada $W_J$-equivariante
$\bar\psi_k:\mathrm{Gr}^k:=F^k/F^{k+1}\hookrightarrow R_{H_{v_k}}[-\ell_k]$.

*Prueba.*

* **Grado.** $e_k(u)$ es homogéneo de grado $\ell_k$.
* **Núcleo.** $\psi_k(p)=0\iff p$ se anula en $W_Jv_k\iff p\in F^{k+1}$.
* **Equivariancia.**
  $(w\cdot p)(uv_k)=w\big(p(w^{-1}uv_k)\big)=w\big(w^{-1}u(\varepsilon_k)\,q(w^{-1}u)\big)=e_k(u)\,(w\cdot q)(u)$. $\square$

**Proposición 4.5.** Cada $\bar\psi_k$ es un isomorfismo. Por tanto, para todo $w\in W_J$,
$$\mathrm{ch}_{R_H}(w;t)=\sum_{k=1}^m t^{\ell_k}\,\mathrm{ch}_{R_{H_{v_k}}}(w;t).$$

*Prueba.*

1. Para cada $d$, por la filtración y por la inyectividad,
   $\dim(R_H)_d=\sum_k\dim\mathrm{Gr}^k_d\le\sum_k\dim(R_{H_{v_k}})_{d-\ell_k}$.
2. Por el Hecho A(A3) para $G$ y para $L_J$ (mismo $r$), y por el Lema 3.3(d), los dos extremos son
   $[t^d]\,P_H(t)/(1-t)^r$ y $[t^d]\sum_kt^{\ell_k}P_{H_{v_k}}(t)/(1-t)^r$, que coinciden.
3. Por tanto cada desigualdad $\dim\mathrm{Gr}^k_d\le\dim(R_{H_{v_k}})_{d-\ell_k}$ es una igualdad, y
   $\bar\psi_k$ es biyectiva.
4. La fórmula de caracteres se sigue del Lema 2.1 en cada grado (filtración $W_J$-estable) y del
   Lema 4.4 (equivariancia). $\square$

---

## 5. Conclusión: la conjetura

Sea $w\in W_J$.

* Por el Hecho A(A2), $R_H$ es libre sobre $S$ y $R_H/S^+R_H\cong H^*(\mathrm{Hess}(s,H))$ con la
  acción punto, restringida aquí a $\Gamma=W_J\subseteq W$. Lo mismo vale para
  $R_{H_v}/S^+R_{H_v}\cong H^*(\mathrm{Hess}(s,H_v))$ con $\Gamma=W_J$.
* El Lema 2.2, aplicado a ambos con el **mismo** $S$ y la misma acción de $W_J$ sobre $\mathfrak t^*$,
  da $\mathrm{ch}_{R_H}(w)=\mathrm{ch}_S(w)\,\mathrm{ch}_{H^*(\mathrm{Hess}(s,H))}(w)$ y
  $\mathrm{ch}_{R_{H_v}}(w)=\mathrm{ch}_S(w)\,\mathrm{ch}_{H^*(\mathrm{Hess}(s,H_v))}(w)$.
* Sustituyendo en la Proposición 4.5 y dividiendo por la serie invertible
  $\mathrm{ch}_S(w;t)=\det(1-tw)^{-1}$ (término constante 1), y escribiendo $t^j$ por grado
  cohomológico $2j$:
$$\sum_{j}\mathrm{tr}\big(w\mid H^{2j}(\mathrm{Hess}(s,H))\big)t^j=\sum_{v\in{}^JW}t^{\ell_H(v)}\sum_k\mathrm{tr}\big(w\mid H^{2k}(\mathrm{Hess}(s,H_v))\big)t^k\qquad(w\in W_J).$$

Comparando coeficientes de $t^j$, los caracteres de $H^{2j}(\mathrm{Hess}(s,H))\downarrow_{W_J}$ y de
$\bigoplus_vH^{2(j-\ell_H(v))}(\mathrm{Hess}(s,H_v))$ coinciden, con la convención $H^{2m}=0$ para
$m<0$, que es automática en la serie. Dos representaciones complejas de dimensión finita de un grupo
finito con el mismo carácter son isomorfas. Esto prueba la conjetura para todo $G,s,H,J,j$, en sus dos
formulaciones, la graduada y la de cada grado $j$. $\blacksquare$

---

## 6. Casos límite y convenciones

* **$J=\varnothing$.** $W_J=1$, $L_J=T$, ${}^JW=W$ y $\mathrm{Hess}(s,H_v)=\{\mathrm{pt}\}$. Para
  $L_J=T$, el anillo GKM tiene un vértice y ninguna arista, así que es $S$. El enunciado se reduce a
  $\dim H^{2j}=\#\{v:\ell_H(v)=j\}$, que es (A3). La prueba lo cubre sin cambios.
* **$J=\Delta$.** ${}^JW=\{1\}$, $H_1=H$ y $f$ es constante. La filtración es trivial y $\psi_1$ es la
  identidad.
* **$G$ no semisimple.** $\mathfrak t^*$ puede ser mayor que $E\otimes\mathbb C$. No afecta: $S$ es
  siempre $\mathrm{Sym}(\mathfrak t^*)$ y $r=\dim\mathfrak t$ es el mismo en $G$ y en $L_J$. El Lema 3.4
  solo usa $E$. Si $\Phi=\varnothing$, todo es trivial.
* **$\dot v$.** $H_v$ no depende del representante $\dot v$, porque $T$ conserva $H$.
* **Elección de $\mu$, $\lambda$ y de los empates.** El resultado final no depende de ella: solo se
  usa para construir la filtración.
* **Convención de la acción punto.** Se ha usado la del enunciado, $(w\cdot p)(u)=w\,p(w^{-1}u)$, en
  ambos lados y con la misma identificación $N_{L_J}(T)/T=W_J\subseteq W$. Si se usara la variante
  $p\mapsto(u\mapsto w^{-1}p(wu))$ (acción a derecha), el carácter pasaría de $\chi(w)$ a
  $\chi(w^{-1})$ en ambos lados a la vez, y la identidad se conserva. De hecho, los caracteres de
  grupos de Weyl son reales.
* **Acción de monodromía.** Si se usa en su lugar, la conclusión se mantiene allí donde se sabe que
  coincide con la acción punto (Brosnan–Chow en tipo A). La prueba anterior es para la acción punto
  definida vía GKM, que es la del enunciado.
* **Cuerpo de coeficientes.** Basta característica 0: Maschke y que los caracteres determinan las
  representaciones. El Hecho A vale con coeficientes $\mathbb Q$ o $\mathbb C$.

---

## 7. Verificación computacional (independiente de la prueba; scripts en este directorio)

* `lemas.py` y `lemas_grandes.py` usan aritmética entera y racional exacta. Comprueban:
  * la definición de ${}^JW$ por longitudes frente al criterio $v^{-1}(J)>0$;
  * la biyección $W_J\times{}^JW\to W$;
  * el Lema 3.1(a), el Lema 3.2 ($M_{H_v}$ es un ideal inferior de $\Phi_J^+$) y el Lema 3.3(a,b,c);
  * el Lema 3.4 (crece o decrece estrictamente sobre cada arista que sale de la coclase; $f$ es
    constante en coclases);
  * la correspondencia de aristas dentro de cada coclase (Lema 4.3).

  Se ejecutaron con **todos** los ideales de Hessenberg y **todos** los $J$ en A3, B2, G2, B3, C3, A4,
  D4, B4 y C4. En F4 se cubrieron los 105 ideales con $J\in\{\varnothing,B_2,B_3,C_3,F_4\}$, y en D5
  los 182 ideales con $J\in\{\varnothing,D_4,D_5\}$. Todo es correcto.
* `gkm.py` y `gkm_todos_J.py` calculan $R_H$ en cada grado $d\le D$ como núcleo de las condiciones
  GKM (RREF módulo $p=1000003$, y también $999983$). Comprueban:
  * $\dim(R_H)_d=[t^d]P_H/(1-t)^r$ (Hecho A);
  * $\dim\mathrm{Gr}^k_d=\dim(R_{H_{v_k}})_{d-\ell_k}$ (Proposición 4.5);
  * la identidad de trazas a nivel GKM para **todo** $w\in W_J$.

  Se ejecutaron con todos los ideales de B3 y C3 con $J$ de tipo $B_2$/$C_2$ hasta $d=6$ (en B3,
  además, con un segundo primo hasta $d=5$). También con todos los $J$ propios no vacíos y todos los
  ideales de B3, C3 y A3 hasta $d=5$, y de G2 hasta $d=8$: en total, 340 pares $(J,M)$, todos
  correctos. Como control, invertir el orden de las coclases rompe la comprobación de la
  Proposición 4.5, lo que muestra que el test es sensible.
