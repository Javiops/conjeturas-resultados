#!/usr/bin/env python3
"""
verificar.py -- arbitraje independiente del supuesto contraejemplo de `contraejemplo.json`.

(Texto sin tildes a proposito: toda la salida es ASCII para no depender de la codificacion
de la consola.)

CONJETURA (Koizumi-Liu, partes (1) y (2)).  Sea A un arreglo de n = #A hiperplanos distintos
de R^m, de rango r; T(A) su grafo de topes (vertices = camaras; adyacentes si las separa
exactamente un hiperplano); d(C,D) = n. de hiperplanos que separan C y D; Z = (q^d(C,D));
Mag(A,q) = suma de las entradas de Z^{-1} = P(q)/Q(q) en forma reducida (P, Q coprimos).
    (1) r >= 3 impar:  T(A) NO es vertice-transitivo  <=>  Phi_{2n}(q) | Q(q)
    (2) r >= 4 par:    T(A) NO es vertice-transitivo  <=>  Phi_n(q)    | Q(q)
Un contraejemplo es un arreglo que cumple las hipotesis y para el que los dos lados de la
equivalencia que le corresponde tienen valores de verdad distintos.

QUE SE USA DEL FICHERO.  Solo la lista `normales` (el objeto).  Todo lo demas que trae el
fichero (r, n, Mag, Q, perfiles, topes con testigo...) se recalcula desde cero y unicamente
se coteja al final, a titulo informativo.

CADENA DE LA PRUEBA (todas las comparaciones decisivas son exactas: enteros, Fraction o
polinomios con coeficientes enteros; no se usa coma flotante en ningun sitio).

  a) Camaras.  Cada vector de signos s en {+-1}^n queda clasificado con un certificado
     comprobado en exacto: o bien un punto entero x con s_i*(n_i.x) > 0 para todo i
     (realizable), o bien lambda >= 0, lambda != 0, con sum lambda_i s_i n_i = 0 (alternativa
     de Gordan/Farkas: no realizable).  El numero de camaras se coteja con la formula de
     Whitney-Zaslavsky  sum_{B subconjunto de A} (-1)^{|B|-rango(B)}.
  b) Grafo y metrica.  Adyacencia = diferir en exactamente un signo.  Se comprueba que la
     distancia del grafo (BFS propio y networkx) es la distancia de Hamming (hiperplanos que
     separan), y que las aristas a traves de H_i son tantas como camaras de la restriccion A^{H_i}.
  c) Vertice-transitividad.  Un grafo vertice-transitivo es regular; si hay dos grados
     distintos NO es vertice-transitivo.  Se coteja con las orbitas de Aut(T) (VF2 exhaustivo).
  d) Magnitud.  Z(0) = I, luego det Z != 0 y Z es invertible sobre Q(q).  Mag se calcula
     (via 1) resolviendo Z w = 1 sobre Q(q) con sympy y (via 2) con el sistema cociente por
     una particion equitativa, verificando Z w = 1 en el sistema completo.  La igualdad
     Mag = P/Q se DEMUESTRA ademas con enteros puros, sin sympy:
       (via 3) serie de potencias: Q(q)*Mag(q) - P(q) = 0 mod q^(B+1);
       (via 4) evaluacion en B+1 enteros distintos: P(a)*det Z(a) + det Zb(a)*Q(a) = 0,
               donde Zb es Z orlada con unos (det Zb = -det Z * Mag) y los determinantes se
               calculan con eliminacion de Bareiss propia.
     Si D = det Z y S = 1^T adj(Z) 1, el polinomio Q*S - P*D tiene grado <= B :=
     max((N-1)*diam + gr Q, N*diam + gr P); anularse modulo q^(B+1) (o en B+1 puntos) lo hace
     identicamente nulo, y entonces Mag = S/D = P/Q.
  e) Forma reducida.  mcd(P,Q) = 1 (Euclides propio sobre Q, sympy y resultante), de modo que
     Q es el denominador reducido salvo constante.
  f) Divisibilidad.  Phi_k es monico: Phi_k | Q  <=>  el resto de la division entera es 0.
     Certificados adicionales de "Phi_k no divide a Q": un entero a con Phi_k(a) que no divide
     a Q(a); y, como Q | det Z en Q[q], un primo p = 1 (mod k) y zeta de orden k en F_p con
     det Z(zeta) != 0 (mod p), calculado con aritmetica modular propia.

SALIDA.  La ULTIMA linea es `VEREDICTO: CONFIRMADO` (codigo de salida 0) si el objeto cumple
todas las hipotesis y viola la conclusion, o `VEREDICTO: RECHAZADO <motivo>` (codigo 1).
"""

import ast
import itertools
import json
import math
import re
import sys
import traceback
from collections import Counter, deque
from fractions import Fraction
from pathlib import Path

import networkx as nx
import sympy as sp
from networkx.algorithms.isomorphism import GraphMatcher
from sympy import QQ
from sympy.polys.matrices import DomainMatrix

q = sp.Symbol("q")


# ----------------------------------------------------------------------------------------
# Informe
# ----------------------------------------------------------------------------------------

class Rechazo(Exception):
    """Una comprobacion exigida ha fallado: el veredicto pasa a RECHAZADO."""


AVISOS = []


def ascii_seguro(texto):
    return str(texto).encode("ascii", "backslashreplace").decode("ascii")


def titulo(texto):
    print()
    print("== " + texto + " ==")


def info(texto):
    print("  " + texto)


def ok(texto):
    print("  [OK] " + texto)


def aviso(texto):
    AVISOS.append(texto)
    print("  [AVISO] " + texto)


def exigir(condicion, texto):
    if not condicion:
        print("  [FALLO] " + texto)
        raise Rechazo("fallo la comprobacion: " + texto)
    ok(texto)


def signos_texto(s):
    return "".join("+" if x > 0 else "-" for x in s)


def forma_lineal(v):
    trozos = []
    for j, c in enumerate(v, 1):
        if c == 0:
            continue
        cuerpo = ("x%d" % j) if abs(c) == 1 else ("%d*x%d" % (abs(c), j))
        if not trozos:
            trozos.append(("-" if c < 0 else "") + cuerpo)
        else:
            trozos.append(("- " if c < 0 else "+ ") + cuerpo)
    return " ".join(trozos) if trozos else "0"


# ----------------------------------------------------------------------------------------
# Algebra lineal exacta sobre Q (Fraction)
# ----------------------------------------------------------------------------------------

def producto_escalar(u, v):
    return sum(a * b for a, b in zip(u, v))


def rango(filas):
    """Rango sobre Q por eliminacion gaussiana exacta."""
    M = [[Fraction(x) for x in fila] for fila in filas]
    if not M:
        return 0
    nf, nc = len(M), len(M[0])
    r = 0
    for c in range(nc):
        if r == nf:
            break
        piv = next((i for i in range(r, nf) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(r + 1, nf):
            if M[i][c] != 0:
                t = M[i][c] / M[r][c]
                M[i] = [a - t * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


def nucleo(A):
    """Base de {c : A c = 0} sobre Q (A como lista de filas), por reduccion escalonada exacta."""
    M = [[Fraction(x) for x in fila] for fila in A]
    nf, nc = len(M), len(M[0])
    pivotes = []
    f = 0
    for c in range(nc):
        if f == nf:
            break
        piv = next((i for i in range(f, nf) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[f], M[piv] = M[piv], M[f]
        inv = 1 / M[f][c]
        M[f] = [a * inv for a in M[f]]
        for i in range(nf):
            if i != f and M[i][c] != 0:
                t = M[i][c]
                M[i] = [a - t * b for a, b in zip(M[i], M[f])]
        pivotes.append(c)
        f += 1
    base = []
    for libre in range(nc):
        if libre in pivotes:
            continue
        v = [Fraction(0)] * nc
        v[libre] = Fraction(1)
        for fila, pc in enumerate(pivotes):
            v[pc] = -M[fila][libre]
        base.append(v)
    return base


def a_enteros_primitivos(v):
    """Reescala un vector racional por un escalar POSITIVO hasta enteros sin factor comun."""
    den = 1
    for c in v:
        c = Fraction(c)
        den = den * c.denominator // math.gcd(den, c.denominator)
    ent = [int(Fraction(c) * den) for c in v]
    g = 0
    for c in ent:
        g = math.gcd(g, abs(c))
    return [c // g for c in ent] if g > 1 else ent


# ----------------------------------------------------------------------------------------
# Polinomios con coeficientes enteros (listas en grado creciente; [] es el polinomio 0)
# ----------------------------------------------------------------------------------------

def pol_recortar(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def pol_eval(a, x):
    v = 0
    for c in reversed(a):
        v = v * x + c
    return v


def pol_divmod_monico(a, b):
    """Division euclidea en Z[x] por un divisor monico: devuelve (cociente, resto)."""
    a = pol_recortar(a)
    b = pol_recortar(b)
    if not b or b[-1] != 1:
        raise ValueError("el divisor debe ser monico")
    resto = a[:]
    cociente = [0] * max(0, len(a) - len(b) + 1)
    for i in range(len(a) - len(b), -1, -1):
        t = resto[i + len(b) - 1]
        cociente[i] = t
        if t:
            for j, c in enumerate(b):
                resto[i + j] -= t * c
    return pol_recortar(cociente), pol_recortar(resto)


def pol_grado_mcd(a, b):
    """Grado del mcd en Q[x] (algoritmo de Euclides con Fraction)."""
    A = [Fraction(c) for c in pol_recortar(a)]
    B = [Fraction(c) for c in pol_recortar(b)]
    while B:
        R = A[:]
        while len(R) >= len(B):
            t = R[-1] / B[-1]
            base = len(R) - len(B)
            for j, c in enumerate(B):
                R[base + j] -= t * c
            while R and R[-1] == 0:
                R.pop()
        A, B = B, R
    return len(A) - 1


def pol_de_sympy(expr):
    """Coeficientes enteros (grado creciente) de un polinomio de sympy en q."""
    coefs = sp.Poly(expr, q).all_coeffs()
    if not all(c.is_Integer for c in coefs):
        raise AssertionError("se esperaban coeficientes enteros")
    return pol_recortar([int(c) for c in reversed(coefs)])


def pol_a_sympy(a):
    return sum(sp.Integer(c) * q ** i for i, c in enumerate(a))


_CICLOTOMICOS = {}


def ciclotomico(k):
    """Phi_k = (x^k - 1) / prod_{d | k, d < k} Phi_d, con divisiones exactas entre monicos."""
    if k not in _CICLOTOMICOS:
        num = [-1] + [0] * (k - 1) + [1]
        for d in range(1, k):
            if k % d == 0:
                num, resto = pol_divmod_monico(num, ciclotomico(d))
                if resto:
                    raise AssertionError("division ciclotomica no exacta")
        _CICLOTOMICOS[k] = num
    return _CICLOTOMICOS[k]


def indicatriz(k):
    return sum(1 for j in range(1, k + 1) if math.gcd(j, k) == 1)


# ----------------------------------------------------------------------------------------
# Arreglos de hiperplanos
# ----------------------------------------------------------------------------------------

def circuitos(normales):
    """Circuitos del matroide lineal de las normales, cada uno con su dependencia entera.

    S es circuito  <=>  el espacio de dependencias de {n_i : i en S} tiene dimension 1 y lo
    genera un vector sin coordenadas nulas."""
    n, m = len(normales), len(normales[0])
    res = []
    for k in range(1, n + 1):
        for S in itertools.combinations(range(n), k):
            columnas = [[normales[i][j] for i in S] for j in range(m)]
            base = nucleo(columnas)
            if len(base) == 1 and all(c != 0 for c in base[0]):
                c = a_enteros_primitivos(base[0])
                if not all(sum(ci * normales[i][j] for i, ci in zip(S, c)) == 0 for j in range(m)):
                    raise AssertionError("dependencia de circuito incorrecta")
                res.append((S, c))
    return res


def clasificar_vectores_de_signos(normales, circs):
    """Clasifica los 2^n vectores de signos con certificados exactos.

    No realizable: lambda >= 0, lambda != 0 con sum_i lambda_i s_i n_i = 0 (si existiera x con
    s_i (n_i.x) > 0 para todo i, seria 0 = sum_i lambda_i s_i (n_i.x) > 0).  Los lambda salen
    de un circuito cuyos coeficientes c_i cumplen que s_i c_i tiene signo constante.
    Realizable: punto entero x con s_i (n_i.x) > 0 para todo i, buscado en rejillas crecientes."""
    n, m = len(normales), len(normales[0])
    farkas = {}
    for s in itertools.product((-1, 1), repeat=n):
        for S, c in circs:
            prods = [s[i] * ci for i, ci in zip(S, c)]
            if all(p > 0 for p in prods) or all(p < 0 for p in prods):
                sigma = 1 if prods[0] > 0 else -1
                lam = [0] * n
                for i, p in zip(S, prods):
                    lam[i] = sigma * p
                if not (all(l >= 0 for l in lam) and any(l > 0 for l in lam)):
                    raise AssertionError("lambda no valido")
                if not all(sum(lam[i] * s[i] * normales[i][j] for i in range(n)) == 0 for j in range(m)):
                    raise AssertionError("certificado de Farkas incorrecto")
                farkas[s] = lam
                break
    testigos = {}
    faltan = 2 ** n - len(farkas)
    K = 0
    while len(testigos) < faltan:
        K += 1
        if (2 * K + 1) ** m > 5000000:
            break
        for x in itertools.product(range(-K, K + 1), repeat=m):
            if max(abs(t) for t in x) != K:
                continue
            vals = [producto_escalar(v, x) for v in normales]
            if 0 in vals:
                continue
            s = tuple(1 if t > 0 else -1 for t in vals)
            if s not in testigos:
                testigos[s] = x
    return farkas, testigos, K


def contar_camaras_whitney(vectores):
    """N. de camaras de un arreglo central: sum_{B} (-1)^{|B| - rango(B)}.

    (Whitney: chi(t) = sum_B (-1)^{|B|} t^{m - rango(B)};  Zaslavsky: camaras = (-1)^m chi(-1).)"""
    k = len(vectores)
    total = 0
    for t in range(k + 1):
        for B in itertools.combinations(range(k), t):
            rg = rango([vectores[i] for i in B]) if B else 0
            total += (-1) ** (t - rg)
    return total


def restriccion(normales, i):
    """Normales, sin direcciones repetidas, del arreglo restringido a H_i (en una base de H_i)."""
    base = nucleo([normales[i]])
    vistos = {}
    for j, v in enumerate(normales):
        if j == i:
            continue
        w = [producto_escalar(v, b) for b in base]
        piv = next((c for c in w if c != 0), None)
        if piv is None:
            raise Rechazo("dos hiperplanos coinciden")
        vistos.setdefault(tuple(c / piv for c in w), j)
    return [list(c) for c in vistos]


# ----------------------------------------------------------------------------------------
# Grafos
# ----------------------------------------------------------------------------------------

def distancias_bfs(vecinos):
    res = []
    for origen in range(len(vecinos)):
        d = [-1] * len(vecinos)
        d[origen] = 0
        cola = deque([origen])
        while cola:
            u = cola.popleft()
            for v in vecinos[u]:
                if d[v] < 0:
                    d[v] = d[u] + 1
                    cola.append(v)
        res.append(d)
    return res


def grafo_de_distancias(dist):
    N = len(dist)
    G = nx.Graph()
    G.add_nodes_from(range(N))
    G.add_edges_from((a, b) for a in range(N) for b in range(a + 1, N) if dist[a][b] == 1)
    return G


def automorfismo_que_lleva(G, u, v):
    """Busca (VF2, exhaustivo) un automorfismo de G con u -> v; lo devuelve verificado, o None."""
    G1, G2 = G.copy(), G.copy()
    nx.set_node_attributes(G1, {x: x == u for x in G1}, "raiz")
    nx.set_node_attributes(G2, {x: x == v for x in G2}, "raiz")
    gm = GraphMatcher(G1, G2, node_match=lambda a, b: a["raiz"] == b["raiz"])
    if not gm.is_isomorphic():
        return None
    phi = dict(gm.mapping)
    nodos = sorted(G.nodes())
    if phi.get(u) != v or sorted(phi) != nodos or sorted(phi.values()) != nodos:
        raise AssertionError("VF2 devolvio una aplicacion que no es una biyeccion con u -> v")
    if not all(G.has_edge(phi[a], phi[b]) for a, b in G.edges()):
        raise AssertionError("VF2 devolvio una aplicacion que no conserva aristas")
    return phi


def orbitas_de_automorfismos(G):
    """Orbitas de Aut(G) sobre los vertices: {vertice: representante}."""
    reps, orbita = [], {}
    for v in sorted(G.nodes()):
        for u in reps:
            if automorfismo_que_lleva(G, u, v) is not None:
                orbita[v] = u
                break
        else:
            reps.append(v)
            orbita[v] = v
    return reps, orbita


# ----------------------------------------------------------------------------------------
# Magnitud
# ----------------------------------------------------------------------------------------

def magnitud_por_sistema_lineal(dist):
    """Via 1: resuelve Z w = 1 sobre el cuerpo Q(q) (LU exacta de sympy) y suma los pesos."""
    N = len(dist)
    K = QQ.frac_field(q)
    diam = max(max(f) for f in dist)
    pot = [K.from_sympy(q ** d) for d in range(diam + 1)]
    Zf = DomainMatrix([[pot[d] for d in fila] for fila in dist], (N, N), K)
    unos = DomainMatrix([[K.one] for _ in range(N)], (N, 1), K)
    w = Zf.lu_solve(unos)
    residuo = (Zf * w - unos).to_list()
    if not all(e == K.zero for fila in residuo for e in fila):
        raise AssertionError("la solucion de sympy no cumple Z w = 1")
    total = K.zero
    for fila in w.to_list():
        total = total + fila[0]
    return sp.cancel(K.to_sympy(total))


def forma_reducida(expr):
    """(P, Q) como listas de enteros: expr = P/Q, sin contenido comun y con Q de coeficiente lider > 0."""
    num, den = sp.fraction(sp.cancel(expr))
    cp = sp.Poly(num, q).all_coeffs()
    cq = sp.Poly(den, q).all_coeffs()
    mult = 1
    for c in cp + cq:
        d = int(sp.Rational(c).q)
        mult = mult * d // math.gcd(mult, d)
    P = pol_recortar([int(c * mult) for c in reversed(cp)])
    Q = pol_recortar([int(c * mult) for c in reversed(cq)])
    g = 0
    for c in P + Q:
        g = math.gcd(g, abs(c))
    if g > 1:
        P, Q = [c // g for c in P], [c // g for c in Q]
    if Q[-1] < 0:
        P, Q = [-c for c in P], [-c for c in Q]
    return P, Q


def particion_equitativa(dist):
    """Particion mas gruesa tal que el n. de vertices de cada celda J a distancia d de u solo
    depende de la celda de u (refinamiento iterado partiendo de la particion trivial)."""
    N = len(dist)
    color = [0] * N
    while True:
        firmas = []
        for u in range(N):
            cuenta = Counter((color[v], dist[u][v]) for v in range(N))
            firmas.append((color[u], tuple(sorted(cuenta.items()))))
        etiqueta = {f: i for i, f in enumerate(sorted(set(firmas)))}
        nuevo = [etiqueta[f] for f in firmas]
        if len(set(nuevo)) == len(set(color)):
            return nuevo
        color = nuevo


def magnitud_por_cociente(dist):
    """Via 2: sistema cociente (k x k) por una particion equitativa; el peso resultante,
    constante en cada celda, se verifica despues contra las N ecuaciones de Z w = 1."""
    N = len(dist)
    celda = particion_equitativa(dist)
    k = len(set(celda))
    miembros = [[u for u in range(N) if celda[u] == I] for I in range(k)]
    cuentas = []
    for I in range(k):
        ref = None
        for u in miembros[I]:
            c = Counter((celda[v], dist[u][v]) for v in range(N))
            if ref is None:
                ref = c
            elif c != ref:
                raise AssertionError("la particion no es equitativa")
        cuentas.append(ref)
    K = QQ.frac_field(q)
    diam = max(max(f) for f in dist)
    pot = [K.from_sympy(q ** d) for d in range(diam + 1)]
    filas = [[K.zero] * k for _ in range(k)]
    for I in range(k):
        for (J, d), mult in cuentas[I].items():
            filas[I][J] = filas[I][J] + K.from_sympy(sp.Integer(mult) * q ** d)
    unos = DomainMatrix([[K.one] for _ in range(k)], (k, 1), K)
    wt = [fila[0] for fila in DomainMatrix(filas, (k, k), K).lu_solve(unos).to_list()]
    for u in range(N):
        total = K.zero
        for v in range(N):
            total = total + pot[dist[u][v]] * wt[celda[v]]
        if total != K.one:
            raise AssertionError("el peso del cociente no cumple Z w = 1 en el sistema completo")
    mag = K.zero
    for I in range(k):
        mag = mag + K.from_sympy(sp.Integer(len(miembros[I]))) * wt[I]
    return sp.cancel(K.to_sympy(mag)), [len(x) for x in miembros], [K.to_sympy(w) for w in wt]


def serie_de_magnitud(dist, L):
    """Via 3: coeficientes chi_0..chi_L de Mag = 1^T Z^{-1} 1 en Z[[q]], solo con enteros.

    De Z w = 1 coeficiente a coeficiente:  w_l(u) = [l = 0] - sum_{v != u} w_{l - d(u,v)}(v)."""
    N = len(dist)
    capas = []
    for u in range(N):
        por_d = {}
        for v in range(N):
            if v != u:
                if dist[u][v] < 1:
                    raise AssertionError("distancia nula entre vertices distintos")
                por_d.setdefault(dist[u][v], []).append(v)
        capas.append(sorted(por_d.items()))
    W = [[1] * N]
    for l in range(1, L + 1):
        fila = []
        for u in range(N):
            acc = 0
            for d, lista in capas[u]:
                if d > l:
                    break
                previo = W[l - d]
                for v in lista:
                    acc += previo[v]
            fila.append(-acc)
        W.append(fila)
    return [sum(f) for f in W]


def det_bareiss(M):
    """Determinante exacto de una matriz cuadrada de enteros (eliminacion sin fracciones)."""
    A = [fila[:] for fila in M]
    tam = len(A)
    signo, previo = 1, 1
    for k in range(tam - 1):
        if A[k][k] == 0:
            piv = next((i for i in range(k + 1, tam) if A[i][k] != 0), None)
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            signo = -signo
        akk, fila_k = A[k][k], A[k]
        for i in range(k + 1, tam):
            fila_i = A[i]
            aik = fila_i[k]
            for j in range(k + 1, tam):
                coc, res = divmod(fila_i[j] * akk - aik * fila_k[j], previo)
                if res:
                    raise AssertionError("division no exacta en Bareiss")
                fila_i[j] = coc
        previo = akk
    return signo * A[tam - 1][tam - 1]


def det_mod_p(M, p):
    """Determinante modulo un primo p (eliminacion gaussiana con inversos modulares)."""
    A = [[x % p for x in fila] for fila in M]
    tam = len(A)
    det = 1
    for c in range(tam):
        piv = next((i for i in range(c, tam) if A[i][c] != 0), None)
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det = det * A[c][c] % p
        inv = pow(A[c][c], -1, p)
        fila_c = A[c]
        for i in range(c + 1, tam):
            if A[i][c]:
                t = A[i][c] * inv % p
                fila_i = A[i]
                for j in range(c, tam):
                    fila_i[j] = (fila_i[j] - t * fila_c[j]) % p
    return det % p


def es_primo(p):
    return p >= 2 and all(p % d for d in range(2, math.isqrt(p) + 1))


def orden_multiplicativo(z, p):
    e, t = 1, z % p
    while t != 1:
        t = t * z % p
        e += 1
        if e > p:
            return None
    return e


# ----------------------------------------------------------------------------------------
# Lectura del fichero
# ----------------------------------------------------------------------------------------

def cargar_objeto():
    candidatos = [Path.cwd() / "contraejemplo.json", Path(__file__).resolve().parent / "contraejemplo.json"]
    ruta = next((c for c in candidatos if c.is_file()), None)
    if ruta is None:
        raise Rechazo("no se encuentra contraejemplo.json")
    with open(ruta, "r", encoding="utf-8") as f:
        datos = json.load(f)
    if not isinstance(datos, dict) or "normales" not in datos:
        raise Rechazo("el fichero no contiene la clave `normales`")
    return ruta, datos


def leer_normales(datos):
    crudo = datos["normales"]
    if not isinstance(crudo, list) or not crudo:
        raise Rechazo("`normales` debe ser una lista no vacia")
    filas = []
    for v in crudo:
        if not isinstance(v, list) or not v:
            raise Rechazo("cada normal debe ser una lista no vacia de coordenadas")
        fila = []
        for x in v:
            if isinstance(x, bool) or not isinstance(x, (int, str)):
                raise Rechazo("coordenada no exacta en `normales` (solo enteros o fracciones 'a/b'): %r" % (x,))
            try:
                fila.append(Fraction(x))
            except (ValueError, ZeroDivisionError):
                raise Rechazo("coordenada ilegible en `normales`: %r" % (x,))
        filas.append(fila)
    if any(len(f) != len(filas[0]) for f in filas):
        raise Rechazo("las normales no tienen todas la misma longitud")
    # Reescalar una normal por un escalar positivo no cambia ni el hiperplano ni su lado positivo.
    return [a_enteros_primitivos(f) for f in filas]


def analizar_racional(texto):
    """Lee sin `eval` una expresion racional en q escrita con enteros, + - * / ** y parentesis."""
    if not isinstance(texto, str) or len(texto) > 5000:
        raise ValueError("expresion no admitida")

    def ev(nodo):
        if isinstance(nodo, ast.Expression):
            return ev(nodo.body)
        if isinstance(nodo, ast.Constant) and isinstance(nodo.value, int) and not isinstance(nodo.value, bool):
            return sp.Integer(nodo.value)
        if isinstance(nodo, ast.Name) and nodo.id == "q":
            return q
        if isinstance(nodo, ast.UnaryOp) and isinstance(nodo.op, (ast.USub, ast.UAdd)):
            v = ev(nodo.operand)
            return -v if isinstance(nodo.op, ast.USub) else v
        if isinstance(nodo, ast.BinOp):
            a = ev(nodo.left)
            if isinstance(nodo.op, ast.Pow):
                e = nodo.right
                if not (isinstance(e, ast.Constant) and isinstance(e.value, int) and 0 <= e.value <= 500):
                    raise ValueError("exponente no admitido")
                return a ** e.value
            b = ev(nodo.right)
            if isinstance(nodo.op, ast.Add):
                return a + b
            if isinstance(nodo.op, ast.Sub):
                return a - b
            if isinstance(nodo.op, ast.Mult):
                return a * b
            if isinstance(nodo.op, ast.Div):
                return a / b
        raise ValueError("expresion no admitida")

    return ev(ast.parse(texto, mode="eval"))


# ----------------------------------------------------------------------------------------
# Verificacion
# ----------------------------------------------------------------------------------------

def ejecutar():
    # ------------------------------------------------------------------------------ 0
    titulo("0. Lectura del objeto")
    ruta, datos = cargar_objeto()
    info("fichero: " + ascii_seguro(ruta.name))
    if isinstance(datos.get("descripcion"), str):
        info("descripcion declarada: " + ascii_seguro(datos["descripcion"]))
    normales = leer_normales(datos)
    n, m = len(normales), len(normales[0])
    if n > 12 or m > 8:
        raise Rechazo("objeto demasiado grande para la enumeracion exhaustiva de este guion")
    info("objeto: %d vectores normales en Z^%d; H_i = {x en R^%d : n_i . x = 0}" % (n, m, m))
    for i, v in enumerate(normales, 1):
        info("  H%d: %s = 0" % (i, forma_lineal(v)))
    conocidas = {"descripcion", "normales", "r", "n", "Mag", "Q_reducido", "vertex_transitivo",
                 "perfiles_distancia", "topes_con_testigo"}
    for clave in datos:
        if clave not in conocidas and not re.fullmatch(r"Phi_\d+_divide_Q", clave):
            aviso("clave no reconocida en el fichero (se ignora): " + ascii_seguro(clave))

    # ------------------------------------------------------------------------------ 1
    titulo("1. Hipotesis: arreglo central de hiperplanos distintos; rango y paridad")
    exigir(all(any(c != 0 for c in v) for v in normales),
           "las %d normales son no nulas: cada una define un hiperplano lineal (por el origen), "
           "luego el arreglo es CENTRAL" % n)
    paralelos = [(i + 1, j + 1) for i, j in itertools.combinations(range(n), 2)
                 if rango([normales[i], normales[j]]) < 2]
    exigir(not paralelos, "los hiperplanos son distintos dos a dos (ningun par de normales "
                          "proporcionales): n = #A = %d" % n)
    r = rango(normales)
    r_sympy = int(sp.Matrix(normales).rank())
    exigir(r == r_sympy, "rango r = codim de la interseccion de todos los hiperplanos = %d "
                         "(eliminacion exacta propia) = %d (sympy)" % (r, r_sympy))
    info("arreglo %s (r = %d, dimension ambiente m = %d)" % ("esencial" if r == m else "NO esencial", r, m))
    if r >= 3 and r % 2 == 1:
        parte, k = 1, 2 * n
    elif r >= 4 and r % 2 == 0:
        parte, k = 2, n
    else:
        raise Rechazo("rango r = %d: no se aplica ni la parte (1) (r >= 3 impar) ni la (2) (r >= 4 par)" % r)
    ok("r = %d es %s y >= %d: se aplica la parte (%d), con ciclotomico Phi_%d (%s)"
       % (r, "impar" if parte == 1 else "par", 3 if parte == 1 else 4, parte, k,
          "2n" if parte == 1 else "n"))

    # ------------------------------------------------------------------------------ 2
    titulo("2. Camaras: clasificacion exacta de los 2^n vectores de signos")
    circs = circuitos(normales)
    if circs:
        for S, c in circs:
            info("circuito {%s}: dependencia %s = 0" % (
                ",".join("H%d" % (i + 1) for i in S),
                " ".join("%+d*n%d" % (ci, i + 1) for i, ci in zip(S, c))))
    else:
        info("las normales son linealmente independientes (arreglo booleano): no hay circuitos")
    farkas, testigos, K = clasificar_vectores_de_signos(normales, circs)
    for s, x in testigos.items():
        if not all(s[i] * producto_escalar(normales[i], x) > 0 for i in range(n)):
            raise AssertionError("testigo incorrecto")
    exigir(not (set(farkas) & set(testigos)),
           "ningun vector de signos tiene a la vez punto testigo y certificado de Farkas")
    exigir(len(farkas) + len(testigos) == 2 ** n,
           "los 2^%d = %d vectores de signos quedan clasificados: %d realizables (punto testigo entero, "
           "rejilla |x_j| <= %d) y %d no realizables (certificado de Farkas)"
           % (n, 2 ** n, len(testigos), K, len(farkas)))
    for s in sorted(farkas, reverse=True):
        info("  no realizable %s: lambda = %s" % (signos_texto(s), tuple(farkas[s])))
    N = len(testigos)
    N_whitney = contar_camaras_whitney(normales)
    exigir(N == N_whitney, "n. de camaras N = %d = sum_B (-1)^(|B|-rango B) = %d (Whitney-Zaslavsky)"
           % (N, N_whitney))
    exigir(all(tuple(-a for a in s) in testigos for s in testigos),
           "el conjunto de camaras es cerrado por la antipoda C -> -C")

    # ------------------------------------------------------------------------------ 3
    titulo("3. Grafo de topes T(A) y su metrica")
    topes = sorted(testigos, reverse=True)
    indice = {s: a for a, s in enumerate(topes)}
    # d(C,D) = n. de hiperplanos que separan C y D = n. de signos distintos
    dist = [[sum(1 for a, b in zip(s, t) if a != b) for t in topes] for s in topes]
    G = grafo_de_distancias(dist)
    vecinos = []
    for s in topes:
        lista = []
        for i in range(n):
            t = s[:i] + (-s[i],) + s[i + 1:]
            if t in indice:
                lista.append(indice[t])
        vecinos.append(sorted(lista))
    exigir(all(sorted(G.neighbors(a)) == vecinos[a] for a in range(N)),
           "adyacencia (camaras separadas por exactamente un hiperplano) construida de dos formas: coincide")
    E = G.number_of_edges()
    exigir(nx.is_connected(G), "T(A) es conexo (N = %d vertices, |E| = %d aristas)" % (N, E))
    bfs = distancias_bfs(vecinos)
    nxd = dict(nx.all_pairs_shortest_path_length(G))
    exigir(all(bfs[a][b] == dist[a][b] == nxd[a][b] for a in range(N) for b in range(N)),
           "la distancia del grafo (BFS propio y networkx) coincide con el n. de hiperplanos que "
           "separan en los %d pares ordenados" % (N * N))
    diam = max(max(f) for f in dist)
    exigir(diam == n and all(dist[a][indice[tuple(-x for x in topes[a])]] == n for a in range(N)),
           "diametro = n = %d y d(C,-C) = n para toda camara" % n)
    por_hiperplano = [sum(1 for a in range(N) for b in vecinos[a] if a < b and topes[a][i] != topes[b][i])
                      for i in range(n)]
    por_restriccion = [contar_camaras_whitney(restriccion(normales, i)) for i in range(n)]
    exigir(por_hiperplano == por_restriccion and sum(por_restriccion) == E,
           "aristas a traves de cada H_i = n. de camaras de la restriccion A^{H_i} (Whitney): %s; suma = |E| = %d"
           % (por_restriccion, E))

    # ------------------------------------------------------------------------------ 4
    titulo("4. Vertice-transitividad de T(A)")
    grados = [len(vecinos[a]) for a in range(N)]
    exigir(grados == [G.degree(a) for a in range(N)] and sum(grados) == 2 * E,
           "grados calculados de dos formas coinciden; suma de grados = 2|E| = %d" % (2 * E))
    perfiles = [tuple(Counter(dist[a])[d] for d in range(diam + 1)) for a in range(N)]
    for g, cuantos in sorted(Counter(grados).items()):
        info("  %d camaras con %d paredes (grado %d)" % (cuantos, g, g))
    for perfil, cuantos in sorted(Counter(perfiles).items()):
        info("  perfil de distancias (n. de vertices a distancia 0..%d) %s: %d vertices" % (diam, perfil, cuantos))
    info("camaras (signos respecto de H1..H%d, punto testigo propio, grado):" % n)
    for a, s in enumerate(topes):
        info("  %s  x = %-18s grado %d" % (signos_texto(s), str(tuple(testigos[s])), grados[a]))
    reps, orbita = orbitas_de_automorfismos(G)
    tam_orbitas = sorted(Counter(orbita.values()).values())
    exigir(all(grados[v] == grados[u] and perfiles[v] == perfiles[u] for v, u in orbita.items()),
           "orbitas de Aut(T) por VF2 (automorfismos explicitos verificados): %d orbitas de tamanos %s, "
           "compatibles con grados y perfiles" % (len(reps), tam_orbitas))
    padre = list(range(N))

    def raiz(x):
        while padre[x] != x:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x

    num_aut, tope_aut = 0, 200000
    for phi in GraphMatcher(G, G).isomorphisms_iter():
        num_aut += 1
        for a, b in phi.items():
            padre[raiz(a)] = raiz(b)
        if num_aut >= tope_aut:
            break
    if num_aut < tope_aut:
        clases = Counter(raiz(a) for a in range(N))
        exigir(sorted(clases.values()) == tam_orbitas and all(num_aut % t == 0 for t in tam_orbitas),
               "enumeracion completa de Aut(T): |Aut| = %d; sus orbitas coinciden con las anteriores "
               "y sus tamanos dividen a |Aut|" % num_aut)
    else:
        info("  |Aut(T)| >= %d: se omite la enumeracion completa" % tope_aut)
    if len(set(grados)) > 1:
        certificado_no_vt = "T(A) no es regular (grados %s) y todo grafo vertice-transitivo es regular" \
                            % sorted(set(grados))
    elif len(set(perfiles)) > 1:
        certificado_no_vt = "hay vertices con perfiles de distancia distintos (invariante por automorfismos)"
    else:
        certificado_no_vt = None
    no_vt = len(reps) > 1
    if certificado_no_vt is not None:
        exigir(no_vt, "certificado elemental: " + certificado_no_vt + "; VF2 lo confirma")
    elif no_vt:
        aviso("la no vertice-transitividad descansa solo en la busqueda exhaustiva VF2 (no hay invariante elemental)")
    else:
        ok("T(A) ES vertice-transitivo: automorfismos explicitos verificados llevan el vertice 0 a todos los demas")
    info("=> T(A) %s vertice-transitivo" % ("NO es" if no_vt else "ES"))

    # ------------------------------------------------------------------------------ 5
    titulo("5. Magnitud Mag(A,q) = suma de las entradas de Z^{-1}, por cuatro vias")
    exigir(all(dist[a][a] == 0 for a in range(N)) and all(dist[a][b] >= 1 for a in range(N) for b in range(N) if a != b)
           and all(dist[a][b] == dist[b][a] for a in range(N) for b in range(N)),
           "Z = (q^d(C,D)) es simetrica y Z(0) = I, luego det Z(0) = 1 != 0: Z es invertible sobre Q(q)")
    mag1 = magnitud_por_sistema_lineal(dist)
    ok("via 1 (sympy, Z w = 1 resuelto sobre Q(q) y comprobado): Mag = " + str(sp.factor(mag1)))
    mag2, tam_celdas, wt = magnitud_por_cociente(dist)
    exigir(sp.cancel(mag1 - mag2) == 0,
           "via 2 (sistema cociente %d x %d por una particion equitativa de celdas %s; peso verificado en "
           "las %d ecuaciones de Z w = 1): mismo resultado" % (len(tam_celdas), len(tam_celdas), tam_celdas, N))
    if len(tam_celdas) <= 6:
        for t, w in zip(tam_celdas, wt):
            info("  peso en la celda de %d vertices: %s" % (t, sp.factor(w)))
    P, Q = forma_reducida(mag1)
    P_expr, Q_expr = pol_a_sympy(P), pol_a_sympy(Q)
    info("candidato a forma reducida:  P = %s" % sp.expand(P_expr))
    info("                             Q = %s" % sp.expand(Q_expr))
    gP, gQ = len(P) - 1, len(Q) - 1
    B = max((N - 1) * diam + gQ, N * diam + gP)
    info("cota de grado: gr(Q*S - P*D) <= B = max((N-1)*diam + gr Q, N*diam + gr P) = %d" % B)

    L = B + 8
    chi = serie_de_magnitud(dist, L)
    exigir(chi[0] == N and chi[1] == -2 * E
           and chi[2] == sum(g * g for g in grados) - sum(1 for a in range(N) for b in range(N) if dist[a][b] == 2),
           "serie Mag = sum chi_l q^l: chi_0 = N = %d, chi_1 = -2|E| = %d, chi_2 = sum grado^2 - #{pares a "
           "distancia 2} = %d" % (chi[0], chi[1], chi[2]))
    exigir(all(sum(Q[j] * chi[l - j] for j in range(min(l, gQ) + 1)) == (P[l] if l <= gP else 0)
               for l in range(L + 1)),
           "via 3 (solo enteros): Q(q)*Mag(q) - P(q) = 0 modulo q^%d (> B): Mag = P/Q DEMOSTRADO" % (L + 1))
    info("  chi_0..chi_12 = %s" % chi[:13])

    mitad = (B + 9) // 2 + 1
    puntos = list(range(-mitad, mitad + 1))
    valores_det = {}
    todo_bien = True
    for a0 in puntos:
        Za = [[a0 ** d for d in fila] for fila in dist]
        Zb = [fila + [1] for fila in Za] + [[1] * N + [0]]
        D0 = det_bareiss(Za)
        Sb0 = det_bareiss(Zb)
        valores_det[a0] = D0
        if pol_eval(P, a0) * D0 + Sb0 * pol_eval(Q, a0) != 0:
            todo_bien = False
    exigir(todo_bien and len(puntos) > B,
           "via 4 (solo enteros, Bareiss propio): P(a)*det Z(a) + det Zb(a)*Q(a) = 0 en los %d enteros "
           "a = %d..%d (> B): Mag = P/Q DEMOSTRADO otra vez" % (len(puntos), puntos[0], puntos[-1]))

    Zsym = DomainMatrix.from_Matrix(sp.Matrix(N, N, lambda i, j: q ** dist[i][j]))
    detZ_expr = Zsym.domain.to_sympy(Zsym.det())
    detZ = pol_de_sympy(detZ_expr)
    exigir(len(detZ) - 1 <= N * diam and all(pol_eval(detZ, a0) == valores_det[a0] for a0 in puntos),
           "det Z simbolico (sympy) coincide con Bareiss en %d enteros (> grado maximo %d): det Z = %s"
           % (len(puntos), N * diam, sp.factor(detZ_expr)))
    exigir(sp.rem(detZ_expr, Q_expr, q) == 0, "Q divide a det Z (como debe ocurrir si P/Q es la forma reducida)")

    # ------------------------------------------------------------------------------ 6
    titulo("6. Forma reducida y divisibilidad por Phi_%d" % k)
    grado_mcd = pol_grado_mcd(P, Q)
    res_PQ = sp.resultant(P_expr, Q_expr, q)
    exigir(grado_mcd == 0 and sp.gcd(P_expr, Q_expr).is_number and res_PQ != 0,
           "mcd(P,Q) = 1 (Euclides propio sobre Q; sympy; resultante Res(P,Q) = %s != 0): P/Q es la forma "
           "reducida y Q su denominador (unico salvo constante)" % res_PQ)
    info("Mag(A,q) = P/Q = %s" % sp.factor(mag1))
    factores = []
    for f, e in sp.factor_list(Q_expr)[1]:
        cf = pol_de_sympy(f)
        gr = len(cf) - 1
        nombre = next(("Phi_%d" % j for j in range(1, 2 * gr * gr + 3)
                       if indicatriz(j) == gr and (ciclotomico(j) == cf or ciclotomico(j) == [-c for c in cf])), None)
        factores.append("%s%s" % (nombre if nombre else "(" + str(f) + ")", "^%d" % e if e > 1 else ""))
    info("factorizacion de Q sobre Q: %s" % (" * ".join(factores) if factores else "constante"))

    Phi = ciclotomico(k)
    Phi_expr = pol_a_sympy(Phi)
    exigir(Phi == pol_de_sympy(sp.cyclotomic_poly(k, q)) and len(Phi) - 1 == indicatriz(k),
           "Phi_%d(q) = %s (construccion propia = sympy; grado = phi(%d) = %d)"
           % (k, sp.expand(Phi_expr), k, indicatriz(k)))
    _, resto = pol_divmod_monico(Q, Phi)
    divide = (resto == [])
    resto_sympy = sp.rem(Q_expr, Phi_expr, q)
    res_QPhi = sp.resultant(Q_expr, Phi_expr, q)
    exigir(divide == (resto_sympy == 0) == (res_QPhi == 0),
           "resto de Q entre Phi_%d: %s (division entera propia) = %s (sympy); Res(Q, Phi_%d) = %s"
           % (k, sp.expand(pol_a_sympy(resto)), sp.expand(resto_sympy), k, res_QPhi))
    _, resto_det = pol_divmod_monico(detZ, Phi)
    if divide:
        exigir(resto_det == [], "coherencia: Phi_%d | Q implica Phi_%d | det Z" % (k, k))
    else:
        a_cert = next((a0 for a0 in range(2, 200) if pol_eval(Q, a0) % pol_eval(Phi, a0) != 0), None)
        if a_cert is not None:
            ok("certificado a mano: si Phi_%d | Q en Z[q], Phi_%d(%d) = %d dividiria a Q(%d) = %d; "
               "pero el resto es %d" % (k, k, a_cert, pol_eval(Phi, a_cert), a_cert, pol_eval(Q, a_cert),
                                        pol_eval(Q, a_cert) % pol_eval(Phi, a_cert)))
        if resto_det:
            ok("mas fuerte: Phi_%d ni siquiera divide a det Z (resto no nulo), y Q | det Z" % k)
        certificados = []
        p = k + 1
        while len(certificados) < 3 and p < 100000:
            if es_primo(p):
                zeta = next((z for z in (pow(g, (p - 1) // k, p) for g in range(2, p))
                             if orden_multiplicativo(z, p) == k), None)
                if zeta is not None and pol_eval(Phi, zeta) % p == 0:
                    d0 = det_mod_p([[pow(zeta, d, p) for d in fila] for fila in dist], p)
                    if d0 != 0:
                        certificados.append((p, zeta, d0))
            p += k
        if certificados:
            exigir(bool(resto_det),
                   "certificado modular independiente de la reduccion: det Z(zeta) != 0 (mod p) con zeta de "
                   "orden %d, para (p, zeta, det) = %s; luego Phi_%d no divide a det Z ni, por tanto, a Q"
                   % (k, certificados, k))
    info("=> Phi_%d %s a Q" % (k, "DIVIDE" if divide else "NO divide"))
    divisores_ciclo = [j for j in range(1, 4 * n + 1) if pol_divmod_monico(Q, ciclotomico(j))[1] == []]
    info("ciclotomicos Phi_j (1 <= j <= %d) que dividen a Q: %s" % (4 * n, divisores_ciclo))
    info("(informativo) parte (3): (-1)^l chi_l >= 0 para todo l <= %d: %s"
         % (L, all((-1) ** l * c >= 0 for l, c in enumerate(chi))))

    # ------------------------------------------------------------------------------ 7
    titulo("7. Estructura del objeto (informativo): componentes del matroide")
    comp = list(range(n))

    def rc(x):
        while comp[x] != x:
            comp[x] = comp[comp[x]]
            x = comp[x]
        return x

    for S, _ in circs:
        for i in S[1:]:
            comp[rc(i)] = rc(S[0])
    grupos = {}
    for i in range(n):
        grupos.setdefault(rc(i), []).append(i)
    componentes = sorted(grupos.values())
    if len(componentes) == 1:
        info("el matroide de las normales es conexo: el arreglo es IRREDUCIBLE")
    else:
        producto = sp.Integer(1)
        suma_rangos, producto_camaras = 0, 1
        for S in componentes:
            rS = rango([normales[i] for i in S])
            topes_S = sorted({tuple(s[i] for i in S) for s in topes}, reverse=True)
            dist_S = [[sum(1 for a, b in zip(s, t) if a != b) for t in topes_S] for s in topes_S]
            mag_S = magnitud_por_sistema_lineal(dist_S)
            G_S = grafo_de_distancias(dist_S)
            vt_S = len(orbitas_de_automorfismos(G_S)[0]) == 1
            _, Q_S = forma_reducida(mag_S)
            texto = "componente {%s}: n = %d, r = %d, %d camaras, %s, Mag = %s" % (
                ",".join("H%d" % (i + 1) for i in S), len(S), rS, len(topes_S),
                "vertice-transitivo" if vt_S else "NO vertice-transitivo", sp.factor(mag_S))
            if rS >= 3:
                kS = 2 * len(S) if rS % 2 == 1 else len(S)
                dS = pol_divmod_monico(Q_S, ciclotomico(kS))[1] == []
                texto += "; Phi_%d %s a su Q (la conjetura %s en este factor)" % (
                    kS, "divide" if dS else "no divide", "se cumple" if dS == (not vt_S) else "FALLA")
            info(texto)
            producto *= mag_S
            suma_rangos += rS
            producto_camaras *= len(topes_S)
        exigir(suma_rangos == r and producto_camaras == N and sp.cancel(producto - mag1) == 0,
               "suma de rangos = r, producto de n. de camaras = N y producto de magnitudes = Mag(A,q) "
               "(T(A) es el producto cartesiano de los grafos de los factores)")
        aviso("el arreglo es REDUCIBLE (producto de %d arreglos). El enunciado recibido no exige "
              "irreducibilidad y el objeto cumple todas las hipotesis tal como estan escritas; pero si el "
              "articulo supone implicitamente arreglos irreducibles, este contraejemplo no se aplicaria"
              % len(componentes))

    # ------------------------------------------------------------------------------ 8
    titulo("8. Cotejo con los valores declarados en el fichero (informativo; no decide nada)")

    def cotejar(nombre, funcion):
        if nombre not in datos:
            info("%s: no declarado" % nombre)
            return
        try:
            coincide = bool(funcion(datos[nombre]))
        except Exception as e:  # el fichero no es de fiar: cualquier fallo de lectura es solo un aviso
            coincide = False
            info("  (no se pudo leer %s: %s)" % (nombre, ascii_seguro(e)))
        if coincide:
            ok("%s declarado coincide con el recalculado" % nombre)
        else:
            aviso("%s declarado NO coincide con el recalculado" % nombre)

    def coteja_topes(valor):
        vistos = set()
        for s, x in valor:
            s, x = tuple(s), tuple(x)
            if len(s) != n or len(x) != m or not all(isinstance(t, int) and not isinstance(t, bool) for t in s + x):
                return False
            if not all(s[i] in (-1, 1) and s[i] * producto_escalar(normales[i], x) > 0 for i in range(n)):
                return False
            vistos.add(s)
        return vistos == set(topes) and len(valor) == N

    cotejar("r", lambda v: type(v) is int and v == r)
    cotejar("n", lambda v: type(v) is int and v == n)
    cotejar("Mag", lambda v: sp.cancel(analizar_racional(v) - mag1) == 0)
    cotejar("Q_reducido", lambda v: sp.expand(analizar_racional(v) - Q_expr) == 0
            or sp.expand(analizar_racional(v) + Q_expr) == 0)
    cotejar("vertex_transitivo", lambda v: type(v) is bool and v == (not no_vt))
    cotejar("Phi_%d_divide_Q" % k, lambda v: type(v) is bool and v == divide)
    cotejar("perfiles_distancia", lambda v: {tuple(c for _, c in sorted((int(d), int(c)) for d, c in p_))
                                             for p_ in v} == set(perfiles))
    cotejar("topes_con_testigo", coteja_topes)

    # ------------------------------------------------------------------------------ 9
    titulo("9. Decision")
    info("hipotesis: arreglo central de n = %d hiperplanos distintos en R^%d, rango r = %d (%s, >= %d): "
         "parte (%d)" % (n, m, r, "impar" if parte == 1 else "par", 3 if parte == 1 else 4, parte))
    info("lado izquierdo, 'T(A) no es vertice-transitivo': %s" % ("VERDADERO" if no_vt else "FALSO"))
    info("lado derecho,   'Phi_%d(q) divide a Q(q)':        %s" % (k, "VERDADERO" if divide else "FALSO"))
    violacion = (no_vt != divide)
    info("la equivalencia de la parte (%d) %s para este objeto"
         % (parte, "FALLA" if violacion else "SE CUMPLE"))
    if AVISOS:
        print()
        print("Avisos (no cambian el veredicto, pero hay que leerlos):")
        for a in AVISOS:
            print("  - " + a)
    print()
    if violacion:
        print("VEREDICTO: CONFIRMADO")
        return 0
    print("VEREDICTO: RECHAZADO el objeto cumple la equivalencia de la parte (%d): no es un contraejemplo" % parte)
    return 1


def main():
    try:
        codigo = ejecutar()
    except Rechazo as e:
        print()
        print("VEREDICTO: RECHAZADO " + " ".join(ascii_seguro(e).split()))
        codigo = 1
    except Exception as e:  # cualquier error interno impide confirmar
        print(ascii_seguro(traceback.format_exc()))
        print("VEREDICTO: RECHAZADO error interno del verificador: "
              + " ".join(ascii_seguro("%s: %s" % (type(e).__name__, e)).split()))
        codigo = 1
    sys.stdout.flush()
    return codigo


if __name__ == "__main__":
    sys.exit(main())
