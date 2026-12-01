#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verificar.py -- arbitraje independiente del supuesto contraejemplo guardado en
contraejemplo.json para la conjetura de Blachar--Pajot--Salez:

    "Todo grafo d-regular que satisface CD(0,inf) satisface CD(0,d)."

Convenciones (exactamente las del enunciado):
    Delta f(x)   = sum_{y~x} (f(y) - f(x))                     (laplaciano no normalizado)
    Gamma1(f,g)  = 1/2 (Delta(fg) - f Delta g - g Delta f)
    Gamma2(f,g)  = 1/2 (Delta Gamma1(f,g) - Gamma1(f, Delta g) - Gamma1(g, Delta f))
    CD(0,n) en o : Gamma2(f,f)(o) >= (Delta f(o))^2 / n   para toda f : V -> R
    CD(0,inf)    : Gamma2(f,f)(o) >= 0 en todo vertice o y para toda f.

Del JSON solo se usa la descripcion del objeto: n, aristas, etiquetas (para leer
la funcion de prueba) y la propia funcion de prueba como testigo. Ningun numero
declarado en el JSON se usa para decidir; solo se compara a titulo informativo.
Todas las comparaciones decisivas son exactas (int / Fraction / sympy.Rational).
Los flotantes (numpy) solo aparecen como comprobacion informativa.

Uso:  uv run python verificar.py
La ultima linea impresa es "VEREDICTO: CONFIRMADO" o "VEREDICTO: RECHAZADO <motivo>";
el codigo de salida es 0 solo si se confirma.
"""

import json
import random
import re
import sys
import time
from fractions import Fraction
from math import lcm
from pathlib import Path

import networkx as nx
import numpy as np
import sympy as sp

RUTA_JSON = Path(__file__).resolve().parent / "contraejemplo.json"


class Rechazo(Exception):
    """Motivo por el que no se puede confirmar el contraejemplo."""


def exigir(condicion, motivo):
    if not condicion:
        raise Rechazo(motivo)


def seccion(texto):
    print()
    print("=" * 78)
    print(texto)
    print("=" * 78)


def es_entero(x):
    return isinstance(x, int) and not isinstance(x, bool)


def a_fraccion(x):
    """Conversion exacta a Fraction desde int, Fraction o racional de sympy."""
    if isinstance(x, Fraction):
        return x
    if es_entero(x):
        return Fraction(x)
    if isinstance(x, sp.Rational):  # incluye sympy.Integer
        return Fraction(int(x.p), int(x.q))
    raise Rechazo(f"valor no racional exacto: {x!r}")


def dec(q, cifras=6):
    """Solo para imprimir: aproximacion decimal de un racional exacto."""
    return f"{float(q):.{cifras}f}"


# ---------------------------------------------------------------------------
# Calculo Gamma literal (sirve para Fraction y para expresiones de sympy)
# ---------------------------------------------------------------------------
class CalculoGamma:
    """Delta, Gamma1 y Gamma2 copiados literalmente de las definiciones.

    `peso` multiplica al laplaciano (1 = no normalizado, 1/d = normalizado en un
    grafo d-regular); `normalizar` se aplica a cada valor (sp.expand en modo
    simbolico, identidad en modo numerico)."""

    def __init__(self, adj, mitad, peso=1, normalizar=None):
        self.adj = adj
        self.n = len(adj)
        self.mitad = mitad
        self.peso = peso
        self.normalizar = normalizar or (lambda z: z)

    def Delta(self, h):
        return [self.normalizar(self.peso * sum((h[y] - h[x] for y in self.adj[x]), 0))
                for x in range(self.n)]

    def Gamma1(self, h, g):
        hg = [h[x] * g[x] for x in range(self.n)]
        D_hg, D_h, D_g = self.Delta(hg), self.Delta(h), self.Delta(g)
        return [self.normalizar(self.mitad * (D_hg[x] - h[x] * D_g[x] - g[x] * D_h[x]))
                for x in range(self.n)]

    def Gamma2(self, h, g):
        D_h, D_g = self.Delta(h), self.Delta(g)
        D_G1 = self.Delta(self.Gamma1(h, g))
        G1_h_Dg = self.Gamma1(h, D_g)
        G1_g_Dh = self.Gamma1(g, D_h)
        return [self.normalizar(self.mitad * (D_G1[x] - G1_h_Dg[x] - G1_g_Dh[x]))
                for x in range(self.n)]


# ---------------------------------------------------------------------------
# Metodo A: forma cuadratica de Gamma2(f,f)(o) extraida simbolicamente (sympy)
# ---------------------------------------------------------------------------
def formas_simbolicas(adj):
    n = len(adj)
    xs = sp.symbols(f"f0:{n}")
    C = CalculoGamma(adj, sp.Rational(1, 2), 1, sp.expand)
    f = list(xs)
    G2 = C.Gamma2(f, f)
    Df = C.Delta(f)
    Ms, vs = [], []
    for o in range(n):
        M = [[Fraction(0)] * n for _ in range(n)]
        if G2[o] != 0:
            for mon, coef in sp.Poly(G2[o], *xs).terms():
                if coef == 0:
                    continue
                ind = [i for i, e in enumerate(mon) for _ in range(e)]
                exigir(len(ind) == 2, f"Gamma2(f,f)({o}) no es una forma cuadratica homogenea")
                c = a_fraccion(coef)
                i, j = ind
                if i == j:
                    M[i][i] += c
                else:
                    M[i][j] += c / 2
                    M[j][i] += c / 2
        Ms.append(M)
        v = [Fraction(0)] * n
        if Df[o] != 0:
            for mon, coef in sp.Poly(Df[o], *xs).terms():
                if coef == 0:
                    continue
                ind = [i for i, e in enumerate(mon) for _ in range(e)]
                exigir(len(ind) == 1, f"Delta f({o}) no es una forma lineal homogenea")
                v[ind[0]] += a_fraccion(coef)
        vs.append(v)
    return Ms, vs


# ---------------------------------------------------------------------------
# Metodo B: formula matricial entera
#   Gamma1(f,g)(x) = 1/2 f^T H_x g,  H_x = sum_{y~x} (e_y-e_x)(e_y-e_x)^T
#   Gamma2(f,f)(o) = f^T M_o f,  4 M_o = sum_x L[o][x] H_x - (H_o L + L H_o)
# ---------------------------------------------------------------------------
def matriz_laplaciana(adj):
    n = len(adj)
    L = [[0] * n for _ in range(n)]
    for x in range(n):
        L[x][x] = -len(adj[x])
        for y in adj[x]:
            L[x][y] += 1
    return L


def matrices_H(adj):
    n = len(adj)
    H = []
    for x in range(n):
        Hx = [[0] * n for _ in range(n)]
        for y in adj[x]:
            Hx[x][x] += 1
            Hx[y][y] += 1
            Hx[x][y] -= 1
            Hx[y][x] -= 1
        H.append(Hx)
    return H


def forma_matricial_4(adj, L, H, o):
    """Devuelve la matriz entera 4*M_o."""
    n = len(adj)
    M4 = [[0] * n for _ in range(n)]
    for x in range(n):
        c = L[o][x]
        if c:
            for i in range(n):
                fila = H[x][i]
                for j in range(n):
                    if fila[j]:
                        M4[i][j] += c * fila[j]
    Ho = H[o]
    for i in range(n):
        for j in range(n):
            s = 0
            for k in range(n):
                s += Ho[i][k] * L[k][j] + L[i][k] * Ho[k][j]
            M4[i][j] -= s
    return M4


# ---------------------------------------------------------------------------
# Semidefinicion positiva exacta
# ---------------------------------------------------------------------------
def ldl(M):
    """Eliminacion simetrica exacta con Fraction.

    Una matriz simetrica es PSD sii cada pivote es >= 0 y, cuando un pivote es 0,
    la fila correspondiente del complemento de Schur es nula. Si es PSD devuelve
    (True, Lm, D, '') con M = Lm diag(D) Lm^T (Lm unitriangular inferior, D >= 0)."""
    n = len(M)
    A = [[Fraction(a) for a in fila] for fila in M]
    Lm = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for k in range(n):
        p = A[k][k]
        if p < 0:
            return False, None, None, f"pivote negativo {p} en la posicion {k}"
        if p == 0:
            for j in range(k + 1, n):
                if A[k][j] != 0:
                    return False, None, None, f"pivote nulo en {k} con entrada ({k},{j}) = {A[k][j]} != 0"
            continue
        D[k] = p
        fila_k = A[k]
        for i in range(k + 1, n):
            if A[i][k] != 0:
                l_ik = A[i][k] / p
                Lm[i][k] = l_ik
                fila_i = A[i]
                for j in range(k + 1, n):
                    if fila_k[j] != 0:
                        fila_i[j] -= l_ik * fila_k[j]
    return True, Lm, D, ""


def reconstruye(Lm, D, M):
    """Comprueba exactamente que Lm diag(D) Lm^T == M (certificado de PSD)."""
    n = len(M)
    for i in range(n):
        for j in range(i, n):
            s = sum((Lm[i][k] * D[k] * Lm[j][k] for k in range(i + 1) if D[k] != 0), Fraction(0))
            if s != M[i][j] or M[i][j] != M[j][i]:
                return False
    return True


def psd_por_polinomio_caracteristico(M4):
    """Segundo criterio exacto: para una matriz simetrica real (raices reales),
    p(t) = det(tI - M) = sum c_k t^k tiene todas sus raices >= 0 sii
    (-1)^(n-k) c_k >= 0 para todo k. Devuelve (es_psd, multiplicidad de la raiz 0)."""
    n = len(M4)
    t = sp.Symbol("t")
    coefs = sp.Matrix(M4).charpoly(t).all_coeffs()  # grado n ... grado 0
    exigir(len(coefs) == n + 1 and coefs[0] == 1, "polinomio caracteristico mal formado")
    traza = sum(M4[i][i] for i in range(n))
    exigir(coefs[1] == -traza, "polinomio caracteristico: coeficiente de t^(n-1) != -traza")
    es_psd = all(((-1) ** (n - k)) * coefs[n - k] >= 0 for k in range(n + 1))
    mult0 = 0
    while mult0 <= n and coefs[n - mult0] == 0:
        mult0 += 1
    return es_psd, mult0


def n_optimo_ldl(Lm, D, v):
    """Con M = Lm diag(D) Lm^T: M x = v es resoluble sii w = Lm^{-1} v se anula donde
    D = 0; entonces v^T M^+ v = sum_{D_k>0} w_k^2 / D_k.
    Devuelve (n_opt, x) o (None, z) con z en el nucleo de M y v.z != 0."""
    n = len(v)
    w = [Fraction(0)] * n
    for i in range(n):
        w[i] = Fraction(v[i]) - sum((Lm[i][k] * w[k] for k in range(i)), Fraction(0))
    for k in range(n):
        if D[k] == 0 and w[k] != 0:
            e = [Fraction(int(i == k)) for i in range(n)]
            return None, sustitucion_atras(Lm, e)
    y = [w[k] / D[k] if D[k] != 0 else Fraction(0) for k in range(n)]
    x = sustitucion_atras(Lm, y)
    nopt = sum((w[k] * w[k] / D[k] for k in range(n) if D[k] != 0), Fraction(0))
    return nopt, x


def sustitucion_atras(Lm, y):
    """Resuelve Lm^T x = y."""
    n = len(y)
    x = [Fraction(0)] * n
    for i in reversed(range(n)):
        x[i] = y[i] - sum((Lm[k][i] * x[k] for k in range(i + 1, n)), Fraction(0))
    return x


def n_optimo_sympy(M, v):
    """Segundo metodo: Gauss-Jordan exacto de sympy sobre M x = v."""
    n = len(v)
    Ms = sp.Matrix(n, n, lambda i, j: sp.Rational(M[i][j].numerator, M[i][j].denominator))
    vs = sp.Matrix(n, 1, lambda i, j: sp.Rational(v[i].numerator, v[i].denominator))
    try:
        sol, params = Ms.gauss_jordan_solve(vs)
    except ValueError:
        return None
    sol = sol.subs({p: 0 for p in params})
    exigir(Ms * sol == vs, "sympy: la solucion de M x = v no verifica el sistema")
    return a_fraccion((vs.T * sol)[0, 0])


def matvec(M, x):
    return [sum((M[i][j] * x[j] for j in range(len(x)) if M[i][j] != 0), Fraction(0))
            for i in range(len(M))]


def prod(u, w):
    return sum((a * b for a, b in zip(u, w)), Fraction(0))


def bola(adj, o, radio):
    dist = {o: 0}
    frontera = [o]
    for r in range(1, radio + 1):
        nueva = []
        for x in frontera:
            for y in adj[x]:
                if y not in dist:
                    dist[y] = r
                    nueva.append(y)
        frontera = nueva
    return dist


# ---------------------------------------------------------------------------
# 1. Hipotesis de la conjetura
# ---------------------------------------------------------------------------
def comprobar_hipotesis(datos):
    seccion("1. Hipotesis: grafo simple, no dirigido, localmente finito y d-regular")
    exigir(isinstance(datos, dict) and "n" in datos and "aristas" in datos,
           "el JSON no contiene 'n' y 'aristas'")
    n = datos["n"]
    exigir(es_entero(n) and n > 0, "'n' no es un entero positivo")
    aristas = datos["aristas"]
    exigir(isinstance(aristas, list), "'aristas' no es una lista")
    vistas = set()
    adj_set = [set() for _ in range(n)]
    for k, e in enumerate(aristas):
        exigir(isinstance(e, (list, tuple)) and len(e) == 2, f"arista {k} mal formada: {e!r}")
        u, v = e
        exigir(es_entero(u) and es_entero(v), f"arista {k} con extremos no enteros: {e!r}")
        exigir(0 <= u < n and 0 <= v < n, f"arista {k} fuera de rango: {e!r}")
        exigir(u != v, f"lazo en la arista {k}: {e!r} (el grafo no es simple)")
        clave = frozenset((u, v))
        exigir(clave not in vistas, f"arista repetida {e!r} (multigrafo, no simple)")
        vistas.add(clave)
        adj_set[u].add(v)
        adj_set[v].add(u)
    adj = [sorted(s) for s in adj_set]
    grados = [len(a) for a in adj]
    d = grados[0]
    exigir(all(g == d for g in grados), f"el grafo no es regular: grados {sorted(set(grados))}")
    exigir(d >= 1, "grado 0")
    print(f"  vertices n = {n}, aristas |E| = {len(aristas)} (pares no ordenados distintos, sin lazos)")
    print(f"  grado de cada vertice (recalculado) = {d}  ->  grafo {d}-regular")
    exigir(2 * len(aristas) == n * d, "identidad de los grados 2|E| = n d falla")
    print(f"  2|E| = {2 * len(aristas)} = n*d = {n * d}  OK")
    if "d" in datos:
        exigir(datos["d"] == d, f"el JSON declara d = {datos['d']} pero el grado real es {d}")
        print(f"  el valor declarado d = {datos['d']} coincide con el grado recalculado")

    # Comprobacion cruzada con networkx
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(tuple(e) for e in aristas)
    exigir(G.number_of_nodes() == n and G.number_of_edges() == len(aristas),
           "networkx: numero de vertices/aristas distinto")
    exigir(nx.number_of_selfloops(G) == 0, "networkx: hay lazos")
    exigir(all(G.degree(v) == d for v in G.nodes), "networkx: no es regular")
    exigir(all(sorted(G.neighbors(v)) == adj[v] for v in range(n)), "networkx: adyacencias distintas")
    Lnx = nx.laplacian_matrix(G, nodelist=list(range(n))).toarray()  # D - A
    L = matriz_laplaciana(adj)                                         # A - D
    exigir(all(int(Lnx[i][j]) == -L[i][j] for i in range(n) for j in range(n)),
           "networkx: la matriz laplaciana no coincide")
    print("  networkx: mismos vecinos, grados, sin lazos, laplaciano D-A = -(A-D)  OK")
    conexo = nx.is_connected(G)
    print(f"  conexo: {conexo} (irrelevante para la condicion local); diametro: "
          f"{nx.diameter(G) if conexo else 'n/a'}")
    print("  grafo finito => localmente finito; aristas como pares no ordenados => no dirigido")
    # Triangulos por arista: si el grafo fuera arista-regular, el teorema del articulo
    # (n_opt = 4d/(4+tau) <= d) impediria que fuera contraejemplo.
    taus = {}
    for u in range(n):
        for v in adj[u]:
            if u < v:
                t_uv = len(adj_set[u] & adj_set[v])
                taus[t_uv] = taus.get(t_uv, 0) + 1
    print(f"  vecinos comunes por arista (tau -> numero de aristas): {dict(sorted(taus.items()))}")
    arista_regular = len(taus) == 1
    print(f"  arista-regular: {arista_regular} "
          f"({'cubierto por el teorema del articulo' if arista_regular else 'fuera del teorema del articulo'})")
    return n, adj, d, G, arista_regular, taus


# ---------------------------------------------------------------------------
# 2. Coherencia con la descripcion (grafo de Cayley de D_12) -- informativo
# ---------------------------------------------------------------------------
def comprobar_descripcion(datos, adj, n):
    seccion("2. Coherencia de las aristas con la descripcion Cay(D_12, S) (informativo)")
    etiquetas = datos.get("etiquetas")
    exigir(isinstance(etiquetas, list) and len(etiquetas) == n, "'etiquetas' ausente o de longitud != n")
    etq = []
    for k, e in enumerate(etiquetas):
        exigir(isinstance(e, (list, tuple)) and len(e) == 2 and all(es_entero(c) for c in e),
               f"etiqueta {k} mal formada: {e!r}")
        etq.append((e[0], e[1]))
    exigir(len(set(etq)) == n, "etiquetas repetidas")
    validas = all(e in (1, -1) and 0 <= b < 12 for e, b in etq)
    if not validas or n != 24:
        print("  AVISO: las etiquetas no son elementos (e,b) de D_12; se omite la comparacion")
        return etq
    indice = {lab: i for i, lab in enumerate(etq)}

    def mul(p, q):  # (x -> e x + b) o (x -> e' x + b') = (e e', b + e b')
        return (p[0] * q[0], (p[1] + p[0] * q[1]) % 12)

    def inv(p):
        return (p[0], (-p[0] * p[1]) % 12)

    S = [(1, 4), (1, 8), (-1, 0), (-1, 4), (-1, 1), (-1, 10)]
    simetrico = (1, 0) not in S and all(inv(s) in S for s in S)
    cay = {frozenset((indice[g], indice[mul(g, s)])) for g in etq for s in S}
    reales = {frozenset((u, v)) for u in range(n) for v in adj[u]}
    print(f"  S = {{x+4, x+8, -x, 4-x, 1-x, 10-x}}: cerrado por inversos y sin identidad: {simetrico}")
    print(f"  las aristas del JSON coinciden con Cay(D_12, S): {cay == reales}")
    if cay != reales:
        print("  AVISO: la descripcion verbal no coincide con la lista de aristas;"
              " el objeto evaluado es la lista de aristas")
    return etq


# ---------------------------------------------------------------------------
# 3. Controles de la implementacion en grafos con valores conocidos
# ---------------------------------------------------------------------------
def analizar_vertice(adj, o):
    L = matriz_laplaciana(adj)
    H = matrices_H(adj)
    M4 = forma_matricial_4(adj, L, H, o)
    M = [[Fraction(a, 4) for a in fila] for fila in M4]
    v = [Fraction(a) for a in L[o]]
    es_psd, Lm, D, info = ldl(M)
    nopt = None
    if es_psd:
        exigir(reconstruye(Lm, D, M), "control: la factorizacion LDL^T no reconstruye M")
        nopt, _ = n_optimo_ldl(Lm, D, v)
    return M, v, es_psd, nopt


def controles():
    seccion("3. Controles de la implementacion (convenciones) en grafos conocidos")
    print("  Valores esperados: K_{d+1} es arista-regular con tau = d-1 y, segun el teorema del")
    print("  articulo, n_opt = 4d/(4+tau) (comprobado a mano para K3, K4, K5); los grafos sin")
    print("  triangulos C7, Q3, C6xC6 tienen n_opt = d (Z: Gamma2 = (a/2-b)^2+(e/2-d)^2+(b+d)^2/2;")
    print("  productos cartesianos suman n_opt); Petersen (cintura 5) coincide localmente con el")
    print("  arbol 3-regular, de curvatura 2-d = -1 < 0, luego NO cumple CD(0,inf).")
    casos = [
        ("K3 = C3 (d=2, tau=1)", nx.cycle_graph(3), True, Fraction(8, 5)),
        ("K4 (d=3, tau=2)", nx.complete_graph(4), True, Fraction(2)),
        ("K5 (d=4, tau=3)", nx.complete_graph(5), True, Fraction(16, 7)),
        ("C7 (d=2, sin triangulos)", nx.cycle_graph(7), True, Fraction(2)),
        ("Q3 (d=3, sin triangulos)", nx.hypercube_graph(3), True, Fraction(3)),
        ("C6 x C6 (d=4, sin triangulos)", nx.grid_2d_graph(6, 6, periodic=True), True, Fraction(4)),
        ("Petersen (d=3, cintura 5)", nx.petersen_graph(), False, None),
    ]
    rng = random.Random(12345)
    for nombre, Gc, psd_esp, nopt_esp in casos:
        Gc = nx.convert_node_labels_to_integers(Gc, ordering="sorted")
        adj = [sorted(Gc.neighbors(v)) for v in range(Gc.number_of_nodes())]
        M, v, es_psd, nopt = analizar_vertice(adj, 0)
        # la matriz reproduce la definicion literal sobre funciones enteras aleatorias
        C = CalculoGamma(adj, Fraction(1, 2))
        for _ in range(5):
            f = [Fraction(rng.randint(-6, 6)) for _ in adj]
            exigir(C.Gamma2(f, f)[0] == prod(f, matvec(M, f)), f"control {nombre}: M != definicion")
            exigir(C.Delta(f)[0] == prod(v, f), f"control {nombre}: v != Delta")
        ok = (es_psd == psd_esp) and (nopt == nopt_esp)
        print(f"  {nombre:32s} CD(0,inf): {str(es_psd):5s} n_opt = {str(nopt):6s} "
              f"(esperado {str(psd_esp):5s} {str(nopt_esp):6s})  {'OK' if ok else 'FALLO'}")
        exigir(ok, f"control fallido en {nombre}: la implementacion no reproduce valores conocidos")


# ---------------------------------------------------------------------------
# Lectura de la funcion de prueba del JSON (testigo)
# ---------------------------------------------------------------------------
def leer_testigo(datos, etq, n):
    ft = datos.get("funcion_test")
    if not isinstance(ft, dict) or not isinstance(ft.get("valores"), dict):
        return None, None
    indice = {lab: i for i, lab in enumerate(etq)}
    f = [Fraction(0)] * n
    for clave, valor in ft["valores"].items():
        m = re.fullmatch(r"\s*(-?\d+)\s*,\s*(-?\d+)\s*", clave)
        exigir(m is not None, f"clave de la funcion de prueba ilegible: {clave!r}")
        lab = (int(m.group(1)), int(m.group(2)))
        exigir(lab in indice, f"la etiqueta {lab} de la funcion de prueba no es un vertice")
        if es_entero(valor):
            val = Fraction(valor)
        elif isinstance(valor, str):
            val = Fraction(valor)
        elif isinstance(valor, float):
            val = Fraction(valor)
        else:
            raise Rechazo(f"valor de la funcion de prueba no numerico: {valor!r}")
        f[indice[lab]] = val
    o = None
    texto = str(ft.get("vertice", ""))
    m_idx = re.search(r"indice\s+(\d+)", texto)
    m_lab = re.search(r"\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)", texto)
    if m_idx:
        o = int(m_idx.group(1))
    if m_lab:
        lab = (int(m_lab.group(1)), int(m_lab.group(2)))
        if lab in indice:
            if o is not None and indice[lab] != o:
                print(f"  AVISO: el vertice declarado es ambiguo ({texto!r}); se evalua en todos")
            o = indice[lab] if o is None else o
    return f, o


# ---------------------------------------------------------------------------
# Programa principal
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    print("Verificacion independiente del contraejemplo a la conjetura de Blachar-Pajot-Salez")
    print("Conjetura: si G es d-regular y cumple CD(0,inf), entonces G cumple CD(0,d).")
    print("Delta f(x) = sum_{y~x}(f(y)-f(x)); Gamma1, Gamma2 de Bakry-Emery con el factor 1/2.")
    print(f"Fichero: {RUTA_JSON.name}")
    with open(RUTA_JSON, encoding="utf-8") as fh:
        datos = json.load(fh)

    n, adj, d, G, arista_regular, taus = comprobar_hipotesis(datos)
    etq = comprobar_descripcion(datos, adj, n)
    controles()

    # ------------------------------------------------------------------ 4
    seccion("4. Matriz M_o de Gamma2(.,.)(o) en cada vertice, por dos metodos exactos")
    Ms_A, vs_A = formas_simbolicas(adj)
    print("  Metodo A: Gamma2(f,f)(o) y Delta f(o) desarrollados simbolicamente (sympy) a partir")
    print("            de las definiciones literales, con f = (f0, ..., f%d) simbolos" % (n - 1))
    L = matriz_laplaciana(adj)
    H = matrices_H(adj)
    Ms4_B = [forma_matricial_4(adj, L, H, o) for o in range(n)]
    print("  Metodo B: 4 M_o = sum_x L[o][x] H_x - (H_o L + L H_o) con enteros")
    for o in range(n):
        for i in range(n):
            exigir(L[o][i] == vs_A[o][i], f"Delta f({o}): metodos A y B discrepan")
            for j in range(n):
                exigir(Fraction(Ms4_B[o][i][j], 4) == Ms_A[o][i][j],
                       f"M_{o}[{i}][{j}]: metodos A ({Ms_A[o][i][j]}) y B ({Fraction(Ms4_B[o][i][j], 4)}) discrepan")
    print(f"  A y B coinciden exactamente en los {n} vertices (todas las entradas de M_o y v_o)")
    Ms = Ms_A
    vs = [[Fraction(a) for a in L[o]] for o in range(n)]
    # Metodo C: definicion literal numerica sobre funciones enteras aleatorias
    rng = random.Random(2026)
    C = CalculoGamma(adj, Fraction(1, 2))
    for _ in range(25):
        f = [Fraction(rng.randint(-9, 9)) for _ in range(n)]
        G2 = C.Gamma2(f, f)
        Df = C.Delta(f)
        for o in range(n):
            exigir(G2[o] == prod(f, matvec(Ms[o], f)), "metodo C: Gamma2 literal != f^T M_o f")
            exigir(Df[o] == prod(vs[o], f), "metodo C: Delta literal != v_o . f")
    print("  Metodo C: 25 funciones enteras aleatorias, Gamma2 literal con Fraction == f^T M_o f"
          " en todos los vertices")
    # Propiedades estructurales
    tam_B2 = []
    for o in range(n):
        B2 = bola(adj, o, 2)
        exigir(set(B2) == set(nx.single_source_shortest_path_length(G, o, cutoff=2)),
               "bola B_2 distinta segun networkx")
        tam_B2.append(len(B2))
        for i in range(n):
            exigir(sum(Ms[o][i]) == 0, f"M_{o} no anula las constantes")
            for j in range(n):
                if Ms[o][i][j] != 0:
                    exigir(i in B2 and j in B2, f"M_{o} tiene soporte fuera de B_2({o})")
        exigir(sum(vs[o]) == 0, "v_o no anula las constantes")
    print(f"  M_o simetrica, M_o 1 = 0, v_o . 1 = 0 y soporte de M_o dentro de B_2(o); "
          f"|B_2(o)| = {sorted(set(tam_B2))}")

    # ------------------------------------------------------------------ 5
    seccion("5. Hipotesis CD(0,inf): M_o semidefinida positiva en TODOS los vertices")
    print("  Criterio 1: factorizacion exacta M_o = L D L^T con D >= 0 (reconstruccion comprobada)")
    print("  Criterio 2: signos alternos del polinomio caracteristico exacto de 4 M_o")
    print("  (lambda_min en coma flotante solo como informacion)")
    print(f"  {'v':>3s} {'etiq':>8s} {'|B2|':>5s} {'rango':>6s} {'LDL':>5s} {'polcar':>7s} "
          f"{'mult0':>6s} {'lambda_min(float)':>18s}")
    factor = []
    for o in range(n):
        es_psd1, Lm, D, info = ldl(Ms[o])
        es_psd2, mult0 = psd_por_polinomio_caracteristico(Ms4_B[o])
        exigir(es_psd1 == es_psd2, f"vertice {o}: los dos criterios de PSD discrepan "
                                    f"(LDL={es_psd1}, polcar={es_psd2})")
        if not es_psd1:
            raise Rechazo(f"no cumple CD(0,inf): M_{o} no es semidefinida positiva ({info})")
        exigir(reconstruye(Lm, D, Ms[o]), f"vertice {o}: L D L^T no reconstruye M_o")
        rango = sum(1 for x in D if x != 0)
        exigir(mult0 == n - rango, f"vertice {o}: rango por LDL y por polinomio caracteristico discrepan")
        exigir(sp.Matrix(Ms4_B[o]).rank() == rango, f"vertice {o}: rango de sympy discrepa")
        lmin = float(np.linalg.eigvalsh(np.array(Ms4_B[o], dtype=float) / 4.0).min())
        factor.append((Lm, D))
        print(f"  {o:3d} {str(etq[o]):>8s} {tam_B2[o]:5d} {rango:6d} {'PSD':>5s} {'PSD':>7s} "
              f"{mult0:6d} {lmin:18.2e}")
        exigir(rango == tam_B2[o] - 1, f"vertice {o}: el nucleo de M_o en B_2 no son solo las constantes")
    print(f"  => CD(0,inf) se cumple en los {n} vertices (certificado exacto doble).")
    print("     En cada vertice el nucleo de M_o restringida a B_2(o) son exactamente las constantes.")

    # ------------------------------------------------------------------ 6
    seccion(f"6. Conclusion CD(0,d) con d = {d}: n_opt(o) = v_o^T M_o^+ v_o en cada vertice")
    print("  CD(0,n) en o <=> v_o en rango(M_o) y n >= n_opt(o)  (M_o PSD).")
    print("  n_opt por LDL (sum w_k^2/D_k) y por Gauss-Jordan de sympy; ademas test PSD exacto de")
    print(f"  M_o - v_o v_o^T/{d} (debe fallar) y de M_o - v_o v_o^T/n_opt (debe cumplirse).")
    nopts = []
    testigo_opt = None
    vertices_fallo = []
    for o in range(n):
        Lm, D = factor[o]
        nopt, x = n_optimo_ldl(Lm, D, vs[o])
        nopt_sp = n_optimo_sympy(Ms[o], vs[o])
        exigir(nopt == nopt_sp, f"vertice {o}: n_opt por LDL ({nopt}) y por sympy ({nopt_sp}) discrepan")
        M_d = [[Ms[o][i][j] - vs[o][i] * vs[o][j] / d for j in range(n)] for i in range(n)]
        cd_d, _, _, _ = ldl(M_d)
        if nopt is None:
            # v_o fuera del rango: x es un vector del nucleo con v_o . x != 0
            exigir(all(c == 0 for c in matvec(Ms[o], x)) and prod(vs[o], x) != 0,
                   "certificado de n_opt = infinito invalido")
            exigir(not cd_d, f"vertice {o}: n_opt infinito pero M - vv^T/d PSD")
            nopts.append(None)
            print(f"  v={o:2d}: v_o fuera de rango(M_o) => n_opt = infinito; CD(0,{d}) falla")
        else:
            exigir(matvec(Ms[o], x) == vs[o], f"vertice {o}: M_o x != v_o")
            exigir(prod(vs[o], x) == nopt, f"vertice {o}: v_o . x != n_opt")
            M_opt = [[Ms[o][i][j] - vs[o][i] * vs[o][j] / nopt for j in range(n)] for i in range(n)]
            cd_opt, _, _, _ = ldl(M_opt)
            exigir(cd_opt, f"vertice {o}: M_o - v v^T/n_opt deberia ser PSD")
            exigir(cd_d == (nopt <= d), f"vertice {o}: test PSD de M - vv^T/d incoherente con n_opt")
            nopts.append(nopt)
            print(f"  v={o:2d} {str(etq[o]):>8s}: n_opt = {str(nopt):>8s} = {dec(nopt)}   "
                  f"n_opt > {d}: {nopt > d}   CD(0,{d}) en o: {cd_d}")
        if not cd_d:
            vertices_fallo.append(o)
            if testigo_opt is None:
                testigo_opt = (o, x, nopt)
    print(f"  Vertices donde falla CD(0,{d}): {len(vertices_fallo)} de {n}")
    if not vertices_fallo:
        raise Rechazo(f"el grafo cumple CD(0,{d}) en todos los vertices (n_opt max = {max(nopts)})")
    if arista_regular:
        tau = next(iter(taus))
        esperado = Fraction(4 * d, 4 + tau)
        exigir(all(q == esperado for q in nopts),
               f"grafo arista-regular con n_opt != 4d/(4+tau) = {esperado}: contradice el teorema "
               f"del articulo, se sospecha un error")

    # ------------------------------------------------------------------ 7
    seccion("7. Testigos explicitos de la violacion de CD(0,d) (definiciones literales, Fraction)")
    Cnum = CalculoGamma(adj, Fraction(1, 2))
    # 7a. testigo optimo propio
    o, x, nopt = testigo_opt
    escala = lcm(*[c.denominator for c in x])
    f_opt = [c * escala for c in x]
    f_opt = [c - f_opt[o] for c in f_opt]  # f(o) = 0 (las constantes no cambian nada)
    B2o = bola(adj, o, 2)
    f_opt = [c if v in B2o else Fraction(0) for v, c in enumerate(f_opt)]  # soporte en B_2(o)
    exigir(all(c.denominator == 1 for c in f_opt), "testigo optimo no entero")
    g2 = Cnum.Gamma2(f_opt, f_opt)[o]
    df = Cnum.Delta(f_opt)[o]
    print(f"  7a. Testigo propio (f = M_o^+ v_o reescalado a enteros) en el vertice {o} {etq[o]}:")
    print(f"      f = {[int(c) for c in f_opt]}")
    print(f"      Gamma2(f,f)(o) = {g2},  Delta f(o) = {df},  (Delta f(o))^2/{d} = {df * df / d}")
    print(f"      Gamma2 - (Delta f)^2/{d} = {g2 - df * df / d}  (< 0: {g2 - df * df / d < 0})")
    exigir(g2 >= 0, "el testigo optimo tiene Gamma2 < 0, incoherente con la seccion 5")
    exigir(g2 - df * df / d < 0, "el testigo optimo propio no viola CD(0,d)")
    if nopt is not None:
        exigir(df * df / g2 == nopt, "el cociente (Delta f)^2/Gamma2 del testigo optimo != n_opt")
        print(f"      (Delta f(o))^2 / Gamma2(f,f)(o) = {df * df / g2} = n_opt  OK")

    # 7b. testigo del JSON
    f_json, o_json = leer_testigo(datos, etq, n)
    if f_json is None:
        print("  7b. El JSON no trae funcion de prueba legible (no es necesaria).")
    else:
        G2j = Cnum.Gamma2(f_json, f_json)
        Dj = Cnum.Delta(f_json)
        viola = [x_ for x_ in range(n) if G2j[x_] - Dj[x_] * Dj[x_] / d < 0]
        print(f"  7b. Funcion de prueba del JSON (0 fuera de los valores listados), vertice declarado {o_json}:")
        if o_json is not None:
            g2j, dfj = G2j[o_json], Dj[o_json]
            exigir(g2j == prod(f_json, matvec(Ms[o_json], f_json)), "testigo JSON: definicion != matriz")
            exigir(dfj == prod(vs[o_json], f_json), "testigo JSON: Delta != v_o . f")
            print(f"      Gamma2(f,f)(o) = {g2j}  (literal y via M_o, coinciden)")
            print(f"      Delta f(o)     = {dfj}")
            print(f"      (Delta f(o))^2/{d} = {dfj * dfj / d}")
            print(f"      Gamma2 - (Delta f)^2/{d} = {g2j - dfj * dfj / d}  (< 0: {g2j - dfj * dfj / d < 0})")
            decl = datos["funcion_test"]
            print(f"      [informativo] valores declarados en el JSON: Gamma2 = {decl.get('Gamma2_f_f_en_o')}, "
                  f"Delta = {decl.get('Delta_f_en_o')}, diferencia = {decl.get('Gamma2_menos_Delta2_sobre_6')}")
            if g2j - dfj * dfj / d < 0:
                print("      El testigo del JSON viola CD(0,d) en el vertice declarado: CONFIRMADO")
            else:
                print("      AVISO: el testigo del JSON NO viola CD(0,d) en el vertice declarado")
            if o_json == o:
                print(f"      coincide con el testigo propio de 7a: {f_json == f_opt}")
        print(f"      vertices donde este f viola la desigualdad CD(0,{d}): {viola}")

    # ------------------------------------------------------------------ 8
    seccion("8. Robustez frente a la normalizacion del laplaciano")
    Cnorm = CalculoGamma(adj, Fraction(1, 2), peso=Fraction(1, d))
    g2n = Cnorm.Gamma2(f_opt, f_opt)[o]
    dfn = Cnorm.Delta(f_opt)[o]
    print(f"  Con Delta normalizado (1/d) sum_y (f(y)-f(x)): Gamma2 = {g2n}, (Delta f)^2/{d} = {dfn * dfn / d}")
    print(f"  Gamma2 - (Delta f)^2/{d} = {g2n - dfn * dfn / d}  (< 0: {g2n - dfn * dfn / d < 0});"
          f" escala exacta 1/d^2: {g2n == g2 / d**2 and dfn * dfn == df * df / d**2}")
    exigir(g2n - dfn * dfn / d < 0, "con el laplaciano normalizado no se viola CD(0,d)")
    print("  (en un grafo regular, CD(0,n) es invariante al reescalar Delta por una constante)")

    # ------------------------------------------------------------------ resumen
    seccion("Resumen")
    nmin = min(q for q in nopts if q is not None) if any(q is not None for q in nopts) else None
    print(f"  * Grafo simple, no dirigido, finito, {d}-regular, n = {n}, |E| = {n * d // 2}.")
    print(f"  * CD(0,inf): M_o PSD en los {n} vertices (LDL^T exacta + polinomio caracteristico).")
    print(f"  * CD(0,{d}) falla en {len(vertices_fallo)} vertices; n_opt minimo = {nmin}"
          f" = {dec(nmin) if nmin is not None else 'inf'} > {d}.")
    print(f"  * Testigo entero explicito con Gamma2(f,f)(o) - (Delta f(o))^2/{d} = {g2 - df * df / d} < 0.")
    print(f"  * Grafo no arista-regular (tau por arista: {dict(sorted(taus.items()))}): no contradice"
          f" el teorema del articulo.")
    print("  * NO verificado aqui: las afirmaciones 'contraejemplo_fuerte_d7' y 'familia_infinita'"
          " del JSON (remiten a otros ficheros).")
    print(f"  Tiempo total: {time.time() - t0:.1f} s")


if __name__ == "__main__":
    try:
        main()
    except Rechazo as motivo:
        print()
        print(f"VEREDICTO: RECHAZADO {motivo}")
        sys.exit(1)
    except Exception as exc:  # cualquier error imprevisto impide confirmar
        print()
        print(f"VEREDICTO: RECHAZADO error inesperado en la verificacion: {type(exc).__name__}: {exc}")
        sys.exit(1)
    print("VEREDICTO: CONFIRMADO")
    sys.exit(0)
