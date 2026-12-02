#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verificar.py -- Verificación independiente, desde cero, del supuesto contraejemplo
a la Conjetura (i) de conj:m2 (arXiv 2607.22297):

    (i) Sea p primo. Todo conjunto de p^2 puntos de AG(4,p) determina todos los
        puntos de alguna recta de PG(3,p) (el hiperplano del infinito).

Del fichero contraejemplo.json solo se usa la DESCRIPCIÓN del objeto: el primo p,
la lista de puntos "T" y, como control de coherencia, la fórmula que la genera.
Todo lo demás (D(T), B, rectas de PG(3,p), rectas contenidas en D(T), ...) se
recalcula aquí con aritmética entera exacta módulo p; no se usa ningún flotante.
Los números guardados en el JSON solo se comparan al final, a título informativo.

Uso:   uv run python verificar.py [ruta/contraejemplo.json]
La última línea impresa es el veredicto; código de salida 0 solo si se confirma.
"""

import itertools
import json
import os
import random
import sys
from collections import Counter

import sympy
from sympy.polys.domains import GF

try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:  # pragma: no cover
    pass


class Rechazo(Exception):
    """El objeto no cumple una hipótesis, no viola la conclusión, o hay incoherencias."""


def exigir(cond, motivo):
    if not cond:
        raise Rechazo(motivo)


def seccion(txt):
    print()
    print("-" * 78)
    print(txt)
    print("-" * 78)


# ---------------------------------------------------------------------------
# Lectura estricta del JSON
# ---------------------------------------------------------------------------

def cargar_json(ruta):
    def sin_duplicados(pares):
        repetidas = sorted(k for k, c in Counter(k for k, _ in pares).items() if c > 1)
        if repetidas:
            raise Rechazo(f"el JSON tiene claves duplicadas {repetidas} (objeto ambiguo)")
        return dict(pares)

    with open(ruta, "r", encoding="utf-8") as f:
        return json.load(f, object_pairs_hook=sin_duplicados)


def es_entero(x):
    return type(x) is int  # excluye bool (subclase de int) y float


def primo_por_division(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


# ---------------------------------------------------------------------------
# PG(3,p) desde cero
# ---------------------------------------------------------------------------

class PG3:
    """Puntos de PG(3,p) = subespacios de dimensión 1 de GF(p)^4 (enteros mod p)."""

    def __init__(self, p):
        self.p = p
        self.inv = {}
        for a in range(1, p):
            b = pow(a, -1, p)
            exigir((a * b) % p == 1, f"inverso modular erróneo de {a} mod {p}")
            self.inv[a] = b
        # Representante canónico: la primera coordenada no nula vale 1.
        self.puntos = []
        for v in itertools.product(range(p), repeat=4):
            nz = [x for x in v if x]
            if nz and nz[0] == 1:
                self.puntos.append(v)
        self.indice = {v: i for i, v in enumerate(self.puntos)}
        # Segundo método (sin inversos): cada vector no nulo es c*P con P canónico, c != 0.
        self.clase = {}
        for i, v in enumerate(self.puntos):
            for c in range(1, p):
                w = tuple((c * x) % p for x in v)
                exigir(w not in self.clase, "un vector no nulo cae en dos clases proyectivas")
                self.clase[w] = i

    def idx(self, v):
        """Índice del punto proyectivo [v] (método 1: normalizar con el inverso modular)."""
        p = self.p
        v = [x % p for x in v]
        for x in v:
            if x:
                a = self.inv[x]
                return self.indice[tuple((a * y) % p for y in v)]
        raise Rechazo("se intentó proyectivizar el vector nulo")

    def rectas_por_pares(self):
        """Rectas como conjuntos de índices: <P,Q> = {P} U {Q + mu*P : mu en GF(p)}."""
        p, pts = self.p, self.puntos
        rectas = set()
        for i in range(len(pts)):
            P = pts[i]
            for j in range(i + 1, len(pts)):
                Q = pts[j]
                L = frozenset([i] + [self.idx([Q[k] + mu * P[k] for k in range(4)])
                                     for mu in range(p)])
                exigir(len(L) == p + 1, "una recta generada por dos puntos no tiene p+1 puntos")
                rectas.add(L)
        return rectas

    def subespacios_rref(self):
        """Subespacios de dimensión 2 de GF(p)^4 vía matrices 2x4 escalonadas reducidas."""
        p = self.p
        res = []
        for c1, c2 in itertools.combinations(range(4), 2):
            libres1 = [k for k in range(c1 + 1, 4) if k != c2]
            libres2 = list(range(c2 + 1, 4))
            for vals1 in itertools.product(range(p), repeat=len(libres1)):
                r1 = [0] * 4
                r1[c1] = 1
                for k, a in zip(libres1, vals1):
                    r1[k] = a
                for vals2 in itertools.product(range(p), repeat=len(libres2)):
                    r2 = [0] * 4
                    r2[c2] = 1
                    for k, a in zip(libres2, vals2):
                        r2[k] = a
                    res.append((tuple(r1), tuple(r2)))
        return res

    def vectores_no_nulos(self, r1, r2):
        p = self.p
        return [tuple((a * r1[k] + b * r2[k]) % p for k in range(4))
                for a in range(p) for b in range(p) if (a, b) != (0, 0)]


def direcciones(G, T):
    """D(T) como conjunto de índices de puntos de PG(3,p) (normalizando t - t')."""
    D = set()
    for t in T:
        for s in T:
            if t != s:
                D.add(G.idx([a - b for a, b in zip(t, s)]))
    return D


def num_rectas_contenidas(G, rectas, T):
    D = direcciones(G, T)
    return sum(1 for L in rectas if L <= D)


# ---------------------------------------------------------------------------
# Programa principal
# ---------------------------------------------------------------------------

def main():
    ruta = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "contraejemplo.json")
    print(f"Fichero analizado: {ruta}")
    datos = cargar_json(ruta)

    # ------------------------------------------------------------------ 1
    seccion("1. Hipótesis de la Conjetura (i): p primo, T ⊆ AG(4,p), |T| = p^2")
    exigir(isinstance(datos, dict) and "p" in datos and "T" in datos,
           "faltan las claves 'p' o 'T' en el JSON")
    p = datos["p"]
    exigir(es_entero(p), f"p no es un entero: {p!r}")
    exigir(sympy.isprime(p) and primo_por_division(p), f"p = {p} no es primo")
    print(f"p = {p}: primo (sympy.isprime y división por tentativa coinciden).")

    T_raw = datos["T"]
    exigir(isinstance(T_raw, list), "'T' no es una lista")
    for t in T_raw:
        exigir(isinstance(t, list) and len(t) == 4, f"punto con formato incorrecto: {t!r}")
        exigir(all(es_entero(x) for x in t), f"coordenada no entera en {t!r}")
        exigir(all(0 <= x < p for x in t), f"coordenada fuera de {{0..{p - 1}}} en {t!r}")
    T = [tuple(t) for t in T_raw]
    Tset = set(T)
    exigir(len(Tset) == len(T),
           f"T tiene puntos repetidos ({len(T)} listados, {len(Tset)} distintos)")
    exigir(len(T) == p * p, f"|T| = {len(T)} != p^2 = {p * p}")
    print(f"T ⊆ GF({p})^4 = AG(4,{p}): {len(T)} vectores con coordenadas enteras en "
          f"{{0..{p - 1}}}, todos distintos; |T| = {len(T)} = p^2.")

    # ------------------------------------------------------------------ 2
    seccion("2. Coherencia de la lista T con la fórmula de la descripción")
    exigir(p == 7, "la fórmula descrita ('mod 7') solo tiene sentido para p = 7")
    K = GF(p)
    T_f_int = {(x, y, (x + 4 * y * y) % p, (3 * pow(x, 5, p) + pow(y, 3, p)) % p)
               for x in range(p) for y in range(p)}
    T_f_sym = set()
    for x in range(p):
        for y in range(p):
            z = K(x) + K(4) * K(y) ** 2
            w = K(3) * K(x) ** 5 + K(y) ** 3
            T_f_sym.add((x, y, int(z) % p, int(w) % p))
    exigir(T_f_int == T_f_sym,
           "error interno: la fórmula evaluada con enteros y con sympy GF(p) difiere")
    exigir(Tset == T_f_int,
           "la lista 'T' no coincide con la fórmula {(x,y,x+4y^2,3x^5+y^3)} de la descripción")
    print("La lista T coincide exactamente con {(x, y, x+4y^2, 3x^5+y^3) : x,y ∈ GF(7)}")
    print("(fórmula evaluada con enteros mod 7 y, por separado, con sympy GF(7)).")

    # ------------------------------------------------------------------ 3
    seccion("3. Puntos de PG(3,p) y direcciones determinadas D(T) (dos métodos)")
    G = PG3(p)
    N = len(G.puntos)
    exigir(N == (p ** 4 - 1) // (p - 1) == p ** 3 + p ** 2 + p + 1,
           "número de puntos de PG(3,p) incorrecto")
    exigir(len(G.clase) == p ** 4 - 1, "las clases proyectivas no cubren GF(p)^4 \\ {0}")
    for w in itertools.product(range(p), repeat=4):
        if any(w):
            exigir(G.idx(w) == G.clase[w],
                   f"los dos métodos de proyectivizar discrepan en el vector {w}")
    print(f"PG(3,{p}): {N} puntos; los {p ** 4 - 1} vectores no nulos se reparten en clases "
          f"de {p - 1} (normalización por inverso = clases por múltiplos escalares).")

    # Método A: normalizar cada diferencia t - t'.
    D_A = direcciones(G, T)
    # Método B: d está determinada  <=>  existen t en T y c != 0 con t + c*d en T.
    D_B = set()
    for i, d in enumerate(G.puntos):
        if any(tuple((t[k] + c * d[k]) % p for k in range(4)) in Tset
               for t in T for c in range(1, p)):
            D_B.add(i)
    exigir(D_A == D_B, "los dos métodos de calcular D(T) discrepan")
    D = D_A
    B = set(range(N)) - D
    print(f"Método A (normalizar t - t' para los {len(T) * (len(T) - 1)} pares ordenados) y "
          f"método B (buscar t + c·d ∈ T) coinciden.")
    print(f"|D(T)| = {len(D)} direcciones determinadas;  |B| = |PG(3,{p}) \\ D(T)| = {len(B)}.")

    # ------------------------------------------------------------------ 4
    seccion("4. Rectas de PG(3,p) (dos construcciones independientes)")
    n_rectas = (p * p + 1) * (p * p + p + 1)
    gauss = ((p ** 4 - 1) * (p ** 3 - 1)) // ((p ** 2 - 1) * (p - 1))
    exigir(n_rectas == gauss, "error interno en el coeficiente gaussiano")
    rectas = G.rectas_por_pares()
    exigir(len(rectas) == n_rectas,
           f"construcción por pares: {len(rectas)} rectas, se esperaban {n_rectas}")
    subesp = G.subespacios_rref()
    exigir(len(subesp) == n_rectas,
           f"construcción RREF: {len(subesp)} subespacios, se esperaban {n_rectas}")
    vecs_de_recta = {}
    for r1, r2 in subesp:
        vecs = G.vectores_no_nulos(r1, r2)
        exigir(len(set(vecs)) == p * p - 1, f"el subespacio <{r1},{r2}> no tiene dimensión 2")
        L = frozenset(G.clase[w] for w in vecs)
        exigir(len(L) == p + 1, "un subespacio de dimensión 2 no da p+1 puntos proyectivos")
        exigir(L not in vecs_de_recta, "dos matrices RREF distintas dan la misma recta")
        vecs_de_recta[L] = vecs
    exigir(set(vecs_de_recta) == rectas,
           "las rectas por pares de puntos y por matrices RREF no coinciden")
    por_punto = Counter(i for L in rectas for i in L)
    exigir(all(por_punto[i] == p * p + p + 1 for i in range(N)),
           "no todo punto está en p^2+p+1 rectas")
    pares = Counter(pq for L in rectas for pq in itertools.combinations(sorted(L), 2))
    exigir(len(pares) == N * (N - 1) // 2 and set(pares.values()) == {1},
           "no todo par de puntos distintos está en exactamente una recta")
    print(f"{n_rectas} rectas = (p^2+1)(p^2+p+1) = [4 sobre 2]_p, obtenidas por pares de puntos "
          f"y por matrices RREF 2x4 (mismo conjunto).")
    print(f"Cada recta tiene {p + 1} puntos, cada punto está en {p * p + p + 1} rectas y cada par "
          f"de puntos distintos en exactamente una.")

    # ------------------------------------------------------------------ 5
    seccion("5. ¿Hay alguna recta ℓ de PG(3,p) con ℓ ⊆ D(T)? (tres métodos)")
    # Método 1: rectas como conjuntos de puntos canónicos frente a D(T).
    cont1 = {L for L in rectas if L <= D}
    # Método 2: vectorial. ℓ = <r1,r2> ⊆ D(T) sii todo vector no nulo de <r1,r2> es múltiplo
    # escalar no nulo de una diferencia t - t'.
    dif = {tuple((a - b) % p for a, b in zip(t, s)) for t in T for s in T if t != s}
    exigir((0, 0, 0, 0) not in dif, "diferencia nula entre puntos distintos (imposible)")
    Dstar = {tuple((c * x) % p for x in d) for d in dif for c in range(1, p)}
    cont2 = {L for L, vecs in vecs_de_recta.items() if all(w in Dstar for w in vecs)}
    exigir(cont1 == cont2, "los métodos 1 y 2 de rectas contenidas en D(T) discrepan")
    K1, K2 = len(cont1), len(cont2)
    print(f"Método 1 (conjuntos de puntos proyectivos):           rectas ⊆ D(T) = {K1}")
    print(f"Método 2 (vectores de cada subespacio RREF vs. dif.): rectas ⊆ D(T) = {K2}")

    # Método 3: estructural, válido si T es grafo de F: GF(p)^2 -> GF(p)^2 sobre (x1,x2).
    K3 = None
    proy = {(t[0], t[1]) for t in T}
    if len(proy) == p * p:
        F = {(t[0], t[1]): (t[2], t[3]) for t in T}
        ell_inf = {i for i, P in enumerate(G.puntos) if P[0] == 0 and P[1] == 0}
        exigir(len(ell_inf) == p + 1 and frozenset(ell_inf) in rectas,
               "l_inf = {[0:0:c:d]} no es una recta")
        exigir(not (ell_inf & D), "T es un grafo pero determina un punto de l_inf (imposible)")
        cortan_inf = {L for L in rectas if L & ell_inf}
        exigir(len(cortan_inf) == n_rectas - p ** 4,
               "número de rectas que cortan a l_inf distinto de (p^2+1)(p^2+p+1) - p^4")
        dirs = [(1, k) for k in range(p)] + [(0, 1)]
        U = sorted(F)
        rectas_M = set()
        K3 = 0
        testigos = Counter()
        n_inyectivas = Counter()
        for m11, m12, m21, m22 in itertools.product(range(p), repeat=4):
            Gu = {u: ((F[u][0] - m11 * u[0] - m12 * u[1]) % p,
                      (F[u][1] - m21 * u[0] - m22 * u[1]) % p) for u in U}
            pts, det = [], []
            for v in dirs:
                # [v : Mv] está determinada sii G = F - M colisiona en alguna recta afín
                # paralela a v; phi(u) = v2*u1 - v1*u2 identifica esa recta.
                vistos, colision = set(), False
                for u in U:
                    clave = ((v[1] * u[0] - v[0] * u[1]) % p, Gu[u])
                    if clave in vistos:
                        colision = True
                        break
                    vistos.add(clave)
                i = G.idx((v[0], v[1], m11 * v[0] + m12 * v[1], m21 * v[0] + m22 * v[1]))
                exigir(colision == (i in D),
                       f"el método 3 discrepa de D(T) en la dirección {G.puntos[i]}")
                pts.append(i)
                det.append(colision)
            L = frozenset(pts)
            exigir(len(L) == p + 1 and L in rectas and not (L & ell_inf),
                   "la recta l_M no es una recta disjunta de l_inf")
            rectas_M.add(L)
            contenida = all(det)
            exigir(contenida == (L in cont1), "el método 3 discrepa del método 1 en una recta")
            if contenida:
                K3 += 1
            else:
                testigos[dirs[det.index(False)]] += 1
                n_inyectivas[det.count(False)] += 1
        exigir(len(rectas_M) == p ** 4 and rectas_M.isdisjoint(cortan_inf)
               and (rectas_M | cortan_inf) == rectas,
               "las rectas l_M y las que cortan a l_inf no particionan las rectas de PG(3,p)")
        print(f"Método 3 (estructural): T es el grafo de F(x,y) = (x+4y^2, 3x^5+y^3); como la "
              f"proyección a (x1,x2) es biyectiva,")
        print(f"  l_inf = {{[0:0:c:d]}} ⊆ B, luego las {len(cortan_inf)} rectas que cortan a "
              f"l_inf no están en D(T);")
        print(f"  las otras {p ** 4} rectas son l_M = {{[v : Mv]}}, M ∈ GF({p})^(2x2), y "
              f"l_M ⊆ D(T) sii G = F - M colisiona")
        print(f"  sobre alguna recta afín paralela a v para TODA dirección v ∈ PG(1,{p}).")
        print(f"  rectas l_M ⊆ D(T) = {K3}  (coincide recta a recta y dirección a dirección "
              f"con los métodos 1 y 2)")
        print(f"  Primera dirección v con F - M inyectiva en todas sus paralelas: "
              f"{dict(sorted(testigos.items()))}")
        print(f"  Nº de direcciones 'testigo' por matriz M: {dict(sorted(n_inyectivas.items()))}")
    else:
        print("T no es un grafo sobre (x1,x2); el método 3 no se aplica.")

    # Formulación equivalente: B corta a todas las rectas.
    inter = Counter(len(L & B) for L in rectas)
    sin_B = inter.get(0, 0)
    exigir(sin_B == K1, "la formulación 'B bloqueante' discrepa del recuento de rectas ⊆ D(T)")
    print(f"Formulación equivalente: rectas disjuntas de B = {sin_B}; "
          f"min_ℓ |ℓ ∩ B| = {min(inter)}.")
    print(f"Distribución de |ℓ ∩ B| sobre las {n_rectas} rectas: {dict(sorted(inter.items()))}")

    # ------------------------------------------------------------------ 6
    seccion("6. Controles del propio verificador (debe detectar rectas cuando las hay)")
    ctrl1 = [(x, y, 0, 0) for x in range(p) for y in range(p)]
    D1 = direcciones(G, ctrl1)
    c1 = sum(1 for L in rectas if L <= D1)
    exigir(len(D1) == p + 1 and c1 == 1,
           f"control plano afín: |D| = {len(D1)}, rectas ⊆ D = {c1} (esperado {p + 1} y 1)")
    ctrl2 = [(x, y, (x + 2 * y) % p, (3 * x + 4 * y) % p) for x in range(p) for y in range(p)]
    D2 = direcciones(G, ctrl2)
    c2 = sum(1 for L in rectas if L <= D2)
    exigir(len(D2) == p + 1 and c2 == 1,
           f"control grafo lineal: |D| = {len(D2)}, rectas ⊆ D = {c2} (esperado {p + 1} y 1)")
    print(f"Plano afín {{(x,y,0,0)}}: |D| = {len(D1)}, rectas ⊆ D = {c1} (esperado 1). OK")
    print(f"Grafo lineal {{(u, Au)}}: |D| = {len(D2)}, rectas ⊆ D = {c2} (esperado 1). OK")
    rng = random.Random(20261202)
    ctrl3 = [(x, y, rng.randrange(p), rng.randrange(p)) for x in range(p) for y in range(p)]
    print(f"Grafo de una F aleatoria (semilla fija): rectas ⊆ D = "
          f"{num_rectas_contenidas(G, rectas, ctrl3)} (informativo).")

    # p = 2 exhaustivo y p = 3 aleatorio: casos en que (i) es conocida (según el artículo).
    G2 = PG3(2)
    r2 = G2.rectas_por_pares()
    exigir(len(r2) == 35, "PG(3,2) no tiene 35 rectas")
    pts2 = list(itertools.product(range(2), repeat=4))
    m2 = min(num_rectas_contenidas(G2, r2, list(S)) for S in itertools.combinations(pts2, 4))
    exigir(m2 >= 1, "control p=2: el verificador encuentra un 'contraejemplo' donde (i) es cierta")
    print(f"p = 2, los C(16,4) = 1820 conjuntos de 4 puntos: mínimo de rectas ⊆ D = {m2} (≥ 1). OK")
    G3 = PG3(3)
    r3 = G3.rectas_por_pares()
    exigir(len(r3) == 130, "PG(3,3) no tiene 130 rectas")
    pts3 = list(itertools.product(range(3), repeat=4))
    m3a = min(num_rectas_contenidas(G3, r3, rng.sample(pts3, 9)) for _ in range(1500))
    m3b = min(num_rectas_contenidas(
        G3, r3, [(x, y, rng.randrange(3), rng.randrange(3)) for x in range(3) for y in range(3)])
        for _ in range(1500))
    exigir(m3a >= 1 and m3b >= 1,
           "control p=3: el verificador encuentra un 'contraejemplo' donde (i) es conocida")
    print(f"p = 3, 1500 conjuntos aleatorios de 9 puntos y 1500 grafos aleatorios: mínimo de "
          f"rectas ⊆ D = {min(m3a, m3b)} (≥ 1). OK")

    # ------------------------------------------------------------------ 7
    seccion("7. Información adicional (no decide el veredicto)")
    planos_en_B = [h for h in G.puntos
                   if all(i in B for i, P in enumerate(G.puntos)
                          if sum(a * b for a, b in zip(h, P)) % p == 0)]
    rectas_en_B = [L for L in rectas if L <= B]
    print(f"Planos de PG(3,{p}) contenidos en B: {len(planos_en_B)}  "
          f"(B no es un bloqueante 'trivial' que contenga un plano)" if not planos_en_B else
          f"Planos de PG(3,{p}) contenidos en B: {len(planos_en_B)}")
    print(f"Rectas contenidas en B: {len(rectas_en_B)}: "
          f"{[sorted(G.puntos[i] for i in L) for L in rectas_en_B][:3]}")

    B_json = datos.get("B_no_determinadas")
    if isinstance(B_json, list) and all(
            isinstance(b, list) and len(b) == 4 and all(es_entero(x) and 0 <= x < p for x in b)
            and any(b) for b in B_json):
        canon_ok = all(tuple(b) in G.indice for b in B_json)
        B_json_idx = {G.idx(b) for b in B_json}
        print(f"Lista 'B_no_determinadas' del JSON: {len(B_json)} entradas, representantes "
              f"canónicos: {canon_ok}, coincide con B recalculado: "
              f"{B_json_idx == B and len(B_json) == len(B)}")
    else:
        print("Lista 'B_no_determinadas' del JSON ausente o con formato no válido (se ignora).")
    afirmados = {
        "num_puntos_T": len(T),
        "num_direcciones_PG3": N,
        "num_direcciones_determinadas": len(D),
        "num_direcciones_no_determinadas": len(B),
        "num_rectas_PG3": n_rectas,
        "num_rectas_contenidas_en_D(T)": K1,
    }
    for clave, valor in afirmados.items():
        if clave in datos:
            marca = "coincide" if datos[clave] == valor else "NO COINCIDE"
            print(f"  JSON {clave} = {datos[clave]!r}; recalculado = {valor} -> {marca}")

    # ------------------------------------------------------------------ 8
    seccion("8. Decisión (comparación entera exacta)")
    exigir(K3 is None or K3 == K1, "el método 3 discrepa de los métodos 1 y 2")
    print(f"Rectas de PG(3,{p}) contenidas en D(T): método 1 = {K1}, método 2 = {K2}"
          + (f", método 3 = {K3}" if K3 is not None else "") + ".")
    if K1 > 0:
        ejemplo = sorted(G.puntos[i] for i in min(cont1, key=sorted))
        raise Rechazo(f"T determina todos los puntos de {K1} recta(s) de PG(3,{p}); "
                      f"p. ej. {ejemplo}")
    print(f"Ninguna de las {n_rectas} rectas de PG(3,{p}) está contenida en D(T): T es un "
          f"conjunto de p^2 = {p * p} puntos de AG(4,{p})")
    print("que NO determina todos los puntos de ninguna recta. Contraejemplo a la Conjetura (i).")
    print("Nota: esto refuta (i) (y por tanto el enunciado conjunto conj:m2), pero NO refuta (ii):")
    print("(ii) se presentaba como consecuencia de (i), y la falsedad de (i) no implica la de (ii).")


if __name__ == "__main__":
    try:
        main()
    except Rechazo as e:
        print()
        print(f"VEREDICTO: RECHAZADO {e}")
        sys.exit(1)
    except Exception as e:  # cualquier fallo inesperado: no se confirma nada
        print()
        print(f"VEREDICTO: RECHAZADO error inesperado del verificador: {type(e).__name__}: {e}")
        sys.exit(1)
    print()
    print("VEREDICTO: CONFIRMADO")
    sys.exit(0)
