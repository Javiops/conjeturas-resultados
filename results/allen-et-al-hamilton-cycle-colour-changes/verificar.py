#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verificar.py -- Verificacion independiente (desde cero) del supuesto
contraejemplo a la conjetura de Allen-Boettcher-Clemens-Hamann-Skokan-Taraz:

    Para todos k, n en N (n >= 3):  R_k^k(C_n) = n.
    Equivalentemente: toda coloracion de las aristas de K_n con k colores
    tiene un ciclo hamiltoniano con a lo sumo k vertices de cambio de color.

    (v es vertice de cambio de un ciclo si sus dos aristas del ciclo tienen
    colores distintos.)

Del fichero contraejemplo.json SOLO se usa la descripcion del objeto: k, n,
la lista explicita de aristas coloreadas, la asignacion de vertices a partes y
la regla de coloracion descrita en el texto. Los numeros "resultado" que trae
el fichero (minimos, recuentos de ciclos, etc.) NO se usan: todo se recalcula.

Todas las comparaciones decisivas son entre enteros exactos de Python (el
numero de vertices de cambio es un entero); no interviene ningun flotante.

Metodos independientes para el minimo, sobre todos los ciclos hamiltonianos,
del numero de vertices de cambio:
  (A) fuerza bruta: enumeracion de los (n-1)!/2 ciclos hamiltonianos y
      recuento con la definicion literal (colores de las aristas incidentes);
  (B) programacion dinamica exacta sobre subconjuntos de vertices;
  (C) programacion dinamica sobre recuentos por parte (la coloracion solo
      depende de las partes, asi que un ciclo es una palabra ciclica);
  (D) CP-SAT de OR-Tools (restriccion AddCircuit), solo si prueba optimalidad.
"""

import itertools
import json
import math
import random
import sys
import time
from pathlib import Path

import networkx as nx
from ortools.sat.python import cp_model

try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass

RUTA = Path(__file__).resolve().parent / "contraejemplo.json"
INF = 1 << 30
FALLOS = []

# Rangos de la verificacion de la familia (k = 3)
N_FAMILIA_MAX = 48          # DP por partes (C), distribucion canonica
N_TODAS_DISTRIB_MAX = 28    # DP por partes (C), TODAS las distribuciones equilibradas
N_DPSUB_MAX = 12            # DP sobre subconjuntos (B), todas las distribuciones
N_DPSUB_CANON_MAX = 14      # DP sobre subconjuntos (B), distribucion canonica
N_BRUTA_TODAS_MAX = 9       # fuerza bruta (A), todas las distribuciones
N_BRUTA_CANON_MAX = 10      # fuerza bruta (A), distribucion canonica
N_CPSAT_MAX = 15            # CP-SAT (D), distribucion canonica (para n >= 16 no
                            # prueba optimalidad en 60 s: se probo hasta n = 20)
LIMITE_CPSAT = 60.0         # segundos por instancia


# ----------------------------------------------------------------------------
# Utilidades de informe
# ----------------------------------------------------------------------------

def comprobar(cond, msg, silencioso=False):
    """Registra una comprobacion. Si falla, se anota para el veredicto."""
    cond = bool(cond)
    if not silencioso or not cond:
        print(f"  [{'OK' if cond else 'FALLO'}] {msg}")
    if not cond:
        FALLOS.append(msg)
    return cond


def seccion(titulo):
    print()
    print("=" * 78)
    print(titulo)
    print("=" * 78)


# ----------------------------------------------------------------------------
# Construccion del objeto
# ----------------------------------------------------------------------------

def color_regla(x, y):
    """Regla descrita en el JSON. Partes 0,1,2,3 = etiquetas 00,01,10,11 de
    Z_2^2. Dentro de una parte: color 0. Entre partes x != y: (x XOR y) - 1."""
    return 0 if x == y else (x ^ y) - 1


COLP_REGLA = [[color_regla(x, y) for y in range(4)] for x in range(4)]

# Pares de partes distintas de cada color (segun el texto del JSON).
EMPAREJAMIENTO = {0: [(0, 1), (2, 3)], 1: [(0, 2), (1, 3)], 2: [(0, 3), (1, 2)]}


def coloracion_desde_partes(partes, colp):
    n = len(partes)
    return [[None if u == v else colp[partes[u]][partes[v]] for v in range(n)]
            for u in range(n)]


def coloracion_desde_aristas(n, aristas):
    """Lee una lista [u, v, color]; detecta entradas mal formadas, lazos,
    vertices fuera de rango y aristas repetidas."""
    col = [[None] * n for _ in range(n)]
    pares = set()
    problemas = []
    for e in aristas:
        if not (isinstance(e, list) and len(e) == 3
                and all(isinstance(t, int) and not isinstance(t, bool) for t in e)):
            problemas.append(f"entrada mal formada {e!r}")
            continue
        u, v, c = e
        if not (0 <= u < n and 0 <= v < n):
            problemas.append(f"vertice fuera de rango en {e}")
            continue
        if u == v:
            problemas.append(f"lazo en {e}")
            continue
        par = frozenset((u, v))
        if par in pares:
            problemas.append(f"arista repetida {sorted(par)}")
            continue
        pares.add(par)
        col[u][v] = col[v][u] = c
    return col, pares, problemas


def tamanos_equilibrados(n):
    """Todas las formas de repartir n vertices en 4 partes etiquetadas con
    tamanos que difieren en <= 1 (la primera es la canonica: el sobrante va a
    las primeras partes, como en los ejemplos del JSON)."""
    m, r = divmod(n, 4)
    return [tuple(m + (1 if i in extra else 0) for i in range(4))
            for extra in itertools.combinations(range(4), r)]


def partes_desde_tamanos(tam):
    partes = []
    for i, t in enumerate(tam):
        partes += [i] * t
    return partes


# ----------------------------------------------------------------------------
# Hipotesis de la conjetura sobre una coloracion concreta
# ----------------------------------------------------------------------------

def validar_coloracion(n, col, k, nombre, silencioso=False):
    """k natural, n >= 3, c : E(K_n) -> conjunto de a lo sumo k colores,
    definida en TODAS las aristas de K_n (grafo completo simple)."""
    comprobar(isinstance(n, int) and n >= 3,
              f"{nombre}: n = {n} >= 3 (C_n esta definido)", silencioso)
    completa = all(col[u][v] is not None
                   for u in range(n) for v in range(n) if u != v)
    comprobar(completa, f"{nombre}: las C({n},2) = {n * (n - 1) // 2} aristas de K_{n} "
                        f"tienen color (grafo completo simple, sin lazos ni repetidas)",
              silencioso)
    if not completa:
        return False
    simetrica = all(col[u][v] == col[v][u]
                    for u in range(n) for v in range(n) if u != v)
    comprobar(simetrica, f"{nombre}: color bien definido en aristas no orientadas",
              silencioso)
    colores = {col[u][v] for u in range(n) for v in range(n) if u != v}
    comprobar(colores <= set(range(k)),
              f"{nombre}: colores usados {sorted(colores)} contenidos en "
              f"{{0..{k - 1}}} (k = {k} colores; renombrar c -> c+1 da [k])",
              silencioso)
    return True


def validar_partes(partes, n, nombre, silencioso=False):
    comprobar(isinstance(partes, list) and len(partes) == n,
              f"{nombre}: 'parte_de_cada_vertice' tiene longitud n = {n}", silencioso)
    comprobar(all(isinstance(p, int) and not isinstance(p, bool) and 0 <= p <= 3
                  for p in partes),
              f"{nombre}: cada vertice esta en una de las partes 0..3", silencioso)
    tam = [partes.count(i) for i in range(4)]
    comprobar(min(tam) >= 1, f"{nombre}: las 4 partes son no vacias (tamanos {tam})",
              silencioso)
    comprobar(max(tam) - min(tam) <= 1,
              f"{nombre}: tamanos equilibrados (difieren en <= 1)", silencioso)
    return tam


# ----------------------------------------------------------------------------
# Numero de vertices de cambio: definicion literal y cuatro metodos
# ----------------------------------------------------------------------------

def vertices_de_cambio(ciclo, col):
    """Definicion literal: v es vertice de cambio del ciclo si las aristas del
    ciclo incidentes en v no tienen todas el mismo color."""
    n = len(ciclo)
    assert n >= 3 and len(set(ciclo)) == n
    incidentes = {v: [] for v in ciclo}
    for i in range(n):
        a, b = ciclo[i], ciclo[(i + 1) % n]
        incidentes[a].append(col[a][b])
        incidentes[b].append(col[a][b])
    assert all(len(l) == 2 for l in incidentes.values())
    return [v for v in ciclo if len(set(incidentes[v])) > 1]


def minimo_fuerza_bruta(n, col, comprobar_distintos=False):
    """(A) Recorre todos los ciclos hamiltonianos de K_n: se fija el vertice 0
    al principio y se toma una sola orientacion (perm[0] < perm[-1])."""
    mejor, testigo, cuenta = INF, None, 0
    vistos = set() if comprobar_distintos else None
    for perm in itertools.permutations(range(1, n)):
        if perm[0] > perm[-1]:
            continue
        cuenta += 1
        ciclo = (0,) + perm
        if vistos is not None:
            vistos.add(frozenset(frozenset((ciclo[i], ciclo[(i + 1) % n]))
                                 for i in range(n)))
        s = len(vertices_de_cambio(ciclo, col))
        if s < mejor:
            mejor, testigo = s, ciclo
    distintos = len(vistos) if vistos is not None else None
    return mejor, testigo, cuenta, distintos


def minimo_dp_subconjuntos(n, col, k):
    """(B) DP exacta. Estado (S, ultimo, color de la primera arista, color de
    la ultima arista) -> minimo de vertices de cambio INTERNOS del camino que
    empieza en 0 y recorre S. Al cerrar se anaden los del ultimo y del 0."""
    N = 1 << n
    K2 = k * k
    dp = [INF] * (N * n * K2)
    for v in range(1, n):
        c = col[0][v]
        dp[((1 | (1 << v)) * n + v) * K2 + c * k + c] = 0
    for mask in range(1, N, 2):  # solo conjuntos que contienen al vertice 0
        for last in range(1, n):
            if not (mask >> last) & 1:
                continue
            base = (mask * n + last) * K2
            fila = col[last]
            for cf in range(k):
                for cl in range(k):
                    val = dp[base + cf * k + cl]
                    if val == INF:
                        continue
                    for w in range(1, n):
                        if (mask >> w) & 1:
                            continue
                        c = fila[w]
                        nv = val + (c != cl)
                        j = ((mask | (1 << w)) * n + w) * K2 + cf * k + c
                        if nv < dp[j]:
                            dp[j] = nv
    lleno = N - 1
    mejor = INF
    for last in range(1, n):
        cc = col[last][0]
        base = (lleno * n + last) * K2
        for cf in range(k):
            for cl in range(k):
                val = dp[base + cf * k + cl]
                if val != INF:
                    mejor = min(mejor, val + (cc != cl) + (cc != cf))
    return mejor


def minimo_dp_partes(tam, colp):
    """(C) Si el color de uv solo depende de las partes de u y v, un ciclo
    hamiltoniano es una palabra ciclica con tam[i] letras i, y toda palabra
    asi se realiza. DP por capas sobre (recuentos usados, parte actual,
    color primera arista, color ultima arista); se empieza en un vertice de
    la parte 0 (no vacia, luego todo ciclo pasa por ella)."""
    P = len(tam)
    n = sum(tam)
    assert tam[0] >= 1 and n >= 3
    capa = {}
    for x in range(P):
        u = [0] * P
        u[0] = 1
        if u[x] < tam[x]:
            u[x] += 1
            c = colp[0][x]
            capa[(tuple(u), x, c, c)] = 0
    for _ in range(n - 2):
        nueva = {}
        for (u, L, cf, cl), val in capa.items():
            fila = colp[L]
            for y in range(P):
                if u[y] < tam[y]:
                    u2 = u[:y] + (u[y] + 1,) + u[y + 1:]
                    c = fila[y]
                    nv = val + (c != cl)
                    clave = (u2, y, cf, c)
                    if nv < nueva.get(clave, INF):
                        nueva[clave] = nv
        capa = nueva
    mejor = INF
    for (u, L, cf, cl), val in capa.items():
        assert u == tuple(tam)
        cc = colp[L][0]
        mejor = min(mejor, val + (cc != cl) + (cc != cf))
    return mejor


def minimo_cpsat(n, col, k, limite=LIMITE_CPSAT):
    """(D) Modelo CP-SAT: arcos x[u,v], AddCircuit sin lazos (=> circuito
    hamiltoniano), cambio[v] >= entra_c(v) - sale_c(v) para cada color c.
    Coeficientes enteros; solo se acepta si el estado es OPTIMAL."""
    modelo = cp_model.CpModel()
    x = {}
    for u in range(n):
        for v in range(n):
            if u != v:
                x[u, v] = modelo.NewBoolVar(f"x_{u}_{v}")
    modelo.AddCircuit([(u, v, lit) for (u, v), lit in x.items()])
    cambio = [modelo.NewBoolVar(f"cambio_{v}") for v in range(n)]
    for v in range(n):
        for c in range(k):
            entra = [x[u, v] for u in range(n) if u != v and col[u][v] == c]
            sale = [x[v, w] for w in range(n) if w != v and col[v][w] == c]
            modelo.Add(cambio[v] >= sum(entra) - sum(sale))
    modelo.Minimize(sum(cambio))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = limite
    try:
        solver.parameters.num_workers = 8
    except AttributeError:
        solver.parameters.num_search_workers = 8
    estado = solver.Solve(modelo)
    if estado != cp_model.OPTIMAL:
        return None, None, solver.StatusName(estado)
    suc = {u: v for (u, v), lit in x.items() if solver.BooleanValue(lit)}
    ciclo = [0]
    while len(ciclo) < n:
        ciclo.append(suc[ciclo[-1]])
    assert suc[ciclo[-1]] == 0 and len(set(ciclo)) == n
    valor = sum(int(solver.BooleanValue(b)) for b in cambio)
    return valor, tuple(ciclo), "OPTIMAL"


def ciclo_con_4_cambios(partes):
    """Ciclo explicito P1, P0, P2, P3 (cota superior): dos caminos de color 0
    (cliques P0uP1 y P2uP3) unidos por dos aristas de color 1."""
    bloques = {i: [v for v, p in enumerate(partes) if p == i] for i in range(4)}
    return tuple(bloques[1] + bloques[0] + bloques[2] + bloques[3])


# ----------------------------------------------------------------------------
# Estructura de las clases de color (lema de la prueba general), con networkx
# ----------------------------------------------------------------------------

def verificar_estructura(partes, col):
    n = len(partes)
    P = [frozenset(v for v in range(n) if partes[v] == i) for i in range(4)]
    todo_ok = True
    for c in range(3):
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from((u, v) for u in range(n) for v in range(u + 1, n)
                         if col[u][v] == c)
        comps = sorted(tuple(sorted(cc)) for cc in nx.connected_components(G))
        esperadas = sorted(tuple(sorted(P[a] | P[b])) for a, b in EMPAREJAMIENTO[c])
        todo_ok &= comps == esperadas
        for a, b in EMPAREJAMIENTO[c]:
            H = G.subgraph(P[a] | P[b])
            if c == 0:   # clique completa sobre P_a u P_b
                todo_ok &= H.number_of_edges() == len(H) * (len(H) - 1) // 2
            else:        # bipartito completo K(P_a, P_b)
                aristas = {frozenset(e) for e in H.edges()}
                todo_ok &= aristas == {frozenset((p, q)) for p in P[a] for q in P[b]}
    return todo_ok


# ----------------------------------------------------------------------------
# Ingredientes finitos de la prueba para todo n >= 4
# ----------------------------------------------------------------------------

def verificar_argumento_general():
    TODAS = frozenset(range(4))
    comp = {c: [frozenset(par) for par in EMPAREJAMIENTO[c]] for c in range(3)}

    for c in range(3):
        pares = sorted((x, y) for x in range(4) for y in range(x + 1, 4)
                       if color_regla(x, y) == c)
        comprobar(pares == sorted(EMPAREJAMIENTO[c]),
                  f"color {c}: pares de partes distintas {pares} = emparejamiento "
                  f"perfecto de K_4 sobre las partes")
    comprobar(all(color_regla(x, x) == 0 for x in range(4)),
              "dentro de cada parte el color es 0 (los colores 1 y 2 son "
              "bipartitos entre sus dos partes)")
    comprobar(all(A != TODAS for c in range(3) for A in comp[c]),
              "s = 0: ninguna componente monocromatica toca las 4 partes")
    comprobar(all(len(A | B) <= 3
                  for c1, c2 in itertools.permutations(range(3), 2)
                  for A in comp[c1] for B in comp[c2]),
              "s = 2: dos componentes de colores distintos tocan <= 3 partes")
    estrellas, no_cubren = [], 0
    for A in comp[0]:
        for B in comp[1]:
            for C in comp[2]:
                if A | B | C != TODAS:
                    no_cubren += 1
                    continue
                centro = A & B & C
                es_estrella = (len(centro) == 1 and len(A & B) == 1
                               and len(A & C) == 1 and len(B & C) == 1)
                comprobar(es_estrella, f"s = 3: {sorted(map(sorted, (A, B, C)))} "
                                       f"cubre las 4 partes y es una estrella")
                (p,) = centro
                q, = B - centro   # hoja del color 1
                r, = C - centro   # hoja del color 2
                s_, = A - centro  # hoja del color 0
                comprobar(q == p ^ 2 and r == p ^ 3 and s_ == p ^ 1,
                          f"s = 3: estrella de centro P{p}: hojas P{q} (color 1), "
                          f"P{r} (color 2), P{s_} (color 0); uniones en P{p}")
                estrellas.append((p, q, r))
    comprobar(len(estrellas) == 4 and no_cubren == 4,
              "s = 3: de las 8 elecciones de componentes, 4 no cubren las 4 partes "
              "(triangulos) y 4 son estrellas")
    print("  [INFO] En una estrella de centro P, las 3 uniones estan en P; el segmento "
          "de color 1 es un camino en K(P,Q) con extremos en P que cubre Q: usa "
          "|Q|+1 vertices de P; el de color 2 usa |R|+1; comparten un extremo. "
          "Luego |P| >= |Q|+|R|+1.")

    # La condicion |P| <= |Q| + |R| para tamanos equilibrados y n >= 4.
    cota = 100000
    bien = all(t[p] <= t[q] + t[r]
               for n in range(4, cota + 1)
               for t in tamanos_equilibrados(n)
               for (p, q, r) in estrellas)
    comprobar(bien, f"tamanos equilibrados, 4 <= n <= {cota}, todas las distribuciones: "
                    f"|P| <= |Q| + |R| para cada estrella")
    print("  [INFO] En general: n = 4m + r, m >= 1, 0 <= r <= 3; cada parte tiene "
          "m o m+1 vertices y m+1 <= 2m, luego |P| <= m+1 <= 2m <= |Q|+|R|.")
    print("  [INFO] s = 1 es imposible en un ciclo (si solo cambia en un vertice, "
          "todas las aristas tienen el mismo color).")
    return estrellas


# ----------------------------------------------------------------------------
# Analisis de una instancia con varios metodos
# ----------------------------------------------------------------------------

def analizar_instancia(nombre, n, col, k, tam=None, colp=None, usar_bruta=True,
                       usar_dpsub=True, usar_cpsat=True):
    resultados = {}
    testigos = {}
    if usar_bruta:
        t0 = time.time()
        m, testigo, cuenta, distintos = minimo_fuerza_bruta(n, col, n <= 8)
        esperado = math.factorial(n - 1) // 2
        comprobar(cuenta == esperado, f"{nombre}: la fuerza bruta recorrio {cuenta} "
                                      f"ciclos = (n-1)!/2 = {esperado}")
        if distintos is not None:
            comprobar(distintos == cuenta,
                      f"{nombre}: los {cuenta} ciclos enumerados son distintos como "
                      f"conjuntos de aristas")
        resultados["(A) fuerza bruta, definicion literal"] = m
        testigos["A"] = testigo
        print(f"  [INFO] (A) {time.time() - t0:.1f} s")
    if usar_dpsub:
        resultados["(B) DP sobre subconjuntos"] = minimo_dp_subconjuntos(n, col, k)
    if tam is not None and colp is not None:
        resultados["(C) DP sobre recuentos por parte"] = minimo_dp_partes(tam, colp)
    if usar_cpsat:
        t0 = time.time()
        valor, ciclo, estado = minimo_cpsat(n, col, k)
        if valor is None:
            print(f"  [INFO] (D) CP-SAT no probo optimalidad (estado {estado}); "
                  f"no se usa")
        else:
            literal = len(vertices_de_cambio(ciclo, col))
            comprobar(literal == valor, f"{nombre}: el ciclo optimo de CP-SAT tiene "
                                        f"{literal} vertices de cambio (recontado)")
            resultados["(D) CP-SAT, optimo probado"] = valor
            testigos["D"] = ciclo
            print(f"  [INFO] (D) {time.time() - t0:.1f} s")
    for metodo, v in resultados.items():
        print(f"  {metodo:<42} minimo = {v}")
    valores = set(resultados.values())
    comprobar(len(resultados) >= 2 and len(valores) == 1,
              f"{nombre}: los {len(resultados)} metodos coinciden")
    minimo = min(valores)
    for clave, ciclo in testigos.items():
        cambios = vertices_de_cambio(ciclo, col)
        print(f"  [INFO] ciclo optimo ({clave}): {list(ciclo)} -> vertices de cambio "
              f"{cambios}")
    comprobar(minimo > k, f"{nombre}: minimo de vertices de cambio = {minimo} > k = {k} "
                          f"=> NINGUN ciclo hamiltoniano tiene <= {k}")
    return minimo


# ----------------------------------------------------------------------------
# Pruebas de cordura de los propios algoritmos
# ----------------------------------------------------------------------------

def pruebas_de_cordura():
    rng = random.Random(20261201)
    # 1) coloracion monocromatica: el minimo debe ser 0
    for n in (4, 6, 9):
        col = [[None if u == v else 0 for v in range(n)] for u in range(n)]
        comprobar(minimo_dp_subconjuntos(n, col, 1) == 0
                  and minimo_fuerza_bruta(n, col)[0] == 0,
                  f"K_{n} monocromatico: minimo 0 (A y B)", silencioso=True)
    print("  [OK] coloraciones monocromaticas: minimo 0")

    # 2) coloraciones aleatorias: (A) == (B), y (D) en las pequenas
    total, total_cp = 0, 0
    fallos_antes = len(FALLOS)
    for n in range(4, 9):
        for kk in (2, 3, 4):
            for rep in range(12):
                col = [[None] * n for _ in range(n)]
                for u in range(n):
                    for v in range(u + 1, n):
                        col[u][v] = col[v][u] = rng.randrange(kk)
                a = minimo_fuerza_bruta(n, col)[0]
                b = minimo_dp_subconjuntos(n, col, kk)
                comprobar(a == b, f"aleatoria n={n} k={kk}: (A)={a} (B)={b}",
                          silencioso=True)
                total += 1
                if n <= 7 and rep < 3:
                    d = minimo_cpsat(n, col, kk, 20.0)[0]
                    comprobar(d == a, f"aleatoria n={n} k={kk}: (D)={d} (A)={a}",
                              silencioso=True)
                    total_cp += 1
    comprobar(len(FALLOS) == fallos_antes,
              f"{total} coloraciones aleatorias (n=4..8, k=2..4): (A) == (B); "
              f"en {total_cp} de ellas tambien (D) == (A)")

    # 3) coloraciones aleatorias por partes: (C) == (B)
    cuenta = 0
    fallos_antes = len(FALLOS)
    for rep in range(40):
        tam = tuple(rng.randint(1, 3) for _ in range(4))
        if sum(tam) > 11:
            continue
        colp = [[None] * 4 for _ in range(4)]
        for x in range(4):
            for y in range(x, 4):
                colp[x][y] = colp[y][x] = rng.randrange(3)
        partes = partes_desde_tamanos(tam)
        col = coloracion_desde_partes(partes, colp)
        b = minimo_dp_subconjuntos(len(partes), col, 3)
        c = minimo_dp_partes(tam, colp)
        comprobar(b == c, f"por partes {tam}: (B)={b} (C)={c}", silencioso=True)
        cuenta += 1
    comprobar(len(FALLOS) == fallos_antes,
              f"{cuenta} coloraciones aleatorias por partes (colores arbitrarios, "
              f"tambien dentro de las partes): (C) == (B)")


def prueba_caracterizacion():
    """Con la MISMA regla pero tamanos arbitrarios (a,b,c,d >= 1), la prueba
    del JSON predice: minimo = 3 si alguna parte P cumple |P| > |Q|+|R|
    (estrella realizable), y minimo >= 4 si no. Comprobarlo con (C) muestra
    que el algoritmo SI encuentra ciclos con 3 cambios cuando existen."""
    estrellas = [(p, p ^ 2, p ^ 3) for p in range(4)]
    n3 = n4 = 0
    fallos_antes = len(FALLOS)
    for tam in itertools.product(range(1, 4), repeat=4):
        viola = any(tam[p] > tam[q] + tam[r] for p, q, r in estrellas)
        m = minimo_dp_partes(tam, COLP_REGLA)
        esperado = 3 if viola else 4
        comprobar(m == esperado, f"tamanos {tam}: minimo {m}, prediccion {esperado}",
                  silencioso=True)
        n3 += viola
        n4 += not viola
    comprobar(len(FALLOS) == fallos_antes and n3 > 0 and n4 > 0,
              f"misma regla, tamanos en {{1,2,3}}^4: minimo = 3 en los {n3} casos con "
              f"alguna |P| > |Q|+|R| y = 4 en los {n4} restantes")
    # comprobacion cruzada de algunos de esos casos con (B)
    for tam in [(3, 1, 1, 1), (1, 3, 1, 1), (3, 1, 1, 2), (2, 1, 1, 1), (2, 2, 1, 1),
                (3, 3, 1, 1), (1, 1, 3, 1)]:
        partes = partes_desde_tamanos(tam)
        col = coloracion_desde_partes(partes, COLP_REGLA)
        b = minimo_dp_subconjuntos(len(partes), col, 3)
        c = minimo_dp_partes(tam, COLP_REGLA)
        comprobar(b == c, f"tamanos {tam}: (B) = {b} = (C) = {c}")


# ----------------------------------------------------------------------------
# Programa principal
# ----------------------------------------------------------------------------

def main():
    t_inicio = time.time()
    seccion("1. Carga del objeto (solo su descripcion)")
    datos = json.loads(RUTA.read_text(encoding="utf-8"))
    print(f"  fichero: {RUTA.name}")
    print("  Se IGNORAN los campos de resultados del fichero (min_vertices_de_cambio, "
          "comprobacion, verificacion_computacional, ...): todo se recalcula.")
    k = datos.get("k")
    comprobar(isinstance(k, int) and not isinstance(k, bool) and k >= 1,
              f"k = {k} es un natural")
    comprobar(k == 3, "k = 3 (numero de colores = cota de vertices de cambio)")
    print("  Conclusion de la conjetura para (k, n): existe un ciclo hamiltoniano de "
          "K_n con <= k vertices de cambio. Para refutarla basta una k-coloracion de "
          "K_n en la que TODO ciclo hamiltoniano tenga >= k+1.")

    # ---------------------------------------------------------------- n = 5
    seccion("2. ejemplo_n5: lista explicita de aristas")
    e5 = datos["ejemplo_n5"]
    n5 = e5["n"]
    col5, pares5, problemas = coloracion_desde_aristas(n5, e5["aristas"])
    comprobar(not problemas, f"aristas bien formadas (problemas: {problemas})")
    comprobar(len(pares5) == n5 * (n5 - 1) // 2,
              f"{len(pares5)} aristas distintas = C({n5},2)")
    validar_coloracion(n5, col5, k, "n=5")
    partes5 = e5["parte_de_cada_vertice"]
    tam5 = validar_partes(partes5, n5, "n=5")
    regla5 = coloracion_desde_partes(partes5, COLP_REGLA)
    comprobar(all(col5[u][v] == regla5[u][v]
                  for u in range(n5) for v in range(n5) if u != v),
              "la lista explicita coincide con la regla descrita aplicada a las partes")
    comprobar(verificar_estructura(partes5, col5),
              "networkx: color 0 = cliques P0uP1, P2uP3; color 1 = K(P0,P2), K(P1,P3); "
              "color 2 = K(P0,P3), K(P1,P2)")
    min5 = analizar_instancia("n=5", n5, col5, k, tam=tuple(tam5), colp=COLP_REGLA)
    print(f"  [INFO] el JSON afirmaba minimo {e5.get('min_vertices_de_cambio')}; "
          f"recalculado: {min5}")

    # ---------------------------------------------------------------- n = 8
    seccion("3. ejemplo_n8: coloracion construida con la regla a partir de las partes")
    e8 = datos["ejemplo_n8"]
    n8 = e8["n"]
    partes8 = e8["parte_de_cada_vertice"]
    tam8 = validar_partes(partes8, n8, "n=8")
    col8 = coloracion_desde_partes(partes8, COLP_REGLA)
    validar_coloracion(n8, col8, k, "n=8")
    comprobar(verificar_estructura(partes8, col8),
              "networkx: estructura de las clases de color como en la descripcion")
    min8 = analizar_instancia("n=8", n8, col8, k, tam=tuple(tam8), colp=COLP_REGLA)
    print(f"  [INFO] el JSON afirmaba minimo {e8.get('min_vertices_de_cambio')}; "
          f"recalculado: {min8}")

    # --------------------------------------------------------- pruebas cordura
    seccion("4. Pruebas de cordura de los algoritmos (A), (B), (C), (D)")
    pruebas_de_cordura()
    prueba_caracterizacion()

    # ---------------------------------------------------------------- familia
    seccion(f"5. Familia k = 3, n = 4..{N_FAMILIA_MAX} (tamanos equilibrados)")
    print(f"  (C) en todas las distribuciones equilibradas hasta n = "
          f"{N_TODAS_DISTRIB_MAX} y en la canonica hasta n = {N_FAMILIA_MAX}; "
          f"(B) hasta n = {N_DPSUB_MAX} (todas) / {N_DPSUB_CANON_MAX} (canonica); "
          f"(A) hasta n = {N_BRUTA_TODAS_MAX} "
          f"(todas) / {N_BRUTA_CANON_MAX} (canonica); (D) canonica hasta "
          f"n = {N_CPSAT_MAX}.")
    print(f"  {'n':>3} {'tamanos':>16} {'(A)':>4} {'(B)':>4} {'(C)':>4} {'(D)':>4} "
          f"{'cota 4':>7} {'estr.':>6}")
    minimos_familia = {}
    for n in range(4, N_FAMILIA_MAX + 1):
        distribuciones = tamanos_equilibrados(n)
        if n > N_TODAS_DISTRIB_MAX:
            distribuciones = distribuciones[:1]
        for i, tam in enumerate(distribuciones):
            canon = i == 0
            partes = partes_desde_tamanos(tam)
            col = coloracion_desde_partes(partes, COLP_REGLA)
            nombre = f"n={n} tam={tam}"
            validar_coloracion(n, col, k, nombre, silencioso=True)
            validar_partes(partes, n, nombre, silencioso=True)
            estr = verificar_estructura(partes, col) if n <= 20 else None
            if estr is not None:
                comprobar(estr, f"{nombre}: estructura de clases de color", True)
            res = {}
            if n <= N_BRUTA_TODAS_MAX or (canon and n <= N_BRUTA_CANON_MAX):
                m, testigo, cuenta, _ = minimo_fuerza_bruta(n, col)
                comprobar(cuenta == math.factorial(n - 1) // 2,
                          f"{nombre}: recuento de ciclos", True)
                res["A"] = m
            if n <= N_DPSUB_MAX or (canon and n <= N_DPSUB_CANON_MAX):
                res["B"] = minimo_dp_subconjuntos(n, col, k)
            res["C"] = minimo_dp_partes(tam, COLP_REGLA)
            cpsat_sin_concluir = False
            if canon and n <= N_CPSAT_MAX:
                valor, ciclo, _ = minimo_cpsat(n, col, k)
                if valor is not None:
                    comprobar(len(vertices_de_cambio(ciclo, col)) == valor,
                              f"{nombre}: testigo CP-SAT", True)
                    res["D"] = valor
                else:
                    cpsat_sin_concluir = True   # no se usa (solo informativo)
            cuatro = len(vertices_de_cambio(ciclo_con_4_cambios(partes), col))
            comprobar(cuatro == 4, f"{nombre}: el ciclo explicito P1,P0,P2,P3 tiene "
                                   f"4 vertices de cambio", True)
            vals = set(res.values())
            comprobar(len(vals) == 1, f"{nombre}: los metodos coinciden {res}", True)
            minimo = min(vals)
            comprobar(minimo > k, f"{nombre}: minimo {minimo} > k = {k}", True)
            comprobar(minimo == cuatro, f"{nombre}: minimo == 4 (cota superior "
                                        f"explicita alcanzada)", True)
            minimos_familia[(n, tam)] = minimo
            fmt = lambda c: (str(res[c]) if c in res
                             else ("t/o" if c == "D" and cpsat_sin_concluir else "-"))
            print(f"  {n:>3} {str(tam):>16} {fmt('A'):>4} {fmt('B'):>4} {fmt('C'):>4} "
                  f"{fmt('D'):>4} {cuatro:>7} {'ok' if estr else ('-' if estr is None else 'MAL'):>6}")
    comprobar(all(m > k for m in minimos_familia.values()),
              f"para las {len(minimos_familia)} instancias (n, distribucion) "
              f"comprobadas, todo ciclo hamiltoniano tiene >= {k + 1} vertices de cambio")

    # ------------------------------------------------------ argumento general
    seccion("6. Ingredientes finitos de la prueba para todo n >= 4")
    verificar_argumento_general()

    # ---------------------------------------------------------------- veredicto
    seccion("7. Resumen")
    print(f"  Tiempo total: {time.time() - t_inicio:.1f} s")
    print(f"  Comprobaciones fallidas: {len(FALLOS)}")
    for f in FALLOS[:20]:
        print(f"    - {f}")
    if not FALLOS:
        print("  Las 3-coloraciones de K_5 (lista explicita) y K_8 son coloraciones "
              "validas de K_n con k = 3 colores en las que TODO ciclo hamiltoniano "
              "tiene 4 > 3 vertices de cambio, luego R_3^3(C_5) > 5 y R_3^3(C_8) > 8.")
        print(f"  Lo mismo para la familia con 4 <= n <= {N_FAMILIA_MAX} "
              "(comprobado) y, por la prueba (ingredientes finitos comprobados), "
              "para todo n >= 4.")
    return not FALLOS


if __name__ == "__main__":
    try:
        confirmado = main()
    except Exception as exc:  # cualquier error -> rechazo
        import traceback
        traceback.print_exc()
        print(f"VEREDICTO: RECHAZADO error durante la verificacion: {exc!r}")
        sys.exit(1)
    if confirmado:
        print("VEREDICTO: CONFIRMADO")
        sys.exit(0)
    print(f"VEREDICTO: RECHAZADO {FALLOS[0]}")
    sys.exit(1)
