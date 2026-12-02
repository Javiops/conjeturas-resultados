#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verificar.py -- Verificación independiente (árbitro escéptico) del supuesto
contraejemplo a la conjetura de Zou (2026):

    Si n >= k + a, entonces m_{k,n}(a,a) es par,

donde m_{k,n}(a,b) es el tamaño máximo de una familia de subconjuntos DISTINTOS
de [n] = {1,...,n} con |F| ≡ a (mod k) para todo F y |F ∩ F'| ≡ b (mod k) para
todo par F ≠ F'.

De contraejemplo.json solo se usa la descripción del objeto: k, a, b, n y la
familia. Los demás campos (tamaño, valor de m, cotas, texto) NO intervienen en
ninguna decisión; al final solo se comparan con lo recalculado aquí.

Refutar la conjetura exige probar que m_{k,n}(a,a) es IMPAR:
  (1) cota inferior: la familia del archivo es válida y tiene tamaño M;
  (2) cota superior: no existe ninguna familia válida de tamaño M + 1;
  (3) M es impar.
Todas las comparaciones decisivas se hacen con enteros exactos de Python.

Métodos para la cota superior (independientes entre sí):
  A. Enumeración exhaustiva y exacta de todas las familias salvo simetría,
     codificadas por su "vector de Venn" (cuántos puntos de [n] hay en cada
     región del diagrama de Venn). Solo enteros, sin resolvedores.
  B. Modelo entero CP-SAT (OR-Tools) sobre las mismas regiones de Venn.
  C. Certificado legible: tabla de tamaños/intersecciones posibles más la
     desigualdad de grados  sum_x (d_x - c)(d_x - c - 1) >= 0,  con enteros.
El método A se valida además contra fuerza bruta (clique máximo con networkx)
en instancias pequeñas, incluidas instancias con a != b y valores impares.
"""

import json
import os
import sys
import time
import traceback
from itertools import combinations, permutations

import networkx as nx
import numpy as np
from ortools.sat.python import cp_model

AQUI = os.path.dirname(os.path.abspath(__file__))
# por defecto, contraejemplo.json junto a este script; se admite otra ruta solo para
# probar el propio verificador con objetos defectuosos
RUTA = sys.argv[1] if len(sys.argv) > 1 else os.path.join(AQUI, "contraejemplo.json")


class Rechazo(Exception):
    """Motivo para rechazar la afirmación."""


def exigir(cond, motivo):
    if not cond:
        raise Rechazo(motivo)


def titulo(texto):
    print()
    print("=" * 78)
    print(texto)
    print("=" * 78, flush=True)


def es_entero(v):
    return isinstance(v, int) and not isinstance(v, bool)


# ---------------------------------------------------------------------------
# Comprobación directa de una familia (conjuntos de Python, enteros exactos)
# ---------------------------------------------------------------------------

def comprobar_familia(familia, k, a, b, n):
    """Devuelve (True, "") si la familia es (a,b)-town mod k en [n]; si no, (False, motivo)."""
    universo = frozenset(range(1, n + 1))
    for i, F in enumerate(familia):
        if not F <= universo:
            return False, f"F_{i + 1} no está contenido en [n]"
        if len(F) % k != a % k:
            return False, f"|F_{i + 1}| = {len(F)} no es ≡ {a} (mod {k})"
    for i, j in combinations(range(len(familia)), 2):
        if familia[i] == familia[j]:
            return False, f"F_{i + 1} = F_{j + 1} (conjuntos repetidos)"
        t = len(familia[i] & familia[j])
        if t % k != b % k:
            return False, f"|F_{i + 1} ∩ F_{j + 1}| = {t} no es ≡ {b} (mod {k})"
    return True, ""


# ---------------------------------------------------------------------------
# Método A: enumeración exacta por órbitas de vectores de Venn
#
# Una familia ordenada (F_1,...,F_m) de subconjuntos de [n] queda determinada,
# salvo permutación de los puntos de [n], por su vector de Venn
#     x[I] = #{ p en [n] : p está exactamente en los F_i con i en I },  I ⊆ {0..m-1}
# (I codificado como máscara de bits). Los tamaños y las intersecciones son
# funciones lineales de x, así que ser familia (a,b)-town solo depende de x.
# Añadir un conjunto F equivale a elegir u[I] (0 <= u[I] <= x[I]) puntos de cada
# región dentro de F. Se recorren todas las elecciones y se guarda un
# representante canónico por órbita bajo permutaciones de los índices de los
# conjuntos. Como toda familia de tamaño m+1 contiene una de tamaño m, el
# recorrido nivel a nivel encuentra todas las órbitas; el primer nivel vacío
# da m_{k,n}(a,b) + 1.
# ---------------------------------------------------------------------------

_PERMS = {}


def permutaciones_de_mascaras(m):
    """Para cada permutación de {0..m-1}, su acción sobre las 2^m máscaras."""
    if m not in _PERMS:
        lista = []
        for sigma in permutations(range(m)):
            pm = [0] * (1 << m)
            for I in range(1 << m):
                J = 0
                for i in range(m):
                    if I >> i & 1:
                        J |= 1 << sigma[i]
                pm[I] = J
            lista.append(pm)
        _PERMS[m] = lista
    return _PERMS[m]


def canonica(vec, m):
    """Mínimo lexicográfico de la órbita de vec bajo S_m (permutar los conjuntos)."""
    R = 1 << m
    mejor = None
    for pm in permutaciones_de_mascaras(m):
        y = [0] * R
        for I in range(R):
            y[pm[I]] = vec[I]
        t = tuple(y)
        if mejor is None or t < mejor:
            mejor = t
    return mejor


def vector_de_venn(familia, n):
    m = len(familia)
    vec = [0] * (1 << m)
    for p in range(1, n + 1):
        I = 0
        for i, F in enumerate(familia):
            if p in F:
                I |= 1 << i
        vec[I] += 1
    return tuple(vec)


def familia_desde_venn(vec, m, n):
    """Realiza un vector de Venn como familia explícita de subconjuntos de [n]."""
    fam = [set() for _ in range(m)]
    p = 0
    for I in range(1 << m):
        for _ in range(vec[I]):
            p += 1
            for i in range(m):
                if I >> i & 1:
                    fam[i].add(p)
    exigir(p == n, "vector de Venn con un número de puntos distinto de n")
    return [frozenset(F) for F in fam]


def extensiones(vec, m, k, a, b):
    """Todas las formas u de añadir un conjunto nuevo F a la familia de vector vec,
    con |F| ≡ a, |F ∩ F_i| ≡ b (mod k) y F distinto de cada F_i."""
    R = 1 << m
    ra, rb = a % k, b % k
    tam = [sum(vec[I] for I in range(R) if I >> i & 1) for i in range(m)]
    orden = [I for I in range(R) if vec[I] > 0]
    miembros = [[i for i in range(m) if I >> i & 1] for I in orden]
    L = len(orden)
    # capacidades restantes (para podar): total y por conjunto
    resto_tot = [0] * (L + 1)
    resto = [[0] * m for _ in range(L + 1)]
    for p in range(L - 1, -1, -1):
        resto_tot[p] = resto_tot[p + 1] + vec[orden[p]]
        for i in range(m):
            resto[p][i] = resto[p + 1][i] + (vec[orden[p]] if i in miembros[p] else 0)
    u = [0] * L
    inter = [0] * m
    salida = []

    def alcanzable(lo, hi, r):
        # ¿existe v con lo <= v <= hi y v ≡ r (mod k)?
        return lo + ((r - lo) % k) <= hi

    def dfs(p, tot):
        if p == L:
            if tot % k != ra:
                return
            for i in range(m):
                if inter[i] % k != rb:
                    return
                if inter[i] == tam[i] == tot:  # F coincide con F_i
                    return
            completo = [0] * R
            for q in range(L):
                completo[orden[q]] = u[q]
            salida.append(tuple(completo))
            return
        mem = miembros[p]
        for c in range(vec[orden[p]] + 1):
            u[p] = c
            for i in mem:
                inter[i] += c
            ok = alcanzable(tot + c, tot + c + resto_tot[p + 1], ra)
            if ok:
                rp = resto[p + 1]
                for i in range(m):
                    if not alcanzable(inter[i], inter[i] + rp[i], rb):
                        ok = False
                        break
            if ok:
                dfs(p + 1, tot + c)
            for i in mem:
                inter[i] -= c
        u[p] = 0

    dfs(0, 0)
    return salida


def ampliar(vec, u, m):
    R = 1 << m
    nuevo = [0] * (2 * R)
    for I in range(R):
        nuevo[I] = vec[I] - u[I]
        nuevo[I | R] = u[I]
    return tuple(nuevo)


def m_por_venn(k, a, b, n, nivel_max=7):
    """m_{k,n}(a,b) exacto. Devuelve (m, órbitas del nivel m, órbitas por nivel)."""
    tamanos = [s for s in range(n + 1) if s % k == a % k]
    if not tamanos:
        return 0, set(), {}
    nivel = {canonica((n - s, s), 1) for s in tamanos}
    m = 1
    recuento = {1: len(nivel)}
    while True:
        hijos = []
        for vec in nivel:
            for u in extensiones(vec, m, k, a, b):
                hijos.append(ampliar(vec, u, m))
        if not hijos:
            break
        if m + 1 > nivel_max:
            raise RuntimeError(f"la búsqueda supera el nivel {nivel_max}")
        nivel = {canonica(h, m + 1) for h in hijos}
        m += 1
        recuento[m] = len(nivel)
    return m, nivel, recuento


# ---------------------------------------------------------------------------
# Fuerza bruta (solo para validar el método A en instancias pequeñas)
# ---------------------------------------------------------------------------

POP16 = np.array([bin(i).count("1") for i in range(1 << 16)], dtype=np.int64)


def popcount(arr):
    arr = np.asarray(arr, dtype=np.int64)
    return POP16[arr & 0xFFFF] + POP16[(arr >> 16) & 0xFFFF]  # vale para n <= 32


def m_fuerza_bruta(k, a, b, n):
    """Número de clique del grafo del enunciado, construido explícitamente."""
    verts = [sum(1 << e for e in c)
             for s in range(n + 1) if s % k == a % k
             for c in combinations(range(n), s)]
    if not verts:
        return 0, 0, None
    V = np.array(verts, dtype=np.int64)
    G = nx.Graph()
    G.add_nodes_from(range(len(V)))
    for i in range(len(V)):
        t = popcount(V[i] & V[i + 1:])
        js = np.nonzero(t % k == b % k)[0] + i + 1
        G.add_edges_from((i, int(j)) for j in js)
    clique, _ = nx.max_weight_clique(G, weight=None)
    # el clique devuelto debe ser una familia válida (comprobación con conjuntos)
    fam = [frozenset(e + 1 for e in range(n) if verts[v] >> e & 1) for v in clique]
    ok, motivo = comprobar_familia(fam, k, a, b, n)
    exigir(ok, f"fuerza bruta devolvió un clique inválido: {motivo}")
    otro = None
    if len(V) <= 400:  # segundo cálculo: máximo sobre todos los cliques maximales
        otro = max(len(c) for c in nx.find_cliques(G))
    return len(V), len(clique), otro


# ---------------------------------------------------------------------------
# Método B: CP-SAT sobre regiones de Venn
# ---------------------------------------------------------------------------

def cpsat_existe(k, a, b, n, m, limite_s=300):
    """¿Existe una familia (a,b)-town mod k de tamaño m en [n]? Devuelve (estado, vector)."""
    md = cp_model.CpModel()
    R = 1 << m
    x = [md.NewIntVar(0, n, f"x{I}") for I in range(R)]
    md.Add(sum(x) == n)
    z = []
    for i in range(m):
        zi = md.NewIntVar(0, n // k + 1, f"z{i}")
        md.Add(sum(x[I] for I in range(R) if I >> i & 1) == (a % k) + k * zi)
        z.append(zi)
    for i, j in combinations(range(m), 2):
        y = md.NewIntVar(0, n // k + 1, f"y{i}_{j}")
        md.Add(sum(x[I] for I in range(R) if (I >> i & 1) and (I >> j & 1)) == (b % k) + k * y)
        # F_i != F_j: algún punto en la diferencia simétrica
        md.Add(sum(x[I] for I in range(R) if ((I >> i) ^ (I >> j)) & 1) >= 1)
    # ruptura de simetría válida: toda familia puede reordenarse por tamaño
    for i in range(m - 1):
        md.Add(z[i] <= z[i + 1])
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = limite_s
    solver.parameters.num_workers = 8
    estado = solver.Solve(md)
    vec = None
    if estado in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        vec = tuple(solver.Value(v) for v in x)
    return solver.StatusName(estado), vec


# ---------------------------------------------------------------------------
# Método C: certificado legible
# ---------------------------------------------------------------------------

def c_que_excluye(N, p, s, lam):
    """Busca c >= 0 entero con c(c+1)N < 2c·p·s - p(p-1)·λ.
    Si existe, NO hay p conjuntos de tamaño s, con intersecciones dos a dos
    exactamente λ, dentro de un universo de N puntos, porque
        0 <= sum_x (d_x - c)(d_x - c - 1) = p(p-1)λ - 2c·p·s + c(c+1)N
    (d_x = número de conjuntos que contienen x; sum d_x = p·s y
    sum d_x(d_x - 1) = sum_{i != j} |G_i ∩ G_j| = p(p-1)λ)."""
    for c in range(0, s + p + 2):
        if c * (c + 1) * N < 2 * c * p * s - p * (p - 1) * lam:
            return c
    return None


def menor_p_excluido(N, s, lam, tope):
    for p in range(1, tope + 1):
        c = c_que_excluye(N, p, s, lam)
        if c is not None:
            return p, c
    return None, None


def certificado(k, a, b, n, M):
    """Intenta probar m_{k,n}(a,b) <= M con un argumento legible.
    Devuelve (éxito, s0, λ0), donde s0 es la única clase de tamaño con varios
    miembros y λ0 la intersección forzada entre dos de ellos."""
    tam = [s for s in range(n + 1) if s % k == a % k]
    lam = {}
    for s in tam:
        for t in tam:
            lo, hi = max(0, s + t - n), min(s, t)
            lam[(s, t)] = [v for v in range(lo, hi + 1)
                           if v % k == b % k and not (s == t and v == s)]
    print(f"  Tamaños posibles (s en [0,{n}], s ≡ {a} mod {k}): {tam}")
    print("  Intersecciones posibles |F ∩ F'| para F ≠ F' (rango [max(0,s+t-n), min(s,t)],")
    print(f"  ≡ {b} mod {k}, y < s si s = t):")
    for s in tam:
        for t in tam:
            if s <= t:
                print(f"    tamaños ({s:2d},{t:2d}): {lam[(s, t)]}")
    unitarias = [s for s in tam if not lam[(s, s)]]
    multiples = [s for s in tam if lam[(s, s)]]
    print(f"  Clases con a lo sumo UN miembro (ninguna intersección posible entre dos de ellas): {unitarias}")
    print(f"  Clases que admiten varios miembros: {multiples}")
    if len(multiples) != 1 or len(lam[(multiples[0], multiples[0])]) != 1:
        print("  Certificado no aplicable a esta instancia.")
        return False, None, None
    s0 = multiples[0]
    l0 = lam[(s0, s0)][0]
    print(f"  => dos {s0}-conjuntos distintos se cortan exactamente en {l0} puntos.")
    p_min = (M + 1) - len(unitarias)
    print(f"  Una familia de tamaño {M + 1} tendría al menos {M + 1} - {len(unitarias)} = {p_min} "
          f"conjuntos de tamaño {s0}.")
    todo_ok = True
    for u in unitarias:
        if u < s0:
            if lam[(u, s0)] != [u] or l0 != u:
                print(f"  Certificado no aplicable (clase {u}).")
                return False, None, None
            cota = (n - u) // (s0 - u)
            ok = cota < p_min
            todo_ok &= ok
            print(f"  Caso con un {u}-conjunto S: |S ∩ G| ∈ {lam[(u, s0)]} obliga S ⊆ G para cada "
                  f"{s0}-conjunto G; como |G ∩ G'| = {l0} = |S|, G ∩ G' = S, y los G \\ S son "
                  f"{s0 - u}-conjuntos disjuntos dos a dos fuera de S ({n - u} puntos): a lo sumo "
                  f"{n - u} // {s0 - u} = {cota} < {p_min}: {'contradicción' if ok else 'NO concluye'}.")
        elif u > s0:
            if lam[(s0, u)] != [s0]:
                print(f"  Certificado no aplicable (clase {u}).")
                return False, None, None
            p0, c = menor_p_excluido(u, s0, l0, M + 1)
            ok = p0 is not None and p0 - 1 < p_min
            todo_ok &= ok
            if p0 is not None:
                print(f"  Caso con un {u}-conjunto T: |G ∩ T| ∈ {lam[(s0, u)]} obliga G ⊆ T para cada "
                      f"{s0}-conjunto G, así que viven en {u} puntos. Desigualdad de grados con "
                      f"N={u}, p={p0}, c={c}: {c * (c + 1) * u} < {2 * c * p0 * s0 - p0 * (p0 - 1) * l0}; "
                      f"luego a lo sumo {p0 - 1} < {p_min}: {'contradicción' if ok else 'NO concluye'}.")
            else:
                print(f"  Caso con un {u}-conjunto T: la desigualdad de grados no concluye.")
    p0, c = menor_p_excluido(n, s0, l0, M + 1)
    ok = p0 is not None and p0 - 1 < M + 1
    todo_ok &= ok
    if p0 is not None:
        print(f"  Caso sin conjuntos de clases unitarias: {M + 1} conjuntos de tamaño {s0} en N={n} "
              f"puntos. Desigualdad de grados con p={p0}, c={c}: {c * (c + 1) * n} < "
              f"{2 * c * p0 * s0 - p0 * (p0 - 1) * l0}; luego a lo sumo {p0 - 1} < {M + 1}: "
              f"{'contradicción' if ok else 'NO concluye'}.")
    else:
        print("  Caso sin clases unitarias: la desigualdad de grados no concluye.")
    if todo_ok:
        print(f"  => Certificado: no existe familia de tamaño {M + 1}; m <= {M}.")
    return todo_ok, s0, l0


# ---------------------------------------------------------------------------
# Programa principal
# ---------------------------------------------------------------------------

CASOS_VALIDACION = [
    # (k, a, b, n): mismos (k,a,b) que el contraejemplo, incluida n=15 (tamaños 3, 9 y 15)
    (6, 3, 3, 9), (6, 3, 3, 11), (6, 3, 3, 13), (6, 3, 3, 15),
    # otros (a,a)
    (2, 0, 0, 4), (2, 0, 0, 5), (2, 1, 1, 5), (2, 1, 1, 6),
    (3, 0, 0, 6), (3, 0, 0, 8), (3, 1, 1, 7), (3, 1, 1, 9), (3, 2, 2, 8), (3, 2, 2, 9),
    (4, 0, 0, 8), (4, 1, 1, 9), (4, 2, 2, 10), (4, 3, 3, 10), (5, 0, 0, 10), (5, 2, 2, 11),
    # a != b (aparecen valores impares: el método no tiene sesgo de paridad)
    (2, 1, 0, 5), (3, 1, 0, 6), (3, 2, 0, 6), (3, 0, 1, 7), (3, 2, 1, 7),
    (4, 1, 0, 5), (4, 2, 0, 8), (4, 3, 1, 8), (6, 2, 4, 11),
]


def main():
    t0 = time.time()

    # -----------------------------------------------------------------------
    titulo("1. Lectura y validación del objeto (contraejemplo.json)")
    with open(RUTA, encoding="utf-8") as f:
        datos = json.load(f)
    exigir(isinstance(datos, dict), "el JSON no es un objeto")
    for clave in ("k", "a", "b", "n", "familia"):
        exigir(clave in datos, f"falta la clave '{clave}' en el JSON")
    k, a, b, n = (datos[c] for c in ("k", "a", "b", "n"))
    for nombre, v in (("k", k), ("a", a), ("b", b), ("n", n)):
        exigir(es_entero(v), f"{nombre} = {v!r} no es un entero")
    bruta = datos["familia"]
    exigir(isinstance(bruta, list) and len(bruta) > 0, "'familia' no es una lista no vacía")
    familia = []
    for idx, F in enumerate(bruta):
        exigir(isinstance(F, list), f"el miembro {idx + 1} no es una lista")
        for e in F:
            exigir(es_entero(e), f"elemento no entero {e!r} en el miembro {idx + 1}")
            exigir(1 <= e <= n, f"elemento {e} fuera de [n] = {{1,...,{n}}} en el miembro {idx + 1}")
        exigir(len(set(F)) == len(F), f"el miembro {idx + 1} tiene elementos repetidos")
        familia.append(frozenset(F))
    exigir(len(set(familia)) == len(familia), "la familia tiene miembros repetidos")
    M = len(familia)
    print(f"  k = {k}, a = {a}, b = {b}, n = {n}; la familia tiene M = {M} miembros:")
    for i, F in enumerate(familia):
        print(f"    F_{i + 1} = {sorted(F)}")
    print("  Todos los elementos son enteros de [n] = {1,...,n}, sin repeticiones dentro de cada")
    print("  conjunto, y los conjuntos son distintos dos a dos.")

    # -----------------------------------------------------------------------
    titulo("2. Hipótesis de la conjetura")
    hip = [
        ("k >= 2", k >= 2),
        ("n >= k", n >= k),
        ("0 <= a <= k-1", 0 <= a <= k - 1),
        ("b = a (la conjetura trata de m_{k,n}(a,a))", b == a),
        (f"n >= k + a  ({n} >= {k + a})", n >= k + a),
    ]
    for desc, ok in hip:
        print(f"  [{'OK' if ok else 'FALLA'}] {desc}")
    for desc, ok in hip:
        exigir(ok, f"hipótesis no satisfecha: {desc}")
    if n % k == 0 and a == 0:
        print("  (Nota: n ≡ 0 y a = 0 es el caso demostrado en el artículo.)")
    else:
        print(f"  El caso demostrado en el artículo (n ≡ 0 mod k y a = 0) NO aplica: "
              f"n mod k = {n % k}, a = {a}.")

    # -----------------------------------------------------------------------
    titulo("3. La familia es (a,a)-town mod k: tres cálculos independientes")
    tam1 = [len(F) for F in familia]
    int1 = {(i, j): len(familia[i] & familia[j]) for i, j in combinations(range(M), 2)}
    mascaras = [sum(1 << (e - 1) for e in F) for F in familia]
    tam2 = [bin(mk).count("1") for mk in mascaras]
    int2 = {(i, j): bin(mascaras[i] & mascaras[j]).count("1") for i, j in combinations(range(M), 2)}
    A = np.zeros((M, n), dtype=np.int64)
    for i, F in enumerate(familia):
        for e in F:
            A[i, e - 1] = 1
    Gram = A @ A.T  # enteros pequeños (<= n): exacto en int64
    tam3 = [int(Gram[i, i]) for i in range(M)]
    int3 = {(i, j): int(Gram[i, j]) for i, j in combinations(range(M), 2)}
    exigir(tam1 == tam2 == tam3, "los tres cálculos de tamaños no coinciden")
    exigir(int1 == int2 == int3, "los tres cálculos de intersecciones no coinciden")
    print("  Tamaños e intersecciones coinciden con conjuntos, máscaras de bits y matriz A·A^T.")
    print("  Matriz de Gram (diagonal = |F_i|, fuera = |F_i ∩ F_j|):")
    for i in range(M):
        print("    " + " ".join(f"{int(Gram[i, j]):3d}" for j in range(M)))
    for i in range(M):
        exigir(tam1[i] % k == a, f"|F_{i + 1}| = {tam1[i]} no es ≡ {a} (mod {k})")
    for (i, j), t in int1.items():
        exigir(t % k == a, f"|F_{i + 1} ∩ F_{j + 1}| = {t} no es ≡ {a} (mod {k})")
    ok, motivo = comprobar_familia(familia, k, a, a, n)
    exigir(ok, motivo)
    print(f"  Tamaños mod {k}: {[t % k for t in tam1]}  (todos = {a})")
    print(f"  Intersecciones mod {k}: {sorted(set(t % k for t in int1.values()))}  (todas = {a})")
    print(f"  => familia ({a},{a})-town mod {k} válida en [{n}]: m_{{{k},{n}}}({a},{a}) >= {M}.")

    # -----------------------------------------------------------------------
    titulo("4. Validación del método A contra fuerza bruta (instancias pequeñas)")
    print("  Fuerza bruta: grafo explícito del enunciado + clique máximo (networkx).")
    for (kk, aa, bb, nn) in CASOS_VALIDACION:
        ti = time.time()
        nv, mb, mb2 = m_fuerza_bruta(kk, aa, bb, nn)
        mv, _, _ = m_por_venn(kk, aa, bb, nn)
        dt = time.time() - ti
        segundo = "" if mb2 is None else f", cliques maximales = {mb2}"
        print(f"    (k,a,b,n) = ({kk},{aa},{bb},{nn:2d}): |V| = {nv:5d}, clique máx = {mb}{segundo}; "
              f"Venn = {mv}   [{dt:.1f} s]", flush=True)
        exigir(mb == mv and (mb2 is None or mb2 == mb),
               f"el método A discrepa de la fuerza bruta en {(kk, aa, bb, nn)}")
    print(f"  Las {len(CASOS_VALIDACION)} instancias coinciden.")

    # -----------------------------------------------------------------------
    titulo(f"5. Método A: m_{{{k},{n}}}({a},{a}) exacto por órbitas de vectores de Venn")
    ti = time.time()
    mA, orbitas, recuento = m_por_venn(k, a, a, n)
    print(f"  Órbitas (familias salvo simetría) por tamaño de familia: {recuento}")
    print(f"  No hay ninguna familia de tamaño {mA + 1}.  =>  m_{{{k},{n}}}({a},{a}) = {mA}   "
          f"[{time.time() - ti:.2f} s]")
    exigir(mA == M, f"el método A da m = {mA}, distinto del tamaño M = {M} de la familia")
    can = canonica(vector_de_venn(familia, n), M)
    exigir(can in orbitas, "la órbita de la familia del archivo no aparece en la enumeración")
    print(f"  La familia del archivo pertenece a una de las {len(orbitas)} órbitas de tamaño {M}.")
    for o in sorted(orbitas):
        fam = familia_desde_venn(o, M, n)
        ok, motivo = comprobar_familia(fam, k, a, a, n)
        exigir(ok, f"una órbita máxima no se realiza como familia válida: {motivo}")
    print(f"  Cada órbita de tamaño {M}, realizada explícitamente, es una familia válida.")
    print(f"  Contexto: m_{{{k},n}}({a},{a}) para n = {k + a}..{n}:")
    tabla = []
    for nn in range(k + a, n + 1):
        tabla.append((nn, m_por_venn(k, a, a, nn)[0]))
    print("    " + ", ".join(f"n={nn}: {mm}" for nn, mm in tabla))

    # -----------------------------------------------------------------------
    titulo("6. Método B: modelo entero CP-SAT sobre regiones de Venn")
    ti = time.time()
    est_M, vec_M = cpsat_existe(k, a, a, n, M)
    print(f"  ¿Familia de tamaño {M}?  CP-SAT: {est_M}   [{time.time() - ti:.1f} s]")
    exigir(est_M in ("OPTIMAL", "FEASIBLE"),
           f"CP-SAT no encuentra familia de tamaño {M} aunque existe: modelo inconsistente")
    fam = familia_desde_venn(vec_M, M, n)
    ok, motivo = comprobar_familia(fam, k, a, a, n)
    exigir(ok, f"la solución de CP-SAT no es una familia válida: {motivo}")
    print("    (su solución, realizada como familia explícita, se comprueba válida)")
    ti = time.time()
    est_M1, vec_M1 = cpsat_existe(k, a, a, n, M + 1)
    print(f"  ¿Familia de tamaño {M + 1}?  CP-SAT: {est_M1}   [{time.time() - ti:.1f} s]")
    if vec_M1 is not None:
        fam = familia_desde_venn(vec_M1, M + 1, n)
        ok, motivo = comprobar_familia(fam, k, a, a, n)
        exigir(not ok, f"existe una familia válida de tamaño {M + 1}: {[sorted(F) for F in fam]}")
        raise Rechazo("CP-SAT devolvió una solución inválida de tamaño M+1: modelo inconsistente")
    b_concluye = est_M1 == "INFEASIBLE"
    if b_concluye:
        print(f"  => CP-SAT coincide: no hay familia de tamaño {M + 1}.")
    else:
        print("  AVISO: CP-SAT no concluyó en el tiempo límite (no contradice; la decisión usa A y C).")

    # -----------------------------------------------------------------------
    titulo("7. Método C: certificado legible con enteros exactos")
    c_ok, s0, l0 = certificado(k, a, a, n, M)
    exigir(c_ok, "el certificado legible no se pudo completar")
    # comprobación de la identidad del lema de grados sobre la propia familia
    grados = [sum(1 for F in familia if p in F) for p in range(1, n + 1)]
    exigir(sum(grados) == sum(tam1), "identidad sum d_x = sum |F_i| falla")
    exigir(sum(d * (d - 1) for d in grados) == 2 * sum(int1.values()),
           "identidad sum d_x(d_x-1) = sum_{i!=j} |F_i ∩ F_j| falla")
    print(f"  Identidades del lema comprobadas en la familia: sum d_x = {sum(grados)}, "
          f"sum d_x(d_x-1) = {sum(d * (d - 1) for d in grados)}; grados = "
          f"{dict(sorted((d, grados.count(d)) for d in set(grados)))} (grado: nº de puntos).")
    # versión Cauchy-Schwarz del caso "solo s0-conjuntos" (la que cita el archivo), recalculada
    p = M + 1
    izq = (p * s0) ** 2
    der = n * (p * s0 + p * (p - 1) * l0)
    print(f"  (Cauchy-Schwarz para {p} conjuntos de tamaño {s0}: ({p}·{s0})^2 = {izq} > "
          f"{n}·({p}·{s0} + {p}·{p - 1}·{l0}) = {der}: {izq > der})")

    # -----------------------------------------------------------------------
    titulo("8. Conclusión")
    print(f"  Cota inferior: familia explícita válida de tamaño {M}.")
    print(f"  Cota superior: no existe familia de tamaño {M + 1} "
          f"(A exhaustivo exacto; C certificado; B CP-SAT {'coincide' if b_concluye else 'sin concluir'}).")
    print(f"  => m_{{{k},{n}}}({a},{a}) = {mA}, con n = {n} >= k + a = {k + a}.")
    exigir(mA % 2 == 1, f"m = {mA} es par: no contradice la conjetura")
    print(f"  {mA} mod 2 = {mA % 2}: m es IMPAR, luego la conclusión de la conjetura falla.")
    # comparación (solo informativa) con lo que afirma el archivo
    for clave in ("tamano_familia", "m_k_n_a_a"):
        if clave in datos:
            print(f"  (El archivo afirma {clave} = {datos[clave]!r}; recalculado: {M if clave == 'tamano_familia' else mA}.)")
    print(f"  Tiempo total: {time.time() - t0:.1f} s")
    print("VEREDICTO: CONFIRMADO")
    sys.stdout.flush()
    sys.exit(0)


if __name__ == "__main__":
    try:
        main()
    except Rechazo as e:
        print(f"VEREDICTO: RECHAZADO {e}")
        sys.stdout.flush()
        sys.exit(1)
    except Exception as e:  # cualquier error imprevisto es un rechazo
        traceback.print_exc(file=sys.stdout)
        print(f"VEREDICTO: RECHAZADO error inesperado: {type(e).__name__}: {e}")
        sys.stdout.flush()
        sys.exit(1)
