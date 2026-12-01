# -*- coding: utf-8 -*-
"""
verificar.py - verificación independiente, desde cero, del supuesto contraejemplo
guardado en contraejemplo.json a la conjetura FGT22 tal como la cita arXiv 2606.02210:

    Si H es una r-gráfica con conjunto de vértices [n] sin cliques de tamaño ell+1,
    entonces  k(H) <= V((r-1)n/ell, r-1)^(ell/(r-1)).

Un clique es un S ⊆ [n] con |S| < r, o con |S| >= r y todos sus r-subconjuntos
aristas (el vacío cuenta); k(H) es el número total de cliques, y
V(x,t) = sum_{j=0}^{t} binom(x,j), con binom(x,j) = x(x-1)...(x-j+1)/j!.

Del JSON sólo se usa la descripción del objeto (n, r, ell, aristas; 'rectas' sólo
para contrastar la descripción verbal). Los números guardados (k, V, ...) no
intervienen en ninguna decisión: al final se comparan con los recalculados.

La última línea impresa es exactamente "VEREDICTO: CONFIRMADO" (código de salida 0)
o "VEREDICTO: RECHAZADO <motivo>" (código 1).
"""
import sys

try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass

import itertools
import json
import traceback
from collections import Counter
from fractions import Fraction
from math import comb, factorial, gcd
from pathlib import Path

import sympy as sp
from mpmath import iv
from ortools.sat.python import cp_model
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

MAX_N = 20               # se recorren los 2^n subconjuntos de [n]
MAX_NO_ARISTAS_IE = 20   # la inclusión-exclusión tiene 2^(no-aristas) términos


class Rechazo(Exception):
    """El objeto no queda verificado como contraejemplo; el mensaje es el motivo."""


def exigir(condicion, motivo):
    if not condicion:
        raise Rechazo(motivo)


def seccion(texto):
    print()
    print(texto)
    print("-" * len(texto))


def mascara(vertices):
    m = 0
    for v in vertices:
        m |= 1 << v
    return m


def popcount(m):
    return bin(m).count("1")


def elementos(m, n):
    return [v for v in range(n) if (m >> v) & 1]


def subconjuntos(n, t):
    """Los t-subconjuntos de {0,...,n-1}, como máscaras de bits."""
    return [mascara(c) for c in itertools.combinations(range(n), t)]


def es_clique(S, r, E):
    return len(S) < r or all(mascara(c) in E for c in itertools.combinations(sorted(S), r))


# ------------------------------------------------------------------ conteo de cliques

def cliques_fuerza_bruta(n, r, E):
    """Método A: definición literal sobre los 2^n subconjuntos de [n].
    Devuelve por_tam con por_tam[s] = número de cliques de tamaño s."""
    por_tam = [0] * (n + 1)
    for S in range(1 << n):
        vs = elementos(S, n)
        if es_clique(vs, r, E):
            por_tam[len(vs)] += 1
    return por_tam


def cliques_inclusion_exclusion(n, r, E):
    """Método B: S es clique si y sólo si no contiene ninguna no-arista (r-conjunto
    que no es arista); con N la familia de no-aristas,
        k(H) = sum_{F ⊆ N} (-1)^|F| 2^(n - |∪F|).
    Devuelve None si N es demasiado grande."""
    N = [m for m in subconjuntos(n, r) if m not in E]
    if len(N) > MAX_NO_ARISTAS_IE:
        return None
    total = 0
    for F in range(1 << len(N)):
        union = 0
        for i, m in enumerate(N):
            if (F >> i) & 1:
                union |= m
        total += (-1) ** popcount(F) * 2 ** (n - popcount(union))
    return total


def cliques_por_niveles(n, r, E):
    """Método C: para s >= r, un (s+1)-conjunto es clique si y sólo si lo son todos
    sus s-subconjuntos; se generan los niveles s = r, r+1, ... desde las aristas.
    Devuelve un diccionario tamaño -> número de cliques."""
    por_tam = {s: comb(n, s) for s in range(min(r, n + 1))}
    nivel = {frozenset(elementos(m, n)) for m in E}
    s = r
    while nivel:
        por_tam[s] = len(nivel)
        siguiente = set()
        for C in nivel:
            for v in range(max(C) + 1, n):
                D = C | {v}
                if all(D - {u} in nivel for u in D):
                    siguiente.add(D)
        nivel = siguiente
        s += 1
    return por_tam


# ------------------------------------------------------------------ número de clique

def existe_clique_sat(n, r, E, t):
    """¿Existe S ⊆ [n] con |S| >= t sin ninguna no-arista dentro, es decir, un clique
    de tamaño >= t? (SAT con pysat/Glucose4). Devuelve (respuesta, testigo)."""
    if t > n:
        return False, None
    clausulas = [[-(v + 1) for v in elementos(m, n)] for m in subconjuntos(n, r) if m not in E]
    if t > 0:
        clausulas += CardEnc.atleast(lits=list(range(1, n + 1)), bound=t, top_id=n,
                                     encoding=EncType.seqcounter).clauses
    with Solver(name="g4", bootstrap_with=clausulas) as solver:
        if not solver.solve():
            return False, None
        modelo = set(solver.get_model())
    return True, [v for v in range(n) if v + 1 in modelo]


def clique_maximo_cpsat(n, r, E):
    """Clique máximo por optimización entera (OR-Tools CP-SAT):
    max sum x_v  sujeto a  sum_{v en e} x_v <= r-1 para cada no-arista e."""
    modelo = cp_model.CpModel()
    x = [modelo.new_bool_var(f"x{v}") for v in range(n)]
    for m in subconjuntos(n, r):
        if m not in E:
            modelo.add(sum(x[v] for v in elementos(m, n)) <= r - 1)
    modelo.maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    exigir(solver.solve(modelo) == cp_model.OPTIMAL, "CP-SAT no certificó el clique máximo")
    testigo = [v for v in range(n) if solver.value(x[v])]
    exigir(len(testigo) == round(solver.objective_value), "CP-SAT: el testigo no cuadra con el óptimo")
    return len(testigo), testigo


# ------------------------------------------------------------------ la cota

def binom_generalizado(x, j):
    """binom(x, j) = x(x-1)...(x-j+1)/j! para x racional (Fraction) y j >= 0 entero."""
    producto = Fraction(1)
    for i in range(j):
        producto *= x - i
    return producto / factorial(j)


def V_fraccion(x, t):
    return sum((binom_generalizado(x, j) for j in range(t + 1)), Fraction(0))


def V_sympy(x, t):
    """El mismo V(x,t) con SymPy, por dos vías: factorial descendente y binomial."""
    xs = sp.Rational(x.numerator, x.denominator)
    via_ff = sp.Add(*[sp.ff(xs, j) / sp.factorial(j) for j in range(t + 1)])
    via_binomial = sp.Add(*[sp.expand_func(sp.binomial(xs, j)) for j in range(t + 1)])
    return via_ff, via_binomial


def comparar(k, V, ell, r):
    """Decide si k > V^(ell/(r-1)), es decir, si se viola la conjetura, por cuatro vías.
    Requiere k >= 0 entero y V > 0 racional (Fraction)."""
    g = gcd(ell, r - 1)
    a, b = ell // g, (r - 1) // g          # V^(ell/(r-1)) = V^(a/b), fracción irreducible
    p, q = V.numerator, V.denominator
    res = {"a": a, "b": b, "p": p, "q": q}
    # (1) Enteros exactos: k >= 0, V > 0 y t -> t^b estrictamente creciente en [0, oo):
    #     k <= V^(a/b)  <=>  k^b <= V^a  <=>  k^b q^a <= p^a.
    res["izq"], res["der"] = k ** b * q ** a, p ** a
    res["exacta"] = res["izq"] > res["der"]
    # (2) Suelo exacto de la cota (mayor m entero con m^b q^a <= p^a, por bisección);
    #     para k entero, k > V^(a/b)  <=>  k > floor(V^(a/b)).
    bajo, alto = 0, 1
    while alto ** b * q ** a <= p ** a:
        alto *= 2
    while alto - bajo > 1:
        medio = (bajo + alto) // 2
        if medio ** b * q ** a <= p ** a:
            bajo = medio
        else:
            alto = medio
    res["suelo"] = bajo
    res["por_suelo"] = k > bajo
    # (3) Aritmética de intervalos (mpmath.iv, redondeo dirigido): encierro de V^(a/b).
    iv.dps = 60
    B = iv.exp(iv.log(iv.mpf(p) / q) * iv.mpf(a) / b)
    res["intervalo"] = B
    if (B < k) is True:
        res["por_intervalos"] = True
    elif (B >= k) is True:
        res["por_intervalos"] = False
    else:
        res["por_intervalos"] = None      # el intervalo contiene a k: no concluyente
    # (4) SymPy: relación entre el entero k y el número algebraico (p/q)^(a/b).
    rel = sp.Integer(k) > sp.Rational(p, q) ** sp.Rational(a, b)
    res["por_sympy"] = True if rel is sp.true else (False if rel is sp.false else None)
    return res


# ------------------------------------------------------------------ autocomprobación

def construccion_extremal(n, r, ell):
    """r-gráfica extremal del enunciado (caso divisible): [n] partido en m = ell/(r-1)
    partes de s = (r-1)n/ell vértices; aristas = r-conjuntos que cortan cada parte en
    a lo sumo r-1 vértices."""
    m, s = ell // (r - 1), (r - 1) * n // ell
    parte = [v // s for v in range(n)]
    E = {mascara(c) for c in itertools.combinations(range(n), r)
         if all(sum(1 for v in c if parte[v] == i) <= r - 1 for i in range(m))}
    return E, m, s


def autocomprobacion():
    seccion("[0] Autocomprobación del verificador con la construcción extremal (respuesta conocida)")
    print("  En el caso divisible la conjetura afirma igualdad: k = V(s, r-1)^m, con m partes de s vértices.")
    for r, ell, n in [(2, 3, 6), (3, 4, 6), (4, 3, 7), (4, 6, 8), (4, 6, 10)]:
        E, m, s = construccion_extremal(n, r, ell)
        por_tam = cliques_fuerza_bruta(n, r, E)
        kA, kB = sum(por_tam), cliques_inclusion_exclusion(n, r, E)
        kC = sum(cliques_por_niveles(n, r, E).values())
        omega = max(t for t, c in enumerate(por_tam) if c)
        hay_mayor, _ = existe_clique_sat(n, r, E, ell + 1)
        hay_igual, testigo = existe_clique_sat(n, r, E, ell)
        omega_cp, _ = clique_maximo_cpsat(n, r, E)
        V = V_fraccion(Fraction(s), r - 1)
        igual, mas_uno = comparar(kA, V, ell, r), comparar(kA + 1, V, ell, r)
        ok = (kA == kC == V ** m and kB in (None, kA)
              and omega == omega_cp == ell and not hay_mayor and hay_igual and es_clique(testigo, r, E)
              and not igual["exacta"] and not igual["por_suelo"] and igual["por_sympy"] is False
              and mas_uno["exacta"] and mas_uno["por_suelo"] and mas_uno["por_sympy"] is True)
        print(f"  (r,ell,n) = ({r},{ell},{n}): {m} parte(s) de {s}; k = {kA} (A) = "
              f"{'-' if kB is None else kB} (B) = {kC} (C), V(s,r-1)^m = {V ** m}; clique máximo {omega}; "
              f"k = cota no viola y k+1 sí: {'OK' if ok else 'FALLO'}")
        exigir(ok, f"el verificador no supera su autocomprobación en (r,ell,n) = ({r},{ell},{n})")
    print("  OK  los tres conteos dan exactamente V^m; esa igualdad sólo se da contando el vacío.")


# ------------------------------------------------------------------ carga e hipótesis

def sin_claves_repetidas(pares):
    objeto = {}
    for clave, valor in pares:
        exigir(clave not in objeto, f"el JSON repite la clave {clave!r}")
        objeto[clave] = valor
    return objeto


def constante_no_finita(nombre):
    raise Rechazo(f"el JSON contiene la constante no finita {nombre}")


def cargar():
    for ruta in (Path.cwd() / "contraejemplo.json", Path(__file__).resolve().parent / "contraejemplo.json"):
        if ruta.is_file():
            with open(ruta, encoding="utf-8") as f:
                return ruta, json.load(f, object_pairs_hook=sin_claves_repetidas,
                                       parse_constant=constante_no_finita)
    raise Rechazo("no se encuentra contraejemplo.json")


def es_entero(x):
    return type(x) is int   # excluye bool y float


def comprobar_hipotesis(datos):
    seccion("[2] Hipótesis: H es una r-gráfica sobre [n], con r >= 2, ell >= 1, n >= 1")
    exigir(isinstance(datos, dict), "el JSON no es un objeto")
    for clave in ("n", "r", "ell", "aristas"):
        exigir(clave in datos, f"falta el campo '{clave}'")
    n, r, ell, aristas = datos["n"], datos["r"], datos["ell"], datos["aristas"]
    exigir(es_entero(n) and es_entero(r) and es_entero(ell), "n, r y ell deben ser enteros (no float ni bool)")
    exigir(r >= 2 and ell >= 1 and n >= 1, f"parámetros fuera de rango: n = {n}, r = {r}, ell = {ell}")
    print(f"  OK  n = {n}, r = {r}, ell = {ell}: enteros con r >= 2, ell >= 1, n >= 1")
    exigir(n <= MAX_N, f"n = {n} > {MAX_N}: fuera del alcance de la verificación exhaustiva")
    exigir(isinstance(aristas, list), "'aristas' no es una lista")
    E = set()
    for i, e in enumerate(aristas):
        exigir(isinstance(e, list) and all(es_entero(v) for v in e),
               f"la arista #{i} no es una lista de enteros: {e!r}")
        exigir(all(0 <= v < n for v in e), f"la arista #{i} = {e} tiene vértices fuera de {{0,...,{n - 1}}}")
        exigir(len(set(e)) == len(e) == r, f"la arista #{i} = {e} no es un conjunto de exactamente r = {r} vértices")
        exigir(mascara(e) not in E, f"la arista #{i} = {e} está repetida: no es una familia de conjuntos")
        E.add(mascara(e))
    print(f"  OK  {len(E)} aristas: r-subconjuntos distintos de {{0,...,{n - 1}}} "
          f"(de los C({n},{r}) = {comb(n, r)} posibles)")
    print(f"      (las etiquetas 0..{n - 1} son una biyección con [n] = {{1,...,{n}}}; el conteo no depende de ellas)")
    union = 0
    for m in E:
        union |= m
    print(f"  --  vértices en alguna arista: {popcount(union)} de {n} "
          "(V(H) = [n] en cualquier caso; un vértice aislado también contaría)")
    return n, r, ell, E


# ------------------------------------------------------------------ informativo

def comprobar_descripcion(datos, n, r, ell, E):
    seccion("[7] Contraste con la descripción verbal del objeto (informativo)")
    rectas = datos.get("rectas")
    if not (isinstance(rectas, list)
            and all(isinstance(l, list) and all(es_entero(v) and 0 <= v < n for v in l) for l in rectas)):
        print("  el JSON no trae un campo 'rectas' utilizable; nada que contrastar")
        return
    lineas = [frozenset(l) for l in rectas]
    fano = (n == 7 and len(lineas) == 7 and len(set(lineas)) == 7 and all(len(l) == 3 for l in lineas)
            and all(sum(1 for l in lineas if {u, v} <= l) == 1 for u, v in itertools.combinations(range(n), 2)))
    print(f"  'rectas' es un plano de Fano (7 rectas de 3 puntos, cada par de puntos en exactamente una): "
          f"{'sí' if fano else 'NO'}")
    no_aristas = {m for m in subconjuntos(n, r) if m not in E}
    complementos = {((1 << n) - 1) ^ mascara(l) for l in lineas}
    print(f"  no-aristas = complementos de las rectas: {'sí' if no_aristas == complementos else 'NO'} "
          f"({len(no_aristas)} no-aristas)")
    if ell + 1 <= n:
        reparto = Counter(sum(1 for m in no_aristas if (m & ~T) == 0) for T in subconjuntos(n, ell + 1))
        print(f"  no-aristas dentro de cada {ell + 1}-conjunto: "
              + ", ".join(f"{c} conjuntos contienen {t}" for t, c in sorted(reparto.items())))
        if fano and no_aristas == complementos and r == 4 and ell == 4:
            print("  (el complemento de un 5-conjunto es un par; la recta por ese par tiene su tercer punto")
            print("   dentro del 5-conjunto, que contiene así el complemento de esa recta: una no-arista)")


def maximo_k_si_ell_igual_r(n, r):
    """Con ell = r no hay cliques de tamaño > r, luego k = sum_{j<r} C(n,j) + |E|.
    Máximo de |E|: C(n,r) menos el mínimo número de r-conjuntos (no-aristas) tal que
    todo (r+1)-conjunto contenga alguno (CP-SAT). Devuelve (k_max, tau)."""
    modelo = cp_model.CpModel()
    y = {c: modelo.new_bool_var(str(c)) for c in itertools.combinations(range(n), r)}
    for T in itertools.combinations(range(n), r + 1):
        modelo.add(sum(y[c] for c in itertools.combinations(T, r)) >= 1)
    modelo.minimize(sum(y.values()))
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    if solver.solve(modelo) != cp_model.OPTIMAL:
        return None, None
    tau = round(solver.objective_value)
    return sum(comb(n, j) for j in range(r)) + comb(n, r) - tau, tau


def alcance_y_sensibilidad(n, r, ell, E, k, V):
    seccion("[8] Alcance y sensibilidad a convenciones (informativo; no cambia el veredicto)")
    divisible = ell % (r - 1) == 0 and ((r - 1) * n) % ell == 0
    print(f"  - La unicidad del extremal sólo se afirma si (r-1) | ell y ell | (r-1)n: aquí "
          f"{'sí' if divisible else 'no'} ((r-1) = {r - 1}, ell = {ell}). El objeto ataca la desigualdad,")
    print("    que el enunciado plantea para todo n, r, ell, sin divisibilidad ni 'n suficientemente grande'.")
    sin_vacio = comparar(k - 1, V, ell, r)
    print(f"  - Sin contar el vacío sería k = {k - 1} y {'seguiría' if sin_vacio['exacta'] else 'NO habría'} "
          f"violación (floor de la cota = {sin_vacio['suelo']}): el contraejemplo depende de contar el vacío,")
    print("    como fija el enunciado y como exige la igualdad k = V^m de la construcción extremal (sección [0]).")
    fuera_sombra = sum(1 for S in range(1 << n) if popcount(S) < r and not any((S & ~e) == 0 for e in E))
    print(f"  - Conjuntos de tamaño < r no contenidos en ninguna arista: {fuera_sombra}; contar sólo los de la "
          f"sombra {'daría el mismo k' if fuera_sombra == 0 else 'cambiaría k'}.")
    x = Fraction((r - 1) * n, ell)
    V_pot = sum((x ** j / factorial(j) for j in range(r)), Fraction(0))
    con_potencias = comparar(k, V_pot, ell, r)
    print(f"  - Con binom(x,j) := x^j/j! (no es la definición del enunciado) la cota valdría "
          f"~{float(V_pot) ** (ell / (r - 1)):.3f} y {'habría' if con_potencias['exacta'] else 'NO habría'} violación;")
    print("    el factorial descendente es lo que hace que V(s, r-1)^m cuente la construcción extremal con s entero.")
    if ell == r:
        k_max, tau = maximo_k_si_ell_igual_r(n, r)
        if k_max is not None:
            print(f"  - Con ell = r, k = sum_(j<r) C(n,j) + |E|. Mínimo de no-aristas para que todo (r+1)-conjunto "
                  f"contenga una (CP-SAT): {tau};")
            print(f"    máximo de k para (r,ell,n) = ({r},{ell},{n}): {k_max}; el objeto da k = {k}.")


def valores_guardados(datos, k, omega, V, a, b):
    seccion("[9] Valores numéricos guardados en el JSON (no usados para decidir; sólo se comparan)")
    for clave, nuestro in [("k", k), ("clique_max", omega), ("V", V), (f"k^{b}", k ** b), (f"V^{a}", V ** a)]:
        if clave not in datos:
            continue
        guardado = datos[clave]
        try:
            coincide = (isinstance(guardado, (str, int)) and not isinstance(guardado, bool)
                        and Fraction(guardado) == nuestro)
        except (ValueError, ZeroDivisionError):
            coincide = False
        print(f"  {clave}: guardado {guardado!r}, recalculado {nuestro} -> {'coincide' if coincide else 'NO coincide'}")


def informativo(funcion, *args):
    try:
        funcion(*args)
    except Exception as error:
        print(f"  AVISO: la comprobación informativa falló ({type(error).__name__}: {error})")


# ------------------------------------------------------------------ principal

def main():
    print("Verificación independiente del supuesto contraejemplo a la conjetura FGT22 (citada en arXiv 2606.02210)")
    print("Conjetura: H r-gráfica sobre [n] sin cliques de tamaño ell+1  =>  k(H) <= V((r-1)n/ell, r-1)^(ell/(r-1))")

    autocomprobacion()

    seccion("[1] Carga del objeto")
    ruta, datos = cargar()
    print(f"  fichero: {ruta}")
    print("  se usan sólo los campos n, r, ell, aristas; los valores numéricos guardados se ignoran")

    n, r, ell, E = comprobar_hipotesis(datos)

    seccion("[3] Número total de cliques k(H) (cuentan el vacío y todo S con |S| < r)")
    por_tam = cliques_fuerza_bruta(n, r, E)
    kA = sum(por_tam)
    print(f"  A) definición literal sobre los 2^{n} = {1 << n} subconjuntos de [n]: k = {kA}")
    print("     por tamaño: " + ", ".join(f"|S|={s}: {c}" for s, c in enumerate(por_tam) if c))
    kB = cliques_inclusion_exclusion(n, r, E)
    print(f"  B) inclusión-exclusión sobre las {comb(n, r) - len(E)} no-aristas: "
          + (f"k = {kB}" if kB is not None else "omitido (demasiadas no-aristas)"))
    por_tam_C = cliques_por_niveles(n, r, E)
    kC = sum(por_tam_C.values())
    print(f"  C) construcción por niveles a partir de las aristas: k = {kC}")
    exigir(kA == kC and kB in (None, kA), f"los conteos de cliques discrepan (A = {kA}, B = {kB}, C = {kC})")
    exigir(all(por_tam[s] == por_tam_C.get(s, 0) for s in range(n + 1)),
           "la distribución por tamaños discrepa entre A y C")
    exigir(all(por_tam[s] == comb(n, s) for s in range(min(r, n + 1))) and (r > n or por_tam[r] == len(E)),
           "el conteo por tamaños no cuadra con C(n,s) para s < r o con |E| para s = r")
    k = kA
    print(f"  OK  k(H) = {k}; los métodos coinciden, también tamaño a tamaño (C(n,s) si s < r, |E| si s = r)")

    seccion(f"[4] Hipótesis: H no tiene ningún clique de tamaño ell+1 = {ell + 1}")
    omega = max(s for s, c in enumerate(por_tam) if c)
    print(f"  fuerza bruta: clique máximo de tamaño {omega}; cliques de tamaño {ell + 1}: "
          f"{por_tam[ell + 1] if ell + 1 <= n else 0}")
    hay, testigo = existe_clique_sat(n, r, E, ell + 1)
    print(f"  SAT (pysat, Glucose4): ¿S con |S| >= {ell + 1} sin no-aristas dentro? "
          + (f"SAT, testigo {testigo}" if hay else "UNSAT"))
    hay_w, testigo_w = existe_clique_sat(n, r, E, omega)
    print(f"  control positivo del mismo codificado con |S| >= {omega}: "
          + (f"SAT, testigo {testigo_w}" if hay_w else "UNSAT"))
    omega_cp, testigo_cp = clique_maximo_cpsat(n, r, E)
    print(f"  CP-SAT (OR-Tools): clique máximo de tamaño {omega_cp} (óptimo certificado), testigo {testigo_cp}")
    exigir(hay_w and len(testigo_w) >= omega and es_clique(testigo_w, r, E),
           "el control positivo del codificado SAT falla")
    exigir(es_clique(testigo_cp, r, E) and omega_cp == omega,
           f"clique máximo discrepante (fuerza bruta {omega}, CP-SAT {omega_cp})")
    exigir(hay == (omega >= ell + 1), "SAT y fuerza bruta discrepan sobre la existencia de un clique de tamaño ell+1")
    exigir(omega <= ell, f"H tiene un clique de tamaño {ell + 1} (p. ej. {testigo}): no cumple la hipótesis")
    print(f"  OK  no hay cliques de tamaño {ell + 1} (ni mayores): la hipótesis se cumple")

    seccion("[5] La cota V((r-1)n/ell, r-1)^(ell/(r-1))")
    x = Fraction((r - 1) * n, ell)
    terminos = [binom_generalizado(x, j) for j in range(r)]
    V = sum(terminos, Fraction(0))
    V_ff, V_bin = V_sympy(x, r - 1)
    print(f"  x = (r-1)n/ell = {(r - 1) * n}/{ell} = {x}")
    print(f"  V(x, {r - 1}) = " + " + ".join(str(t) for t in terminos) + f" = {V}   (Fraction)")
    print(f"  SymPy: sum ff(x,j)/j! = {V_ff};  sum binomial(x,j) = {V_bin}")
    exigir(V_ff == V_bin == sp.Rational(V.numerator, V.denominator), "los cálculos de V discrepan")
    exigir(V > 0, f"V = {V} <= 0: la potencia real de la cota no está definida")
    print(f"  OK  V = {V} > 0; exponente ell/(r-1) = {Fraction(ell, r - 1)}")

    seccion("[6] Comparación decisiva: ¿k(H) <= V^(ell/(r-1))?  (aritmética exacta)")
    res = comparar(k, V, ell, r)
    a, b, p, q = res["a"], res["b"], res["p"], res["q"]
    aprox = sp.N(sp.Rational(p, q) ** sp.Rational(a, b), 30)
    print(f"  cota = ({p}/{q})^({a}/{b}) ≈ {aprox}  (decimal sólo orientativo)")
    print(f"  Como k >= 0, V > 0 y t -> t^{b} es estrictamente creciente en [0, oo):")
    print(f"      k <= V^({a}/{b})  <=>  k^{b} * {q}^{a} <= {p}^{a}")
    print(f"  (1) enteros exactos: {k}^{b} * {q}^{a} = {res['izq']}  {'>' if res['exacta'] else '<='}  "
          f"{p}^{a} = {res['der']}")
    print(f"  (2) suelo exacto de la cota por bisección entera: floor = {res['suelo']};  "
          f"k = {k} {'>' if res['por_suelo'] else '<='} {res['suelo']}")
    veredicto_iv = {True: "todo el intervalo < k", False: "todo el intervalo >= k", None: "no concluyente"}
    print(f"  (3) intervalos mpmath (60 dígitos, redondeo dirigido): cota ∈ {res['intervalo']}")
    print(f"      -> {veredicto_iv[res['por_intervalos']]}")
    print(f"  (4) SymPy: {k} > ({p}/{q})**({a}/{b})  ->  {res['por_sympy']}")
    viola = res["exacta"]
    exigir(res["por_suelo"] == viola, "la comparación exacta y la del suelo discrepan")
    exigir(res["por_intervalos"] in (viola, None), "la aritmética de intervalos contradice a la comparación exacta")
    exigir(res["por_sympy"] in (viola, None), "SymPy contradice a la comparación exacta")
    exigir(viola, f"k(H) = {k} <= V^({a}/{b}) (k^{b} q^{a} = {res['izq']} <= p^{a} = {res['der']}): "
                  "la conclusión de la conjetura se cumple")
    print(f"  OK  k(H) = {k} > V({x}, {r - 1})^({a}/{b}): la conclusión de la conjetura FALLA para este H")

    informativo(comprobar_descripcion, datos, n, r, ell, E)
    informativo(alcance_y_sensibilidad, n, r, ell, E, k, V)
    informativo(valores_guardados, datos, k, omega, V, a, b)

    seccion("Resumen")
    print(f"  H es una {r}-gráfica sobre [{n}] con {len(E)} aristas y clique máximo {omega} <= ell = {ell}"
          f" (no tiene cliques de tamaño {ell + 1}).")
    print(f"  k(H) = {k} > V({x}, {r - 1})^({a}/{b}) = ({V})^({a}/{b}) ≈ {sp.N(sp.Rational(p, q) ** sp.Rational(a, b), 12)},")
    print(f"  decidido con enteros exactos: {k}^{b} * {q}^{a} = {res['izq']} > {p}^{a} = {res['der']}.")


if __name__ == "__main__":
    try:
        main()
    except Rechazo as motivo:
        print()
        print("VEREDICTO: RECHAZADO " + " ".join(str(motivo).split()))
        sys.exit(1)
    except Exception as error:
        traceback.print_exc(file=sys.stdout)
        print()
        print("VEREDICTO: RECHAZADO error inesperado del verificador: "
              + " ".join(f"{type(error).__name__}: {error}".split()))
        sys.exit(1)
    print()
    print("VEREDICTO: CONFIRMADO")
    sys.exit(0)
