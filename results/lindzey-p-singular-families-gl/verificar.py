"""
verificar.py -- arbitro independiente del supuesto contraejemplo de contraejemplo.json

CONJETURA (Lindzey, arXiv:2601.12613; reformulacion recibida con el encargo)
    Sea p primo, q = p^a (a >= 1), n >= 2 y G = GL_n(F_q).  Un elemento g de G es
    p-singular si p divide a su orden (equivalentemente, g no es semisimple) y p-regular
    en caso contrario.  Una familia F de G es p-singular si s t^-1 es p-singular para
    todo par de elementos distintos s, t de F; es decir, F es un conjunto independiente
    del grafo de Cayley Gamma_{p'}(G) = Cay(G, {g != 1 : g p-regular}).
    Conjetura:  (VALOR)    el tamano maximo de una familia p-singular es q^C(n,2) = |Sylow_p|;
                (UNICIDAD) las familias p-singulares de tamano maximo son EXACTAMENTE los
                           trasladados dobles g P h de los p-subgrupos de Sylow P.
    (En contraejemplo.json la parte de unicidad se llama "lectura A" y la del valor "lectura B".)

AFIRMACION ARBITRADA
    El objeto de contraejemplo.json (G = GL_2(F_3) y las familias F1, F2) viola (UNICIDAD):
    cada familia es p-singular, de tamano maximo, y no es de la forma g P h.

QUE SE HACE AQUI
    Del JSON solo se usa la DESCRIPCION DEL OBJETO (n, q, p y las matrices).  Todo lo
    demas se recalcula desde cero.  Toda la aritmetica es entera y exacta (enteros
    modulo q, tablas de grupo, conjuntos; el unico rango se calcula con fracciones
    exactas).  Ninguna decision depende de numeros en coma flotante.

      1. Hipotesis: p primo, q = p^a, n >= 2 (y q primo, unico caso implementado).
      2. G se enumera matriz a matriz (det != 0 cotejado con biyectividad), se construye
         su tabla y se clasifican los elementos p-singulares con 5 criterios distintos.
      3. El tamano maximo de una familia p-singular se calcula de 6 maneras:
         enumeracion exhaustiva propia, networkx, certificado de cota superior
         (particion de G en cliques de Gamma_{p'}), CP-SAT (ortools), SAT (pysat) y
         fuerza bruta sobre subconjuntos sin usar la tabla del grupo.
      4. Subgrupos de Sylow y trasladados dobles g P h, enumerados de varias maneras.
      5. Cada familia del JSON: pertenencia a G, p-singularidad (calculo matricial directo
         y por tabla), tamano maximo, y que NO es trasladado doble (4 argumentos).
      6. Recuento global de familias maximas frente a trasladados dobles.
      7. Robustez frente a otras lecturas del enunciado (convenio s^-1 t, transpuestas,
         maximal por inclusion, cociente PGL, lectura "p-elemento"; y, a titulo
         informativo, PGL_2(F_r) para r = 2, 3, 5, 7 y la lectura estricta en GL_2(F_5)).
      8. Coherencia con la cota de Haemers/Steinberg q^(n^2-n) del articulo.
      9. Construccion por escalares en este grupo.
     10. Controles positivos del propio verificador (GL_2(F_2), GL_3(F_2)).
     11. Cotejo con los numeros almacenados en el JSON (que no se han usado).

La ultima linea impresa es `VEREDICTO: CONFIRMADO` o `VEREDICTO: RECHAZADO <motivo>`.
Codigo de salida 0 solo si se confirma.
"""

import itertools
import json
import re
import sys
import time
import traceback
from fractions import Fraction
from math import comb, prod
from pathlib import Path

import networkx as nx
from ortools.sat.python import cp_model
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

RUTA_JSON = Path(__file__).resolve().parent / "contraejemplo.json"

CONVENIO_ENUNCIADO = "s*t^-1"
CONVENIO_ALTERNATIVO = "s^-1*t"
LIMITE_ORDEN = 2500   # mayor |G| que este verificador exhaustivo acepta tratar

FALLOS = []   # comprobaciones decisivas fallidas  -> RECHAZADO
AVISOS = []   # discrepancias no decisivas         -> se informan, no cambian el veredicto


class Rechazo(Exception):
    """Fallo de una comprobacion imprescindible para poder continuar."""


def titulo(texto):
    print()
    print("=" * 78)
    print(texto)
    print("=" * 78)


def comprobar(cond, texto):
    """Comprobacion DECISIVA."""
    print("  [%s] %s" % ("OK   " if cond else "FALLO", texto))
    if not cond:
        FALLOS.append(texto)
    return bool(cond)


def exigir(cond, texto):
    """Comprobacion decisiva sin la cual no tiene sentido seguir."""
    if not comprobar(cond, texto):
        raise Rechazo(texto)


def avisar(cond, texto):
    """Comprobacion NO decisiva (cotejos, lecturas alternativas, datos laterales)."""
    print("  [%s] %s" % ("ok   " if cond else "AVISO", texto))
    if not cond:
        AVISOS.append(texto)
    return bool(cond)


# --------------------------------------------------------------------------------------
# Aritmetica elemental
# --------------------------------------------------------------------------------------

def es_primo(m):
    if type(m) is not int or m < 2:
        return False
    d = 2
    while d * d <= m:
        if m % d == 0:
            return False
        d += 1
    return True


def exponente(q, p):
    """Devuelve a >= 1 con q == p**a, o None."""
    a, x = 0, 1
    while x < q:
        x *= p
        a += 1
    return a if (x == q and a >= 1) else None


def parte_p(m, p):
    """Mayor potencia de p que divide a m."""
    r = 1
    while m % p == 0:
        m //= p
        r *= p
    return r


def es_potencia_de(m, p):
    """True si m = p^k con k >= 0."""
    return m == parte_p(m, p)


# --------------------------------------------------------------------------------------
# Matrices n x n sobre Z/qZ (q primo), como tuplas de filas
# --------------------------------------------------------------------------------------

def mat_id(n):
    return tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))


def mat_mul(A, B, q):
    n = len(A)
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(n)) % q for j in range(n))
        for i in range(n)
    )


def mat_pow(A, k, q):
    R = mat_id(len(A))
    B = A
    while k > 0:
        if k & 1:
            R = mat_mul(R, B, q)
        B = mat_mul(B, B, q)
        k >>= 1
    return R


def mat_resta_id(A, q):
    n = len(A)
    return tuple(tuple((A[i][j] - (1 if i == j else 0)) % q for j in range(n)) for i in range(n))


def mat_transpuesta(A):
    n = len(A)
    return tuple(tuple(A[j][i] for j in range(n)) for i in range(n))


def det_leibniz(A, q):
    """Determinante por la formula de Leibniz (exacto; n pequeno)."""
    n = len(A)
    total = 0
    for perm in itertools.permutations(range(n)):
        signo = 1
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    signo = -signo
        termino = signo
        for i in range(n):
            termino *= A[i][perm[i]]
        total += termino
    return total % q


def aplica(A, v, q):
    n = len(A)
    return tuple(sum(A[i][k] * v[k] for k in range(n)) % q for i in range(n))


def orden_matricial(A, q):
    """Orden multiplicativo de A calculado multiplicando matrices (sin tabla)."""
    n = len(A)
    ident = mat_id(n)
    cota = q ** (n * n)
    k, X = 1, A
    while X != ident:
        X = mat_mul(X, A, q)
        k += 1
        if k > cota:
            raise Rechazo("matriz sin orden finito (no invertible): %r" % (A,))
    return k


def mat_inv_gauss(A, q):
    """Inversa por Gauss-Jordan modulo q primo (camino independiente de la tabla del grupo)."""
    n = len(A)
    M = [list(A[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] % q != 0), None)
        if piv is None:
            raise Rechazo("matriz no invertible: %r" % (A,))
        M[c], M[piv] = M[piv], M[c]
        inv = pow(M[c][c], q - 2, q)  # q primo (Fermat)
        M[c] = [(x * inv) % q for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] % q != 0:
                f = M[r][c]
                M[r] = [(x - f * y) % q for x, y in zip(M[r], M[c])]
    return tuple(tuple(M[i][n:]) for i in range(n))


def mat_txt(A):
    return "[" + ",".join("[" + ",".join(str(x) for x in fila) + "]" for fila in A) + "]"


def normaliza(v, q):
    """Representante del punto proyectivo [v]: primera coordenada no nula igual a 1."""
    for x in v:
        if x % q != 0:
            inv = pow(x, q - 2, q)  # q primo (Fermat)
            return tuple((inv * y) % q for y in v)
    return None


def puntos_proyectivos(n, q):
    return sorted({normaliza(v, q) for v in itertools.product(range(q), repeat=n) if any(v)})


def puntos_fijos(A, q, puntos):
    return sum(1 for v in puntos if normaliza(aplica(A, v, q), q) == v)


def construye_GL(n, q):
    """Enumera GL_n(Z/qZ) y devuelve (elementos, indice, tabla de multiplicar)."""
    vectores = list(itertools.product(range(q), repeat=n))
    elems = []
    for entradas in itertools.product(range(q), repeat=n * n):
        A = tuple(tuple(entradas[i * n:(i + 1) * n]) for i in range(n))
        d = det_leibniz(A, q)
        biyectiva = len({aplica(A, v, q) for v in vectores}) == len(vectores)
        if (d != 0) != biyectiva:
            raise AssertionError("det != 0 y biyectividad discrepan en %r" % (A,))
        if d != 0:
            elems.append(A)
    indice = {A: i for i, A in enumerate(elems)}
    # KeyError aqui significaria que el conjunto no es cerrado bajo el producto
    mul = [[indice[mat_mul(A, B, q)] for B in elems] for A in elems]
    return elems, indice, mul


# --------------------------------------------------------------------------------------
# Grupos finitos dados por su tabla
# --------------------------------------------------------------------------------------

class Grupo:
    """Grupo finito dado por su tabla de multiplicar sobre los indices 0..N-1."""

    def __init__(self, mul, nombre):
        self.mul = mul
        self.N = N = len(mul)
        self.nombre = nombre
        neutros = [e for e in range(N)
                   if all(mul[e][x] == x and mul[x][e] == x for x in range(N))]
        if len(neutros) != 1:
            raise AssertionError("la tabla no tiene un unico neutro")
        self.e = neutros[0]
        todos = list(range(N))
        for a in range(N):
            if sorted(mul[a]) != todos or sorted(mul[b][a] for b in range(N)) != todos:
                raise AssertionError("la tabla no es un cuadrado latino")
        self.inv = [None] * N
        for a in range(N):
            b = mul[a].index(self.e)
            if mul[b][a] != self.e:
                raise AssertionError("inverso por un solo lado")
            self.inv[a] = b
        self.asociatividad_completa = N <= 64
        if self.asociatividad_completa:
            for a in range(N):
                fila_a = mul[a]
                for b in range(N):
                    ab = fila_a[b]
                    for c in range(N):
                        if mul[ab][c] != fila_a[mul[b][c]]:
                            raise AssertionError("la tabla no es asociativa")
        self.orden = [self._orden(a) for a in range(N)]

    def _orden(self, a):
        k, x = 1, a
        while x != self.e:
            x = self.mul[x][a]
            k += 1
            if k > self.N:
                raise AssertionError("orden mayor que |G|")
        return k

    def potencia(self, a, k):
        r, b = self.e, a
        while k > 0:
            if k & 1:
                r = self.mul[r][b]
            b = self.mul[b][b]
            k >>= 1
        return r

    def es_subgrupo(self, S):
        return self.e in S and all(self.mul[a][b] in S for a in S for b in S)

    def subgrupo_generado(self, gens, limite=None):
        S = {self.e}
        pila = [self.e]
        while pila:
            x = pila.pop()
            for g in gens:
                y = self.mul[x][g]
                if y not in S:
                    S.add(y)
                    if limite is not None and len(S) > limite:
                        return None
                    pila.append(y)
        return frozenset(S)


def construye_PGL(n, q):
    """PGL_n(F_q), q primo, con un representante normalizado por clase (primera entrada no
    nula igual a 1).  Construccion directa, independiente de cociente_por_centro."""
    def norm(A):
        for fila in A:
            for x in fila:
                if x % q != 0:
                    inv = pow(x, q - 2, q)
                    return tuple(tuple((inv * y) % q for y in f) for f in A)
        return None

    elems = []
    for entradas in itertools.product(range(q), repeat=n * n):
        A = tuple(tuple(entradas[i * n:(i + 1) * n]) for i in range(n))
        if det_leibniz(A, q) != 0 and norm(A) == A:
            elems.append(A)
    indice = {A: i for i, A in enumerate(elems)}
    mul = [[indice[norm(mat_mul(A, B, q))] for B in elems] for A in elems]
    return Grupo(mul, "PGL_%d(F_%d)" % (n, q))


def cociente_por_centro(G):
    """Devuelve (G/Z(G) como Grupo, aplicacion elemento -> clase, centro Z)."""
    N = G.N
    Z = [z for z in range(N) if all(G.mul[z][x] == G.mul[x][z] for x in range(N))]
    clase_de = {}
    clases = []
    for x in range(N):
        if x in clase_de:
            continue
        c = frozenset(G.mul[z][x] for z in Z)
        for y in c:
            clase_de[y] = len(clases)
        clases.append(c)
    M = len(clases)
    if M * len(Z) != N:
        raise AssertionError("las clases modulo el centro no tienen todas tamano |Z|")
    reps = [min(c) for c in clases]
    mulq = [[clase_de[G.mul[reps[a]][reps[b]]] for b in range(M)] for a in range(M)]
    for a in range(M):
        for b in range(M):
            if any(clase_de[G.mul[x][y]] != mulq[a][b] for x in clases[a] for y in clases[b]):
                raise AssertionError("producto mal definido en el cociente")
    return Grupo(mulq, G.nombre + "/Z"), clase_de, Z


# --------------------------------------------------------------------------------------
# El grafo Sigma (s ~ t <=> el "cociente" de s y t cumple el criterio) y sus cliques.
# Familia p-singular = clique de Sigma = conjunto independiente de Gamma_{p'}.
# --------------------------------------------------------------------------------------

def grafo_sigma(G, p, convenio=CONVENIO_ENUNCIADO, criterio="p-singular"):
    """Mascaras de bits adj[i]; el bit j vale 1 <=> i != j y el cociente cumple el criterio.
    convenio "s*t^-1": cociente = s t^-1 (el del enunciado);  "s^-1*t": cociente = s^-1 t.
    criterio "p-singular": p divide al orden;  "p-elemento": orden p^k con k >= 1."""
    N, mul, inv, orden = G.N, G.mul, G.inv, G.orden
    if criterio == "p-singular":
        cumple = [o % p == 0 for o in orden]
    elif criterio == "p-elemento":
        cumple = [o > 1 and es_potencia_de(o, p) for o in orden]
    else:
        raise ValueError(criterio)
    adj = [0] * N
    for i in range(N):
        m = 0
        for j in range(N):
            if i == j:
                continue
            c = mul[i][inv[j]] if convenio == CONVENIO_ENUNCIADO else mul[inv[i]][j]
            if cumple[c]:
                m |= 1 << j
        adj[i] = m
    for i in range(N):
        for j in range(i):
            if ((adj[i] >> j) & 1) != ((adj[j] >> i) & 1):
                raise AssertionError("el grafo Sigma no es simetrico")
    return adj


def es_clique(adj, S):
    S = list(S)
    return all((adj[a] >> b) & 1 for a in S for b in S if a != b)


def todas_las_cliques(adj, N):
    """Enumeracion exhaustiva de TODAS las cliques del grafo (cada una exactamente una vez,
    construidas en orden decreciente de vertice).  Devuelve (numero de cliques por tamano,
    tamano maximo, lista de las cliques de tamano maximo)."""
    conteo = [0] * (N + 1)
    estado = {"mejor": 0, "mejores": []}
    clique = []

    def rec(cand):
        k = len(clique)
        conteo[k] += 1
        if k > estado["mejor"]:
            estado["mejor"] = k
            estado["mejores"] = [frozenset(clique)]
        elif k == estado["mejor"]:
            estado["mejores"].append(frozenset(clique))
        while cand:
            v = cand.bit_length() - 1
            cand ^= 1 << v
            clique.append(v)
            rec(cand & adj[v])
            clique.pop()

    rec((1 << N) - 1)
    return conteo, estado["mejor"], estado["mejores"]


def cliques_maximales_networkx(adj, N):
    H = nx.Graph()
    H.add_nodes_from(range(N))
    for i in range(N):
        for j in range(i):
            if (adj[i] >> j) & 1:
                H.add_edge(i, j)
    return [frozenset(c) for c in nx.find_cliques(H)]


def clique_maxima_cpsat(adj, N):
    """Clique maxima de Sigma con CP-SAT (optimo demostrado por el resolvedor)."""
    modelo = cp_model.CpModel()
    x = [modelo.NewBoolVar("x%d" % i) for i in range(N)]
    for i in range(N):
        for j in range(i):
            if not (adj[i] >> j) & 1:
                modelo.AddBoolOr([x[i].Not(), x[j].Not()])
    modelo.Maximize(sum(x))
    resolvedor = cp_model.CpSolver()
    try:
        resolvedor.parameters.num_search_workers = 1
        resolvedor.parameters.random_seed = 0
    except AttributeError:
        pass
    estado = resolvedor.Solve(modelo)
    if estado != cp_model.OPTIMAL:
        raise AssertionError("CP-SAT no devolvio OPTIMAL")
    sol = [i for i in range(N) if resolvedor.Value(x[i]) == 1]
    return len(sol), sol


def sat_existe_clique(adj, N, k, nombre_resolvedor):
    """Decide con un resolvedor SAT si Sigma tiene una clique de tamano >= k."""
    if k > N:
        return False, None
    clausulas = []
    for i in range(N):
        for j in range(i):
            if not (adj[i] >> j) & 1:
                clausulas.append([-(i + 1), -(j + 1)])
    card = CardEnc.atleast(lits=list(range(1, N + 1)), bound=k, top_id=N,
                           encoding=EncType.seqcounter)
    with Solver(name=nombre_resolvedor, bootstrap_with=clausulas + card.clauses) as s:
        sat = s.solve()
        modelo = s.get_model() if sat else None
    if not sat:
        return False, None
    sol = [i for i in range(N) if modelo[i] > 0]
    return True, sol


def busca_subgrupo_p_regular(G, p, tam):
    """Busca un subgrupo de orden `tam` generado por dos elementos p-regulares y formado
    solo por elementos p-regulares (un p-complemento).  Es solo una BUSQUEDA: lo que se
    use como certificado se verifica aparte."""
    regulares = [a for a in range(G.N) if G.orden[a] % p != 0]
    vistos = set()
    for a in regulares:
        for b in regulares:
            Q = G.subgrupo_generado([a, b], limite=tam)
            if Q is None or Q in vistos:
                continue
            vistos.add(Q)
            if len(Q) == tam and all(G.orden[x] % p != 0 for x in Q):
                return Q, (a, b)
    return None, None


def verifica_cubierta(G, adj, Q, convenio):
    """Verifica el certificado de cota superior: las clases laterales de Q (a derecha Qg
    para el convenio s t^-1; a izquierda gQ para s^-1 t) parten G y dentro de cada clase
    NO hay ninguna arista de Sigma.  Entonces toda clique de Sigma (familia p-singular)
    tiene a lo sumo un elemento por clase.  Devuelve (valido, numero de clases)."""
    N = G.N
    if convenio == CONVENIO_ENUNCIADO:
        clases = {frozenset(G.mul[x][g] for x in Q) for g in range(N)}
    else:
        clases = {frozenset(G.mul[g][x] for x in Q) for g in range(N)}
    union = set()
    for c in clases:
        union |= c
    particion = sum(len(c) for c in clases) == N and union == set(range(N))
    sin_aristas = all(not (adj[a] >> b) & 1 for c in clases for a in c for b in c if a != b)
    return particion and sin_aristas, len(clases)


# --------------------------------------------------------------------------------------
# Sylow, trasladados dobles, clases laterales
# --------------------------------------------------------------------------------------

def trasladados_dobles(G, P):
    """Todos los conjuntos g P h con g, h en G (fuerza bruta sobre los N^2 pares)."""
    N, mul = G.N, G.mul
    res = set()
    for g in range(N):
        gP = [mul[g][s] for s in P]
        for h in range(N):
            res.add(frozenset(mul[x][h] for x in gP))
    return res


def conjugados(G, P):
    return {frozenset(G.mul[G.mul[g][s]][G.inv[g]] for s in P) for g in range(G.N)}


def testigo_no_clase_lateral(G, F):
    """Un subconjunto finito no vacio F de un grupo es clase lateral de un subgrupo (y por
    tanto un trasladado doble g H h = (g H g^-1) g h) si y solo si a b^-1 c esta en F para
    todo a, b, c de F.  [=>: (h1 k)(h2 k)^-1 (h3 k) = h1 h2^-1 h3 k.  <=: fijado f en F,
    H = F f^-1 contiene a 1 y es cerrado por producto, luego es subgrupo y F = H f.]
    Devuelve None si F es clase lateral, o una terna testigo (a, b, c) en caso contrario."""
    for a in F:
        for b in F:
            ab = G.mul[a][G.inv[b]]
            for c in F:
                if G.mul[ab][c] not in F:
                    return (a, b, c)
    return None


def rango_exacto(filas):
    """Rango sobre Q por eliminacion gaussiana con fracciones exactas."""
    M = [[Fraction(x) for x in fila] for fila in filas]
    r = 0
    for c in range(len(M[0])):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        for i in range(r + 1, len(M)):
            if M[i][c] != 0:
                f = M[i][c] / pv
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r


def unitriangulares(n, q, indice):
    """Indices de las matrices triangulares superiores con unos en la diagonal."""
    pos = [(i, j) for i in range(n) for j in range(i + 1, n)]
    res = []
    for vals in itertools.product(range(q), repeat=len(pos)):
        A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for (i, j), v in zip(pos, vals):
            A[i][j] = v
        res.append(indice[tuple(tuple(f) for f in A)])
    return frozenset(res)


# --------------------------------------------------------------------------------------
# Control positivo: el mismo procedimiento sobre grupos donde la conjetura deberia cumplirse
# --------------------------------------------------------------------------------------

def control(n, q):
    p = next(d for d in range(2, q + 1) if q % d == 0)
    elems, indice, mul = construye_GL(n, q)
    G = Grupo(mul, "GL_%d(F_%d)" % (n, q))
    adj = grafo_sigma(G, p)
    conteo, alpha, maximas = todas_las_cliques(adj, G.N)
    maximas = set(maximas)
    maximales_nx = cliques_maximales_networkx(adj, G.N)
    alpha_nx = max(len(c) for c in maximales_nx)
    maximas_nx = {c for c in maximales_nx if len(c) == alpha_nx}
    P = unitriangulares(n, q, indice)
    D = trasladados_dobles(G, P)
    return {
        "N": G.N, "p": p, "alpha": alpha, "alpha_nx": alpha_nx,
        "coinciden_metodos": maximas == maximas_nx,
        "ordP": len(P), "P_subgrupo": G.es_subgrupo(P),
        "num_maximas": len(maximas), "num_dobles": len(D),
        "con_neutro": sum(1 for c in maximas if G.e in c),
        "caracterizacion": maximas == D,
    }


# --------------------------------------------------------------------------------------
# Programa principal
# --------------------------------------------------------------------------------------

def lee_matriz(M, n, q):
    if type(M) is not list or len(M) != n:
        raise Rechazo("matriz con numero de filas distinto de n: %r" % (M,))
    filas = []
    for fila in M:
        if type(fila) is not list or len(fila) != n:
            raise Rechazo("fila de longitud distinta de n: %r" % (M,))
        for x in fila:
            if type(x) is not int or not 0 <= x < q:
                raise Rechazo("entrada que no es un entero de {0..q-1}: %r" % (M,))
        filas.append(tuple(fila))
    return tuple(filas)


def main():
    t0 = time.time()
    FALLOS.clear()
    AVISOS.clear()
    with open(RUTA_JSON, encoding="utf-8") as fh:
        datos = json.load(fh)

    # ---------------------------------------------------------------------------- 0
    titulo("0. OBJETO LEIDO DE contraejemplo.json (solo se usa la descripcion del objeto)")
    n, q, p = datos.get("n"), datos.get("q"), datos.get("p")
    print("  grupo declarado: %r ;  n = %r, q = %r, p = %r" % (datos.get("grupo"), n, q, p))
    crudas = {k: v for k, v in sorted(datos.items())
              if k.startswith("familia_") and isinstance(v, list)}
    for k, v in crudas.items():
        print("  %s = %s" % (k, json.dumps(v)))
    exigir(len(crudas) >= 1, "el JSON contiene al menos una familia (encontradas: %d)" % len(crudas))

    # ---------------------------------------------------------------------------- 1
    titulo("1. HIPOTESIS DE LA CONJETURA SOBRE (n, q, p)")
    exigir(type(n) is int and type(q) is int and type(p) is int, "n, q, p son enteros")
    exigir(es_primo(p), "p = %d es primo" % p)
    a = exponente(q, p)
    exigir(a is not None, "q = %d es potencia de p = %d con exponente a >= 1" % (q, p))
    print("         (q = p^a con a = %d)" % a)
    exigir(n >= 2, "n = %d >= 2" % n)
    exigir(es_primo(q), "q es primo, luego F_q = Z/qZ y la aritmetica modulo q es la del cuerpo "
                        "(unico caso implementado en este verificador)")
    avisar(datos.get("grupo") == "GL_%d(F_%d)" % (n, q),
           "el rotulo 'grupo' del JSON coincide con GL_%d(F_%d)" % (n, q))
    # Formato de las familias (antes de construir nada): matrices n x n con entradas en {0..q-1}
    try:
        matrices = {clave: [lee_matriz(M, n, q) for M in cruda] for clave, cruda in crudas.items()}
        formato = ""
    except Rechazo as exc:
        matrices, formato = None, " -- %s" % exc
    exigir(matrices is not None,
           "todas las matrices de las familias son %dx%d con entradas enteras en {0..%d}%s" % (n, n, q - 1, formato))
    orden_G = prod(q ** n - q ** i for i in range(n))
    exigir(orden_G <= LIMITE_ORDEN,
           "|GL_%d(F_%d)| = %d <= %d: el grupo cabe en este verificador exhaustivo" % (n, q, orden_G, LIMITE_ORDEN))

    # ---------------------------------------------------------------------------- 2
    titulo("2. EL GRUPO G = GL_n(F_q) DESDE CERO Y SUS ELEMENTOS p-SINGULARES")
    elems, indice, mul = construye_GL(n, q)
    G = Grupo(mul, "GL_%d(F_%d)" % (n, q))
    N, e = G.N, G.e
    ident = mat_id(n)
    comprobar(N == orden_G,
              "|G| = %d matrices invertibles (det != 0 <=> biyectiva en F_q^n) = prod(q^n - q^i) = %d"
              % (N, orden_G))
    comprobar(elems[e] == ident, "el neutro de la tabla es la matriz identidad")
    print("         tabla %dx%d: neutro unico, cuadrado latino, inversos bilaterales%s"
          % (N, N, ", asociatividad comprobada en las N^3 ternas" if G.asociatividad_completa else ""))
    comprobar(all(G.orden[i] == orden_matricial(elems[i], q) for i in range(N)),
              "ordenes por tabla = ordenes por potencias de matrices, para los %d elementos" % N)
    comprobar(all(N % o == 0 for o in G.orden), "todo orden divide a |G| (Lagrange)")
    dist = {}
    for o in G.orden:
        dist[o] = dist.get(o, 0) + 1
    print("  distribucion de ordenes {orden: cuantos}: %s" % dict(sorted(dist.items())))

    sing = [G.orden[i] % p == 0 for i in range(N)]
    num_sing = sum(sing)
    print("  elementos p-singulares (p | orden): %d ;  p-regulares: %d" % (num_sing, N - num_sing))

    # (a) semisimple <=> A^(q^L) = A, con L = mcm(1..n)
    L = 1
    for d in range(1, n + 1):
        L = L * d // next(g for g in range(min(L, d), 0, -1) if L % g == 0 and d % g == 0)
    semis = [mat_pow(A, q ** L, q) == A for A in elems]
    comprobar(all(sing[i] == (not semis[i]) for i in range(N)),
              "criterio (a): p-singular <=> no semisimple, es decir A^(q^%d) != A" % L)
    # (b) p-regular <=> g^(|G|_{p'}) = 1
    ordP_aritm = parte_p(N, p)
    m_reg = N // ordP_aritm
    comprobar(all(sing[i] == (G.potencia(i, m_reg) != e) for i in range(N)),
              "criterio (b): p-singular <=> g^m != 1 con m = |G|_{p'} = %d" % m_reg)
    # (c) descomposicion de Jordan g = g_s g_u
    ok_jordan = True
    for i in range(N):
        o = G.orden[i]
        pk = parte_p(o, p)
        m = o // pk
        c = next(c for c in range(o + 1) if c % m == 0 and c % pk == 1 % pk)
        d = next(d for d in range(o + 1) if d % pk == 0 and d % m == 1 % m)
        gu, gs = G.potencia(i, c), G.potencia(i, d)
        nilp = mat_pow(mat_resta_id(elems[gu], q), n, q)
        ok_jordan &= all(x == 0 for fila in nilp for x in fila)          # g_u unipotente
        ok_jordan &= semis[gs] and G.orden[gs] % p != 0                   # g_s semisimple
        ok_jordan &= G.mul[gs][gu] == i and G.mul[gu][gs] == i            # g = g_s g_u = g_u g_s
        ok_jordan &= sing[i] == (gu != e)
    comprobar(ok_jordan, "criterio (c): Jordan g = g_s g_u (g_u unipotente, g_s semisimple, "
                         "conmutan) y p-singular <=> g_u != 1")
    unipotentes = sum(1 for o in G.orden if es_potencia_de(o, p))
    comprobar(unipotentes == q ** (n * n - n),
              "numero de elementos de orden potencia de p = %d = q^(n^2-n) (teorema de Steinberg)"
              % unipotentes)
    puntos = puntos_proyectivos(n, q)
    fijos = None
    if n == 2:
        # (d) y (e) son especificos de n = 2
        fijos = [puntos_fijos(A, q, puntos) for A in elems]
        comprobar(all(sing[i] == (fijos[i] == 1) for i in range(N)),
                  "criterio (d), n=2: p-singular <=> exactamente 1 punto fijo en la recta proyectiva "
                  "P^1(F_q) (%d puntos)" % len(puntos))
        ok_disc = True
        for i, A in enumerate(elems):
            tr = (A[0][0] + A[1][1]) % q
            dt = det_leibniz(A, q)
            escalar = A[0][1] == 0 and A[1][0] == 0 and A[0][0] == A[1][1]
            ok_disc &= sing[i] == ((not escalar) and (tr * tr - 4 * dt) % q == 0)
        comprobar(ok_disc, "criterio (e), n=2: p-singular <=> no escalar y tr^2 - 4 det = 0 en F_q")
        comprobar(num_sing == (q - 1) * (q * q - 1),
                  "numero de p-singulares = (q-1)(q^2-1) = %d (escalar por unipotente no trivial)"
                  % ((q - 1) * (q * q - 1)))

    # ---------------------------------------------------------------------------- 3
    titulo("3. TAMANO MAXIMO DE UNA FAMILIA p-SINGULAR EN G  (= alpha de Gamma_{p'}(G))")
    adj = grafo_sigma(G, p, CONVENIO_ENUNCIADO, "p-singular")
    grados = {bin(m).count("1") for m in adj}
    aristas = sum(bin(m).count("1") for m in adj) // 2
    print("  Grafo Sigma: s ~ t <=> s != t y ord(s t^-1) divisible por p.  %d vertices, grados %s, "
          "%d aristas." % (N, sorted(grados), aristas))
    print("  Familia p-singular = clique de Sigma = conjunto independiente de Gamma_{p'}.")
    comprobar(grados == {num_sing}, "Sigma es regular de grado %d = numero de elementos p-singulares"
              % num_sing)
    # Gamma_{p'}: s ~ t <=> s t^-1 es p-regular y distinto de 1.  Debe ser el complementario de Sigma.
    ok_compl = True
    for i in range(N):
        for j in range(N):
            cociente = G.mul[i][G.inv[j]]
            en_gamma = (cociente != e) and (G.orden[cociente] % p != 0)
            en_sigma = bool((adj[i] >> j) & 1)
            ok_compl &= (i == j and not en_gamma and not en_sigma) or (i != j and en_gamma != en_sigma)
    comprobar(ok_compl, "Sigma es exactamente el complementario de Gamma_{p'}(G) = Cay(G, p-regulares != 1)")

    # Metodo 1: enumeracion exhaustiva propia
    conteo, alpha, maximas = todas_las_cliques(adj, N)
    maximas = set(maximas)
    print("  Metodo 1 (enumeracion exhaustiva propia de TODAS las familias p-singulares):")
    print("           numero de familias por tamano: %s"
          % {k: conteo[k] for k in range(1, N + 1) if conteo[k]})
    print("           tamano maximo = %d ; familias de tamano maximo = %d" % (alpha, len(maximas)))
    comprobar(conteo[alpha] == len(maximas) and all(conteo[k] == 0 for k in range(alpha + 1, N + 1)),
              "metodo 1: no existe ninguna familia p-singular de tamano %d o mayor" % (alpha + 1))
    comprobar(all(len(c) == alpha and es_clique(adj, c) for c in maximas),
              "metodo 1: las %d familias maximas listadas son realmente p-singulares de tamano %d"
              % (len(maximas), alpha))

    # Metodo 2: networkx
    maximales_nx = cliques_maximales_networkx(adj, N)
    alpha_nx = max(len(c) for c in maximales_nx)
    maximas_nx = {c for c in maximales_nx if len(c) == alpha_nx}
    comprobar(alpha_nx == alpha and maximas_nx == maximas,
              "metodo 2 (networkx.find_cliques): maximo = %d y el MISMO conjunto de %d familias maximas"
              % (alpha_nx, len(maximas_nx)))

    # Metodo 3: certificado de cota superior (particion de G en cliques de Gamma_{p'})
    cota_cert = None
    if N % alpha == 0:
        Q, gens = busca_subgrupo_p_regular(G, p, N // alpha)
        if Q is not None:
            valido, num_clases = verifica_cubierta(G, adj, Q, CONVENIO_ENUNCIADO)
            if valido:
                cota_cert = num_clases
            print("  Metodo 3: subgrupo Q = <%s, %s> de orden %d, todo el p-regular (es subgrupo: %s)."
                  % (mat_txt(elems[gens[0]]), mat_txt(elems[gens[1]]), len(Q), G.es_subgrupo(Q)))
            print("           Sus %d clases laterales Qg parten G y dentro de cada una todos los "
                  "cocientes s t^-1 son p-regulares," % num_clases)
            print("           luego una familia p-singular tiene a lo sumo un elemento en cada clase.")
    comprobar(cota_cert == alpha,
              "metodo 3 (certificado verificado par a par): tamano maximo <= %s ; y hay familias de "
              "tamano %d" % (cota_cert, alpha))

    # Metodo 4: CP-SAT
    alpha_cp, sol_cp = clique_maxima_cpsat(adj, N)
    comprobar(alpha_cp == alpha and es_clique(adj, sol_cp) and frozenset(sol_cp) in maximas,
              "metodo 4 (ortools CP-SAT, estado OPTIMAL): maximo = %d y su solucion es una familia valida"
              % alpha_cp)

    # Metodo 5: SAT
    ok_sat = True
    for nombre in ("g3", "m22"):
        sat_a, sol_a = sat_existe_clique(adj, N, alpha, nombre)
        sat_b, _ = sat_existe_clique(adj, N, alpha + 1, nombre)
        ok_sat &= sat_a and es_clique(adj, sol_a) and len(sol_a) >= alpha and not sat_b
    comprobar(ok_sat, "metodo 5 (pysat, Glucose3 y Minisat22): 'existe familia de tamano %d' es SAT "
                      "(modelo comprobado) y 'tamano %d' es UNSAT" % (alpha, alpha + 1))

    # Metodo 6: fuerza bruta sobre subconjuntos, sin la tabla del grupo ni el grafo anterior
    # (inversas por Gauss-Jordan, ordenes por potencias de matrices, itertools.combinations)
    inversas = [mat_inv_gauss(A, q) for A in elems]
    par = [[i != j and orden_matricial(mat_mul(elems[i], inversas[j], q), q) % p == 0
            for j in range(N)] for i in range(N)]
    comprobar(all(par[i][j] == bool((adj[i] >> j) & 1) for i in range(N) for j in range(N)),
              "metodo 6: la relacion 'ord(s t^-1) divisible por p' recalculada sin tabla coincide con Sigma")
    if comb(N, alpha + 1) <= 5000000:
        def cuenta_familias(k):
            return sum(1 for S in itertools.combinations(range(N), k)
                       if all(par[x][y] and par[y][x] for x, y in itertools.combinations(S, 2)))
        n_alpha, n_mas = cuenta_familias(alpha), cuenta_familias(alpha + 1)
        comprobar(n_alpha == len(maximas) and n_mas == 0,
                  "metodo 6 (fuerza bruta): de los C(%d,%d) = %d subconjuntos, %d son familias p-singulares; "
                  "de los C(%d,%d) = %d, ninguno (%d)"
                  % (N, alpha, comb(N, alpha), n_alpha, N, alpha + 1, comb(N, alpha + 1), n_mas))
    else:
        comprobar(False, "metodo 6: fuerza bruta inviable para este tamano")

    con_neutro = {c for c in maximas if e in c}
    comprobar(len(maximas) * alpha == N * len(con_neutro),
              "transitividad: #maximas * alpha = |G| * #(maximas que contienen I): %d * %d = %d * %d"
              % (len(maximas), alpha, N, len(con_neutro)))

    # ---------------------------------------------------------------------------- 4
    titulo("4. p-SUBGRUPOS DE SYLOW Y TRASLADADOS DOBLES g P h")
    ordP_formula = q ** comb(n, 2)
    P = unitriangulares(n, q, indice)
    print("  P = unitriangulares superiores = { %s }" % ", ".join(mat_txt(elems[i]) for i in sorted(P)))
    comprobar(G.es_subgrupo(P) and len(P) == ordP_formula == ordP_aritm,
              "P es subgrupo y |P| = %d = q^C(n,2) = %d = parte p de |G| = %d  => P es p-Sylow"
              % (len(P), ordP_formula, ordP_aritm))
    comprobar(alpha == ordP_formula,
              "parte (VALOR) en este grupo: tamano maximo = %d = q^C(n,2) = |Sylow_p| (esa parte NO se refuta)"
              % alpha)

    D = trasladados_dobles(G, P)
    sylows_conj = conjugados(G, P)
    # Subgrupos de orden |P| hallados sin usar el teorema de Sylow: son exactamente las
    # familias maximas que contienen a I y son cerradas por producto.
    sylows_dir = {c for c in con_neutro if G.es_subgrupo(c)}
    comprobar(sylows_dir == sylows_conj,
              "los subgrupos de orden %d hallados directamente (%d) = conjugados de P (%d)"
              % (ordP_formula, len(sylows_dir), len(sylows_conj)))
    cl_der = {frozenset(G.mul[s][k] for s in S) for S in sylows_dir for k in range(N)}
    cl_izq = {frozenset(G.mul[k][s] for s in S) for S in sylows_dir for k in range(N)}
    D_todos = set()
    for S in sylows_dir:
        D_todos |= trasladados_dobles(G, S)
    comprobar(D == cl_der == cl_izq == D_todos,
              "{g P h} = clases a derecha de los Sylow = clases a izquierda = {g P' h : P' Sylow}: "
              "%d conjuntos distintos" % len(D))
    comprobar(len(D) == len(sylows_dir) * (N // ordP_formula),
              "#trasladados dobles = #Sylow * |G|/|P| = %d * %d = %d"
              % (len(sylows_dir), N // ordP_formula, len(sylows_dir) * (N // ordP_formula)))
    D_con_neutro = {c for c in D if e in c}
    comprobar(D_con_neutro == sylows_dir and all(es_potencia_de(G.orden[x], p) for c in D_con_neutro for x in c),
              "los trasladados dobles que contienen a I son los %d subgrupos de Sylow (solo elementos "
              "de orden potencia de p)" % len(D_con_neutro))
    comprobar(D <= maximas,
              "todo trasladado doble es una familia p-singular de tamano maximo (inclusion facil de (UNICIDAD))")

    # ---------------------------------------------------------------------------- 5
    titulo("5. LAS FAMILIAS DEL JSON")
    familias = {}
    for clave, mats in matrices.items():
        print()
        print("  --- %s ---" % clave)
        print("  F = { %s }" % ", ".join(mat_txt(A) for A in mats))
        exigir(all(det_leibniz(A, q) != 0 for A in mats),
               "las %d matrices son %dx%d sobre {0..%d} con det != 0: pertenecen a G" % (len(mats), n, n, q - 1))
        exigir(len(set(mats)) == len(mats), "las matrices son distintas dos a dos")
        idx = [indice[A] for A in mats]
        F = frozenset(idx)
        print("  ordenes de sus elementos: %s" % [orden_matricial(A, q) for A in mats])

        # p-singularidad con calculo matricial directo (sin tabla): t^-1 = t^(ord(t)-1)
        ok_mat = True
        ok_tabla = True
        ok_alt = True
        ordenes = {}
        for i, A in enumerate(mats):
            for j, B in enumerate(mats):
                if i == j:
                    continue
                Binv = mat_pow(B, orden_matricial(B, q) - 1, q)
                if mat_mul(B, Binv, q) != ident or mat_mul(Binv, B, q) != ident:
                    raise AssertionError("inverso matricial incorrecto")
                C = mat_mul(A, Binv, q)
                oC = orden_matricial(C, q)
                ordenes[(i, j)] = oC
                ok_mat &= oC % p == 0
                c = G.mul[idx[i]][G.inv[idx[j]]]
                ok_tabla &= elems[c] == C and G.orden[c] == oC and sing[c] and not semis[c]
                if fijos is not None:
                    ok_tabla &= fijos[c] == 1
                Ainv = mat_pow(A, orden_matricial(A, q) - 1, q)
                ok_alt &= orden_matricial(mat_mul(Ainv, B, q), q) % p == 0
                print("    s = %s  t = %s  s*t^-1 = %s  orden %d  (%d | orden: %s)"
                      % (mat_txt(A), mat_txt(B), mat_txt(C), oC, p, "SI" if oC % p == 0 else "NO"))
        h3 = comprobar(ok_mat, "HIPOTESIS: F es p-singular, s*t^-1 tiene orden divisible por p para todo "
                               "s != t (calculo matricial directo)")
        comprobar(ok_tabla and es_clique(adj, F),
                  "lo mismo por la tabla del grupo y con los demas criterios de p-singularidad; F es clique de Sigma")
        tam = comprobar(len(F) == alpha == ordP_formula,
                        "|F| = %d = tamano maximo = %d = |Sylow_p| = q^C(n,2) = %d: F es extremal"
                        % (len(F), alpha, ordP_formula))
        comprobar(F in maximas, "F figura en la lista exhaustiva de las %d familias maximas" % len(maximas))

        # F no es trasladado doble: cuatro argumentos
        no_en_D = F not in D and F not in D_todos and F not in cl_der and F not in cl_izq
        comprobar(no_en_D, "(i) F no esta entre los %d conjuntos g P h enumerados por fuerza bruta "
                           "(ni entre las clases laterales de ningun Sylow)" % len(D))
        testigo = testigo_no_clase_lateral(G, F)
        if testigo is not None:
            ta, tb, tc = testigo
            fuera = G.mul[G.mul[ta][G.inv[tb]]][tc]
            print("         testigo: a = %s, b = %s, c = %s  =>  a b^-1 c = %s no esta en F"
                  % (mat_txt(elems[ta]), mat_txt(elems[tb]), mat_txt(elems[tc]), mat_txt(elems[fuera])))
        comprobar(testigo is not None,
                  "(ii) F no es cerrada bajo (a,b,c) -> a b^-1 c, luego no es clase lateral de ningun subgrupo")
        ningun_subgrupo = all(
            not G.es_subgrupo(frozenset(G.mul[x][G.inv[f]] for x in F))
            and not G.es_subgrupo(frozenset(G.mul[G.inv[f]][x] for x in F))
            for f in F)
        comprobar(ningun_subgrupo, "(iii) ni F f^-1 ni f^-1 F son subgrupos, para ningun f de F")
        if e in F:
            malos = [x for x in F if not es_potencia_de(G.orden[x], p)]
            comprobar(len(malos) > 0,
                      "(iv) F contiene a I; un g P h que contiene a I es un Sylow (p-grupo), pero F tiene "
                      "un elemento de orden %s" % ([G.orden[x] for x in malos] or "-"))
        no_doble = no_en_D and testigo is not None and ningun_subgrupo
        if h3 and tam and no_doble:
            print("  ==> %s es una familia p-singular de tamano maximo que NO es trasladado doble de un Sylow."
                  % clave)
        familias[clave] = {"mats": mats, "idx": idx, "F": F, "no_doble": no_doble,
                           "ordenes": ordenes, "alt": ok_alt, "valida": h3 and tam and no_doble}

    # ---------------------------------------------------------------------------- 6
    titulo("6. RECUENTO GLOBAL: LA PARTE (UNICIDAD) EN ESTE GRUPO")
    print("  familias p-singulares de tamano maximo (%d): %d ;  de ellas contienen a I: %d"
          % (alpha, len(maximas), len(con_neutro)))
    print("  trasladados dobles de Sylow:               %d ;  de ellos contienen a I: %d"
          % (len(D), len(D_con_neutro)))
    comprobar(maximas != D and len(maximas) > len(D),
              "el conjunto de familias maximas NO coincide con el de trasladados dobles (%d > %d): "
              "(UNICIDAD) es falsa en %s" % (len(maximas), len(D), G.nombre))
    comprobar(all(f["F"] in maximas - D for f in familias.values()),
              "todas las familias del JSON estan en (maximas) \\ (trasladados dobles)")

    # ---------------------------------------------------------------------------- 7
    titulo("7. ROBUSTEZ FRENTE A OTRAS LECTURAS DEL ENUNCIADO (informativo, no decide)")
    # 7a. convenio s^-1 t
    adj2 = grafo_sigma(G, p, CONVENIO_ALTERNATIVO, "p-singular")
    conteo2, alpha2, maximas2 = todas_las_cliques(adj2, N)
    maximas2 = set(maximas2)
    avisar(alpha2 == alpha and all(f["alt"] and es_clique(adj2, f["F"]) and f["F"] in maximas2 - D
                                   for f in familias.values()),
           "7a. convenio s^-1*t: maximo = %d, %d familias maximas; las del JSON siguen siendo "
           "p-singulares, maximas y no trasladados dobles" % (alpha2, len(maximas2)))
    # 7b. matrices leidas por columnas (transpuestas)
    ok_t = True
    for f in familias.values():
        Ft = frozenset(indice[mat_transpuesta(A)] for A in f["mats"])
        ok_t &= es_clique(adj, Ft) and es_clique(adj2, Ft) and Ft in maximas and Ft not in D
    avisar(ok_t, "7b. si las matrices se leyeran por columnas (transpuestas), la conclusion es la misma")
    # 7c. extremal = maximal por inclusion
    tam_maximales = {}
    for c in maximales_nx:
        tam_maximales[len(c)] = tam_maximales.get(len(c), 0) + 1
    print("  7c. familias p-singulares maximales por inclusion, por tamano: %s" % dict(sorted(tam_maximales.items())))
    avisar(all(f["F"] in set(maximales_nx) for f in familias.values()),
           "7c. las familias del JSON tambien son maximales por inclusion (la lectura 'extremal = "
           "maximal' no las salva)")
    # 7d. modulo el centro: PGL_n(F_q)
    Gq, clase_de, Z = cociente_por_centro(G)
    escalares = {indice[tuple(tuple((lam if i == j else 0) for j in range(n)) for i in range(n))]
                 for lam in range(1, q)}
    avisar(set(Z) == escalares, "7d. el centro de G son las %d matrices escalares; G/Z = PGL_%d(F_%d) "
                                "tiene orden %d" % (len(Z), n, q, Gq.N))
    adj_q = grafo_sigma(Gq, p, CONVENIO_ENUNCIADO, "p-singular")
    conteo_q, alpha_q, maximas_q = todas_las_cliques(adj_q, Gq.N)
    maximas_q = set(maximas_q)
    ordP_q = parte_p(Gq.N, p)
    cosets_q = {c for c in maximas_q if testigo_no_clase_lateral(Gq, c) is None}
    print("      PGL: tamano maximo = %d, |Sylow_p| = %d, familias maximas = %d, de ellas clases "
          "laterales de Sylow = %d" % (alpha_q, ordP_q, len(maximas_q), len(cosets_q)))
    avisar(len(maximas) == len(maximas_q) * len(Z) ** alpha and alpha == alpha_q,
           "7d. estructura: #maximas(G) = #maximas(PGL) * |Z|^alpha = %d * %d^%d (Gamma_{p'}(G) es "
           "Gamma_{p'}(PGL) inflado por el centro)" % (len(maximas_q), len(Z), alpha))
    imagen_es_clase = {}
    for clave, f in familias.items():
        im = frozenset(clase_de[x] for x in f["idx"])
        inyectiva = len(im) == len(f["idx"])
        maxima_q = inyectiva and es_clique(adj_q, im) and len(im) == alpha_q
        es_clase = maxima_q and len(im) == ordP_q and testigo_no_clase_lateral(Gq, im) is None
        imagen_es_clase[clave] = es_clase
        print("      imagen de %s en PGL: %d clases distintas, familia p-singular maxima en PGL: %s, "
              "clase lateral de un Sylow de PGL: %s"
              % (clave, len(im), "SI" if maxima_q else "NO", "SI" if es_clase else "NO"))
    sobreviven = [k for k, v in imagen_es_clase.items() if not v]
    avisar(len(sobreviven) > 0,
           "7d. al menos una familia (%s) sigue siendo contraejemplo modulo el centro, es decir en PGL"
           % ", ".join(sobreviven))
    # 7e. lectura estricta: s t^-1 de orden potencia de p ("p-elemento")
    adj3 = grafo_sigma(G, p, CONVENIO_ENUNCIADO, "p-elemento")
    conteo3, alpha3, maximas3 = todas_las_cliques(adj3, N)
    maximas3 = set(maximas3)
    validas3 = [k for k, f in familias.items() if es_clique(adj3, f["F"])]
    print("  7e. LECTURA ESTRICTA (s t^-1 de orden potencia de p, en vez de orden divisible por p):")
    print("      tamano maximo = %d ; familias maximas = %d ; trasladados dobles = %d ; coinciden: %s"
          % (alpha3, len(maximas3), len(D), "SI" if maximas3 == D else "NO"))
    print("      familias del JSON que cumplen la lectura estricta: %s" % (validas3 or "ninguna"))
    if not validas3 and maximas3 == D:
        print("      ATENCION: con la lectura estricta el objeto NO seria contraejemplo y (UNICIDAD) se "
              "cumpliria en este grupo.")
        print("      El enunciado recibido define 'p-singular' como 'orden divisible por p' (lectura usada "
              "para el veredicto).")
    # la lectura estricta, pero modulo el centro
    adj3q = grafo_sigma(Gq, p, CONVENIO_ENUNCIADO, "p-elemento")
    _, alpha3q, maximas3q = todas_las_cliques(adj3q, Gq.N)
    maximas3q = set(maximas3q)
    cosets3q = {c for c in maximas3q if testigo_no_clase_lateral(Gq, c) is None}
    validas3q = [k for k, f in familias.items()
                 if len({clase_de[x] for x in f["idx"]}) == len(f["idx"])
                 and es_clique(adj3q, frozenset(clase_de[x] for x in f["idx"]))
                 and frozenset(clase_de[x] for x in f["idx"]) not in cosets3q]
    print("      Lectura estricta en PGL (modulo el centro): maximo = %d ; familias maximas = %d ; clases "
          "laterales de Sylow = %d ;" % (alpha3q, len(maximas3q), len(cosets3q)))
    print("      familias del JSON cuya imagen es familia estricta maxima y no clase lateral en PGL: %s"
          % (validas3q or "ninguna"))
    # 7f. la misma pregunta modulo el centro para otros q primos pequenos (solo n = 2)
    if n == 2:
        print("  7f. (UNICIDAD) MODULO EL CENTRO, en PGL_2(F_r) para primos r pequenos (construccion directa de PGL):")
        for r in (2, 3, 5, 7):
            H = construye_PGL(2, r)
            adj_h = grafo_sigma(H, r, CONVENIO_ENUNCIADO, "p-singular")
            _, alpha_h, maximas_h = todas_las_cliques(adj_h, H.N)
            maximas_h = set(maximas_h)
            clases_h = {c for c in maximas_h if testigo_no_clase_lateral(H, c) is None}
            syl_h = parte_p(H.N, r)
            print("      PGL_2(F_%d): orden %d, maximo %d, |Sylow_%d| %d, familias maximas %d, clases laterales "
                  "de Sylow %d  => (UNICIDAD) modulo el centro %s"
                  % (r, H.N, alpha_h, r, syl_h, len(maximas_h), len(clases_h),
                     "SE CUMPLE" if alpha_h == syl_h and maximas_h == clases_h else "FALLA"))
            if r == q:
                avisar((H.N, alpha_h, len(maximas_h), len(clases_h))
                       == (Gq.N, alpha_q, len(maximas_q), len(cosets_q)),
                       "7f. la construccion directa de PGL_2(F_%d) reproduce los numeros del cociente G/Z de 7d" % q)
        # 7g. lectura estricta en otro grupo
        elems5, indice5, mul5 = construye_GL(2, 5)
        G5 = Grupo(mul5, "GL_2(F_5)")
        _, alpha5, maximas5 = todas_las_cliques(grafo_sigma(G5, 5, CONVENIO_ENUNCIADO, "p-elemento"), G5.N)
        D5 = trasladados_dobles(G5, unitriangulares(2, 5, indice5))
        print("  7g. lectura estricta en GL_2(F_5): maximo %d, familias maximas %d, trasladados dobles %d, "
              "coinciden: %s" % (alpha5, len(set(maximas5)), len(D5), "SI" if set(maximas5) == D5 else "NO"))

    # ---------------------------------------------------------------------------- 8
    titulo("8. COHERENCIA CON LA COTA DE HAEMERS/STEINBERG q^(n^2-n) DEL ARTICULO (informativo)")
    if n == 2:
        St = [fx - 1 for fx in fijos]   # caracter de Steinberg de GL_2(q): puntos fijos en P^1 menos 1
        avisar(St[e] == q and sum(St) == 0 and sum(s * s for s in St) == N,
               "St = (puntos fijos en P^1) - 1 es un caracter irreducible no trivial de grado q "
               "(St(1) = %d, suma = 0, suma de cuadrados = |G|)" % St[e])
        avisar(all((St[i] == 0) == sing[i] for i in range(N)),
               "St(g) = 0 <=> g es p-singular (orden divisible por p): es la definicion usada aqui")
        MSt = [[St[G.mul[i][G.inv[j]]] for j in range(N)] for i in range(N)]
        rango = rango_exacto(MSt)
        avisar(rango == q ** (n * n - n),
               "rango exacto de M = [St(s t^-1)] = %d = q^(n^2-n) = %d (cota de Haemers del articulo)"
               % (rango, q ** (n * n - n)))
        avisar(alpha <= rango, "tamano maximo %d <= cota de Haemers %d" % (alpha, rango))
        ok_diag = all(MSt[s][t] == (q if s == t else 0) for f in familias.values()
                      for s in f["idx"] for t in f["idx"])
        avisar(ok_diag, "M restringida a cada familia del JSON es q*Identidad: son familias a las que se "
                        "aplica el argumento del articulo")
    else:
        print("  (solo implementado para n = 2)")

    # ---------------------------------------------------------------------------- 9
    titulo("9. CONSTRUCCION POR ESCALARES EN ESTE GRUPO: F = { z_s * s : s en P } (informativo)")
    P_lista = sorted(P)
    no_neutros = [s for s in P_lista if s != e]
    if len(Z) ** len(no_neutros) <= 20000:
        total = validas = no_dobles = 0
        for zs in itertools.product(Z, repeat=len(no_neutros)):
            Fz = frozenset([e] + [G.mul[z][s] for z, s in zip(zs, no_neutros)])
            total += 1
            validas += len(Fz) == len(P) and Fz in maximas
            no_dobles += Fz not in D
            if (Fz not in D) != any(z != e for z in zs):
                AVISOS.append("construccion por escalares: caso inesperado")
        print("  %d elecciones de escalares (z_I = 1): %d dan familias p-singulares maximas; %d no son "
              "trasladados dobles (todas salvo z = 1)" % (total, validas, no_dobles))
        avisar(validas == total and no_dobles == total - 1,
               "la construccion por escalares funciona en este grupo como se afirma")
        for clave, f in familias.items():
            es_esc = any(f["F"] == frozenset([e] + [G.mul[z][s] for z, s in zip(zs, no_neutros)])
                         for zs in itertools.product(Z, repeat=len(no_neutros)))
            print("  %s es de este tipo (escalares por elementos de P): %s" % (clave, "SI" if es_esc else "NO"))

    # --------------------------------------------------------------------------- 10
    titulo("10. CONTROLES POSITIVOS DEL VERIFICADOR (grupos donde (UNICIDAD) deberia cumplirse)")
    c22 = control(2, 2)
    print("  GL_2(F_2) (= S_3, p = 2): |G| = %d, maximo = %d, |P| = %d, maximas = %d, trasladados dobles = %d"
          % (c22["N"], c22["alpha"], c22["ordP"], c22["num_maximas"], c22["num_dobles"]))
    comprobar(c22["N"] == 6 and c22["alpha"] == c22["alpha_nx"] == 2 == c22["ordP"]
              and c22["num_maximas"] == 9 == c22["num_dobles"] and c22["caracterizacion"]
              and c22["coinciden_metodos"],
              "control GL_2(F_2): el verificador encuentra que (UNICIDAD) SE CUMPLE (9 familias maximas = 9 "
              "trasladados dobles), como se demuestra a mano en S_3")
    c32 = control(3, 2)
    print("  GL_3(F_2) (p = 2): |G| = %d, maximo = %d, |P| = %d, maximas = %d (con I: %d), "
          "trasladados dobles = %d" % (c32["N"], c32["alpha"], c32["ordP"], c32["num_maximas"],
                                       c32["con_neutro"], c32["num_dobles"]))
    comprobar(c32["N"] == 168 and c32["alpha"] == c32["alpha_nx"] == 8 == c32["ordP"]
              and c32["P_subgrupo"] and c32["coinciden_metodos"],
              "control GL_3(F_2): maximo = 8 = |Sylow_2| (dos metodos coinciden)")
    avisar(c32["caracterizacion"] and c32["con_neutro"] == 21,
           "control GL_3(F_2): (UNICIDAD) SE CUMPLE (familias maximas = trasladados dobles; 21 contienen a I), "
           "como dice el JSON en 'otros_datos'")

    # --------------------------------------------------------------------------- 11
    titulo("11. COTEJO CON LOS NUMEROS ALMACENADOS EN EL JSON (no se han usado para nada)")
    alm = datos.get("valores_exactos", {})
    tam_fams = {len(f["F"]) for f in familias.values()}
    recalculado = {
        "tamano_maximo_de_familia_3_singular_en_GL_2(3)": alpha,
        "tamano_de_F1_y_F2": tam_fams.pop() if len(tam_fams) == 1 else sorted(tam_fams),
        "orden_de_Sylow_3": ordP_formula,
        "familias_maximas_que_contienen_I": len(con_neutro),
        "trasladados_dobles_gPh_que_contienen_I": len(D_con_neutro),
    }
    for clave, f in familias.items():
        suf = clave[len("familia_"):]
        recalculado["%s_es_gPh" % suf] = not f["no_doble"]
        recalculado["imagen_de_%s_en_PGL_2(3)_es_clase_lateral_de_Sylow" % suf] = imagen_es_clase[clave]
    for clave in sorted(set(alm) | set(recalculado)):
        if clave not in alm:
            print("  [ -   ] %s: no figura en el JSON; recalculado = %r" % (clave, recalculado[clave]))
        elif clave not in recalculado:
            avisar(False, "%s = %r figura en el JSON pero este script no lo recalcula" % (clave, alm[clave]))
        else:
            avisar(type(alm[clave]) is type(recalculado[clave]) and alm[clave] == recalculado[clave],
                   "%s: almacenado %r, recalculado %r" % (clave, alm[clave], recalculado[clave]))
    # ordenes almacenados de los cocientes
    nombres = {"familia_F1": ["I", "u", "(-u^2)"], "familia_F2": ["I", "u", "w"]}
    for clave, f in familias.items():
        suf = clave[len("familia_"):]
        alm_ord = datos.get("ordenes_de_s_t_inv_%s" % suf)
        if not isinstance(alm_ord, dict) or clave not in nombres or len(nombres[clave]) != len(f["mats"]):
            print("  [ -   ] ordenes almacenados de %s: no se cotejan (sin rotulos reconocibles)" % clave)
            continue
        pos = {nom: i for i, nom in enumerate(nombres[clave])}
        ok_ord = f["mats"][pos["I"]] == ident
        if "(-u^2)" in pos:
            u = f["mats"][pos["u"]]
            menos_u2 = tuple(tuple((-x) % q for x in fila) for fila in mat_mul(u, u, q))
            ok_ord &= f["mats"][pos["(-u^2)"]] == menos_u2
        detalles = []
        for etiqueta, valor in alm_ord.items():
            m = re.fullmatch(r"(.+)\*(.+)\^-1", etiqueta)
            if m is None or m.group(1) not in pos or m.group(2) not in pos:
                ok_ord = False
                detalles.append("%s: rotulo no reconocido" % etiqueta)
                continue
            real = f["ordenes"][(pos[m.group(1)], pos[m.group(2)])]
            ok_ord &= real == valor
            detalles.append("%s: %r/%d" % (etiqueta, valor, real))
        avisar(ok_ord, "ordenes almacenados de %s (almacenado/recalculado): %s" % (clave, "; ".join(detalles)))
    print("  NO verificado por este script: 'familia_infinita' para otros (n, q) y el dato de PGL_3(3) "
          "de 'otros_datos'.")

    # --------------------------------------------------------------------------- 12
    titulo("12. RESUMEN")
    print("  Grupo: %s, |G| = %d, p = %d." % (G.nombre, N, p))
    print("  Tamano maximo de una familia p-singular: %d = q^C(n,2) = |Sylow_p|  (6 metodos exactos)." % alpha)
    print("  Familias p-singulares de tamano maximo: %d ; trasladados dobles de Sylow: %d." % (len(maximas), len(D)))
    for clave, f in familias.items():
        print("  %s: p-singular, de tamano maximo y NO trasladado doble: %s" % (clave, "SI" if f["valida"] else "NO"))
    print("  Alcance: se refuta SOLO la parte (UNICIDAD) (caracterizacion de las familias extremales) con la")
    print("  definicion del enunciado recibido (p-singular = orden divisible por p).  La parte (VALOR)")
    print("  (maximo = q^C(n,2)) se cumple en este grupo y no queda refutada.")
    print("  Avisos no decisivos: %d%s" % (len(AVISOS), "" if not AVISOS else " -> " + " | ".join(AVISOS)))
    print("  Tiempo: %.1f s" % (time.time() - t0))
    return all(f["valida"] for f in familias.values())


def ejecuta():
    """Ejecuta la verificacion, imprime el veredicto en la ultima linea y devuelve el codigo
    de salida (0 solo si se confirma)."""
    try:
        todas_validas = main()
    except Rechazo as exc:
        print()
        print("VEREDICTO: RECHAZADO %s" % exc)
        return 1
    except Exception as exc:  # cualquier error inesperado impide confirmar
        traceback.print_exc(file=sys.stdout)
        print()
        print("VEREDICTO: RECHAZADO error interno del verificador (%s: %s)" % (type(exc).__name__, exc))
        return 1
    print()
    if FALLOS:
        print("VEREDICTO: RECHAZADO fallan %d comprobaciones decisivas; la primera: %s" % (len(FALLOS), FALLOS[0]))
        return 1
    if not todas_validas:
        print("VEREDICTO: RECHAZADO alguna familia del JSON no es un contraejemplo valido")
        return 1
    print("VEREDICTO: CONFIRMADO")
    return 0


if __name__ == "__main__":
    sys.exit(ejecuta())
