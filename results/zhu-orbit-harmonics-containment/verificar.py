# -*- coding: utf-8 -*-
"""
verificar.py -- arbitraje independiente de un supuesto contraejemplo
====================================================================

Conjetura (arXiv:2602.12623, Conj. "contain").  Para enteros positivos a >= b, n = ab,

        gr I(Pi_{(b^a)})  ⊆  gr I(Pi_{(a^b)}),

donde Pi_{(b^a)} es el conjunto de puntos 0/1 z(pi) en C^{binom(n,2)} (z_{ij} = 1 sii i,j
están en el mismo bloque) asociados a las particiones de [n] en a bloques de tamaño b,
I(Z) es el ideal de anulación de Z y gr I(Z) el ideal generado por las componentes
homogéneas de grado máximo tau(f) de los f != 0 de I(Z).

Objeto afirmado (contraejemplo.json): a = 5, b = 3, n = 15,
        X = Pi_{(3^5)}  (5 bloques de tamaño 3),   Y = Pi_{(5^3)}  (3 bloques de tamaño 5),
y un polinomio homogéneo h de grado 4 con  h en gr I(X)  pero  h fuera de gr I(Y).

Qué se demuestra aquí (todo con enteros exactos; ningún número del JSON se da por bueno
salvo la descripción del objeto: los tipos y coeficientes de h, g y los pesos de mu):

 (C1) h es un polinomio no nulo, homogéneo de grado 4; g tiene grado <= 3.
 (C2) (h+g)(z(pi)) = 0 para TODA pi en X (enumeración completa, 1401400 puntos).
      => f = h+g está en I(X) y tau(f) = h  =>  h en gr I(X).
 (C3) la medida mu sobre Y (peso/|órbita| en cada punto) cumple
      sum_{pi en Y} mu(pi) m(z(pi)) = 0 para TODO monomio libre de cuadrados m de grado <= 3
      (los 193026 monomios, sobre los 126126 puntos de Y).
 (C4) sum_{pi en Y} mu(pi) h(z(pi)) != 0.
      => h|_Y no es la restricción de ningún polinomio de grado <= 3  =>  h fuera de gr I(Y).

Hechos matemáticos usados (elementales):

 (F1) Para Z finito y G homogéneo no nulo de grado d:  G en gr I(Z)  <=>  existe F en I(Z)
      de grado d con tau(F) = G  <=>  G|_Z es restricción de un polinomio de grado <= d-1.
      [Si G = sum q_k tau(f_k), tomando la parte de grado d: G = sum (q_k)_{d-d_k} tau(f_k);
       F := sum (q_k)_{d-d_k} f_k está en I(Z), tiene grado <= d y su parte de grado d es G.]
 (F2) En puntos 0/1, x_e^k = x_e: todo monomio de grado <= 3 coincide sobre Y con un
      monomio libre de cuadrados de grado <= 3.  Por linealidad (sobre C), (C3) implica que
      mu anula la restricción a Y de todo polinomio complejo de grado <= 3.
 (F3) En z(pi), un monomio libre de cuadrados prod_{e en E} x_e vale 1 si toda arista de E
      cae dentro de un bloque de pi y 0 si no.  En particular x^sigma (producto sobre un
      bosque generador de los bloques de sigma) vale [sigma refina a pi], sea cual sea el
      bosque elegido.

Comprobaciones redundantes (cada cantidad clave por vías independientes):
  * enumeración de puntos / órbitas: fuerza bruta frente a fórmulas multinomiales;
  * valores de h y g: evaluación de monomios en todos los puntos (numpy), evaluación en
    Python puro en representantes y muestras, y conteo combinatorio por tipos de color;
  * anulación de mu: fuerza bruta sobre todos los puntos y monomios (bitsets enteros),
    muestra con numpy, y comprobación a nivel de órbitas con la matriz N[T][O]
    (fórmula y enumeración explícita);
  * decisión final: certificado (g, mu) Y ADEMÁS álgebra lineal exacta sobre Q, sin usar
    ni g ni mu:  h|_X en V_3(X)^H   y   h|_Y fuera de V_3(Y)^H;
  * autocomprobación del método: el mismo cálculo de rangos NO detecta violación en los
    casos demostrados en el artículo (b = 2, a = 3..7) y SÍ la detecta, con la dimensión
    predicha por la teoría de representaciones, si se invierte la inclusión (n = 6).

Comprobación humana de (C2), independiente del programa.  En pi de X sean p = nº de pares
AA dentro de bloques, q = nº de pares BB dentro de bloques, t = nº de bloques AAA y
r = nº de bloques ABB.  Entonces (h+g)(z(pi)) = (r - q) W + 2 q t (p - 3), con
W = (p-1)(p-2)/2 - t.  Los 5 elementos de A se reparten en bloques de tamaño 3 como
(3,2): W = 2, r = 0, y queda 2(r-q) + 2q = 0;  (3,1,1): p = 3, W = 0;  (2,2,1) y (2,1,1,1):
t = 0, W = 0;  (1,1,1,1,1): t = 0, W = 1 y r = q.  En todos los casos el valor es 0.

La ÚLTIMA línea impresa es `VEREDICTO: CONFIRMADO` o `VEREDICTO: RECHAZADO <motivo>`.
Código de salida 0 sólo si se confirma.
"""

import itertools
import json
import math
import sys
import time
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

import numpy as np

# El objeto se lee (sólo lectura) de contraejemplo.json: argumento opcional, directorio
# actual o, en su defecto, el directorio de este script.
if len(sys.argv) > 1:
    RUTA = Path(sys.argv[1])
elif Path("contraejemplo.json").is_file():
    RUTA = Path("contraejemplo.json")
else:
    RUTA = Path(__file__).resolve().parent / "contraejemplo.json"

# Convenciones de lectura del objeto (campo "como_leer" del JSON):
# elementos 0..14, color(i) = i // 5 (A = 0..4, B = 5..9, C = 10..14), H = S_A x S_B x S_C.
N = 15
NCOL = 3
TCOL = 5
TOTAL = (TCOL,) * NCOL
ARISTAS = [(i, j) for i in range(N) for j in range(i + 1, N)]
IDX = {e: k for k, e in enumerate(ARISTAS)}
ORD_H = math.factorial(TCOL) ** NCOL

FALLOS = []
T0 = time.time()


class Rechazo(Exception):
    """El objeto no supera una comprobación estructural (no se puede seguir)."""


def titulo(texto):
    print()
    print("-" * 78)
    print(f"{texto}   [t = {time.time() - T0:.1f} s]")
    print("-" * 78)


def comprobar(cond, texto):
    if cond:
        print(f"  [OK]    {texto}")
    else:
        print(f"  [FALLO] {texto}")
        FALLOS.append(texto)
    return bool(cond)


def es_entero(x):
    return isinstance(x, int) and not isinstance(x, bool)


def popcount(x):
    return x.bit_count() if hasattr(x, "bit_count") else bin(x).count("1")


# ----------------------------------------------------------------------------
# Tipos (multiconjuntos de vectores de color) y combinatoria asociada
# ----------------------------------------------------------------------------

def leer_tipo(obj, donde):
    """Valida un tipo del JSON y lo devuelve en forma canónica (tupla ordenada de 3-tuplas)."""
    if not isinstance(obj, list) or not obj:
        raise Rechazo(f"{donde}: el tipo no es una lista no vacia")
    vs = []
    for v in obj:
        if not (isinstance(v, list) and len(v) == NCOL and all(es_entero(x) and x >= 0 for x in v)):
            raise Rechazo(f"{donde}: vector de color invalido {v!r}")
        if sum(v) == 0:
            raise Rechazo(f"{donde}: bloque vacio")
        vs.append(tuple(v))
    tot = tuple(sum(v[c] for v in vs) for c in range(NCOL))
    if tot != TOTAL:
        raise Rechazo(f"{donde}: los colores suman {tot} y no {TOTAL}")
    return tuple(sorted(vs))


def tipo_de_bloques(bloques):
    """Tipo de la partición de {0..14} cuyos bloques no triviales son `bloques`
    (los demás elementos son singletons)."""
    usados = [0] * NCOL
    vs = []
    for B in bloques:
        v = [0] * NCOL
        for i in B:
            v[i // TCOL] += 1
        vs.append(tuple(v))
        for c in range(NCOL):
            usados[c] += v[c]
    for c in range(NCOL):
        unidad = tuple(1 if k == c else 0 for k in range(NCOL))
        vs.extend([unidad] * (TCOL - usados[c]))
    return tuple(sorted(vs))


def tipo_de_etiquetas(lab):
    """Tipo de la partición dada por un vector de etiquetas de bloque."""
    cuenta = defaultdict(lambda: [0] * NCOL)
    for i, bi in enumerate(lab):
        cuenta[bi][i // TCOL] += 1
    return tuple(sorted(tuple(v) for v in cuenta.values()))


def canon_part(bloques):
    return tuple(sorted(tuple(sorted(B)) for B in bloques))


def num_de_tipo(tipo):
    """Número de particiones de {0..14} de un tipo dado = |H| / |estabilizador|
    (fórmula multinomial)."""
    den = 1
    for v in tipo:
        for x in v:
            den *= math.factorial(x)
    for m in Counter(tipo).values():
        den *= math.factorial(m)
    q, r = divmod(ORD_H, den)
    assert r == 0
    return q


def vectores(s, ncol=NCOL, tcol=TCOL):
    """Vectores de color con suma s y cada entrada <= tcol, en orden lexicográfico."""
    return sorted(v for v in itertools.product(range(tcol + 1), repeat=ncol) if sum(v) == s)


def tipos_de_rango(r, ncol=NCOL, tcol=TCOL):
    """Todos los tipos de particiones de ncol*tcol elementos (ncol colores, tcol elementos
    de cada color) con exactamente r = (nº de elementos) - (nº de bloques), por enumeración
    de multiconjuntos de vectores de color."""
    cand = [v for s in range(2, r + 2) for v in vectores(s, ncol, tcol)]
    res = set()

    def rec(idx, resto, usados, actuales):
        if resto == 0:
            sing = []
            for c in range(ncol):
                unidad = tuple(1 if k == c else 0 for k in range(ncol))
                sing.extend([unidad] * (tcol - usados[c]))
            res.add(tuple(sorted(actuales + sing)))
            return
        for k in range(idx, len(cand)):
            v = cand[k]
            if sum(v) - 1 > resto:
                continue
            nu = tuple(usados[c] + v[c] for c in range(ncol))
            if max(nu) > tcol:
                continue
            rec(k, resto - (sum(v) - 1), nu, actuales + [v])

    rec(0, r, (0,) * ncol, [])
    return sorted(res)


def tipos_de_forma(num_bloques, tam, ncol=NCOL, tcol=TCOL):
    """Todos los tipos con `num_bloques` bloques, todos de tamaño `tam`
    (= H-órbitas de Pi_{(tam^num_bloques)}, con H = (S_tcol)^ncol)."""
    vs = vectores(tam, ncol, tcol)
    total = (tcol,) * ncol
    res = []

    def rec(idx, k, usados, actuales):
        if k == num_bloques:
            if usados == total:
                res.append(tuple(sorted(actuales)))
            return
        for j in range(idx, len(vs)):
            v = vs[j]
            nu = tuple(usados[c] + v[c] for c in range(ncol))
            if max(nu) > tcol:
                continue
            rec(j, k + 1, nu, actuales + [v])

    rec(0, 0, (0,) * ncol, [])
    return sorted(res)


@lru_cache(maxsize=None)
def _colocaciones(V, resto):
    """Número de tuplas ORDENADAS (S_1, ..., S_k) de subconjuntos disjuntos, S_i con vector
    de color V[i] y contenido en un solo bloque de una partición fija cuyos bloques tienen
    todavía `resto` elementos libres por color."""
    if not V:
        return 1
    v = V[0]
    nc = len(v)
    tot = 0
    for j, r in enumerate(resto):
        if all(r[c] >= v[c] for c in range(nc)):
            formas = 1
            for c in range(nc):
                formas *= math.comb(r[c], v[c])
            nuevo = resto[:j] + (tuple(r[c] - v[c] for c in range(nc)),) + resto[j + 1:]
            tot += formas * _colocaciones(V[1:], tuple(sorted(nuevo)))
    return tot


def contar_refinamientos(tipo_fino, tipo_grueso):
    """N(T, P): número de particiones sigma de tipo T que refinan a una partición fija de
    tipo P.  Conteo puramente combinatorio (no enumera sigma ni usa monomios)."""
    V = tuple(sorted(v for v in tipo_fino if sum(v) >= 2))
    ordenadas = _colocaciones(V, tuple(sorted(tipo_grueso)))
    sim = 1
    for m in Counter(V).values():
        sim *= math.factorial(m)
    q, r = divmod(ordenadas, sim)
    assert r == 0
    return q


def representante(tipo):
    """Vector de etiquetas de una partición concreta de tipo dado."""
    lab = [None] * N
    sig = [0] * NCOL
    for bi, v in enumerate(tipo):
        for c in range(NCOL):
            for _ in range(v[c]):
                lab[TCOL * c + sig[c]] = bi
                sig[c] += 1
    assert sig == [TCOL] * NCOL and None not in lab
    return lab


def particiones_de_tipo(tipo):
    """Todas las particiones de {0..14} de un tipo (constructivo, color a color).
    Cada una como tupla de sus bloques no triviales."""
    V = sorted(v for v in tipo if sum(v) >= 2)
    por_color = [list(range(TCOL * c, TCOL * (c + 1))) for c in range(NCOL)]
    usados = [False] * N
    res = []

    def subconjuntos(v):
        libres = [[i for i in por_color[c] if not usados[i]] for c in range(NCOL)]
        for partes in itertools.product(*(itertools.combinations(libres[c], v[c]) for c in range(NCOL))):
            yield tuple(x for parte in partes for x in parte)

    def rec(k, actuales):
        if k == len(V):
            res.append(tuple(actuales))
            return
        for S in subconjuntos(V[k]):
            if k > 0 and V[k] == V[k - 1] and S <= actuales[-1]:
                continue        # bloques con el mismo vector: orden creciente (sin repeticiones)
            for i in S:
                usados[i] = True
            actuales.append(S)
            rec(k + 1, actuales)
            actuales.pop()
            for i in S:
                usados[i] = False

    rec(0, [])
    return res


def particiones_con_rango(r):
    """TODAS las particiones de {0..14} con 15 - r bloques, sin mirar colores
    (bloques no triviales en orden creciente de su mínimo)."""
    res = []
    usados = [False] * N

    def rec(min_prev, resto, actuales):
        if resto == 0:
            res.append(tuple(actuales))
            return
        for m in range(min_prev + 1, N):
            if usados[m]:
                continue
            libres = [j for j in range(m + 1, N) if not usados[j]]
            usados[m] = True
            for s in range(1, resto + 1):
                for comp in itertools.combinations(libres, s):
                    for j in comp:
                        usados[j] = True
                    actuales.append((m,) + comp)
                    rec(m, resto - s, actuales)
                    actuales.pop()
                    for j in comp:
                        usados[j] = False
            usados[m] = False

    rec(-1, r, [])
    return res


def stirling2(n, k):
    S = [[0] * (k + 1) for _ in range(n + 1)]
    S[0][0] = 1
    for i in range(1, n + 1):
        for j in range(1, min(i, k) + 1):
            S[i][j] = j * S[i - 1][j] + S[i - 1][j - 1]
    return S[n][k]


# ----------------------------------------------------------------------------
# Polinomios y evaluación
# ----------------------------------------------------------------------------

def aristas_bosque(bloques, modo="camino"):
    """Monomio x^sigma: aristas de un bosque generador de los bloques (tupla ordenada).
    modo 'camino': b0-b1-b2-...;  modo 'estrella': b0-b1, b0-b2, ..."""
    es = []
    for B in bloques:
        B = sorted(B)
        if modo == "camino":
            es.extend((B[k], B[k + 1]) for k in range(len(B) - 1))
        else:
            es.extend((B[0], B[k]) for k in range(1, len(B)))
    return tuple(sorted(es))


def construir_polinomio(items, modo="camino"):
    """items: [(tipo, coef)].  Devuelve (dict monomio -> coef, dict tipo -> lista de sigma)."""
    poli = {}
    sigmas_por_tipo = {}
    for tipo, coef in items:
        sigmas = particiones_de_tipo(tipo)
        if any(tipo_de_bloques(s) != tipo for s in sigmas):
            raise Rechazo("error interno: sigma enumerada con tipo incorrecto")
        if len({canon_part(s) for s in sigmas}) != len(sigmas):
            raise Rechazo("error interno: sigma repetida en la enumeracion por tipo")
        if len(sigmas) != num_de_tipo(tipo):
            raise Rechazo("error interno: la enumeracion por tipo no coincide con la formula multinomial")
        sigmas_por_tipo[tipo] = sigmas
        if coef == 0:
            continue
        for s in sigmas:
            m = aristas_bosque(s, modo)
            if m in poli:
                raise Rechazo("monomio repetido al construir el polinomio")
            poli[m] = coef
    return poli, sigmas_por_tipo


def evaluar_py(poli, lab):
    """Evaluación en Python puro de un polinomio (dict) en el punto z(pi), pi dada por etiquetas."""
    return sum(c for mono, c in poli.items() if all(lab[i] == lab[j] for i, j in mono))


def evaluar_np(L, poli):
    """Evaluación exacta (int64) del polinomio en todos los puntos (filas de etiquetas de L)."""
    npts = L.shape[0]
    cols = {}

    def col(e):
        c = cols.get(e)
        if c is None:
            c = (L[:, e[0]] == L[:, e[1]])
            cols[e] = c
        return c

    por_coef = defaultdict(list)
    for mono, c in poli.items():
        por_coef[c].append(mono)
    total = np.zeros(npts, dtype=np.int64)
    for c, monos in por_coef.items():
        cnt = np.zeros(npts, dtype=np.int32)
        for mono in monos:
            if not mono:
                cnt += 1
                continue
            p = col(mono[0])
            for e in mono[1:]:
                p = p & col(e)
            cnt += p
        total += np.int64(c) * cnt.astype(np.int64)
    return total


# ----------------------------------------------------------------------------
# Enumeración de puntos y de H-órbitas
# ----------------------------------------------------------------------------

def enumerar_uniformes(n, k):
    """Todas las particiones de {0..n-1} en bloques de tamaño k, como matriz de etiquetas
    (bloques numerados por orden de su mínimo)."""
    nb = n // k
    buf = bytearray()
    lab = [0] * n
    libre = [True] * n

    def rec(bi):
        i = libre.index(True)
        libre[i] = False
        lab[i] = bi
        resto = [j for j in range(i + 1, n) if libre[j]]
        if bi == nb - 1:
            for j in resto:
                lab[j] = bi
            buf.extend(lab)
        else:
            for comb in itertools.combinations(resto, k - 1):
                for j in comb:
                    libre[j] = False
                    lab[j] = bi
                rec(bi + 1)
                for j in comb:
                    libre[j] = True
        libre[i] = True

    rec(0)
    return np.frombuffer(bytes(buf), dtype=np.int8).reshape(-1, n)


def validar_puntos(L, nb, tam):
    """Comprueba que cada fila es una partición en nb bloques de tamaño tam, con etiquetado
    canónico, y que no hay filas repetidas (=> particiones distintas dos a dos)."""
    ok = bool(((L >= 0) & (L < nb)).all())
    primeros = []
    for bi in range(nb):
        es = (L == bi)
        ok = ok and bool((es.sum(axis=1) == tam).all())
        primeros.append(es.argmax(axis=1))
    for bi in range(nb - 1):
        ok = ok and bool((primeros[bi] < primeros[bi + 1]).all())
    clave = np.zeros(L.shape[0], dtype=np.int64)
    for i in range(L.shape[1]):
        clave = clave * nb + L[:, i]
    return ok and (np.unique(clave).size == L.shape[0])


def claves_de_tipo(L, nb):
    cod = np.zeros((L.shape[0], nb), dtype=np.int64)
    for bi in range(nb):
        for c in range(NCOL):
            cod[:, bi] += (6 ** c) * (L[:, TCOL * c:TCOL * (c + 1)] == bi).sum(axis=1)
    cod.sort(axis=1)
    clave = np.zeros(L.shape[0], dtype=np.int64)
    for k in range(nb):
        clave = clave * 216 + cod[:, k]
    return clave


def decodificar_clave(clave, nb):
    vs = []
    for _ in range(nb):
        clave, c = divmod(clave, 216)
        vs.append((c % 6, (c // 6) % 6, c // 36))
    return tuple(sorted(vs))


def orbitas(L, nb):
    """H-órbitas de los puntos por fuerza bruta: (lista de tipos, índice de órbita de cada
    punto, tamaños)."""
    cl = claves_de_tipo(L, nb)
    u, inv, cnt = np.unique(cl, return_inverse=True, return_counts=True)
    tipos = [decodificar_clave(int(k), nb) for k in u]
    return tipos, inv, [int(x) for x in cnt]


def min_max_por_orbita(vals, inv, n_orb):
    orden = np.argsort(inv, kind="stable")
    v = vals[orden]
    ini = np.searchsorted(inv[orden], np.arange(n_orb))
    return np.minimum.reduceat(v, ini), np.maximum.reduceat(v, ini), np.add.reduceat(v, ini)


def contar_explicito(taus, R):
    """Para cada fila de etiquetas de R: número de particiones de la lista `taus` (todas con
    el mismo rango) que la refinan.  Enumeración explícita."""
    E = np.array([aristas_bosque(t) for t in taus], dtype=np.int64)
    if E.size == 0:
        return np.full(R.shape[0], len(taus), dtype=np.int64)
    eq = (R[:, E[:, :, 0]] == R[:, E[:, :, 1]])
    return eq.all(axis=2).sum(axis=1)


# ----------------------------------------------------------------------------
# Álgebra lineal exacta sobre Q (eliminación con enteros)
# ----------------------------------------------------------------------------

class EspacioFilas:
    """Subespacio de Q^m generado por filas enteras; base escalonada entera, exacta.
    Cada fila de la base se anula en los pivotes de las anteriores, de modo que un vector
    pertenece al subespacio sii su reducción sucesiva es el vector cero."""

    def __init__(self):
        self.base = []          # [(columna pivote, fila entera primitiva)]

    def reducir(self, v):
        v = [int(x) for x in v]
        for pc, r in self.base:
            b = v[pc]
            if b:
                a = r[pc]
                v = [a * x - b * y for x, y in zip(v, r)]
                g = math.gcd(*v)
                if g > 1:
                    v = [x // g for x in v]
        return v

    def agregar(self, v):
        w = self.reducir(v)
        for k, x in enumerate(w):
            if x:
                self.base.append((k, w))
                return True
        return False

    def contiene(self, v):
        return not any(self.reducir(v))

    def dim(self):
        return len(self.base)

    def copia(self):
        otro = EspacioFilas()
        otro.base = list(self.base)
        return otro


def dimensiones_de_fallo(ncol, tcol, forma_x, forma_y, dmax=None):
    """Sean Zx = Pi_(tam^num) con forma_x = (num_bloques, tam), Zy ídem con forma_y, sobre
    ncol*tcol elementos, y H = (S_tcol)^ncol.  Devuelve, para d = 1, 2, ..., la terna

        ( dim R(Zx)_d^H ,  dim R(Zy)_d^H ,  dim (gr I(Zx)_d / (gr I(Zx)_d ∩ gr I(Zy)_d))^H ).

    La tercera es 0 en todos los grados sii se cumple la parte H-invariante de la inclusión
    gr I(Zx) ⊆ gr I(Zy) (con H trivial, tcol = 1, es la inclusión completa).

    Método (rangos exactos).  V_d(Z)^H está generado, como funciones en las H-órbitas de Z,
    por las filas N[T][.] con rango(T) <= d.  Una forma H-invariante de grado d cuya parte
    de rango d es sum_T c_T F_T está en gr I(Zx) sii sum_T c_T N[T]|_Zx está en
    V_{d-1}(Zx)^H.  La dimensión de la imagen de esas c en V_d(Zy)^H / V_{d-1}(Zy)^H es
        J - dim V_{d-1}(Zy)^H - dim V_d(Zx)^H,
    con J = dim( V_{d-1}(Zx)^H ⊕ V_{d-1}(Zy)^H + <(N[T]|_Zx , N[T]|_Zy) : rango(T) = d> )."""
    tx = tipos_de_forma(forma_x[0], forma_x[1], ncol, tcol)
    ty = tipos_de_forma(forma_y[0], forma_y[1], ncol, tcol)
    nx, ny = len(tx), len(ty)
    ex, ey, ej = EspacioFilas(), EspacioFilas(), EspacioFilas()
    ex.agregar([1] * nx)
    ey.agregar([1] * ny)
    ej.agregar([1] * nx + [0] * ny)
    ej.agregar([0] * nx + [1] * ny)
    res = []
    d = 0
    while d < ncol * tcol - 1 and (dmax is None or d < dmax):
        d += 1
        filas = [([contar_refinamientos(T, P) for P in tx], [contar_refinamientos(T, P) for P in ty])
                 for T in tipos_de_rango(d, ncol, tcol)]
        ejd, exd, eyd = ej.copia(), ex.copia(), ey.copia()
        for rx, ry in filas:
            ejd.agregar(rx + ry)
            exd.agregar(rx)
            eyd.agregar(ry)
        res.append((exd.dim() - ex.dim(), eyd.dim() - ey.dim(), ejd.dim() - ey.dim() - exd.dim()))
        for rx, ry in filas:
            ej.agregar(rx + [0] * ny)
            ej.agregar([0] * nx + ry)
        ex, ey = exd, eyd
        if dmax is None and ex.dim() == nx and ey.dim() == ny:
            break
    return res


# ----------------------------------------------------------------------------
# Programa principal
# ----------------------------------------------------------------------------

def ejecutar():
    print("=" * 78)
    print("VERIFICACIÓN INDEPENDIENTE: contraejemplo a gr I(Pi_{(b^a)}) ⊆ gr I(Pi_{(a^b)})")
    print("(arXiv:2602.12623, Conj. 'contain');  aritmética entera exacta en todo el proceso")
    print("=" * 78)

    # ------------------------------------------------------------------ paso 0
    titulo("0. Lectura del objeto e hipótesis de la conjetura")
    with open(RUTA, encoding="utf-8") as fh:
        datos = json.load(fh)
    a, b, n = datos.get("a"), datos.get("b"), datos.get("n")
    if not (es_entero(a) and es_entero(b) and es_entero(n)):
        raise Rechazo("a, b, n deben ser enteros")
    comprobar(a >= 1 and b >= 1, f"a = {a}, b = {b} son enteros positivos")
    comprobar(a >= b, f"hipótesis a >= b  ({a} >= {b})")
    comprobar(n == a * b, f"n = ab  ({n} = {a}*{b})")
    if (a, b, n) != (TCOL, NCOL, N):
        raise Rechazo("este verificador implementa solo la codificacion a=5, b=3, n=15 descrita en el JSON")
    comprobar(b not in (1, 2) and a != b,
              "el caso (a,b) = (5,3) no es de los ya demostrados o triviales (b=2, b=1, a=b)")
    print(f"  X = Pi_(b^a) = Pi_({b}^{a}): particiones de [15] en {a} bloques de tamaño {b}")
    print(f"  Y = Pi_(a^b) = Pi_({a}^{b}): particiones de [15] en {b} bloques de tamaño {a}")
    print("  La conjetura afirma gr I(X) ⊆ gr I(Y); se viola si existe h en gr I(X) \\ gr I(Y).")

    def leer_lista(clave, campo_tipo, campo_coef):
        if not isinstance(datos.get(clave), list) or not datos[clave]:
            raise Rechazo(f"falta la lista '{clave}'")
        items, vistos = [], set()
        for k, ent in enumerate(datos[clave]):
            if not isinstance(ent, dict):
                raise Rechazo(f"{clave}[{k}] no es un objeto")
            tipo = leer_tipo(ent.get(campo_tipo), f"{clave}[{k}]")
            coef = ent.get(campo_coef)
            if not es_entero(coef):
                raise Rechazo(f"{clave}[{k}]: '{campo_coef}' no es un entero")
            if tipo in vistos:
                raise Rechazo(f"{clave}[{k}]: tipo repetido")
            vistos.add(tipo)
            items.append((tipo, coef, ent))
        return items

    c_raw = leer_lista("c", "tipo", "coef")
    u_raw = leer_lista("u", "tipo", "coef")
    mu_raw = leer_lista("mu", "orbita_Y", "peso")
    c_items = [(t, c) for t, c, _ in c_raw]
    u_items = [(t, c) for t, c, _ in u_raw]
    comprobar(all(N - len(t) == 4 for t, _ in c_items),
              f"los {len(c_items)} tipos de h tienen 11 bloques (rango 4 => monomios de grado 4)")
    comprobar(all(N - len(t) <= 3 for t, _ in u_items),
              f"los {len(u_items)} tipos de g tienen rango <= 3 (monomios de grado <= 3)")
    comprobar(all(ent.get("grado") == N - len(t) for t, _, ent in u_raw) and datos.get("grado") == 4,
              "los campos 'grado' del JSON coinciden con los rangos recalculados")
    comprobar(all(len(t) == b and all(sum(v) == a for v in t) for t, _, _ in mu_raw),
              f"las {len(mu_raw)} órbitas con peso son tipos de particiones en {b} bloques de tamaño {a}")
    pesos = {t: w for t, w, _ in mu_raw}

    # ------------------------------------------------------------------ paso 1
    titulo("1. Los polinomios h y g (monomios x^sigma con bosque 'camino')")
    h, sig_h = construir_polinomio(c_items)
    g, sig_g = construir_polinomio(u_items)
    comprobar(len(h) > 0 and all(c != 0 for c in h.values())
              and all(len(m) == 4 and len(set(m)) == 4 for m in h),
              f"(C1) h != 0 y homogéneo de grado 4: {len(h)} monomios libres de cuadrados distintos")
    comprobar(all(len(m) <= 3 for m in g), f"(C1) g tiene grado <= 3 ({len(g)} monomios)")
    print("  => la componente homogénea de grado máximo de f = h + g es exactamente h.")
    for t, cf in c_items:
        nt = [v for v in t if sum(v) >= 2]
        print(f"     h: coef {cf:+d}, bloques no triviales {nt}, {len(sig_h[t])} particiones sigma")
    for t, cf in u_items:
        nt = [v for v in t if sum(v) >= 2]
        print(f"     g: coef {cf:+d}, bloques no triviales {nt}, {len(sig_g[t])} particiones sigma")
    h_estrella, _ = construir_polinomio(c_items, modo="estrella")
    g_estrella, _ = construir_polinomio(u_items, modo="estrella")
    comprobar(set(h_estrella) != set(h),
              "el bosque 'estrella' da otro polinomio h' (se comprueba abajo que toma los mismos valores)")

    # Enumeración ciega (sin colores) de todas las particiones de rango <= 3 y tipos de rango <= 3
    expl = {}                                   # tipo -> lista de tau (enumeración explícita)
    for r in range(4):
        todas = particiones_con_rango(r)
        comprobar(len(todas) == stirling2(N, N - r) and len({canon_part(t) for t in todas}) == len(todas),
                  f"particiones de [15] de rango {r}: {len(todas)} = S(15,{N - r}) (enumeración ciega)")
        for t in todas:
            expl.setdefault(tipo_de_bloques(t), []).append(t)
    tipos3 = [T for r in range(4) for T in tipos_de_rango(r)]
    comprobar(set(tipos3) == set(expl) and len(set(tipos3)) == len(tipos3),
              f"tipos de rango <= 3: {len(tipos3)} (enumeración de multiconjuntos = clasificación ciega)")
    comprobar(all(len(expl[T]) == num_de_tipo(T) for T in tipos3),
              "tamaño de cada tipo de rango <= 3: enumeración ciega = fórmula multinomial")
    comprobar(all({canon_part(s) for s in sig_g[t]} == {canon_part(s) for s in expl[t]} for t, _ in u_items),
              "las sigma de g (enumeración por tipo) coinciden con la enumeración ciega")

    # ------------------------------------------------------------------ paso 2
    titulo("2. X = Pi_(3^5): h + g se anula en todo X  =>  h en gr I(X)")
    LX = enumerar_uniformes(N, b)
    nX_teor = math.factorial(n) // (math.factorial(b) ** a * math.factorial(a))
    comprobar(LX.shape[0] == nX_teor, f"|X| = {LX.shape[0]} = 15!/(3!^5 5!) = {nX_teor}")
    comprobar(validar_puntos(LX, a, b), "cada punto es una partición en 5 bloques de tamaño 3; todas distintas")
    hX = evaluar_np(LX, h)
    gX = evaluar_np(LX, g)
    fX = hX + gX
    comprobar(not fX.any(),
              f"(C2) (h+g)(z(pi)) = 0 en los {LX.shape[0]} puntos de X (fuerza bruta, monomio a monomio)")
    comprobar(bool(hX.any()), f"control: h sola NO se anula en X (valores entre {int(hX.min())} y {int(hX.max())})")
    rng = np.random.default_rng(260212623)
    muestra = [int(p) for p in rng.choice(LX.shape[0], size=150, replace=False)]
    comprobar(all(evaluar_py(h, LX[p].tolist()) == int(hX[p]) and evaluar_py(g, LX[p].tolist()) == int(gX[p])
                  for p in muestra),
              "evaluación numpy = evaluación en Python puro en 150 puntos de X al azar")

    tiposX, invX, tamX = orbitas(LX, a)
    nOX = len(tiposX)
    comprobar(sorted(tiposX) == tipos_de_forma(a, b) and len(set(tiposX)) == nOX,
              f"H-órbitas de X: {nOX} (fuerza bruta = enumeración de tipos)")
    comprobar(all(tamX[o] == num_de_tipo(t) for o, t in enumerate(tiposX)) and sum(tamX) == nX_teor,
              "tamaño de cada órbita de X: fuerza bruta = fórmula multinomial; suman |X|")
    repX = [representante(t) for t in tiposX]
    comprobar(all(tipo_de_etiquetas(repX[o]) == tiposX[o] for o in range(nOX)),
              "los representantes construidos tienen el tipo correcto")
    hX_form = [sum(cf * contar_refinamientos(t, P) for t, cf in c_items) for P in tiposX]
    gX_form = [sum(cf * contar_refinamientos(t, P) for t, cf in u_items) for P in tiposX]
    mn, mx, _ = min_max_por_orbita(hX, invX, nOX)
    comprobar(all(int(mn[o]) == int(mx[o]) == hX_form[o] for o in range(nOX)),
              "h es constante en cada órbita de X y coincide con el conteo combinatorio N(T,P)")
    mn, mx, _ = min_max_por_orbita(gX, invX, nOX)
    comprobar(all(int(mn[o]) == int(mx[o]) == gX_form[o] for o in range(nOX)),
              "g es constante en cada órbita de X y coincide con el conteo combinatorio N(T,P)")
    comprobar(all(hX_form[o] + gX_form[o] == 0 for o in range(nOX)),
              "(C2, segunda vía) h + g = 0 en las órbitas de X por conteo combinatorio")
    comprobar(all(evaluar_py(h, repX[o]) == hX_form[o] and evaluar_py(g, repX[o]) == gX_form[o]
                  and evaluar_py(h_estrella, repX[o]) == hX_form[o] and evaluar_py(g_estrella, repX[o]) == gX_form[o]
                  for o in range(nOX)),
              "(C2, tercera vía) Python puro en representantes; el bosque 'estrella' da los mismos valores")
    del LX, fX, gX

    # ------------------------------------------------------------------ paso 3
    titulo("3. Y = Pi_(5^3): la medida mu anula el grado <= 3 y no anula h  =>  h fuera de gr I(Y)")
    LY = enumerar_uniformes(N, a)
    nY_teor = math.factorial(n) // (math.factorial(a) ** b * math.factorial(b))
    comprobar(LY.shape[0] == nY_teor, f"|Y| = {LY.shape[0]} = 15!/(5!^3 3!) = {nY_teor}")
    comprobar(validar_puntos(LY, b, a), "cada punto es una partición en 3 bloques de tamaño 5; todas distintas")
    tiposY, invY, tamY = orbitas(LY, b)
    nOY = len(tiposY)
    comprobar(sorted(tiposY) == tipos_de_forma(b, a) and len(set(tiposY)) == nOY,
              f"H-órbitas de Y: {nOY} (fuerza bruta = enumeración de tipos)")
    comprobar(all(tamY[o] == num_de_tipo(t) for o, t in enumerate(tiposY)) and sum(tamY) == nY_teor,
              "tamaño de cada órbita de Y: fuerza bruta = fórmula multinomial; suman |Y|")
    if not set(pesos) <= set(tiposY):
        raise Rechazo("mu asigna peso a un tipo que no es una H-orbita de Y")
    w = [pesos.get(t, 0) for t in tiposY]                     # peso por órbita (0 si no figura)
    comprobar(any(w), f"mu no es nula: {sum(1 for x in w if x)} órbitas con peso != 0 de {nOY}")
    # Medida entera en los puntos: M(pi) = |H| * peso(O)/|O|   (|O| divide a |H|)
    M = []
    for o in range(nOY):
        q, r = divmod(ORD_H, tamY[o])
        if r:
            raise Rechazo("error interno: el tamano de una orbita no divide a |H|")
        M.append(w[o] * q)
    print(f"  Medida en los puntos: mu(pi) = peso(O)/|O|; se usa M(pi) = |H| mu(pi) entero, |H| = {ORD_H}")

    # bitsets por órbita: bits[o][e] = entero cuyos bits marcan los puntos de O con z_e = 1
    bits = []
    for o in range(nOY):
        sub = LY[np.flatnonzero(invY == o)]
        fila = []
        for (i, j) in ARISTAS:
            col = (sub[:, i] == sub[:, j])
            fila.append(int.from_bytes(np.packbits(col, bitorder="little").tobytes(), "little"))
        bits.append(fila)
    esperado = math.comb(13, 3) * math.comb(10, 5) // 2
    comprobar(all(sum(popcount(bits[o][e]) for o in range(nOY)) == esperado for e in range(len(ARISTAS))),
              f"ancla: cada variable x_ij vale 1 en exactamente C(13,3)*C(10,5)/2 = {esperado} puntos de Y")

    # (C3) fuerza bruta: todos los monomios libres de cuadrados de grado <= 3
    act = [o for o in range(nOY) if M[o] != 0]
    Ms = [M[o] for o in act]
    Bs = [[bits[o][e] for o in act] for e in range(len(ARISTAS))]
    n_mon, n_malos, primero = 0, 0, None
    s = sum(M[o] * tamY[o] for o in range(nOY))                  # monomio 1
    n_mon += 1
    if s:
        n_malos, primero = n_malos + 1, ((), s)
    nE = len(ARISTAS)
    for e1 in range(nE):
        b1 = Bs[e1]
        s = 0
        for m, x in zip(Ms, b1):
            s += m * popcount(x)
        n_mon += 1
        if s:
            n_malos += 1
            primero = primero or ((e1,), s)
        for e2 in range(e1 + 1, nE):
            b12 = [x & y for x, y in zip(b1, Bs[e2])]
            s = 0
            for m, x in zip(Ms, b12):
                s += m * popcount(x)
            n_mon += 1
            if s:
                n_malos += 1
                primero = primero or ((e1, e2), s)
            for e3 in range(e2 + 1, nE):
                s = 0
                for m, x, y in zip(Ms, b12, Bs[e3]):
                    s += m * popcount(x & y)
                n_mon += 1
                if s:
                    n_malos += 1
                    primero = primero or ((e1, e2, e3), s)
    total_mon = 1 + nE + math.comb(nE, 2) + math.comb(nE, 3)
    comprobar(n_mon == total_mon,
              f"se han recorrido los {total_mon} monomios libres de cuadrados de grado <= 3 en {nE} variables")
    comprobar(n_malos == 0,
              f"(C3) sum_pi M(pi) m(z(pi)) = 0 para los {n_mon} monomios, sobre los {nY_teor} puntos de Y"
              + ("" if n_malos == 0 else f"  [{n_malos} fallan; primero: {primero}]"))

    # misma suma con numpy (otra ruta de código) en una muestra de monomios de grado <= 3
    if sum(abs(x) for x in w) * ORD_H >= 2 ** 62:               # cota de sum_pi |M(pi)|
        raise Rechazo("pesos demasiado grandes para la comprobacion con int64")
    Mpt = np.array(M, dtype=np.int64)[invY]
    colY = {}

    def col_y(e):
        c = colY.get(e)
        if c is None:
            c = (LY[:, ARISTAS[e][0]] == LY[:, ARISTAS[e][1]])
            colY[e] = c
        return c

    def emparejar_np(ids):
        sel = np.ones(LY.shape[0], dtype=bool)
        for e in ids:
            sel = sel & col_y(e)
        return int(Mpt[sel].sum())

    muestra_mon = [sorted(int(e) for e in rng.choice(nE, size=int(k), replace=False))
                   for k in rng.integers(1, 4, size=300)]
    comprobar(all(emparejar_np(ids) == 0 for ids in muestra_mon),
              "(C3, muestra) la suma con numpy sobre todos los puntos da 0 en 300 monomios al azar de grado <= 3")

    # (C4) mu(h) por tres vías
    hY = evaluar_np(LY, h)
    gY = evaluar_np(LY, g)
    hY_form = [sum(cf * contar_refinamientos(t, P) for t, cf in c_items) for P in tiposY]
    gY_form = [sum(cf * contar_refinamientos(t, P) for t, cf in u_items) for P in tiposY]
    mn, mx, sumas_h = min_max_por_orbita(hY, invY, nOY)
    comprobar(all(int(mn[o]) == int(mx[o]) == hY_form[o] for o in range(nOY)),
              "h es constante en cada órbita de Y y coincide con el conteo combinatorio N(T,P)")
    mn, mx, sumas_g = min_max_por_orbita(gY, invY, nOY)
    comprobar(all(int(mn[o]) == int(mx[o]) == gY_form[o] for o in range(nOY)),
              "g es constante en cada órbita de Y y coincide con el conteo combinatorio N(T,P)")
    repY = [representante(t) for t in tiposY]
    comprobar(all(tipo_de_etiquetas(repY[o]) == tiposY[o] and evaluar_py(h, repY[o]) == hY_form[o]
                  and evaluar_py(h_estrella, repY[o]) == hY_form[o] for o in range(nOY)),
              "h en representantes (Python puro, bosques 'camino' y 'estrella') = conteo combinatorio")

    muh_orb = sum(w[o] * hY_form[o] for o in range(nOY))                    # vía 1: órbitas
    muh_np = sum(M[o] * int(sumas_h[o]) for o in range(nOY))                # vía 2: todos los puntos, numpy
    muh_bits = 0                                                             # vía 3: todos los puntos, bitsets
    sumas_h_bits = [0] * nOY
    pares_mono = {}
    for mono, cf in h.items():
        ids = [IDX[e] for e in mono]
        par = 0
        for o in range(nOY):
            x = bits[o][ids[0]]
            for e in ids[1:]:
                x &= bits[o][e]
            cuenta = popcount(x)
            sumas_h_bits[o] += cf * cuenta
            par += M[o] * cuenta
        pares_mono[mono] = par
        muh_bits += cf * par
    comprobar(all(sumas_h_bits[o] == int(sumas_h[o]) == tamY[o] * hY_form[o] for o in range(nOY)),
              f"sum_(pi en O) h(pi) por órbita: bitsets = numpy = |O| * conteo combinatorio ({nOY} órbitas)")
    comprobar(muh_np == muh_bits == ORD_H * muh_orb,
              f"mu(h|_Y) por tres vías: sum_pi M(pi) h(pi) = {muh_np} = |H| * ({muh_orb})")
    n_no_nulos = sum(1 for v in pares_mono.values() if v)
    comprobar(n_no_nulos > 0 and all(emparejar_np([IDX[e] for e in mono]) == pares_mono[mono]
                                     for mono in list(h)[::9]),
              f"control: mu NO anula el grado 4 ({n_no_nulos} de los {len(h)} monomios de h tienen suma != 0; "
              "bitsets = numpy en 50 de ellos)")
    mug_np = sum(M[o] * int(sumas_g[o]) for o in range(nOY))
    comprobar(mug_np == 0, "coherencia: mu(g|_Y) = 0 (g tiene grado <= 3), evaluando g en todos los puntos")
    comprobar(bool((hY + gY).any()), "control: f = h + g NO se anula en Y")
    comprobar(muh_orb != 0, f"(C4) mu(h|_Y) = sum_O peso(O) h(rep_O) = {muh_orb} != 0")
    if muh_orb == datos.get("valor"):
        print(f"  (coincide con el campo 'valor' = {datos.get('valor')} del JSON)")
    else:
        print(f"  AVISO: el campo 'valor' del JSON dice {datos.get('valor')!r}; lo recalculado es {muh_orb}")
    del LY, colY

    # ------------------------------------------------------------------ paso 4
    titulo("4. Nivel de órbitas: matriz N[T][O] y álgebra lineal exacta (sin usar g ni mu)")
    RX = np.array(repX, dtype=np.int64)
    RY = np.array(repY, dtype=np.int64)
    NX3, NY3 = {}, {}
    ok_expl = True
    for T in tipos3:
        NX3[T] = [contar_refinamientos(T, P) for P in tiposX]
        NY3[T] = [contar_refinamientos(T, P) for P in tiposY]
        ok_expl = ok_expl and [int(x) for x in contar_explicito(expl[T], RX)] == NX3[T]
        ok_expl = ok_expl and [int(x) for x in contar_explicito(expl[T], RY)] == NY3[T]
    comprobar(ok_expl, f"N[T][O] para los {len(tipos3)} tipos de rango <= 3: fórmula = enumeración explícita "
                       f"({nOX} órbitas de X y {nOY} de Y)")
    # doble conteo con los bitsets de Y:  |O| N[T][O] = |T| #{pi en O : tau0 <= pi}
    ok_dc = True
    for T in tipos3:
        ids = [IDX[e] for e in aristas_bosque(expl[T][0])]
        for o in range(nOY):
            if ids:
                x = bits[o][ids[0]]
                for e in ids[1:]:
                    x &= bits[o][e]
                cuenta = popcount(x)
            else:
                cuenta = tamY[o]
            ok_dc = ok_dc and (tamY[o] * NY3[T][o] == len(expl[T]) * cuenta)
    comprobar(ok_dc, f"doble conteo |O| N[T][O] = |T| #(pi en O: tau <= pi) con los bitsets de Y "
                     f"({len(tipos3)} x {nOY})")
    comprobar(all(sum(w[o] * NY3[T][o] for o in range(nOY)) == 0 for T in tipos3),
              f"(C3, segunda vía) sum_O peso(O) N[T][O] = 0 para los {len(tipos3)} tipos T de rango <= 3")

    EX, EY = EspacioFilas(), EspacioFilas()
    dimsX, dimsY = [], []
    for r in range(4):
        for T in tipos_de_rango(r):
            EX.agregar(NX3[T])
            EY.agregar(NY3[T])
        dimsX.append(EX.dim())
        dimsY.append(EY.dim())
    print(f"  dim V_d(X)^H (d = 0..3) = {dimsX}   (de {nOX} órbitas)")
    print(f"  dim V_d(Y)^H (d = 0..3) = {dimsY}   (de {nOY} órbitas)")
    comprobar(EX.contiene(hX_form),
              "(método 2, X) h|_X pertenece a V_3(X)^H: rango exacto sobre Q, sin usar g")
    comprobar(not EY.contiene(hY_form),
              "(método 2, Y) h|_Y NO pertenece a V_3(Y)^H: rango exacto sobre Q, sin usar mu")
    comprobar(EY.contiene(gY_form) and EX.contiene(gX_form), "coherencia: g|_X y g|_Y sí están en V_3^H")
    print("  (h|_Z es H-invariante; si fuera restricción de un polinomio p de grado <= 3 lo sería")
    print("   también del promedio de p sobre H, que es combinación de las sumas de órbita F_T.)")

    # Dimensión del cociente H-invariante por grados (sin usar h, g ni mu)
    res53 = dimensiones_de_fallo(NCOL, TCOL, (a, b), (b, a))
    print("  Por grado d = 1, 2, ...:  (dim R(X)_d^H, dim R(Y)_d^H, dim (gr I(X)_d/(gr I(X)_d ∩ gr I(Y)_d))^H)")
    print(f"     = {res53}")
    comprobar(1 + sum(r[0] for r in res53) == nOX and 1 + sum(r[1] for r in res53) == nOY,
              f"las dimensiones graduadas suman el número de órbitas ({nOX} y {nOY}): se agotan todos los grados")
    comprobar(len(res53) >= 4 and res53[3][2] >= 1,
              f"(método 3) la inclusión falla en grado 4 a nivel H-invariante: dimensión {res53[3][2]} >= 1, "
              "por rangos exactos, sin usar h, g ni mu")
    print(f"  (el JSON afirma que esa dimensión es 4; lo recalculado es {res53[3][2]})")

    # ------------------------------------------------------------------ paso 5
    titulo("5. Autocomprobación del método en casos conocidos (misma rutina de rangos)")
    print("  Ternas por grado d = 1, 2, ...: (dim R(X)_d^H, dim R(Y)_d^H, dimensión del fallo),")
    print("  con X = Pi_(b^a), Y = Pi_(a^b); se recorre hasta agotar las funciones en X y en Y.")
    print("  Con H = (S_a)^b la prueba H-invariante equivale a la inclusión completa: la imagen")
    print("  de gr I(X)_d en R(Y)_d es un S_n-submódulo, y todo irreducible de R(Y) = h_b[h_a]")
    print("  (sumando directo de h_a^b) tiene invariantes no nulos bajo (S_a)^b.")
    ok_b2 = True
    casos_b2 = ([(3, 2, 6, 1)] + [(aa, 2, 2, aa) for aa in range(3, 8)]
                + [(3, 2, 3, 2), (4, 2, 4, 2), (5, 2, 5, 2)])
    for (aa, bb, ncol, tcol) in casos_b2:
        res = dimensiones_de_fallo(ncol, tcol, (aa, bb), (bb, aa))
        nombre = "trivial" if tcol == 1 else f"(S_{tcol})^{ncol}"
        print(f"  (a,b) = ({aa},{bb}), H = {nombre}: {res}")
        ok_b2 = ok_b2 and all(r[2] == 0 for r in res)
    comprobar(ok_b2, "casos b = 2 (demostrados en el artículo), a = 3..7: el método da fallo 0 en todos los grados")
    # Inclusión invertida para n = 6: debe fallar exactamente en la componente S^(2,2,2)
    # (dimensión 5; un único invariante bajo (S_2)^3; ninguno bajo (S_3)^2).
    res_inv = {nombre: dimensiones_de_fallo(ncol, tcol, (2, 3), (3, 2))
               for nombre, ncol, tcol in [("trivial", 6, 1), ("(S_2)^3", 3, 2), ("(S_3)^2", 2, 3)]}
    for nombre, res in res_inv.items():
        print(f"  inclusión invertida, n = 6 (gr I(Pi_(3^2)) ⊆ gr I(Pi_(2^3))?), H = {nombre}: {res}")
    comprobar([sum(r[2] for r in res_inv[k]) for k in ("trivial", "(S_2)^3", "(S_3)^2")] == [5, 1, 0],
              "control: con la inclusión invertida el método SÍ detecta la violación; dimensiones "
              "5, 1, 0 = dim S^(2,2,2) y sus invariantes bajo (S_2)^3 y (S_3)^2")
    res43 = dimensiones_de_fallo(3, 4, (4, 3), (3, 4))
    print(f"  (a,b) = (4,3), H = (S_4)^3: {res43}")
    print("  (subproducto, no auditado con la redundancia del caso (5,3): el método no encuentra")
    print("   violación para (4,3) en ningún grado.)")

    titulo("6. Conclusión")
    print("  h = tau(h+g) con h+g en I(X)            =>  h en gr I(Pi_(3^5))")
    print("  mu anula V_3(Y) y mu(h|_Y) != 0          =>  h fuera de gr I(Pi_(5^3))")
    print("  => gr I(Pi_(3^5)) no está contenido en gr I(Pi_(5^3)), con a = 5 >= b = 3.")


def main():
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    try:
        ejecutar()
    except Rechazo as e:
        print(f"VEREDICTO: RECHAZADO {' '.join(str(e).split())}")
        sys.exit(1)
    except Exception as e:                                   # cualquier error => no se confirma
        import traceback
        traceback.print_exc(file=sys.stdout)
        print(f"VEREDICTO: RECHAZADO error interno del verificador ({type(e).__name__}: {' '.join(str(e).split())})")
        sys.exit(2)
    print(f"  tiempo total: {time.time() - T0:.1f} s")
    if FALLOS:
        extra = f" (y {len(FALLOS) - 1} comprobaciones fallidas mas)" if len(FALLOS) > 1 else ""
        print(f"VEREDICTO: RECHAZADO {' '.join(FALLOS[0].split())}{extra}")
        sys.exit(1)
    print("VEREDICTO: CONFIRMADO")
    sys.exit(0)


if __name__ == "__main__":
    main()
