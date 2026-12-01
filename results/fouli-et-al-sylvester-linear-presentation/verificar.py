#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verificar.py  --  verificación independiente (árbitro escéptico).

Afirmación a comprobar: el objeto de contraejemplo.json (AG(3,3) como matroide vectorial
sobre F_3) es contraejemplo a la conjetura

    M simple, |E| >= 3, GMA(M) cuadrática
        ==>  [ GMA(M) linealmente presentada  <=>  M de Sylvester ].

Del archivo SOLO se usa la descripción del objeto (cuerpo de representación y lista de
vectores). Todo lo demás se recalcula desde cero:

  1. matroide (rango por eliminación gaussiana exacta en F_3), simplicidad, retículo de
     flats (dos métodos: clausura lineal y geometría afín explícita);
  2. propiedad de Sylvester (dos métodos: circuitos de 3 elementos por fuerza bruta y
     tamaño de las rectas);
  3. cuadraticidad de I_M (dos métodos: conteo combinatorio exacto de S/<(I_M)_2>, válido
     en todo cuerpo, y anulación de beta_{1,j}, j = 3,4,5, por homología de Koszul mod p);
  4. no presentación lineal: certificado PROPIO (z, w), z ciclo y w cociclo ENTEROS del
     complejo de Koszul K(x_1..x_n) (x) GMA(M) en grado interno 4, comprobados sobre el
     complejo COMPLETO (sin descomposiciones) con aritmética entera exacta, y w(z) != 0
     ==>  beta_{2,4}(S/I_M) >= 1 sobre Q (y sobre F_p para p que no divida w(z)).
     Además: valor exacto de beta_{2,4} sobre Q (cota inferior por certificados, cota
     superior por rangos módulo p), y comprobaciones en característica 2 y 3.

El certificado (w, z) que trae el archivo se comprueba aparte como dato NO fiable y no
interviene en el veredicto.

Uso:  uv run python verificar.py
"""
import itertools
import json
import math
import sys
import time
from collections import defaultdict
from fractions import Fraction

import numpy as np
import sympy

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:  # pragma: no cover
    pass

T0 = time.time()


def log(*args):
    print(*args, flush=True)


def seccion(titulo):
    log("")
    log("-" * 78)
    log(f"[{time.time() - T0:7.1f} s] {titulo}")
    log("-" * 78)


class Rechazo(Exception):
    pass


def exige(cond, motivo):
    if not cond:
        raise Rechazo(motivo)


def popcount(x):
    return bin(x).count("1")


# =============================================================================
# Álgebra lineal exacta y modular
# =============================================================================

def rango_mod(filas, q):
    """Rango sobre F_q (q primo) de una lista de vectores enteros. Exacto."""
    M = [[x % q for x in f] for f in filas]
    if not M:
        return 0
    m, nc = len(M), len(M[0])
    r = 0
    for c in range(nc):
        k = next((i for i in range(r, m) if M[i][c]), None)
        if k is None:
            continue
        M[r], M[k] = M[k], M[r]
        inv = pow(M[r][c], q - 2, q)
        M[r] = [(x * inv) % q for x in M[r]]
        for i in range(m):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f * y) % q for x, y in zip(M[i], M[r])]
        r += 1
        if r == m:
            break
    return r


def span_mod(vectores, q, dim):
    """Conjunto de todas las combinaciones lineales sobre F_q (subespacio generado)."""
    S = {(0,) * dim}
    for v in vectores:
        v = tuple(x % q for x in v)
        if v in S:
            continue
        S = {tuple((s[k] + c * v[k]) % q for k in range(dim)) for s in S for c in range(q)}
    return S


def rango_np(M, p):
    """Rango exacto sobre F_p (p primo < 2^30) de una matriz entera (eliminación gaussiana)."""
    A = np.array(M, dtype=np.int64) % p
    if A.ndim != 2 or A.size == 0:
        return 0
    m, n = A.shape
    if m > n:
        A = np.ascontiguousarray(A.T)
        m, n = n, m
    r = 0
    for c in range(n):
        if r == m:
            break
        nz = np.flatnonzero(A[r:, c])
        if nz.size == 0:
            continue
        k = r + int(nz[0])
        if k != r:
            A[[r, k]] = A[[k, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r, c:] = (A[r, c:] * inv) % p
        filas = r + 1 + np.flatnonzero(A[r + 1:, c])
        if filas.size:
            A[filas, c:] = (A[filas, c:] - A[filas, c][:, None] * A[r, c:][None, :]) % p
        r += 1
    return r


def rref_np(M, p):
    """Forma escalonada reducida exacta sobre F_p. Devuelve (filas no nulas, columnas pivote)."""
    A = np.array(M, dtype=np.int64) % p
    m, n = A.shape
    piv = []
    r = 0
    for c in range(n):
        if r == m:
            break
        nz = np.flatnonzero(A[r:, c])
        if nz.size == 0:
            continue
        k = r + int(nz[0])
        if k != r:
            A[[r, k]] = A[[k, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r, c:] = (A[r, c:] * inv) % p
        filas = np.flatnonzero(A[:, c])
        filas = filas[filas != r]
        if filas.size:
            A[filas, c:] = (A[filas, c:] - A[filas, c][:, None] * A[r, c:][None, :]) % p
        piv.append(c)
        r += 1
    return A[:r], piv


def rref_frac(filas):
    """Forma escalonada reducida exacta sobre Q (Fractions)."""
    A = [[Fraction(x) for x in f] for f in filas]
    m = len(A)
    n = len(A[0]) if m else 0
    piv = []
    r = 0
    for c in range(n):
        if r == m:
            break
        k = next((i for i in range(r, m) if A[i][c] != 0), None)
        if k is None:
            continue
        A[r], A[k] = A[k], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    return A[:r], piv


def det_frac(filas):
    """Determinante exacto sobre Q."""
    A = [[Fraction(x) for x in f] for f in filas]
    n = len(A)
    det = Fraction(1)
    for c in range(n):
        k = next((i for i in range(c, n) if A[i][c] != 0), None)
        if k is None:
            return Fraction(0)
        if k != c:
            A[c], A[k] = A[k], A[c]
            det = -det
        det *= A[c][c]
        for i in range(c + 1, n):
            if A[i][c] != 0:
                f = A[i][c] / A[c][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return det


def crt(residuos):
    """Teorema chino del resto: [(p, a)] -> (x, m)."""
    x, m = 0, 1
    for p, a in residuos:
        t = ((a - x) * pow(m, -1, p)) % p
        x += m * t
        m *= p
    return x % m, m


def reconstruccion_racional(a, m):
    """n/d con n = a*d (mod m), |n|, d <= sqrt(m/2); None si no existe."""
    a %= m
    cota = math.isqrt(m // 2)
    r0, r1, s0, s1 = m, a, 0, 1
    while r1 > cota:
        cc = r0 // r1
        r0, r1 = r1, r0 - cc * r1
        s0, s1 = s1, s0 - cc * s1
    if s1 == 0 or abs(s1) > cota:
        return None
    if s1 < 0:
        r1, s1 = -r1, -s1
    if math.gcd(r1, s1) != 1:
        return None
    return Fraction(r1, s1)


def a_enteros(v):
    """Escala un vector disperso de Fractions a enteros primitivos."""
    den = 1
    for x in v.values():
        den = den * x.denominator // math.gcd(den, x.denominator)
    w = {k: int(x * den) for k, x in v.items() if x != 0}
    g = 0
    for x in w.values():
        g = math.gcd(g, x)
    return {k: x // g for k, x in w.items()} if g > 1 else w


def nucleo_Q(A, max_primos=12):
    """Base exacta de ker_Q(A) (A entera, numpy) por RREF modular + CRT + reconstrucción
    racional; cada vector se verifica EXACTAMENTE (A v = 0 en enteros). Como además
    rango_Q(A) >= rango_p(A) = número de pivotes, la base obtenida genera todo ker_Q(A) y
    rango_Q(A) queda determinado exactamente. Devuelve (base, rango_Q)."""
    m, n = A.shape
    filas = [[(int(c), int(A[r, c])) for c in np.flatnonzero(A[r])] for r in range(m)]

    def anula(v):
        return all(sum(a * v.get(c, 0) for c, a in fila) == 0 for fila in filas)

    p = 2 ** 30
    piv_ref, datos = None, []
    for _ in range(max_primos):
        p = int(sympy.prevprime(p))
        R, piv = rref_np(A, p)
        if piv_ref is None or len(piv) > len(piv_ref) or (len(piv) == len(piv_ref) and piv < piv_ref):
            piv_ref, datos = piv, []
        if piv != piv_ref:
            continue
        datos.append((p, R))
        piv_set = set(piv_ref)
        libres = [c for c in range(n) if c not in piv_set]
        base, ok = [], True
        for f in libres:
            v = {f: Fraction(1)}
            for i, c in enumerate(piv_ref):
                x, mod = crt([(pp, int(RR[i, f])) for pp, RR in datos])
                fr = reconstruccion_racional(-x, mod)
                if fr is None:
                    ok = False
                    break
                if fr != 0:
                    v[c] = fr
            if not ok:
                break
            vi = a_enteros(v)
            if not anula(vi):
                ok = False
                break
            base.append(vi)
        if ok:
            return base, len(piv_ref)
    raise Rechazo("no se pudo reconstruir exactamente el núcleo racional (error interno)")


# =============================================================================
# Matroide vectorial y retículo de flats
# =============================================================================

class Matroide:
    def __init__(self, vecs, q):
        self.q = q
        self.vecs = [tuple(x % q for x in v) for v in vecs]
        self.n = len(self.vecs)
        self.dim = len(self.vecs[0])
        self.r = rango_mod(self.vecs, q)
        self._reticulo()

    def rango(self, elems):
        return rango_mod([self.vecs[e] for e in elems], self.q) if elems else 0

    def clausura(self, elems):
        S = span_mod([self.vecs[e] for e in elems], self.q, self.dim)
        return sum(1 << e for e in range(self.n) if self.vecs[e] in S)

    def puntos(self, mascara):
        return [e for e in range(self.n) if mascara >> e & 1]

    def _reticulo(self):
        n = self.n
        F0 = self.clausura([])
        flats, frk, fidx = [F0], [0], {F0: 0}
        join = {}
        frontera = [0]
        while frontera:
            nueva = []
            for fi in frontera:
                F = flats[fi]
                pts = self.puntos(F)
                fila = []
                for e in range(n):
                    if F >> e & 1:
                        fila.append(fi)
                        continue
                    G = self.clausura(pts + [e])
                    if G not in fidx:
                        fidx[G] = len(flats)
                        flats.append(G)
                        frk.append(frk[fi] + 1)
                        nueva.append(fidx[G])
                    if frk[fidx[G]] != frk[fi] + 1:
                        raise Rechazo("retículo inconsistente: cl(F u e) no cubre a F")
                    fila.append(fidx[G])
                join[fi] = fila
            frontera = nueva
        self.flats, self.frk, self.fidx = flats, frk, fidx
        self.joinpt = [join[i] for i in range(len(flats))]
        self.vacio = 0
        self.total = fidx[(1 << n) - 1]

    def flats_de_rango(self, k):
        return [f for f in range(len(self.flats)) if self.frk[f] == k]

    def cl_de(self, elems):
        G = self.vacio
        for a in elems:
            G = self.joinpt[G][a]
        return G


# =============================================================================
# Complejo de Koszul  K(x_1..x_n) (x)_S GMA(M)
#   base: e_A (x) y_F, A subconjunto ordenado, F flat; grado interno |A| + rk F
#   d(e_{a_0}^...^e_{a_{i-1}} (x) y_F) = sum_s (-1)^s e_{A - a_s} (x) x_{a_s} y_F,
#   x_a y_F = y_{cl(F u a)} si a no está en F, y 0 si a está en F.
# =============================================================================

def d_koszul(M, A, F):
    Fm = M.flats[F]
    res = []
    for s, a in enumerate(A):
        if not (Fm >> a) & 1:
            res.append((-1 if s & 1 else 1, (A[:s] + A[s + 1:], M.joinpt[F][a])))
    return res


def clausura_AF(M, A, F):
    G = F
    for a in A:
        G = M.joinpt[G][a]
    return G


def base_koszul(M, i, j, G=None):
    """Base de K_{i,j} = Lambda^i V (x) R_{j-i}; si G se da, solo la componente cl(A u F) = G."""
    k = j - i
    if i < 0 or k < 0 or k > M.r or i > M.n:
        return []
    flats_k = M.flats_de_rango(k)
    if G is None:
        pts = list(range(M.n))
    else:
        Gm = M.flats[G]
        pts = M.puntos(Gm)
        flats_k = [f for f in flats_k if M.flats[f] & ~Gm == 0]
    out = []
    for A in itertools.combinations(pts, i):
        for f in flats_k:
            if G is None or clausura_AF(M, A, f) == G:
                out.append((A, f))
    return out


def matriz_d(M, dom, cod):
    idx = {b: k for k, b in enumerate(cod)}
    D = np.zeros((len(cod), len(dom)), dtype=np.int64)
    for col, (A, F) in enumerate(dom):
        for c, b in d_koszul(M, A, F):
            if b not in idx:
                raise Rechazo("la diferencial sale de la componente (error interno)")
            D[idx[b], col] += c
    return D


def betti_componente(M, j, G, p, ies):
    """{i: beta_{i,j}^G} sobre F_p para la componente G (G=None: complejo completo)."""
    nec = set()
    for i in ies:
        nec |= {i - 1, i, i + 1}
    bases = {i: base_koszul(M, i, j, G) for i in nec if i >= 0}
    rk = {}
    for i in sorted(nec):
        if i >= 1 and bases.get(i) and bases.get(i - 1):
            rk[i] = rango_np(matriz_d(M, bases[i], bases[i - 1]), p)
    return {i: len(bases.get(i, [])) - rk.get(i, 0) - rk.get(i + 1, 0) for i in ies}


def tabla_betti(M, p):
    """Tabla de Betti completa (sobre F_p) por el complejo de Koszul completo (matroides pequeños)."""
    tabla = {}
    for j in range(0, M.n + M.r + 1):
        bases = [base_koszul(M, i, j) for i in range(M.n + 1)]
        rk = [0] * (M.n + 2)
        for i in range(1, M.n + 1):
            if bases[i] and bases[i - 1]:
                rk[i] = rango_np(matriz_d(M, bases[i], bases[i - 1]), p)
        for i in range(M.n + 1):
            b = len(bases[i]) - rk[i] - rk[i + 1]
            if b:
                tabla[(i, j)] = b
    return tabla


def es_ciclo(M, Z, p=None):
    acc = defaultdict(int)
    for (A, F), c in Z.items():
        if c:
            for s, b in d_koszul(M, A, F):
                acc[b] += s * c
    if p:
        return all(v % p == 0 for v in acc.values())
    return all(v == 0 for v in acc.values())


def es_cociclo(M, W, i, j, p=None, base_sig=None):
    """W funcional sobre K_{i,j}: comprueba W(d u) = 0 para TODO u de la base de K_{i+1,j}."""
    if base_sig is None:
        base_sig = base_koszul(M, i + 1, j)
    for (A, F) in base_sig:
        tot = 0
        for s, b in d_koszul(M, A, F):
            tot += s * W.get(b, 0)
        if (tot % p if p else tot) != 0:
            return False
    return True


def emparejar(W, Z):
    return sum(c * W.get(b, 0) for b, c in Z.items())


# =============================================================================
# Acciones de grupo (automorfismos lineales) y reducción por caracteres
# =============================================================================

def normaliza(v, q):
    for x in v:
        if x % q:
            inv = pow(x, q - 2, q)
            return tuple((y * inv) % q for y in v)
    return None


def perm_de_matriz(M, Mat):
    tabla = {normaliza(v, M.q): e for e, v in enumerate(M.vecs)}
    g = []
    for v in M.vecs:
        w = tuple(sum(Mat[r][c] * v[c] for c in range(M.dim)) % M.q for r in range(M.dim))
        e2 = tabla.get(normaliza(w, M.q))
        if e2 is None:
            return None
        g.append(e2)
    return tuple(g) if len(set(g)) == M.n else None


def imagen_flats(M, g):
    img = []
    for F in M.flats:
        G = 0
        for e in M.puntos(F):
            G |= 1 << g[e]
        if G not in M.fidx:
            return None
        img.append(M.fidx[G])
    return img


def es_grupo(M, perms):
    S = set(perms)
    ident = tuple(range(M.n))
    if ident not in S:
        return False
    return all(tuple(g[h[e]] for e in range(M.n)) in S for g in perms for h in perms)


def traslaciones(M):
    """Traslaciones x -> x + t de AG(m,3) (vectores (1,x)), como matrices lineales de F_3^{m+1}."""
    m = M.dim - 1
    grupo = []
    for t in itertools.product(range(M.q), repeat=m):
        Mat = [[0] * M.dim for _ in range(M.dim)]
        Mat[0][0] = 1
        for k in range(1, M.dim):
            Mat[k][k] = 1
            Mat[k][0] = t[k - 1]
        g = perm_de_matriz(M, Mat)
        if g is None:
            return None
        img = imagen_flats(M, g)
        if img is None:
            return None
        grupo.append((t, g, img))
    pos = {t: k for k, (t, _, _) in enumerate(grupo)}
    for (t, g, _) in grupo:
        for (s, h, _) in grupo:
            ts = tuple((a + b) % M.q for a, b in zip(t, s))
            if grupo[pos[ts]][1] != tuple(g[h[e]] for e in range(M.n)):
                return None
    return grupo


def signo_orden(seq):
    inv = 0
    for x in range(len(seq)):
        for y in range(x + 1, len(seq)):
            if seq[x] > seq[y]:
                inv += 1
    return -1 if inv & 1 else 1


def orbitas(base, indice, grupo):
    """Órbitas (acción libre exigida): para cada u, (órbita o, elemento k, signo s) con
    g_k . rep_o = s . u."""
    N = len(base)
    orb, gi, sg = [-1] * N, [0] * N, [0] * N
    reps = []
    for i, (A, F) in enumerate(base):
        if orb[i] >= 0:
            continue
        o = len(reps)
        reps.append(i)
        for k, (_, g, img) in enumerate(grupo):
            im = [g[a] for a in A]
            j = indice[(tuple(sorted(im)), img[F])]
            if orb[j] >= 0:
                raise Rechazo("la acción del grupo no es libre sobre la base (error interno)")
            orb[j], gi[j], sg[j] = o, k, signo_orden(im)
    return reps, orb, gi, sg


def matriz_reducida(M, base_dom, reps_dom, indice_cod, info_cod, chi, p=None):
    """Matriz de d restringida a la componente isotípica del carácter chi:
    columna O = P_chi(rep_O), fila O' = P_chi(rep_O'), entrada sum_u c_u s_u chi(g_u)."""
    reps_cod, orb, gi, sg = info_cod
    D = np.zeros((len(reps_cod), len(reps_dom)), dtype=np.int64)
    for col, i in enumerate(reps_dom):
        A, F = base_dom[i]
        for c, b in d_koszul(M, A, F):
            j = indice_cod[b]
            D[orb[j], col] += c * sg[j] * chi[gi[j]]
    return D % p if p else D


def expandir(vec_orb, base, info, chi=None, inverso=False, p=None):
    """Vector reducido (por órbitas) -> cadena/funcional en la base completa.
    Cadena  Z[u] = s_u chi(g_u)^{-1} z_O ;  funcional  W[u] = s_u chi(g_u) w_O."""
    _, orb, gi, sg = info
    out = {}
    for u, b in enumerate(base):
        val = vec_orb.get(orb[u], 0)
        if val:
            x = sg[u] * val
            if chi is not None:
                cv = chi[gi[u]]
                if inverso:
                    cv = pow(cv, -1, p)
                x = (x * cv) % p
            out[b] = x
    return out


def complejo_top_reducido(M, grupo, j):
    """Bases e información de órbitas de la componente top (cl(A u F) = E) en grado j."""
    E = M.total
    base, indice, info = {}, {}, {}
    for i in range(0, j + 1):
        base[i] = base_koszul(M, i, j, E)
        indice[i] = {b: k for k, b in enumerate(base[i])}
    for i in range(1, j + 1):
        if base[i]:
            info[i] = orbitas(base[i], indice[i], grupo)
    return base, indice, info


def betti_top_por_caracteres(M, grupo, j, p, omega, ies=(1, 2)):
    """beta^top_{i,j} sobre F_p (p = 1 mod 3) sumando sobre los caracteres de las traslaciones."""
    base, indice, info = complejo_top_reducido(M, grupo, j)
    imax = max(ies) + 1
    tot = {i: 0 for i in ies}
    por_car = {}
    for c in itertools.product(range(3), repeat=M.dim - 1):
        chi = [pow(omega, sum(a * b for a, b in zip(c, t)) % 3, p) for (t, _, _) in grupo]
        trivial = not any(c)
        dim = {}
        for i in range(1, imax + 1):
            dim[i] = len(info[i][0]) if i in info else 0
        # K_0^top = {y_E} (solo si j = rk E) es fijo por el grupo: solo carácter trivial
        dim[0] = 1 if (base[0] and trivial) else 0
        rk = {}
        mats = {}
        for i in range(1, imax + 1):
            if dim[i] == 0 or dim[i - 1] == 0:
                rk[i] = 0
                continue
            if i == 1:
                D = np.zeros((1, dim[1]), dtype=np.int64)
                for col, u in enumerate(info[1][0]):
                    A, F = base[1][u]
                    for cc, b in d_koszul(M, A, F):
                        D[0, col] += cc
                D %= p
            else:
                D = matriz_reducida(M, base[i], info[i][0], indice[i - 1], info[i - 1], chi, p)
            mats[i] = D
            rk[i] = rango_np(D, p)
        for i in range(2, imax + 1):
            if i in mats and (i - 1) in mats:
                exige(not ((mats[i - 1] @ mats[i]) % p).any(), "d o d != 0 en el complejo reducido")
        por_car[c] = {i: dim[i] - rk.get(i, 0) - rk.get(i + 1, 0) for i in ies}
        for i in ies:
            tot[i] += por_car[c][i]
    return tot, por_car


# =============================================================================
# Programa principal
# =============================================================================

def main():
    # -------------------------------------------------------------------------
    seccion("1. Lectura del objeto (solo su descripción: cuerpo y vectores)")
    with open("contraejemplo.json", encoding="utf-8") as fh:
        datos = json.load(fh)
    cuerpo = datos.get("cuerpo_de_representacion")
    log(f"cuerpo de representación declarado: {cuerpo!r}")
    exige(cuerpo == "F_3", "el cuerpo de representación no es F_3 (no cubierto)")
    q = 3
    crudos = datos.get("vectores")
    exige(isinstance(crudos, list) and crudos, "no hay lista 'vectores'")
    exige(all(isinstance(v, list) and all(type(x) is int for x in v) for v in crudos),
          "algún vector no es una lista de enteros")
    dim = len(crudos[0])
    exige(all(len(v) == dim for v in crudos), "vectores de longitudes distintas")
    exige(all(0 <= x < q for v in crudos for x in v), "entradas fuera de {0,1,2}")
    vecs = [tuple(v) for v in crudos]
    n = len(vecs)
    log(f"n = |E| = {n} vectores de F_3^{dim}")

    # -------------------------------------------------------------------------
    seccion("2. Matroide: rango, simplicidad y retículo de flats (dos métodos)")
    M = Matroide(vecs, q)
    log(f"rango(E) = {M.r}")
    exige(n >= 3, "|E| < 3: fuera de la hipótesis")
    lazos = [e for e in range(n) if rango_mod([vecs[e]], q) == 0]
    paralelos = [(a, b) for a, b in itertools.combinations(range(n), 2)
                 if rango_mod([vecs[a], vecs[b]], q) < 2]
    log(f"lazos: {len(lazos)}; pares paralelos: {len(paralelos)}")
    exige(not lazos and not paralelos, "el matroide no es simple")
    log("=> M es SIMPLE (sin lazos ni elementos paralelos), |E| = 27 >= 3")

    # comprobación de que el retículo calculado es correcto
    for fi, F in enumerate(M.flats):
        exige(M.rango(M.puntos(F)) == M.frk[fi], "rango de un flat inconsistente")
        exige(M.clausura(M.puntos(F)) == F, "un 'flat' no es cerrado")
    for F in M.flats:
        for G in M.flats:
            exige((F & G) in M.fidx, "la intersección de dos flats no es flat")
    # joinpt[F][a] = cl(F u a): flat que contiene F u {a} con rango rk F + [a no en F]
    for fi, F in enumerate(M.flats):
        for a in range(n):
            Gj = M.joinpt[fi][a]
            exige(M.flats[Gj] & (F | (1 << a)) == (F | (1 << a)), "joinpt no contiene F u a")
            exige(M.frk[Gj] == M.frk[fi] + (0 if F >> a & 1 else 1), "joinpt con rango erróneo")
    h = [len(M.flats_de_rango(k)) for k in range(M.r + 1)]
    log(f"flats por rango (= función de Hilbert de GMA(M)): h = {h}")
    exige(M.r == 4, "el rango no es 4")
    exige(sorted(M.puntos(M.flats[f]) for f in M.flats_de_rango(1)) == [[e] for e in range(n)],
          "los flats de rango 1 no son los puntos")

    # método 2: geometría afín explícita AG(3,3)
    X = [v[1:] for v in vecs]
    afin = all(v[0] == 1 for v in vecs) and len(set(X)) == n == 27 and dim == 4
    exige(afin, "los vectores no son exactamente los 27 puntos (1,x), x en F_3^3")
    rectas_af = {frozenset((i, j, k)) for i, j, k in itertools.combinations(range(n), 3)
                 if all((X[i][c] + X[j][c] + X[k][c]) % 3 == 0 for c in range(3))}
    planos_af = set()
    for alfa in itertools.product(range(3), repeat=3):
        if any(alfa):
            for cst in range(3):
                planos_af.add(frozenset(i for i in range(n)
                                        if sum(a * x for a, x in zip(alfa, X[i])) % 3 == cst))
    rectas_ret = {frozenset(M.puntos(M.flats[f])) for f in M.flats_de_rango(2)}
    planos_ret = {frozenset(M.puntos(M.flats[f])) for f in M.flats_de_rango(3)}
    log(f"método afín: {len(rectas_af)} rectas (x+y+z=0), {len(planos_af)} planos (a.x=c)")
    exige(rectas_af == rectas_ret, "rectas: los dos métodos discrepan")
    exige(planos_af == planos_ret, "planos: los dos métodos discrepan")
    log("=> retículo de flats confirmado por dos métodos (clausura lineal y AG(3,3) afín)")

    # -------------------------------------------------------------------------
    seccion("3. Propiedad de Sylvester (dos métodos)")
    circ3 = []
    for T in itertools.combinations(range(n), 3):
        if M.rango(list(T)) == 2 and all(M.rango(list(par)) == 2
                                         for par in itertools.combinations(T, 2)):
            circ3.append(T)
    cubiertos = {par for T in circ3 for par in itertools.combinations(T, 2)}
    sylv1 = len(cubiertos) == n * (n - 1) // 2
    tam_rectas = sorted({popcount(M.flats[f]) for f in M.flats_de_rango(2)})
    sylv2 = all(popcount(M.flats[f]) >= 3 for f in M.flats_de_rango(2))
    log(f"método 1: {len(circ3)} circuitos de 3 elementos; pares cubiertos "
        f"{len(cubiertos)}/{n * (n - 1) // 2}")
    log(f"método 2: tamaños de las rectas (flats de rango 2): {tam_rectas}")
    exige(sylv1 == sylv2, "Sylvester: los dos métodos discrepan")
    exige(sylv1, "M NO es de Sylvester")
    log("=> M es de SYLVESTER (en particular conexo: todo par de elementos está en un circuito)")

    # -------------------------------------------------------------------------
    seccion("4. GMA(M) cuadrática: conteo exacto de S/J, J = <(I_M)_2> (vale en todo cuerpo)")
    # (I_M)_2 = núcleo de S_2 -> GMA_2: x_e^2 -> 0, x_a x_b -> y_{cl{a,b}} (a != b).
    # Generado por x_e^2 y las diferencias x_a x_b - x_a' x_b' con cl{a,b} = cl{a',b'}.
    pares_por_recta = defaultdict(list)
    for a, b in itertools.combinations(range(n), 2):
        pares_por_recta[M.cl_de([a, b])].append((a, b))
    dim_I2 = n + sum(len(v) - 1 for v in pares_por_recta.values())
    log(f"dim S_2 = {n * (n + 1) // 2}, h_2 = {h[2]}, dim (I_M)_2 = {dim_I2} "
        f"(= {n * (n + 1) // 2} - {h[2]}: {dim_I2 == n * (n + 1) // 2 - h[2]})")
    exige(dim_I2 == n * (n + 1) // 2 - h[2], "dimensión de (I_M)_2 inconsistente")
    # En T = S/(x_e^2) (base: monomios libres de cuadrados x_B), J'_d está generado por
    # x_C (x_a x_b - x_a' x_b'): son binomios puros (o monomios si un término tiene
    # cuadrados), así que dim (S/J)_d = nº de clases de la relación generada que no
    # contienen un monomio anulado. Este número no depende del cuerpo.
    puntos_flat = {f: M.puntos(M.flats[f]) for f in range(len(M.flats))}
    # otros pares (como máscaras) con la misma clausura que {a,b}
    otros_pares = {}
    for pares in pares_por_recta.values():
        for (a, b) in pares:
            otros_pares[(a, b)] = [(1 << a2) | (1 << b2) for (a2, b2) in pares if (a2, b2) != (a, b)]
    cuadratica = True
    for d in range(2, M.r + 2):
        nodos = [sum(1 << e for e in B) for B in itertools.combinations(range(n), d)]
        pos = {m: i for i, m in enumerate(nodos)}
        N = len(nodos)
        padre = list(range(N + 1))  # nodo N = "cero"

        def raiz(x):
            while padre[x] != x:
                padre[x] = padre[padre[x]]
                x = padre[x]
            return x

        def une(x, y):
            rx, ry = raiz(x), raiz(y)
            if rx != ry:
                if rx == N:
                    padre[ry] = rx
                else:
                    padre[rx] = ry

        for i, B in enumerate(nodos):
            elems = [e for e in range(n) if B >> e & 1]
            for a, b in itertools.combinations(elems, 2):
                resto = B & ~((1 << a) | (1 << b))
                for m2 in otros_pares[(a, b)]:
                    if resto & m2:
                        une(i, N)
                    else:
                        une(i, pos[resto | m2])
        clases = defaultdict(list)
        for i in range(N):
            rr = raiz(i)
            if rr != N:
                clases[rr].append(i)
        dimSJ = len(clases)
        hd = h[d] if d <= M.r else 0
        # coherencia con el morfismo S/J -> GMA: cada clase no nula = conjuntos
        # independientes con la misma clausura; clases distintas -> flats distintos
        flats_clase = set()
        for rr, miembros in clases.items():
            cls = {M.cl_de([e for e in range(n) if nodos[i] >> e & 1]) for i in miembros}
            exige(len(cls) == 1, "una clase mezcla clausuras distintas")
            (fl,) = cls
            exige(M.frk[fl] == d, "una clase no nula contiene un conjunto dependiente")
            flats_clase.add(fl)
        exige(len(flats_clase) == dimSJ, "dos clases con la misma clausura")
        log(f"  d = {d}: {N} monomios libres de cuadrados, dim (S/J)_d = {dimSJ}, "
            f"dim GMA_d = {hd}")
        if dimSJ != hd:
            cuadratica = False
    exige(cuadratica, "GMA(M) NO es cuadrática: no se cumple la hipótesis")
    log("  (d <= 1: J_d = (I_M)_d = 0; d >= 6: (S/J)_d = 0 porque (S/J)_5 = 0 y S/J está")
    log("   generada en grado 1, y GMA_d = 0)  =>  J = I_M: GMA(M) es CUADRÁTICA")

    # -------------------------------------------------------------------------
    seccion("5. Pruebas de cordura del motor de Koszul en casos conocidos")
    p_big = 1000000009
    exige(sympy.isprime(p_big) and p_big % 3 == 1, "primo auxiliar incorrecto")
    U23 = Matroide([(1, 0), (0, 1), (1, 1)], 3)
    U33 = Matroide([(1, 0, 0), (0, 1, 0), (0, 0, 1)], 3)
    t23 = tabla_betti(U23, p_big)
    t23_2 = tabla_betti(U23, 2)
    t33 = tabla_betti(U33, p_big)
    log(f"U(2,3), car. 0/p grande: {dict(sorted(t23.items()))}")
    log(f"U(2,3), car. 2        : {dict(sorted(t23_2.items()))}")
    log(f"U(3,3) (booleano)      : {dict(sorted(t33.items()))}")
    exige(t23 == {(0, 0): 1, (1, 2): 5, (2, 3): 5, (3, 5): 1},
          "el motor de Koszul falla en U(2,3) (esperado 1,5,5,1 Gorenstein)")
    exige(t33 == {(0, 0): 1, (1, 2): 3, (2, 4): 3, (3, 6): 1},
          "el motor de Koszul falla en U(3,3) (esperado Koszul de x^2,y^2,z^2)")
    log("=> el motor reproduce las resoluciones conocidas (U(2,3) Gorenstein; U(3,3) intersección")
    log("   completa). Nota: en car. 2, U(2,3) tiene beta_{2,4} = 1.")

    # validación de la reducción por caracteres en AG(2,3) (denso vs reducido)
    AG2 = Matroide([(1, a, b) for a in range(3) for b in range(3)], 3)
    grupo2 = traslaciones(AG2)
    exige(grupo2 is not None and len(grupo2) == 9, "traslaciones de AG(2,3)")
    omega = None
    for x in range(2, 100):
        w0 = pow(x, (p_big - 1) // 3, p_big)
        if w0 != 1:
            omega = w0
            break
    exige(omega is not None and pow(omega, 3, p_big) == 1 and omega != 1, "raíz cúbica de 1")
    denso = betti_componente(AG2, 4, AG2.total, p_big, [1, 2])
    red, _ = betti_top_por_caracteres(AG2, grupo2, 4, p_big, omega, ies=(1, 2))
    log(f"AG(2,3), componente top en grado 4: denso {denso}, por caracteres {red}")
    exige(denso == red, "la reducción por caracteres no coincide con el cálculo denso")
    ag2 = {}
    for jj in range(3, 7):
        ag2[jj] = betti_componente(AG2, jj, None, p_big, [1, 2])
    log("AG(2,3) (informativo), complejo completo: " +
        ", ".join(f"beta_1,{jj}={ag2[jj][1]} beta_2,{jj}={ag2[jj][2]}" for jj in ag2))

    # -------------------------------------------------------------------------
    seccion("6. Complejo de Koszul de AG(3,3) en grado interno 4: parte invariante por traslaciones")
    grupo = traslaciones(M)
    exige(grupo is not None and len(grupo) == 27, "las traslaciones no son automorfismos")
    log("27 traslaciones x -> x+t verificadas como automorfismos (envían flats a flats; ley de grupo)")
    base, indice, info = complejo_top_reducido(M, grupo, 4)
    for i in range(0, 5):
        log(f"  componente top (cl(A u F) = E), K_{i},4: {len(base[i])} elementos"
            + (f", {len(info[i][0])} órbitas libres" if i in info else ""))
    uno = [1] * 27
    D1Z = np.zeros((1, len(info[1][0])), dtype=np.int64)
    for col, u in enumerate(info[1][0]):
        A, F = base[1][u]
        for cc, b in d_koszul(M, A, F):
            D1Z[0, col] += cc
    D2Z = matriz_reducida(M, base[2], info[2][0], indice[1], info[1], uno)
    D3Z = matriz_reducida(M, base[3], info[3][0], indice[2], info[2], uno)
    exige(not (D1Z @ D2Z).any() and not (D2Z @ D3Z).any(), "d o d != 0 (exacto) en la parte invariante")
    log(f"matrices enteras de la parte invariante: d1 {D1Z.shape}, d2 {D2Z.shape}, d3 {D3Z.shape};"
        " d o d = 0 exacto")
    # núcleo exacto de d2 (Q)
    R2, piv2 = rref_frac(D2Z.tolist())
    r2Q = len(piv2)
    piv2s = set(piv2)
    Zs = []
    for f in range(D2Z.shape[1]):
        if f in piv2s:
            continue
        v = {f: Fraction(1)}
        for i, c in enumerate(piv2):
            if R2[i][f] != 0:
                v[c] = -R2[i][f]
        Zs.append(a_enteros(v))
    filas2 = [[(int(c), int(D2Z[r, c])) for c in np.flatnonzero(D2Z[r])] for r in range(D2Z.shape[0])]
    exige(all(sum(a * z.get(c, 0) for c, a in fila) == 0 for z in Zs for fila in filas2),
          "núcleo de d2 mal calculado")
    # núcleo izquierdo exacto de d3 (Q)
    t1 = time.time()
    Ws, r3Q = nucleo_Q(np.ascontiguousarray(D3Z.T))
    log(f"rango_Q(d1) = 1, rango_Q(d2) = {r2Q}, rango_Q(d3) = {r3Q} (exactos; núcleo izquierdo de d3"
        f" de dimensión {len(Ws)} reconstruido y verificado en enteros, {time.time() - t1:.1f} s)")
    beta_inv_Q = D2Z.shape[1] - r2Q - r3Q
    beta1_inv_Q = D2Z.shape[0] - 1 - r2Q
    log(f"=> parte invariante: beta_2 = {beta_inv_Q}, beta_1 = {beta1_inv_Q} (sobre Q, exacto)")
    # matriz de emparejamiento cociclos x ciclos
    P = [[sum(w.get(k, 0) * x for k, x in z.items()) for z in Zs] for w in Ws]
    Pp = np.array([[x % p_big for x in fila] for fila in P], dtype=np.int64)
    rP = rango_np(Pp, p_big)
    log(f"emparejamiento (núcleo izq. de d3) x (núcleo de d2): {len(Ws)} x {len(Zs)}, "
        f"rango >= {rP} (rango mod p, cota inferior del rango sobre Q)")
    exige(rP == beta_inv_Q, "el rango del emparejamiento no coincide con beta (inconsistencia)")
    exige(beta_inv_Q >= 1, "beta_{2,4} invariante nulo: no hay sicigia no lineal en esta parte")

    # -------------------------------------------------------------------------
    seccion("7. CERTIFICADO PROPIO verificado sobre el complejo de Koszul COMPLETO (enteros exactos)")
    # elegir una submatriz no singular beta x beta del emparejamiento
    _, pivc = rref_np(Pp, p_big)
    _, pivr = rref_np(np.ascontiguousarray(Pp[:, pivc].T), p_big)
    filas_sel = pivr
    cols_sel = pivc
    exige(len(filas_sel) == len(cols_sel) == beta_inv_Q, "selección de submatriz")
    sub = [[P[a][b] for b in cols_sel] for a in filas_sel]
    det_sub = det_frac(sub)
    log(f"submatriz {len(sub)}x{len(sub)} del emparejamiento: det exacto = {det_sub}")
    exige(det_sub != 0, "submatriz singular")
    base24 = base_koszul(M, 3, 4)  # base COMPLETA de K_{3,4} (todas las componentes)
    exige(len(base24) == math.comb(n, 3) * h[1], "base de K_3,4 incompleta")
    log(f"base completa de K_3,4 = Lambda^3 V (x) R_1: {len(base24)} = C(27,3)*27 elementos")
    # d o d = 0 exacto en el complejo completo (K_4,4 -> K_2,4 y K_3,4 -> K_1,4)
    for (A, F) in base_koszul(M, 4, 4) + base24:
        acc = defaultdict(int)
        for s1, b1 in d_koszul(M, A, F):
            for s2, b2 in d_koszul(M, *b1):
                acc[b2] += s1 * s2
        exige(all(v == 0 for v in acc.values()), "d o d != 0 en el complejo completo")
    log("d o d = 0 comprobado exactamente sobre todo K_4,4 y K_3,4 del complejo completo")
    Wfull = [expandir(Ws[a], base[2], info[2]) for a in filas_sel]
    Zfull = [expandir(Zs[b], base[2], info[2]) for b in cols_sel]
    for W in Wfull:
        exige(all(len(A) == 2 and M.frk[F] == 2 for (A, F) in W), "soporte de w inválido")
        exige(es_cociclo(M, W, 2, 4, base_sig=base24), "w propio NO es cociclo (w o d3 != 0)")
    for Z in Zfull:
        exige(all(len(A) == 2 and M.frk[F] == 2 for (A, F) in Z), "soporte de z inválido")
        exige(es_ciclo(M, Z), "z propio NO es ciclo (d2 z != 0)")
    G = [[emparejar(W, Z) for Z in Zfull] for W in Wfull]
    detG = det_frac(G)
    log(f"{len(Wfull)} cociclos w_a y {len(Zfull)} ciclos z_b enteros: d2 z_b = 0 y w_a(d3 u) = 0")
    log(f"para los {len(base24)} elementos u de K_3,4, comprobado EXACTAMENTE en enteros.")
    log(f"matriz de emparejamiento w_a(z_b) sobre el complejo completo: det = {detG} "
        f"(= 27^{len(G)} * det anterior: {detG == Fraction(27) ** len(G) * det_sub})")
    exige(detG != 0, "emparejamiento singular")
    # certificado mínimo: un par (w, z) con w(z) != 0
    a0, b0 = min(((a, b) for a in range(len(G)) for b in range(len(G)) if G[a][b] != 0),
                 key=lambda ab: (abs(G[ab[0]][ab[1]]), len(Zfull[ab[1]]) + len(Wfull[ab[0]])))
    w0, z0, val0 = Wfull[a0], Zfull[b0], G[a0][b0]
    log(f"par más simple: |sop(w)| = {len(w0)}, |sop(z)| = {len(z0)}, w(z) = {val0} "
        f"= {sympy.factorint(abs(val0))} (signo {'-' if val0 < 0 else '+'})")
    log("=> z es un ciclo que NO es borde (si z = d3 v, w(z) = w(d3 v) = 0): Tor_2^S(GMA, k)_4 != 0.")
    fact_det = sympy.factorint(abs(detG.numerator))
    primos_det = sorted(fact_det.keys())
    log(f"=> beta_{{2,4}}(S/I_M) >= {len(G)} sobre Q; |det| = {fact_det}. Como w_a, z_b son enteros y")
    log("   las condiciones de ciclo/cociclo valen en Z, también beta_{2,4}(F_p) >= "
        f"{len(G)} para todo primo p no en {primos_det}.")
    log("   GMA(M) NO es linealmente presentada.")

    # -------------------------------------------------------------------------
    seccion("8. Cota superior: beta_{2,4} y beta_{1,4} módulo p en TODAS las piezas (p = 1000000009)")
    t1 = time.time()
    tot_top, por_car = betti_top_por_caracteres(M, grupo, 4, p_big, omega, ies=(1, 2))
    no_triv = {c: v for c, v in por_car.items() if any(c) and (v[1] or v[2])}
    log(f"componente top (27 caracteres): beta_1,4 = {tot_top[1]}, beta_2,4 = {tot_top[2]}; "
        f"carácter trivial {por_car[(0, 0, 0)]}; caracteres no triviales con homología: "
        f"{len(no_triv)}  ({time.time() - t1:.1f} s)")
    exige(por_car[(0, 0, 0)][2] == beta_inv_Q, "mod p y Q discrepan en la parte invariante")
    b24 = {"top": tot_top[2], "planos": 0, "rectas": 0}
    b14 = {"top": tot_top[1], "planos": 0, "rectas": 0}
    for f in M.flats_de_rango(3):
        bb = betti_componente(M, 4, f, p_big, [1, 2])
        b24["planos"] += bb[2]
        b14["planos"] += bb[1]
    for f in M.flats_de_rango(2):
        bb = betti_componente(M, 4, f, p_big, [1, 2])
        b24["rectas"] += bb[2]
        b14["rectas"] += bb[1]
    beta24_p = sum(b24.values())
    log(f"beta_2,4 mod p por componentes: {b24} -> total {beta24_p}")
    log(f"beta_1,4 mod p por componentes: {b14} -> total {sum(b14.values())}")
    exige(beta24_p >= len(G), "inconsistencia: cota superior mod p menor que la inferior sobre Q")
    if beta24_p == len(G):
        log(f"=> beta_{{2,4}}(S/I_M) = {beta24_p} EXACTAMENTE sobre Q "
            f"(>= {len(G)} por certificados; <= {beta24_p} porque rango_Q >= rango_p)")

    # -------------------------------------------------------------------------
    seccion("9. Cuadraticidad, segundo método: beta_{1,j}(F_p) = 0 para j = 3, 4, 5")
    b1 = {3: 0, 4: sum(b14.values()), 5: 0}
    for jj in (3, 5):
        for f in range(len(M.flats)):
            if M.frk[f] >= 2:
                b1[jj] += betti_componente(M, jj, f, p_big, [1])[1]
    log(f"beta_1,j sobre F_p: {b1}  (beta_1,j(Q) <= beta_1,j(F_p))")
    exige(all(v == 0 for v in b1.values()), "beta_{1,j} != 0: contradice la cuadraticidad (inconsistencia)")
    log("=> I_M no tiene generadores mínimos de grado 3, 4, 5 (sobre Q y F_p): coincide con el punto 4")

    # -------------------------------------------------------------------------
    seccion("10. (Informativo) Características pequeñas")
    # car. 2: cada recta aporta homología; certificado mod 2 sobre el complejo completo
    L = M.flats_de_rango(2)[0]
    a, b, c3 = puntos_flat[L]
    z2 = {((a, b), L): 1}
    w2 = {((a, b), L): 1, ((a, c3), L): 1, ((b, c3), L): 1}
    ok2 = es_ciclo(M, z2, 2) and es_cociclo(M, w2, 2, 4, p=2, base_sig=base24) and emparejar(w2, z2) % 2
    log(f"car. 2: z = e_ab (x) y_L, w = suma de los e_xy (x) y_L de una recta: certificado mod 2 "
        f"{'VÁLIDO' if ok2 else 'no válido'}  -> beta_2,4(F_2) >= 1")
    log(f"        (también U(2,3) da beta_2,4 = {t23_2.get((2, 4), 0)} en car. 2: allí la conjetura ya falla)")
    # car. 3: grupo cíclico de orden 26 (Singer de orden 13 x {+-1}), orden primo con 3
    res3 = None
    try:
        C = [[0, 0, 1], [1, 0, 1], [0, 1, 0]]  # compañera de x^3 - x - 1 (irreducible en F_3)

        def mul(X1, Y1):
            return [[sum(X1[i][k] * Y1[k][j] for k in range(3)) % 3 for j in range(3)] for i in range(3)]

        def potencia(X1, e):
            R1 = [[int(i == j) for j in range(3)] for i in range(3)]
            for _ in range(e):
                R1 = mul(R1, X1)
            return R1
        I3 = potencia(C, 0)
        hgen = C if potencia(C, 13) == I3 else mul(C, C)
        exige(potencia(hgen, 13) == I3 and hgen != I3, "elemento de orden 13")
        grupo3 = []
        for k in range(13):
            Hk = potencia(hgen, k)
            for eps in (0, 1):
                s = 2 if eps else 1
                Mat = [[1, 0, 0, 0]] + [[0] + [(s * x) % 3 for x in fila] for fila in Hk]
                g = perm_de_matriz(M, Mat)
                img = imagen_flats(M, g) if g else None
                exige(img is not None, "elemento de C26 no es automorfismo")
                grupo3.append((eps, g, img))
        exige(es_grupo(M, [g for _, g, _ in grupo3]) and len({g for _, g, _ in grupo3}) == 26,
              "C26 no es grupo")
        info3 = {i: orbitas(base[i], indice[i], grupo3) for i in (1, 2, 3)}
        res3 = None
        for nombre, chi3 in (("trivial", [1] * 26), ("signo", [2 if e else 1 for e, _, _ in grupo3])):
            E2 = matriz_reducida(M, base[2], info3[2][0], indice[1], info3[1], chi3, 3)
            E3 = matriz_reducida(M, base[3], info3[3][0], indice[2], info3[2], chi3, 3)
            exige(not ((E2 @ E3) % 3).any(), "d o d != 0 mod 3")
            r2_3, r3_3 = rango_np(E2, 3), rango_np(E3, 3)
            beta3 = E2.shape[1] - r2_3 - r3_3
            log(f"car. 3, carácter {nombre} de C26 ({E2.shape[1]} órbitas): beta_2,4 = {beta3}")
            if beta3 > 0 and res3 is None:
                Rz, pz = rref_np(E2, 3)
                libz = [f for f in range(E2.shape[1]) if f not in set(pz)]
                Rw, pw = rref_np(np.ascontiguousarray(E3.T), 3)
                libw = [f for f in range(E3.shape[0]) if f not in set(pw)]

                def vec_nucleo(R_, piv_, f):
                    v = {f: 1}
                    for i, cc in enumerate(piv_):
                        if R_[i, f]:
                            v[cc] = (-int(R_[i, f])) % 3
                    return v
                Zc = [vec_nucleo(Rz, pz, f) for f in libz]
                Wc = [vec_nucleo(Rw, pw, f) for f in libw]
                hallado = None
                for wv in Wc:
                    for zv in Zc:
                        if sum(x * zv.get(k, 0) for k, x in wv.items()) % 3:
                            hallado = (wv, zv)
                            break
                    if hallado:
                        break
                if hallado:
                    Wf = expandir(hallado[0], base[2], info3[2], chi=chi3, inverso=False, p=3)
                    Zf = expandir(hallado[1], base[2], info3[2], chi=chi3, inverso=True, p=3)
                    ok3 = es_ciclo(M, Zf, 3) and es_cociclo(M, Wf, 2, 4, p=3, base_sig=base24)
                    v3 = emparejar(Wf, Zf) % 3
                    res3 = ok3 and v3 != 0
                    log(f"car. 3: certificado mod 3 sobre el complejo completo: "
                        f"{'VÁLIDO' if res3 else 'no válido'} (w(z) = {v3} mod 3) -> beta_2,4(F_3) >= 1")
        if res3 is None:
            log("car. 3: no se obtuvo certificado con estos caracteres (sin conclusión en car. 3)")
    except Rechazo as e:
        log(f"car. 3: comprobación no concluyente ({e})")

    # -------------------------------------------------------------------------
    seccion("11. (Informativo, NO decisivo) Certificado (w, z) que trae el archivo")
    try:
        cert = datos.get("certificado", {})

        def lee(entradas):
            out = {}
            for a_, b_, pts, val in entradas:
                F = M.fidx.get(sum(1 << e for e in pts))
                if F is None or M.frk[F] != 2 or a_ == b_:
                    return None
                key = ((min(a_, b_), max(a_, b_)), F)
                out[key] = out.get(key, 0) + (val if a_ < b_ else -val)
            return out
        Wa, Za = lee(cert.get("w_entradas", [])), lee(cert.get("z_entradas", []))
        if Wa is None or Za is None:
            log("certificado del archivo mal formado (soporte fuera de la base)")
        else:
            okw = es_cociclo(M, Wa, 2, 4, base_sig=base24)
            okz = es_ciclo(M, Za)
            log(f"w del archivo es cociclo: {okw}; z del archivo es ciclo: {okz}; "
                f"w(z) recalculado = {emparejar(Wa, Za)}")
    except Exception as e:  # noqa: BLE001
        log(f"no se pudo comprobar el certificado del archivo: {e}")

    # -------------------------------------------------------------------------
    seccion("RESUMEN")
    log("Hipótesis: M = matroide vectorial de los 27 vectores (1,x) de F_3^4 = AG(3,3);")
    log("  simple, |E| = 27 >= 3, rango 4; GMA(M) cuadrática (conteo exacto, todo cuerpo).")
    log("Sylvester: sí (las 117 rectas tienen 3 puntos).")
    log(f"Conclusión de la conjetura: exigiría beta_2,j = 0 para j != 3; pero beta_2,4 >= {len(G)} sobre Q")
    log(f"  y sobre F_p para todo p no en {primos_det} (certificados enteros propios verificados en el")
    log(f"  complejo completo); beta_2,4 = {beta24_p} exactamente sobre Q (cota superior mod 1000000009).")
    log(f"  Car. 3 (informativo): certificado mod 3 {'VÁLIDO' if res3 else 'no obtenido'}.")
    log("Ningún número del archivo (salvo los vectores) se ha usado para decidir.")
    log(f"Tiempo total: {time.time() - T0:.1f} s")
    return True


if __name__ == "__main__":
    try:
        main()
    except Rechazo as e:
        log(f"VEREDICTO: RECHAZADO {e}")
        sys.exit(1)
    except Exception as e:  # noqa: BLE001
        log(f"VEREDICTO: RECHAZADO error interno del verificador: {type(e).__name__}: {e}")
        sys.exit(2)
    log("VEREDICTO: CONFIRMADO")
    sys.exit(0)
