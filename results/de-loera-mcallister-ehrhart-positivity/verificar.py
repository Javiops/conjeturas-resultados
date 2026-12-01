#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Verificación independiente (árbitro escéptico) del supuesto contraejemplo guardado en
contraejemplo.json a la conjetura de positividad de Ehrhart para multiplicidades tensoriales
estiradas (King–Tollu–Toumazet en tipo A; extendida por De Loera–McAllister 2006 a B, C, D):

    g de tipo A_n, B_n, C_n o D_n, λ, μ, ν dominantes  ==>  todos los coeficientes de cada
    polinomio constituyente del cuasipolinomio (de periodo mínimo) t -> c_{tλ,tν}^{tμ} son >= 0.

Del JSON solo se usa la DESCRIPCIÓN del objeto (álgebra, convención, λ, ν, μ). Ningún número
calculado por el proponente se usa como dato: todo se recalcula desde cero con aritmética
entera/racional exacta, por cuatro vías independientes:

  M1  Brauer–Klimyk (Racah–Speiser) + multiplicidades de pesos por la fórmula de Freudenthal
      (maquinaria genérica en coordenadas de Dynkin; grupo de Weyl generado por reflexiones).
  M2  Brauer–Klimyk en coordenadas ε con el grupo hiperoctaédrico escrito explícitamente
      + multiplicidades contando tablas simplécticas de King (ramificación Sp(2k) -> Sp(2k-2)).
  M3  Fórmula de Steinberg (doble suma sobre W) + función de partición de Kostant (PD exacta).
  M4  Término constante (integración de Weyl): c = CT[ χ_λ χ_ν χ_μ ∏_{α>0} (1 - e^{-α}) ],
      con caracteres de King; no usa el grupo de Weyl ni ρ.

La decisión final usa un argumento independiente del periodo (Ehrhart + propiedad de semigrupo).
"""
import itertools
import json
import os
import re
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm, prod, factorial

import networkx as nx
import numpy as np
import sympy as sp

import traceback

try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass


def _gancho_excepciones(tipo, valor, tb):
    """Cualquier error no previsto termina con un veredicto de rechazo (código de salida 1)."""
    traceback.print_exception(tipo, valor, tb, file=sys.stdout)
    print("", flush=True)
    print(f"VEREDICTO: RECHAZADO error interno del verificador: {valor!r}", flush=True)


sys.excepthook = _gancho_excepciones

T_INICIO = time.time()
BASE = os.path.dirname(os.path.abspath(__file__))
RUTA_JSON = os.path.join(BASE, "contraejemplo.json")

T_STEINBERG = 18   # M3 para t = 1..18
T_FREUD = 8        # M1 para t = 1..8
T_KING = 4         # M2 y M4 para t = 1..4
T_PERM = 4         # M1 con los 6 órdenes de (λ, ν, μ) para t = 1..4
T_GLOBAL = 3       # descomposición completa de V_{tλ} ⊗ V_{tν} para t = 1..3


def log(msg=""):
    print(msg, flush=True)


def seccion(titulo):
    log("")
    log("=" * 78)
    log(f"{titulo}   [t = {time.time() - T_INICIO:.1f} s]")
    log("=" * 78)


def rechazar(motivo):
    log("")
    log(f"VEREDICTO: RECHAZADO {motivo}")
    sys.exit(1)


def exigir(cond, motivo):
    if not cond:
        rechazar(motivo)


# =============================================================================
# Utilidades de matrices enteras pequeñas
# =============================================================================
def matmul(A, B):
    m, p = len(B), len(B[0])
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p))
                 for i in range(len(A)))


def matvec(A, x):
    return tuple(sum(a * b for a, b in zip(fila, x)) for fila in A)


def simples_bourbaki(tipo, n):
    """Raíces simples (numeración de Bourbaki) en coordenadas ε de R^n."""
    S = []
    for i in range(n - 1):
        v = [0] * n
        v[i], v[i + 1] = 1, -1
        S.append(v)
    v = [0] * n
    if tipo == "B":
        v[n - 1] = 1
    elif tipo == "C":
        v[n - 1] = 2
    elif tipo == "D":
        v[n - 2], v[n - 1] = 1, 1
    else:
        raise ValueError(tipo)
    S.append(v)
    return S


# =============================================================================
# Sistema de raíces genérico (pesos en coordenadas de Dynkin, siempre enteras)
# =============================================================================
class SistemaRaices:
    def __init__(self, nombre, simples):
        self.nombre = nombre
        self.S = [tuple(int(c) for c in a) for a in simples]
        self.r = r = len(self.S)
        self.d = len(self.S[0])
        # C[i][j] = <α_i, α_j^∨> = 2(α_i,α_j)/(α_j,α_j);  α_i en coord. de Dynkin = fila i
        C = [[0] * r for _ in range(r)]
        for i in range(r):
            for j in range(r):
                q = 2 * self.pe(self.S[i], self.S[j]) / self.pe(self.S[j], self.S[j])
                if q.denominator != 1:
                    raise ValueError("entero de Cartan no entero")
                C[i][j] = int(q)
        self.C = C
        self.alpha = [tuple(C[i]) for i in range(r)]
        Cs = sp.Matrix(C)
        self.detC = int(Cs.det())
        if self.detC <= 0:
            raise ValueError("det de la matriz de Cartan no positivo")
        A = Cs.adjugate()
        self.adj = [[int(A[i, j]) for j in range(r)] for i in range(r)]
        # ω_i = Σ_k (C^{-1})_{ik} α_k  (en el espacio ambiente)
        self.omega = []
        for i in range(r):
            v = [Fraction(0)] * self.d
            for k in range(r):
                coef = Fraction(self.adj[i][k], self.detC)
                for x in range(self.d):
                    v[x] += coef * self.S[k][x]
            self.omega.append(tuple(v))
        for i in range(r):
            for j in range(r):
                val = 2 * self.pe(self.omega[i], self.S[j]) / self.pe(self.S[j], self.S[j])
                if val != (1 if i == j else 0):
                    raise ValueError("pesos fundamentales mal calculados")
        Gf = [[self.pe(self.omega[i], self.omega[j]) for j in range(r)] for i in range(r)]
        L = 1
        for fila in Gf:
            for g in fila:
                L = lcm(L, g.denominator)
        self.G = [[int(g * L) for g in fila] for fila in Gf]   # Gram de los ω, escalada
        self._cache_dom = {}
        self._generar_weyl()
        self._generar_raices()

    @staticmethod
    def pe(u, v):
        return sum((Fraction(x) * Fraction(y) for x, y in zip(u, v)), Fraction(0))

    # ---------------- grupo de Weyl ----------------
    def _generar_weyl(self):
        r = self.r
        I = tuple(tuple(1 if a == b else 0 for b in range(r)) for a in range(r))
        gens = []
        for i in range(r):            # s_i(x) = x - x_i α_i
            M = [[1 if a == b else 0 for b in range(r)] for a in range(r)]
            for a in range(r):
                M[a][i] -= self.alpha[i][a]
            gens.append(tuple(tuple(f) for f in M))
        self.gens = gens
        largo = {I: 0}
        frontera = [I]
        while frontera:            # BFS en el grafo de Cayley: distancia = longitud
            nueva = []
            for w in frontera:
                for s in gens:
                    w2 = matmul(s, w)
                    if w2 not in largo:
                        largo[w2] = largo[w] + 1
                        nueva.append(w2)
            frontera = nueva
        self.W = [(w, -1 if l % 2 else 1) for w, l in largo.items()]

    def _generar_raices(self):
        raices = set()
        for w, _ in self.W:
            for a in self.alpha:
                raices.add(matvec(w, a))
        self.raices = raices
        pos = []
        for b in raices:
            c = self.coords_simples(b)
            if any(x.denominator != 1 for x in c):
                raise ValueError("raíz con coordenadas simples no enteras")
            if all(x >= 0 for x in c):
                pos.append(b)
            elif not all(x <= 0 for x in c):
                raise ValueError("raíz ni positiva ni negativa")
        self.pos = sorted(pos)
        self.pos_simples = [self.coords_simples_int(a) for a in self.pos]

    # ---------------- utilidades ----------------
    def ip(self, x, y):
        G, r = self.G, self.r
        return sum(x[a] * sum(G[a][b] * y[b] for b in range(r)) for a in range(r))

    def coords_simples(self, x):
        r = self.r
        return tuple(Fraction(sum(x[a] * self.adj[a][j] for a in range(r)), self.detC)
                     for j in range(r))

    def coords_simples_int(self, x):
        r = self.r
        out = []
        for j in range(r):
            s = sum(x[a] * self.adj[a][j] for a in range(r))
            if s % self.detC:
                return None
            out.append(s // self.detC)
        return tuple(out)

    def a_ambiente(self, x):
        v = [Fraction(0)] * self.d
        for i in range(self.r):
            for k in range(self.d):
                v[k] += x[i] * self.omega[i][k]
        return tuple(v)

    def de_ambiente(self, v):
        out = []
        for j in range(self.r):
            q = 2 * self.pe(v, self.S[j]) / self.pe(self.S[j], self.S[j])
            assert q.denominator == 1
            out.append(int(q))
        return tuple(out)

    def dominar(self, x):
        """Representante dominante de la W-órbita de x y paridad del nº de reflexiones."""
        res = self._cache_dom.get(x)
        if res is not None:
            return res
        y = list(x)
        par = 0
        r = self.r
        while True:
            for i in range(r):
                if y[i] < 0:
                    c = y[i]
                    ai = self.alpha[i]
                    for j in range(r):
                        y[j] -= c * ai[j]
                    par ^= 1
                    break
            else:
                break
        res = (tuple(y), par)
        self._cache_dom[x] = res
        return res

    def orbita(self, b):
        return {matvec(w, b) for w, _ in self.W}

    def dimension(self, lam):
        lr = tuple(x + 1 for x in lam)
        rho = (1,) * self.r
        num = den = 1
        for a in self.pos:
            num *= self.ip(lr, a)
            den *= self.ip(rho, a)
        if num % den:
            raise RuntimeError("fórmula de Weyl no entera")
        return num // den

    # ---------------- M1: Freudenthal ----------------
    def freudenthal(self, lam):
        """dict: peso dominante -> multiplicidad en V_lam (aritmética entera exacta)."""
        r = self.r
        lam = tuple(lam)
        dom = {lam}
        pila = [lam]
        while pila:
            b = pila.pop()
            for a in self.pos:
                c = tuple(b[i] - a[i] for i in range(r))
                if min(c) >= 0 and c not in dom:
                    dom.add(c)
                    pila.append(c)
        altura = {b: sum(self.coords_simples(tuple(lam[i] - b[i] for i in range(r)))) for b in dom}
        orden = sorted(dom, key=lambda b: altura[b])
        lr = tuple(x + 1 for x in lam)
        nlr = self.ip(lr, lr)
        nl = self.ip(lam, lam)
        datos = []
        for a in self.pos:
            Ga = tuple(sum(self.G[i][j] * a[j] for j in range(r)) for i in range(r))
            datos.append((a, Ga, self.ip(a, a)))
        mult = {}
        for b in orden:
            if b == lam:
                mult[b] = 1
                continue
            br = tuple(x + 1 for x in b)
            den = nlr - self.ip(br, br)
            if den <= 0:
                raise RuntimeError("denominador de Freudenthal no positivo")
            bb = self.ip(b, b)
            num = 0
            for a, Ga, aa in datos:
                g = list(b)
                ga = sum(g[i] * Ga[i] for i in range(r))
                gg = bb
                while True:
                    gg = gg + 2 * ga + aa          # (g+α, g+α)
                    ga = ga + aa                   # (g+α, α)
                    g = [g[i] + a[i] for i in range(r)]
                    if ga > 0 and gg > nl:         # fuera de la bola (λ,λ) y alejándose
                        break
                    d, _ = self.dominar(tuple(g))
                    m = mult.get(d)
                    if m is None:
                        if d in dom:
                            raise RuntimeError("orden de Freudenthal violado")
                        m = 0
                    num += ga * m
            num *= 2
            if num % den:
                raise RuntimeError("Freudenthal da un valor no entero")
            mult[b] = num // den
            if mult[b] <= 0:
                raise RuntimeError("peso dominante <= λ con multiplicidad nula")
        return mult

    def suma_dimension(self, mult):
        return sum(m * len(self.orbita(b)) for b, m in mult.items())

    # ---------------- M1: Brauer–Klimyk ----------------
    def klimyk(self, lam, mu, mult_nu):
        """c_{lam,nu}^{mu} = Σ_w ε(w) m_nu(w(mu+ρ) - lam - ρ)."""
        r = self.r
        mr = tuple(x + 1 for x in mu)
        lr = tuple(x + 1 for x in lam)
        tot = 0
        for w, s in self.W:
            y = matvec(w, mr)
            d, _ = self.dominar(tuple(y[i] - lr[i] for i in range(r)))
            tot += s * mult_nu.get(d, 0)
        return tot

    def descomponer(self, lam, mult_nu):
        """Descomposición completa de V_lam ⊗ V_nu (Racah–Speiser)."""
        r = self.r
        res = defaultdict(int)
        for b, m in mult_nu.items():
            for g in self.orbita(b):
                x = tuple(lam[i] + g[i] + 1 for i in range(r))
                d, par = self.dominar(x)
                if min(d) == 0:
                    continue
                res[tuple(v - 1 for v in d)] += -m if par else m
        return {k: v for k, v in res.items() if v != 0}

    # ---------------- M3: Steinberg + Kostant ----------------
    def tabla_kostant(self, caja):
        r = self.r
        forma = tuple(c + 1 for c in caja)
        P = np.zeros(forma, dtype=object)
        P[(0,) * r] = 1
        for a in self.pos_simples:     # multiplicar por 1/(1 - x^a)
            if any(a[j] >= forma[j] for j in range(r)):
                continue
            ax = next(i for i in range(r) if a[i] > 0)
            for i in range(a[ax], forma[ax]):
                dst, src = [], []
                for j in range(r):
                    if j == ax:
                        dst.append(i)
                        src.append(i - a[ax])
                    else:
                        dst.append(slice(a[j], forma[j]))
                        src.append(slice(0, forma[j] - a[j]))
                P[tuple(dst)] += P[tuple(src)]
        return P

    def steinberg(self, lam, nu, mu, P):
        """c_{lam,nu}^{mu} = Σ_{σ,τ} ε(σ)ε(τ) K(σ(lam+ρ) + τ(nu+ρ) - (mu+2ρ))."""
        r = self.r
        lr = tuple(x + 1 for x in lam)
        nr = tuple(x + 1 for x in nu)
        obj = tuple(x + 2 for x in mu)
        A = [(matvec(w, lr), s) for w, s in self.W]
        B = [(matvec(w, nr), s) for w, s in self.W]
        forma = P.shape
        tot = 0
        for x, s1 in A:
            for y, s2 in B:
                c = self.coords_simples_int(tuple(x[i] + y[i] - obj[i] for i in range(r)))
                if c is None or min(c) < 0:
                    continue
                if any(c[i] >= forma[i] for i in range(r)):
                    raise RuntimeError("argumento fuera de la tabla de Kostant")
                tot += s1 * s2 * int(P[c])
        return tot


def kostant_fuerza_bruta(pos_simples, caja):
    r = len(caja)
    cotas = [min(caja[j] // a[j] for j in range(r) if a[j] > 0) for a in pos_simples]
    cuenta = Counter()
    for ns in itertools.product(*[range(c + 1) for c in cotas]):
        v = tuple(sum(n * a[j] for n, a in zip(ns, pos_simples)) for j in range(r))
        if all(v[j] <= caja[j] for j in range(r)):
            cuenta[v] += 1
    return cuenta


# =============================================================================
# Tipo C_n en coordenadas ε, independiente de la maquinaria genérica (M2, M4)
# =============================================================================
def caracter_king(kappa):
    """Carácter de V_kappa de sp(2n) (kappa partición con <= n partes, coordenadas ε)
    contando tablas simplécticas de King: tablas semiestándar de forma kappa en el alfabeto
    1 < 1' < 2 < 2' < ... < n < n' cuyas entradas de la fila i son >= i. Equivale a cadenas
        kappa = λ^(n) ⊇ ζ^(n) ⊇ λ^(n-1) ⊇ ... ⊇ λ^(1) ⊇ ζ^(1) ⊇ λ^(0) = ∅
    con cocientes tiras horizontales y ℓ(λ^(k)) <= k; exponente de x_k = 2|ζ^(k)| - |λ^(k)| - |λ^(k-1)|.
    Devuelve (array denso indexado por exponente + K, K)."""
    n = len(kappa)
    K = max(kappa[0], 1)
    L = 2 * K + 1
    memo = {}

    def car(k, kap):
        if k == 0:
            return np.ones((), dtype=np.int64)
        if kap in memo:
            return memo[kap]
        res = np.zeros((L,) * k, dtype=np.int64)
        sk = sum(kap)
        acum = defaultdict(Counter)
        rz = [range(kap[i + 1] if i + 1 < k else 0, kap[i] + 1) for i in range(k)]
        for z in itertools.product(*rz):
            sz = sum(z)
            rk = [range(z[i + 1], z[i] + 1) for i in range(k - 1)]
            for kp in itertools.product(*rk):
                acum[kp][2 * sz - sk - sum(kp)] += 1
        for kp, cnt in acum.items():
            sub = car(k - 1, kp)
            for e, c in cnt.items():
                if not -K <= e <= K:
                    raise RuntimeError("exponente fuera de rango")
                res[..., e + K] += c * sub
        memo[kap] = res
        return res

    return car(n, tuple(kappa)), K


def grupo_hiperoctaedrico(n):
    """Permutaciones con signo: (g x)_i = s_i x_{π(i)}, con ε(g) = det = sgn(π)·∏ s_i."""
    G = []
    for perm in itertools.permutations(range(n)):
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if perm[i] > perm[j])
        for signos in itertools.product((1, -1), repeat=n):
            G.append((perm, signos, (-1) ** inv * prod(signos)))
    return G


def aplicar_hiper(g, x):
    perm, signos, _ = g
    return tuple(signos[i] * x[perm[i]] for i in range(len(x)))


def positivas_C_eps(n):
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            v = [0] * n; v[i], v[j] = 1, -1; out.append(tuple(v))
            v = [0] * n; v[i], v[j] = 1, 1; out.append(tuple(v))
        v = [0] * n; v[i] = 2; out.append(tuple(v))
    return out


def dimension_C_eps(kappa):
    n = len(kappa)
    rho = tuple(range(n, 0, -1))
    num = den = Fraction(1)
    for a in positivas_C_eps(n):
        num *= sum((kappa[i] + rho[i]) * a[i] for i in range(n))
        den *= sum(rho[i] * a[i] for i in range(n))
    q = num / den
    assert q.denominator == 1
    return int(q)


def klimyk_eps(lam_e, mu_e, chi_nu, K_nu, hiper):
    """M2: c = Σ_g ε(g) m_nu(g(mu+ρ) - lam - ρ), ρ = (n, ..., 1), m_nu por King."""
    n = len(lam_e)
    rho = tuple(range(n, 0, -1))
    mr = tuple(mu_e[i] + rho[i] for i in range(n))
    tot = 0
    for g in hiper:
        y = aplicar_hiper(g, mr)
        beta = tuple(y[i] - lam_e[i] - rho[i] for i in range(n))
        if all(-K_nu <= b <= K_nu for b in beta):
            tot += g[2] * int(chi_nu[tuple(b + K_nu for b in beta)])
    return tot


def alternante_por_producto(chi, K, positivas):
    """χ · ∏_{α>0} (1 - x^{-α}) calculado multiplicando polinomios de Laurent (dict)."""
    d = {}
    for idx in zip(*np.nonzero(chi)):
        d[tuple(int(i) - K for i in idx)] = int(chi[idx])
    for a in positivas:
        nd = dict(d)
        for e, v in d.items():
            f = tuple(e[i] - a[i] for i in range(len(e)))
            nd[f] = nd.get(f, 0) - v
        d = {e: v for e, v in nd.items() if v != 0}
    return d


def conv_punto(A, KA, B, KB, gamma):
    """Σ_a A[a] B[gamma - a] (coeficiente de x^gamma en el producto de caracteres)."""
    sa, sb = [], []
    for g in gamma:
        lo, hi = max(0, g + KA - KB), min(2 * KA, g + KA + KB)
        if lo > hi:
            return 0
        sa.append(slice(lo, hi + 1))
        sb.append(slice(g + KA + KB - hi, g + KA + KB - lo + 1))
    subA = A[tuple(sa)].astype(object)
    subB = B[tuple(sb)][(slice(None, None, -1),) * len(gamma)].astype(object)
    return int((subA * subB).sum())


def termino_constante(chi_l, K_l, chi_n, K_n, chi_m, K_m, positivas):
    """M4: c = CT[χ_λ χ_ν χ_μ ∏_{α>0}(1 - x^{-α})] (μ autodual en tipo C)."""
    E = alternante_por_producto(chi_m, K_m, positivas)
    tot = 0
    for e, coef in E.items():
        tot += coef * conv_punto(chi_l, K_l, chi_n, K_n, tuple(-x for x in e))
    return tot, E


def parsear_combinacion(expr, n):
    toks = re.findall(r"([+-]?)\s*(\d*)\s*e(\d+)", expr)
    if not toks:
        return None
    v = [0] * n
    for sg, coef, idx in toks:
        c = int(coef) if coef else 1
        k = int(idx) - 1
        if not 0 <= k < n:
            return None
        v[k] += -c if sg == "-" else c
    return v


# =============================================================================
# 1. Carga
# =============================================================================
seccion("1. Carga del objeto (solo se usa su descripción, no sus números)")
with open(RUTA_JSON, "r", encoding="utf-8") as fh:
    OBJ = json.load(fh)
log(f"Claves del JSON: {list(OBJ.keys())}")

alg = OBJ.get("algebra", "")
log(f"algebra            : {alg}")
log(f"convencion_pesos   : {OBJ.get('convencion_pesos')}")
m_tipo = re.search(r"tipo\s+([A-G])_?\{?(\d+)", alg)
exigir(m_tipo is not None, "no se reconoce el tipo del álgebra en 'algebra'")
TIPO, N = m_tipo.group(1), int(m_tipo.group(2))

# =============================================================================
# 2. Hipótesis
# =============================================================================
seccion("2. Hipótesis de la conjetura sobre el objeto")
exigir(TIPO in "ABCD", f"el tipo {TIPO}_{N} no es clásico (la conjetura solo trata A, B, C, D)")
exigir(TIPO in "BCD", "tipo A no implementado en este verificador")
exigir(N >= 2, "rango demasiado pequeño")
m_sp = re.search(r"sp_?\{?(\d+)", alg)
if m_sp:
    exigir(int(m_sp.group(1)) == 2 * N and TIPO == "C",
           f"incoherencia: '{m_sp.group(0)}' no es el álgebra de tipo {TIPO}_{N}")
    log(f"[ok] '{m_sp.group(0)}' coincide con tipo C_{N} (sp_{{2n}}, n = {N})")

SIMPLES = simples_bourbaki(TIPO, N)
declaradas = dict(re.findall(r"alpha_(\d+)\s*=\s*([^,)]*)", alg))
for k, expr in sorted(declaradas.items()):
    v = parsear_combinacion(expr, N)
    exigir(v is not None and 1 <= int(k) <= N and v == SIMPLES[int(k) - 1],
           f"la raíz simple declarada alpha_{k} = {expr.strip()} no es la de Bourbaki")
log(f"[ok] raíces simples declaradas = Bourbaki: {SIMPLES}")

RS = SistemaRaices(f"{TIPO}_{N}", SIMPLES)
orden_W = {"B": 2 ** N * factorial(N), "C": 2 ** N * factorial(N), "D": 2 ** (N - 1) * factorial(N)}[TIPO]
exigir(len(RS.W) == orden_W, "orden del grupo de Weyl incorrecto")
for w, s in RS.W:
    exigir(int(sp.Matrix(w).det()) == s, "signo de Weyl distinto del determinante")
log(f"[ok] |W| = {len(RS.W)} = {orden_W}; ε(w) = (-1)^ℓ(w) = det(w) para todo w")

n_raices = {"B": 2 * N * N, "C": 2 * N * N, "D": 2 * N * (N - 1)}[TIPO]
exigir(len(RS.raices) == n_raices and len(RS.pos) == n_raices // 2, "número de raíces incorrecto")
amb = {tuple(int(x) for x in RS.a_ambiente(b)) for b in RS.raices}
if TIPO == "C":
    esperado = set()
    for i in range(N):
        for j in range(i + 1, N):
            for si in (1, -1):
                for sj in (1, -1):
                    v = [0] * N; v[i], v[j] = si, sj; esperado.add(tuple(v))
        for si in (2, -2):
            v = [0] * N; v[i] = si; esperado.add(tuple(v))
    exigir(amb == esperado, "las raíces no son {±e_i±e_j, ±2e_i}")
    log(f"[ok] raíces = {{±e_i±e_j, ±2e_i}}: {len(RS.raices)} raíces, {len(RS.pos)} positivas")
    pos_amb = {tuple(int(x) for x in RS.a_ambiente(b)) for b in RS.pos}
    exigir(pos_amb == set(positivas_C_eps(N)), "raíces positivas distintas de {e_i±e_j, 2e_i}")

Gd = nx.Graph()
Gd.add_nodes_from(range(N))
for i in range(N):
    for j in range(i + 1, N):
        if RS.C[i][j] != 0:
            Gd.add_edge(i, j)
exigir(nx.is_connected(Gd), "diagrama de Dynkin no conexo: el álgebra no es simple")
gram = sp.Matrix([[RS.pe(a, b) for b in SIMPLES] for a in SIMPLES])
menores = [gram[:k, :k].det() for k in range(1, N + 1)]
exigir(all(m > 0 for m in menores), "Gram de raíces simples no definida positiva")
log(f"[ok] Cartan = {RS.C}; diagrama de Dynkin conexo (networkx); Gram definida positiva "
    f"(menores {menores}) => álgebra simple de tipo finito")
largos = [RS.pe(a, a) for a in SIMPLES]
if TIPO == "C":
    exigir(largos == [2] * (N - 1) + [4], "longitudes de raíces simples no son las de C_n")
    exigir(sum(1 for b in amb if sum(x * x for x in b) == 4) == 2 * N, "nº de raíces largas no es 2n")
    log(f"[ok] |α_i|^2 = {largos}: una única raíz simple larga (la última), 2n = {2 * N} raíces "
        f"largas => tipo C_{N} (no B_{N})")
dim_g = N + len(RS.raices)
exigir(TIPO != "C" or dim_g == N * (2 * N + 1), "dim g incorrecta")
log(f"[ok] dim g = {dim_g} = n(2n+1) = dim sp_{2 * N}")

om = [tuple(int(x) for x in w) for w in RS.omega]
if TIPO == "C":
    exigir(om == [tuple(1 if k <= i else 0 for k in range(N)) for i in range(N)],
           "los pesos fundamentales no son ω_k = e_1+...+e_k")
log(f"[ok] pesos fundamentales ω_k = {om} (coincide con la convención declarada ω_k = e1+...+ek)")
rho_amb = tuple(int(x) for x in RS.a_ambiente((1,) * N))
semisuma = tuple(Fraction(sum(RS.a_ambiente(b)[k] for b in RS.pos), 2) for k in range(N))
exigir(rho_amb == tuple(semisuma), "ρ ≠ semisuma de raíces positivas")
log(f"[ok] ρ = {rho_amb} = semisuma de raíces positivas = Σ ω_k")
if TIPO == "C":
    W_amb = set()
    for w, s in RS.W:
        cols = []
        for j in range(N):
            ej = tuple(1 if k == j else 0 for k in range(N))
            cols.append(tuple(int(x) for x in RS.a_ambiente(matvec(w, RS.de_ambiente(ej)))))
        M = tuple(tuple(cols[j][i] for j in range(N)) for i in range(N))
        W_amb.add(M)
        exigir(int(sp.Matrix(M).det()) == s, "signo ≠ det en coordenadas ε")
    perm_signo = set()
    for perm, signos, _ in grupo_hiperoctaedrico(N):
        M = [[0] * N for _ in range(N)]
        for i in range(N):
            M[i][perm[i]] = signos[i]
        perm_signo.add(tuple(tuple(f) for f in M))
    exigir(W_amb == perm_signo, "W no es el grupo de permutaciones con signo")
    log(f"[ok] W actúa en coordenadas ε exactamente como las {len(perm_signo)} permutaciones con signo")


def leer_pesos(clave):
    v = OBJ.get(clave)
    exigir(isinstance(v, list) and len(v) == N and
           all(isinstance(x, int) and not isinstance(x, bool) for x in v),
           f"'{clave}' no es una lista de {N} enteros")
    exigir(min(v) >= 0, f"'{clave}' = {v} no es dominante (etiqueta de Dynkin negativa)")
    return tuple(v)


LAM, NU, MU = leer_pesos("lambda"), leer_pesos("nu"), leer_pesos("mu")
log(f"[ok] λ = {LAM}, ν = {NU}, μ = {MU}: etiquetas de Dynkin enteras >= 0 => pesos dominantes enteros")


def a_eps(x):
    v = RS.a_ambiente(x)
    assert all(c.denominator == 1 for c in v)
    return tuple(int(c) for c in v)


for nombre, x, clave in (("λ", LAM, "lambda_particion"), ("ν", NU, "nu_particion"),
                         ("μ", MU, "mu_particion")):
    e = a_eps(x)
    decl = OBJ.get(clave)
    if decl is not None:
        exigir(list(e) == list(decl), f"incoherencia en la descripción: {nombre} = {x} da {e} y "
                                      f"el JSON dice {clave} = {decl}")
    log(f"    {nombre} = {x} (Dynkin)  ->  {e} (coordenadas ε)   [JSON {clave} = {decl}: coherente]")

dif = tuple(LAM[i] + NU[i] - MU[i] for i in range(N))
cs = RS.coords_simples(dif)
en_red = all(c.denominator == 1 for c in cs)
log(f"    λ+ν-μ = {a_eps(dif)} (ε), coordenadas en raíces simples {tuple(str(c) for c in cs)}: "
    f"{'en' if en_red else 'FUERA de'} la red de raíces; en Q_+: {en_red and min(cs) >= 0}")
log("    (pertenecer a la red de raíces no es hipótesis de la conjetura; se informa por completitud)")
DIMS = {nombre: RS.dimension(x) for nombre, x in (("λ", LAM), ("ν", NU), ("μ", MU))}
if TIPO == "C":
    for nombre, x in (("λ", LAM), ("ν", NU), ("μ", MU)):
        exigir(DIMS[nombre] == dimension_C_eps(a_eps(x)), "dos fórmulas de Weyl discrepan")
log(f"    dim V_λ = {DIMS['λ']}, dim V_ν = {DIMS['ν']}, dim V_μ = {DIMS['μ']} "
    f"(Weyl, dos implementaciones; el JSON declara {OBJ.get('dimensiones')})")
exigir(TIPO == "C", "este verificador implementa los métodos M2 y M4 solo para tipo C")
log("Todas las hipótesis se cumplen: g = sp_6 simple de tipo clásico C_3; λ, ν, μ dominantes enteros.")

# =============================================================================
# 3. Controles de la maquinaria
# =============================================================================
seccion("3. Controles de la maquinaria con resultados conocidos")
ctrl = RS.descomponer((1, 0, 0), RS.freudenthal((1, 0, 0)))
exigir(ctrl == {(2, 0, 0): 1, (0, 1, 0): 1, (0, 0, 0): 1}, f"control sp_6 V_ω1⊗V_ω1 falla: {ctrl}")
log("[ok] sp_6: V_ω1 ⊗ V_ω1 = V_2ω1 ⊕ V_ω2 ⊕ V_0   (6·6 = 21 + 14 + 1)")
ctrl = RS.descomponer((1, 0, 0), RS.freudenthal((0, 1, 0)))
exigir(ctrl == {(1, 1, 0): 1, (0, 0, 1): 1, (1, 0, 0): 1}, f"control sp_6 V_ω1⊗V_ω2 falla: {ctrl}")
log("[ok] sp_6: V_ω1 ⊗ V_ω2 = V_ω1+ω2 ⊕ V_ω3 ⊕ V_ω1   (6·14 = 64 + 14 + 6)")
G2 = SistemaRaices("G_2", [(1, -1, 0), (-2, 1, 1)])
exigir(len(G2.W) == 12 and G2.dimension((1, 0)) == 7 and G2.dimension((0, 1)) == 14, "G_2 mal construido")
c77 = G2.descomponer((1, 0), G2.freudenthal((1, 0)))
c714 = G2.descomponer((1, 0), G2.freudenthal((0, 1)))
exigir(c77 == {(0, 0): 1, (1, 0): 1, (0, 1): 1, (2, 0): 1}, f"control G_2 7⊗7 falla: {c77}")
exigir(c714 == {(1, 0): 1, (2, 0): 1, (1, 1): 1}, f"control G_2 7⊗14 falla: {c714}")
log("[ok] G_2: 7⊗7 = 1+7+14+27 y 7⊗14 = 7+27+64 (en particular 14 ⊄ 7⊗14)")
caja_bf = (2, 3, 2)
bf = kostant_fuerza_bruta(RS.pos_simples, caja_bf)
Pbf = RS.tabla_kostant(caja_bf)
for c in itertools.product(*[range(x + 1) for x in caja_bf]):
    exigir(int(Pbf[c]) == bf.get(c, 0), f"función de Kostant incorrecta en {c}")
log(f"[ok] función de partición de Kostant (PD) = enumeración directa en la caja {caja_bf}")
log(f"     raíces positivas en coordenadas simples: {RS.pos_simples}")
HIPER = grupo_hiperoctaedrico(N)
POS_EPS = positivas_C_eps(N)
for x in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 1, 0)):
    chi, K = caracter_king(a_eps(x))
    exigir(int(chi.sum()) == RS.dimension(x), f"King: dimensión incorrecta para {x}")
log("[ok] tablas de King: dimensiones de V_ω1, V_ω2, V_ω3, V_2ω1+ω2 = fórmula de Weyl")

# =============================================================================
# 4. c(t) para t = 1..4 por cuatro métodos
# =============================================================================
seccion("4. c(t) = c_{tλ,tν}^{tμ} para t = 1..4 por los métodos M1, M2, M3, M4")


def esc(t, x):
    return tuple(t * v for v in x)


MULT = {}


def mult_F(hw):
    if hw not in MULT:
        MULT[hw] = RS.freudenthal(hw)
    return MULT[hw]


KING = {}


def king(part):
    if part not in KING:
        KING[part] = caracter_king(part)
    return KING[part]


caja_max = RS.coords_simples_int(esc(T_STEINBERG, dif))
exigir(caja_max is not None and min(caja_max) >= 0,
       "λ+ν-μ no está en Q_+: c(t) = 0 para todo t (no puede haber contraejemplo)")
t0 = time.time()
PK = RS.tabla_kostant(caja_max)
log(f"Tabla de Kostant en la caja {caja_max} (coordenadas simples) calculada en {time.time() - t0:.1f} s")


def kostant_recursivo(gamma, raices):
    """Número de soluciones de Σ n_a a = gamma (n_a >= 0), por recursión directa raíz a raíz."""
    memo = {}

    def rec(g, k):
        if k == len(raices):
            return 1 if not any(g) else 0
        if (g, k) in memo:
            return memo[(g, k)]
        a, tot, h = raices[k], 0, g
        while min(h) >= 0:
            tot += rec(h, k + 1)
            h = tuple(h[i] - a[i] for i in range(len(h)))
        memo[(g, k)] = tot
        return tot

    return rec(tuple(gamma), 0)


for c in itertools.product(*[range(x + 1) for x in caja_bf]):
    exigir(int(PK[c]) == bf.get(c, 0), f"tabla de Kostant grande incorrecta en {c}")
puntos = [RS.coords_simples_int(esc(t, dif)) for t in (1, 2, 3, 6)] + [(7, 3, 11), (31, 50, 20)]
for c in puntos:
    exigir(int(PK[c]) == kostant_recursivo(c, RS.pos_simples), f"tabla de Kostant incorrecta en {c}")
log(f"[ok] tabla grande = enumeración directa en {caja_bf} y = recursión independiente en {puntos} "
    f"(p. ej. K{puntos[0]} = {int(PK[puntos[0]])})")

VAL = defaultdict(dict)   # VAL[t][método] = valor
for t in range(1, T_KING + 1):
    l, nn, mm = esc(t, LAM), esc(t, NU), esc(t, MU)
    le, ne, me = a_eps(l), a_eps(nn), a_eps(mm)
    # M1 (y comprobación interna de Freudenthal: suma de multiplicidades = dimensión)
    for hw in (l, nn, mm):
        exigir(RS.suma_dimension(mult_F(hw)) == RS.dimension(hw),
               f"Freudenthal: Σ multiplicidades ≠ dim para {hw}")
    VAL[t]["M1"] = RS.klimyk(l, mm, mult_F(nn))
    # M1 con los seis órdenes (en tipo C todo V es autodual: c es simétrico en (λ, ν, μ))
    if t <= T_PERM:
        trip = {"λ": l, "ν": nn, "μ": mm}
        perms = {}
        for a, b, c in itertools.permutations("λνμ"):
            perms[f"c_{{{a}{b}}}^{{{c}}}"] = RS.klimyk(trip[a], trip[c], mult_F(trip[b]))
        VAL[t]["M1-perm"] = perms
    # M2, M4 (King)
    chi_l, Kl = king(le)
    chi_n, Kn = king(ne)
    chi_m, Km = king(me)
    for (chi, K), hw, nombre in (((chi_l, Kl), l, "λ"), ((chi_n, Kn), nn, "ν"), ((chi_m, Km), mm, "μ")):
        exigir(int(chi.sum()) == RS.dimension(hw), f"King: Σ ≠ dim para t{nombre}")
        for ax in range(N):
            exigir(np.array_equal(chi, np.flip(chi, axis=ax)), "carácter de King no W-invariante")
        exigir(np.array_equal(chi, np.transpose(chi, (1, 0, 2))) and
               np.array_equal(chi, np.transpose(chi, (0, 2, 1))), "carácter de King no W-invariante")
        # comparación peso a peso con Freudenthal en todos los pesos dominantes
        mf = mult_F(hw)
        mf_eps = {a_eps(b): v for b, v in mf.items()}
        for idx in zip(*np.nonzero(chi)):
            e = tuple(int(i) - K for i in idx)
            if all(e[i] >= e[i + 1] for i in range(N - 1)) and e[-1] >= 0:
                exigir(mf_eps.get(e, 0) == int(chi[idx]), f"King ≠ Freudenthal en {e} para t{nombre}")
        for e, v in mf_eps.items():
            exigir(int(chi[tuple(x + K for x in e)]) == v, f"King ≠ Freudenthal en {e}")
    VAL[t]["M2"] = klimyk_eps(le, me, chi_n, Kn, HIPER)
    c4, E = termino_constante(chi_l, Kl, chi_n, Kn, chi_m, Km, POS_EPS)
    rho_e = tuple(range(N, 0, -1))
    E_weyl = {}
    for g in HIPER:
        y = aplicar_hiper(g, tuple(me[i] + rho_e[i] for i in range(N)))
        E_weyl[tuple(y[i] - rho_e[i] for i in range(N))] = g[2]
    exigir(E == E_weyl, "χ_μ·∏(1-x^{-α}) no es el alternante de Weyl: carácter de King erróneo")
    VAL[t]["M4"] = c4
    # M3
    VAL[t]["M3"] = RS.steinberg(l, nn, mm, PK)
    log(f"t = {t}:  tλ = {le}, tν = {ne}, tμ = {me}  (ε);  dims {RS.dimension(l)}, "
        f"{RS.dimension(nn)}, {RS.dimension(mm)}")
    log(f"     M1 = {VAL[t]['M1']}, M2 = {VAL[t]['M2']}, M3 = {VAL[t]['M3']}, M4 = {VAL[t]['M4']}")
    if "M1-perm" in VAL[t]:
        log(f"     M1 con los 6 órdenes: {VAL[t]['M1-perm']}")
    log(f"     [ok] King = Freudenthal en todos los pesos dominantes; χ_tμ·∏(1-x^-α) = alternante "
        f"de Weyl ({len(E)} términos ±1)")
    vals = [VAL[t]["M1"], VAL[t]["M2"], VAL[t]["M3"], VAL[t]["M4"]] + list(VAL[t].get("M1-perm", {}).values())
    exigir(len(set(vals)) == 1, f"los métodos discrepan en t = {t}: {vals}")

# =============================================================================
# 5. c(t) para t hasta 18
# =============================================================================
seccion(f"5. c(t) para t = 1..{T_STEINBERG} (M3) y t = 1..{T_FREUD} (M1)")
C = {}
for t in range(1, T_STEINBERG + 1):
    l, nn, mm = esc(t, LAM), esc(t, NU), esc(t, MU)
    v3 = VAL[t]["M3"] if "M3" in VAL[t] else RS.steinberg(l, nn, mm, PK)
    VAL[t]["M3"] = v3
    if t <= T_FREUD:
        if "M1" not in VAL[t]:
            VAL[t]["M1"] = RS.klimyk(l, mm, mult_F(nn))
        exigir(VAL[t]["M1"] == v3, f"M1 ≠ M3 en t = {t}")
    C[t] = v3
    log(f"   t = {t:2d}: c(t) = {v3}" + (f"   (M1 = {VAL[t]['M1']})" if t <= T_FREUD else ""))
clave_seq = next((k for k in OBJ if k.startswith("c(t)")), None)
if clave_seq:
    decl = OBJ[clave_seq]
    coinc = all(decl[i] == C[i + 1] for i in range(min(len(decl), T_STEINBERG)))
    log(f"Comparación (solo informativa) con la sucesión declarada en el JSON: "
        f"{'coincide' if coinc else 'NO coincide'} en t = 1..{min(len(decl), T_STEINBERG)}")

# =============================================================================
# 6. Comprobación global
# =============================================================================
seccion(f"6. Comprobación global: descomposición completa de V_tλ ⊗ V_tν, t = 1..{T_GLOBAL}")
for t in range(1, T_GLOBAL + 1):
    l, nn, mm = esc(t, LAM), esc(t, NU), esc(t, MU)
    dec = RS.descomponer(l, mult_F(nn))
    exigir(all(v > 0 for v in dec.values()), f"multiplicidad negativa en la descomposición (t = {t})")
    suma = sum(v * RS.dimension(k) for k, v in dec.items())
    exigir(suma == RS.dimension(l) * RS.dimension(nn), f"Σ c·dim ≠ dim·dim en t = {t}")
    exigir(dec.get(mm, 0) == C[t], f"la descomposición completa no reproduce c({t})")
    log(f"   t = {t}: {len(dec)} irreducibles distintos, Σ c_γ dim V_γ = {suma} = "
        f"dim V_tλ · dim V_tν;  multiplicidad de V_tμ = {dec.get(mm, 0)}")

# =============================================================================
# 7. Constituyentes (suplementario)
# =============================================================================
seccion("7. Constituyentes de periodo 2 por interpolación exacta (suplementario)")
tt = sp.Symbol("t")
f_imp = sp.expand(sp.interpolate([(k, C[k]) for k in range(1, 14, 2)], tt))
f_par = sp.expand(sp.interpolate([(k, C[k]) for k in range(2, 15, 2)], tt))
pred_ok = all(f_imp.subs(tt, k) == C[k] for k in range(1, T_STEINBERG + 1, 2)) and \
    all(f_par.subs(tt, k) == C[k] for k in range(2, T_STEINBERG + 1, 2))
log(f"   t impar: interpolante de grado <= 6 por t = 1,3,...,13:  f_impar(t) = {f_imp}")
log(f"   t par  : interpolante de grado <= 6 por t = 2,4,...,14:  f_par(t)   = {f_par}")
log(f"   predicciones en t = 15, 16, 17, 18 correctas: {pred_ok}")
log(f"   coeficientes f_impar: {sp.Poly(f_imp, tt).all_coeffs()};  f_par: {sp.Poly(f_par, tt).all_coeffs()}")
f_uno = sp.expand(sp.interpolate([(k, C[k]) for k in range(1, 8)], tt))
log(f"   ¿un solo polinomio (periodo 1)? interpolante por t = 1..7 predice c(8) = {f_uno.subs(tt, 8)} "
    f"frente a c(8) = {C[8]}")
log(f"   coincide con lo declarado ((t+2)(t+4)/8 y (t^2-1)/8): "
    f"{sp.expand(f_par - (tt + 2) * (tt + 4) / 8) == 0 and sp.expand(f_imp - (tt ** 2 - 1) / 8) == 0}")
log("   (Esto supone periodo 2 y grado <= dim BZ <= |Φ+| - rango = 6; el argumento decisivo de")
log("    la sección 9 NO usa ninguno de estos dos supuestos.)")

# =============================================================================
# 8. Otros ejemplos del JSON (informativo, no afecta al veredicto)
# =============================================================================
seccion("8. Otros ejemplos del JSON y ejemplo G_2 del artículo (informativo)")
try:
    fam = []
    for a in range(1, 7):
        nu_a, mu_a = (2, 2, a), (0, 0, a + 2)
        if RS.coords_simples_int(tuple(LAM[i] + nu_a[i] - mu_a[i] for i in range(N))) != RS.coords_simples_int(dif):
            raise RuntimeError("familia: λ+ν-μ distinto, la tabla de Kostant no sirve")
        fam.append([RS.steinberg(esc(t, LAM), esc(t, nu_a), esc(t, mu_a), PK) for t in range(1, 11)])
        log(f"   C_3, ν = (2,2,{a}), μ = (0,0,{a + 2}): c(1..10) = {fam[-1]} (M3)")
    for nombre, tipo, n_, l_, n2_, m_ in (("B_4", "B", 4, (1, 0, 1, 0), (1, 1, 1, 0), (1, 1, 2, 0)),
                                          ("C_4", "C", 4, (0, 0, 1, 1), (0, 0, 1, 1), (0, 2, 0, 1))):
        R2 = SistemaRaices(nombre, simples_bourbaki(tipo, n_))
        d2 = tuple(l_[i] + n2_[i] - m_[i] for i in range(n_))
        caja2 = R2.coords_simples_int(esc(3, d2))
        if caja2 is None or min(caja2) < 0:
            log(f"   {nombre}: λ+ν-μ ∉ Q_+ ")
            continue
        P2 = R2.tabla_kostant(caja2)
        v1 = [R2.klimyk(esc(t, l_), esc(t, m_), R2.freudenthal(esc(t, n2_))) for t in range(1, 4)]
        v3 = [R2.steinberg(esc(t, l_), esc(t, n2_), esc(t, m_), P2) for t in range(1, 4)]
        log(f"   {nombre}, λ = {l_}, ν = {n2_}, μ = {m_}: c(1..3) = {v1} (M1), {v3} (M3)")
    cg = [G2.klimyk(esc(t, (1, 0)), esc(t, (0, 1)), G2.freudenthal(esc(t, (0, 1)))) for t in range(1, 14)]
    log(f"   G_2 (Bourbaki), λ = ω1, ν = μ = ω2: c(1..13) = {cg};  c(1), c(7), c(13) = "
        f"{cg[0]}, {cg[6]}, {cg[12]} (compatible con el constituyente (t-1)/6 del artículo: "
        f"{(cg[0], cg[6], cg[12]) == (0, 1, 2)})")
except SystemExit:
    raise
except Exception as exc:   # informativo: un fallo aquí no afecta al veredicto
    log(f"   (error en la parte informativa: {exc!r})")

# =============================================================================
# 9. Argumento decisivo
# =============================================================================
seccion("9. Argumento decisivo (independiente del periodo)")
c1, c2, c3 = C[1], C[2], C[3]
log(f"   c(1) = {c1}, c(2) = {c2}, c(3) = {c3}   (enteros exactos; M1 = M2 = M3 = M4 y los 6 órdenes)")
exigir(c1 == 0, f"c(1) = {c1} ≠ 0: el constituyente de la clase de t = 1 no se anula en t = 1")
exigir(c2 > 0 and c3 > 0, "c(2) o c(3) es 0: no basta para el argumento de semigrupo")
exigir(all(C[t] > 0 for t in range(2, T_STEINBERG + 1)), "algún c(t) = 0 con t >= 2")
log("   (a) Semigrupo: si c_{λν}^μ > 0 y c_{λ'ν'}^{μ'} > 0 entonces c_{λ+λ',ν+ν'}^{μ+μ'} > 0")
log("       (el anillo ⊕ (V_λ⊗V_ν⊗V_μ*)^G ⊂ C[G/U × G/U × G/U] es un dominio). Como todo t >= 2")
log("       es 2a + 3b con a, b >= 0, c(2) > 0 y c(3) > 0 dan c(t) > 0 para todo t >= 2")
log(f"       (comprobado además directamente para 2 <= t <= {T_STEINBERG}).")
log("   (b) Sea p >= 1 el periodo mínimo y f el constituyente de la clase t ≡ 1 (mod p).")
log("       Por Ehrhart (polítopo BZ racional) f(t) = c(t) para todo t >= 1 de esa clase, luego")
log("       f(1) = c(1) = 0 y f(1+p) = c(1+p) > 0. Así f ≠ 0 y la suma de sus coeficientes es")
log("       f(1) = 0: si todos fuesen >= 0 serían todos 0, absurdo. Algún coeficiente es < 0.")
if pred_ok:
    coefs = sp.Poly(f_imp, tt).all_coeffs()
    negativos = [cf for cf in coefs if cf < 0]
    log(f"   (c) Con periodo 2 (lo declarado): f_impar(t) = {f_imp}, coeficiente negativo {negativos}")
    log(f"       (f_impar(1) = {f_imp.subs(tt, 1)}, f_impar(3) = {f_imp.subs(tt, 3)}: ya bastan c(1) = 0 y c(3) = 1 > 0).")
log("   Conclusión: el cuasipolinomio t -> c_{tλ,tν}^{tμ} de sp_6 tiene un constituyente con un")
log("   coeficiente negativo: el objeto viola la conjetura.")
log(f"   Tiempo total: {time.time() - T_INICIO:.1f} s")
log("")
log("VEREDICTO: CONFIRMADO")
sys.exit(0)
