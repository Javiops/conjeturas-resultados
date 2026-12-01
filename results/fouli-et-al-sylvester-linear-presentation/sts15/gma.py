"""Auditoria independiente: numeros de Betti graduados de GMA(M) = S/I_M.

beta_{i,j}(A) = dim H_i( K(y;A) )_j, con K_i,j = A_{j-i} (x) wedge^i k^n,
d(y_F (x) e_T) = sum_k (-1)^k (y_{t_k} y_F) (x) e_{T - t_k},
y_e y_F = y_{F v e} si e no esta en F (rango sube 1), 0 si e en F.
El complejo se parte por G = cl(F u T), que la diferencial conserva.
"""
import itertools, sys
import numpy as np
from fractions import Fraction

P = 2147483647


class Matroid:
    def __init__(self, n, closure, name=""):
        self.n = n
        self.name = name
        self._cl = closure
        self.cache = {}
        # flats por rango
        E = frozenset(range(n))
        flats = [[frozenset()]]
        seen = {frozenset()}
        while True:
            nxt = []
            for F in flats[-1]:
                for e in range(n):
                    if e not in F:
                        G = self.cl(F | {e})
                        if G not in seen:
                            seen.add(G); nxt.append(G)
            if not nxt:
                break
            flats.append(nxt)
        self.flats = flats
        self.rank = len(flats) - 1
        self.rk = {F: r for r, L in enumerate(flats) for F in L}
        assert flats[-1] == [E]

    def cl(self, X):
        X = frozenset(X)
        if X not in self.cache:
            self.cache[X] = frozenset(self._cl(X))
        return self.cache[X]

    def mult(self, e, F):
        """y_e * y_F -> flat o None"""
        if e in F:
            return None
        return self.cl(F | {e})


def rank_mod(M, p=P):
    M = np.array(M, dtype=np.int64) % p
    if M.size == 0:
        return 0
    if M.shape[0] > M.shape[1]:
        M = M.T.copy()
    r = 0
    rows, cols = M.shape
    for c in range(cols):
        if r == rows:
            break
        nz = np.nonzero(M[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + nz[0]
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r] = (M[r] * inv) % p
        below = np.nonzero(M[r + 1:, c])[0] + r + 1
        if below.size:
            f = M[below, c].copy()
            M[below] = (M[below] - (f[:, None] * M[r][None, :]) % p) % p
        r += 1
    return r


def basis(Mt, i, deg):
    """base de K_i en grado interno deg: pares (F, T) con rk F = deg - i, |T| = i"""
    r = deg - i
    if r < 0 or r > Mt.rank:
        return []
    return [(F, T) for F in Mt.flats[r] for T in itertools.combinations(range(Mt.n), i)]


def diff_matrix(Mt, i, deg, src, tgt):
    idx = {b: k for k, b in enumerate(tgt)}
    D = np.zeros((len(tgt), len(src)), dtype=np.int64)
    for col, (F, T) in enumerate(src):
        for k, t in enumerate(T):
            G = Mt.mult(t, F)
            if G is None:
                continue
            row = idx[(G, T[:k] + T[k + 1:])]
            D[row, col] += (-1) ** k
    return D


def split(Mt, B):
    out = {}
    for b in B:
        F, T = b
        out.setdefault(Mt.cl(F | set(T)), []).append(b)
    return out


def betti(Mt, i, j, p=P, verbose=False):
    Ci = split(Mt, basis(Mt, i, j))
    Cin = split(Mt, basis(Mt, i + 1, j))
    Cout = split(Mt, basis(Mt, i - 1, j)) if i >= 1 else {}
    tot = 0
    for G, src in Ci.items():
        a = len(src)
        rout = rank_mod(diff_matrix(Mt, i, j, src, Cout.get(G, [])), p) if Cout.get(G) else 0
        rin = rank_mod(diff_matrix(Mt, i + 1, j, Cin.get(G, []), src), p) if Cin.get(G) else 0
        h = a - rout - rin
        if verbose and h:
            print("   bloque G=", sorted(G), "dim", a, "->", h)
        tot += h
    return tot


def betti_table(Mt, maxi, p=P):
    tab = {}
    for i in range(0, maxi + 1):
        for j in range(i, i + Mt.rank + 1):
            b = betti(Mt, i, j, p)
            if b:
                tab[(i, j)] = b
    return tab


def show(tab):
    rows = sorted({j - i for (i, j) in tab})
    cols = sorted({i for (i, j) in tab})
    for r in rows:
        print("  %d:" % r, " ".join("%5s" % (tab.get((i, i + r), "-")) for i in range(max(cols) + 1)))


# ---------- constructores ----------

def paving3(n, lines):
    lines = [frozenset(L) for L in lines]
    E = frozenset(range(n))

    def cl(X):
        if len(X) <= 1:
            return X
        for L in lines:
            if X <= L:
                return L
        if len(X) == 2:
            return X  # par en ninguna recta: flat de rango 2 de tamano 2
        return E
    return cl


def uniform(r, n):
    E = frozenset(range(n))
    return lambda X: X if len(X) < r else E


def vector_matroid(vecs, q):
    """vectores sobre F_q, q primo"""
    def rk(S):
        M = [list(vecs[s]) for s in S]
        r = 0
        if not M:
            return 0
        m = len(M[0])
        for c in range(m):
            piv = None
            for k in range(r, len(M)):
                if M[k][c] % q:
                    piv = k; break
            if piv is None:
                continue
            M[r], M[piv] = M[piv], M[r]
            inv = pow(M[r][c], q - 2, q)
            M[r] = [(x * inv) % q for x in M[r]]
            for k in range(len(M)):
                if k != r and M[k][c] % q:
                    f = M[k][c]
                    M[k] = [(a - f * b) % q for a, b in zip(M[k], M[r])]
            r += 1
        return r
    n = len(vecs)

    def cl(X):
        r = rk(list(X))
        return frozenset(e for e in range(n) if e in X or rk(list(X) + [e]) == r)
    return cl, rk


def graphic(edges, nv):
    def rk(S):
        par = list(range(nv))
        def f(x):
            while par[x] != x:
                par[x] = par[par[x]]; x = par[x]
            return x
        r = 0
        for s in S:
            a, b = f(edges[s][0]), f(edges[s][1])
            if a != b:
                par[a] = b; r += 1
        return r
    n = len(edges)

    def cl(X):
        r = rk(list(X))
        return frozenset(e for e in range(n) if e in X or rk(list(X) + [e]) == r)
    return cl


def is_sylvester(Mt):
    # todo par en un circuito de 3 elementos <=> {a,b} no es flat (cl tiene un tercer elemento) en matroide simple
    for a, b in itertools.combinations(range(Mt.n), 2):
        if len(Mt.cl({a, b})) < 3:
            return False
    return True
