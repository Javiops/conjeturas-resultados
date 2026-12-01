"""Auditoria independiente: Gamma_2 exacto (Fraction) en grafos, Laplaciano no normalizado,
Gamma con factor 1/2 (como en arXiv:2606.11094, ec. def:Delta y Gamma_k)."""
from fractions import Fraction as F
import itertools


def ball(adj, o, r):
    dist = {o: 0}
    fr = [o]
    for k in range(1, r + 1):
        nf = []
        for x in fr:
            for y in adj[x]:
                if y not in dist:
                    dist[y] = k
                    nf.append(y)
        fr = nf
    return dist


def lap(adj, f, x):
    return sum(f.get(y, 0) - f.get(x, 0) for y in adj[x])


def gam1(adj, f, g, x):
    return F(1, 2) * sum((f.get(y, 0) - f.get(x, 0)) * (g.get(y, 0) - g.get(x, 0)) for y in adj[x])


def gam2(adj, f, g, o):
    # Gamma2(f,g)(o) = 1/2 [ Delta Gamma1(f,g)(o) - Gamma1(f,Delta g)(o) - Gamma1(g,Delta f)(o) ]
    pts = [o] + list(adj[o])
    G1 = {x: gam1(adj, f, g, x) for x in pts}
    Df = {x: lap(adj, f, x) for x in pts}
    Dg = {x: lap(adj, g, x) for x in pts}
    dG1 = sum(G1[y] - G1[o] for y in adj[o])
    return F(1, 2) * (dG1 - gam1(adj, f, Dg, o) - gam1(adj, g, Df, o))


def matrices(adj, o):
    B = sorted(ball(adj, o, 2), key=lambda v: (ball(adj, o, 2)[v], str(v)))
    e = [{v: F(1)} for v in B]
    n = len(B)
    M = [[None] * n for _ in range(n)]
    G = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            M[i][j] = M[j][i] = gam2(adj, e[i], e[j], o)
            G[i][j] = G[j][i] = gam1(adj, e[i], e[j], o)
    v = [lap(adj, e[i], o) for i in range(n)]
    return B, M, G, v


def is_psd(M):
    """LDL^T exacta con pivoteo diagonal; PSD sii pivotes >=0 y filas de pivote 0 nulas."""
    A = [row[:] for row in M]
    n = len(A)
    idx = list(range(n))
    while idx:
        # elegir pivote diagonal maximo
        p = max(idx, key=lambda i: A[i][i])
        if A[p][p] < 0:
            return False
        if A[p][p] == 0:
            return all(A[i][j] == 0 for i in idx for j in idx)
        idx.remove(p)
        for i in idx:
            if A[i][p] != 0:
                c = A[i][p] / A[p][p]
                for j in idx:
                    A[i][j] -= c * A[p][j]
    return True


def solve(M, v):
    """Resuelve M x = v exacto (sistema posiblemente singular); devuelve x o None si v no esta en rango."""
    n = len(M)
    A = [M[i][:] + [v[i]] for i in range(n)]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, n) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        for i in range(n):
            if i != r and A[i][c] != 0:
                k = A[i][c] / A[r][c]
                A[i] = [a - k * b for a, b in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    for i in range(r, n):
        if A[i][n] != 0:
            return None
    x = [F(0)] * n
    for i, c in enumerate(piv):
        x[c] = A[i][n] / A[i][c]
    return x


def quad(M, x, y):
    return sum(x[i] * M[i][j] * y[j] for i in range(len(x)) for j in range(len(y)) if x[i] and y[j])


def n_opt(adj, o):
    """Devuelve (psd, n_opt, f) con n_opt = v^T M^+ v (inf si v fuera de rango) y f de prueba."""
    B, M, G, v = matrices(adj, o)
    if not is_psd(M):
        return False, None, None, B
    x = solve(M, v)
    if x is None:
        return True, 'inf', None, B
    return True, sum(a * b for a, b in zip(v, x)), dict(zip(B, x)), B


def kappa_ok(adj, o, k):
    B, M, G, v = matrices(adj, o)
    return is_psd([[M[i][j] - k * G[i][j] for j in range(len(B))] for i in range(len(B))])


def from_edges(E):
    adj = {}
    for a, b in E:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    return {k: sorted(v, key=str) for k, v in adj.items()}


def cayley(elems, mul, S):
    E = set()
    for g in elems:
        for s in S:
            h = mul(g, s)
            if h != g:
                E.add(frozenset((g, h)))
    return from_edges([tuple(e) for e in E])


def taus(adj):
    return sorted({len(set(adj[a]) & set(adj[b])) for a in adj for b in adj[a]})
