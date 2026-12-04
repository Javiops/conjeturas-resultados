"""Independent audit of Conjecture 6.1 (arXiv:2512.16572v2), exact integer arithmetic.

For every 2-connected graph G on n<=NMAX vertices (networkx atlas, up to isomorphism) and every edge ij:
  * N_H(y) for y in L = Z^n cap {sum=0} computed by BFS in the Cayley graph of L with
    generators e_u - e_v (uv arc of H): minimum number of arcs summing to y (integer flow, TU).
  * Cross-check: N_H(y) == max over facet normals f of <f,y>, where facet normals are enumerated
    from the f-characterisation (f(0)=0, |f(u)-f(v)|<=1 on edges, tight edges connected spanning).
    For small n also a box check that {y : max_f <f,y> <= m} == {y : N(y) <= m}.
  * h*_P(t) = (1-t)^n * sum_m Ehr(m) t^m  (checked to have degree <= n-1).
  * visible facets of P_H from e_i - e_j: phi(f)=f(i)-f(j) >= 2; height = phi - 1.
  * h_{Gamma_s} from Ehrhart counts of the union U of visible facets of height >= h_s:
    |mU cap Z^n| = sum_k f_{k-1} C(m-1,k-1) (m>=1) for a unimodular triangulation;
    then h(t) = sum_k f_{k-1} t^k (1-t)^{n-1-k}.
  * checks (a) and (b) (palindromic with q(t) = t^{n-3} q(1/t), nonneg coefficients).
Also reproduces Examples 6.2 and 6.3 / Table 1 of the paper.
Usage: python audit.py NMAX
"""
import sys, itertools
from math import comb
import networkx as nx
import numpy as np

# ---------- polynomial helpers (lists of ints, index = degree) ----------
def padd(a, b):
    r = [0] * max(len(a), len(b))
    for k, c in enumerate(a): r[k] += c
    for k, c in enumerate(b): r[k] += c
    return trim(r)
def pneg(a): return [-c for c in a]
def pmul(a, b):
    if not a or not b: return []
    r = [0] * (len(a) + len(b) - 1)
    for x, c in enumerate(a):
        if c:
            for y, d in enumerate(b): r[x + y] += c * d
    return trim(r)
def trim(a):
    a = list(a)
    while a and a[-1] == 0: a.pop()
    return a
def one_minus_t_pow(k):
    return [(-1) ** r * comb(k, r) for r in range(k + 1)]

# ---------- geometry ----------
def arcs(n, edges):
    out = []
    for u, v in edges:
        a = [0] * n; a[u] += 1; a[v] -= 1
        out.append(tuple(a)); out.append(tuple(-x for x in a))
    return out

def bfs_norm(n, edges, R):
    gens = arcs(n, edges)
    zero = tuple([0] * n)
    N = {zero: 0}
    frontier = [zero]
    for r in range(1, R + 1):
        nf = []
        for y in frontier:
            for g in gens:
                z = tuple(p + q for p, q in zip(y, g))
                if z not in N:
                    N[z] = r; nf.append(z)
        frontier = nf
    return N

def facet_normals(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges: adj[u].add(v); adj[v].add(u)
    res = []
    f = [None] * n
    f[0] = 0
    order = list(range(1, n))
    def rec(k):
        if k == len(order):
            # tight edges connected spanning
            tadj = [[] for _ in range(n)]
            for u, v in edges:
                if abs(f[u] - f[v]) == 1: tadj[u].append(v); tadj[v].append(u)
            seen = {0}; st = [0]
            while st:
                x = st.pop()
                for y in tadj[x]:
                    if y not in seen: seen.add(y); st.append(y)
            if len(seen) == n: res.append(tuple(f))
            return
        v = order[k]
        for val in range(-n, n + 1):
            ok = all(f[w] is None or abs(f[w] - val) <= 1 for w in adj[v])
            if ok:
                f[v] = val; rec(k + 1); f[v] = None
    rec(0)
    return res

def dot(a, b): return sum(x * y for x, y in zip(a, b))

def hstar_from_N(n, N, R):
    ehr = [0] * (R + 1)
    for y, r in N.items():
        for m in range(r, R + 1): ehr[m] += 1
    hs = trim(pmul(one_minus_t_pow(n), ehr)[: R + 1])
    return hs, ehr

def is_2conn(G):
    return G.number_of_nodes() >= 3 and nx.is_biconnected(G)

class Fail(Exception): pass

def analyse(n, edges, i, j, box_m=-1, info=None):
    """returns (lhs, rhs, list of (h_s, q_s, A_s, hGamma_s)).
    Dot products are done with numpy int64 matrices (exact: all entries are small integers)."""
    H = [e for e in edges if set(e) != {i, j}]
    R = n - 1  # Ehr(0..n-1) determines h* of a polytope of dimension n-1
    NG = bfs_norm(n, edges, R)
    NH = bfs_norm(n, H, R)
    FH = facet_normals(n, H)
    FG = facet_normals(n, edges)
    mats = {}
    for name, N, F in (("G", NG, FG), ("H", NH, FH)):
        pts = list(N.keys())
        Y = np.array(pts, dtype=np.int64)
        r = np.array([N[y] for y in pts], dtype=np.int64)
        Fm = np.array(F, dtype=np.int64)
        V = Y @ Fm.T
        # cross-check: BFS word length == max over facet normals (polar description)
        if not np.array_equal(V.max(axis=1), r): raise Fail("norm mismatch " + name)
        mats[name] = (Y, r, Fm, V)
    # box check (outer description vs BFS) for small m
    for m in range(0, box_m + 1):
        for name, N, F in (("G", NG, FG), ("H", NH, FH)):
            Fm = np.array(F, dtype=np.int64)
            box = np.array(list(itertools.product(range(-m, m + 1), repeat=n - 1)), dtype=np.int64).reshape(-1, n - 1)
            last = -box.sum(axis=1, keepdims=True)
            Yb = np.hstack([box, last])
            Yb = Yb[np.abs(last[:, 0]) <= m]
            inside = (Yb @ Fm.T).max(axis=1) <= m
            outer = {tuple(int(x) for x in row) for row in Yb[inside]}
            inner = {y for y, r in N.items() if r <= m}
            if outer != inner: raise Fail("box mismatch " + name)
    hG, _ = hstar_from_N(n, NG, R)
    hH, _ = hstar_from_N(n, NH, R)
    for h in (hG, hH):
        hh = h + [0] * (n - len(h))
        if hh[:n] != list(reversed(hh[:n])):
            raise Fail("h* not palindromic")
    lhs = padd(hG, pneg(hH))
    eij = [0] * n; eij[i] = 1; eij[j] = -1
    Y, r, Fm, V = mats["H"]
    phi = Fm @ np.array(eij, dtype=np.int64)
    heights = sorted({int(x) - 1 for x in phi if x >= 2}, reverse=True)
    tight = (V == r[:, None])  # y/N(y) lies on facet f
    def hGamma(hmin):
        cols = phi - 1 >= hmin
        if not cols.any(): return []
        onU = tight[:, cols].any(axis=1)
        cnt = [int(((r == m) & onU).sum()) for m in range(n)]
        fk = [0] * n
        fk[0] = 1
        for m in range(1, n):
            s = sum(fk[k] * comb(m - 1, k - 1) for k in range(1, m))
            fk[m] = cnt[m] - s
            if fk[m] < 0: raise Fail("negative face count")
        h = []
        for k in range(n):
            h = padd(h, pmul([0] * k + [fk[k]], one_minus_t_pow(n - 1 - k)))
        return h
    rhs_sum = []
    parts = []
    prev = []
    for hs in heights:
        cur = hGamma(hs)
        A = padd(cur, pneg(prev))
        q = pmul(A, [1] * hs)
        parts.append((hs, q, A, cur))
        rhs_sum = padd(rhs_sum, q)
        prev = cur
    rhs = pmul([0, 2], rhs_sum)
    return lhs, rhs, parts

def check_b(n, q):
    if any(c < 0 for c in q): return False
    if len(q) > n - 2: return False  # degree <= n-3
    qq = q + [0] * (n - 2 - len(q))
    return qq == qq[::-1]

def check_literal(n, q):
    # literal reading: q itself palindromic with center (n-1)/2  => q(t)=t^{n-1}q(1/t)
    if len(q) > n: return False
    qq = q + [0] * (n - len(q))
    return qq == qq[::-1]

def main():
    NMAX = int(sys.argv[1])
    out = []
    total_pairs = 0; ngraphs = 0; fails = 0; literal_ok = 0; nparts = 0
    maxk = 0
    for G in nx.graph_atlas_g():
        n = G.number_of_nodes()
        if n < 3 or n > NMAX or not is_2conn(G): continue
        ngraphs += 1
        edges = [tuple(e) for e in G.edges()]
        for (i, j) in edges:
            total_pairs += 1
            try:
                for attempt in range(20):  # retry on transient system-wide memory pressure
                    try:
                        lhs, rhs, parts = analyse(n, edges, i, j, box_m=(n - 1 if n <= 5 else 3)); break
                    except MemoryError:
                        import time, gc; gc.collect(); time.sleep(15)
                else:
                    raise Fail("persistent MemoryError")
                ok_a = lhs == rhs
                ok_b = all(check_b(n, q) for _, q, _, _ in parts)
                literal_ok += sum(check_literal(n, q) for _, q, _, _ in parts)
                nparts += len(parts); maxk = max(maxk, len(parts))
                if not (ok_a and ok_b):
                    fails += 1
                    out.append(f"FAIL n={n} edges={edges} ij={(i,j)} lhs={lhs} rhs={rhs} parts={parts}")
            except Fail as e:
                fails += 1
                out.append(f"FAIL(check) n={n} edges={edges} ij={(i,j)}: {e}")
    out.append(f"2-connected graphs (n=3..{NMAX}, up to iso): {ngraphs}; (G,ij) pairs: {total_pairs}; "
               f"summands q_s checked: {nparts}; max k: {maxk}; failures: {fails}")
    out.append(f"literal reading (q_s with center (n-1)/2) holds for {literal_ok}/{nparts} summands")

    # ---- paper examples ----
    ex_ok = True
    # Example 6.2: vertices 1..5 -> 0..4, edges 12,23,34,45,15,13
    E62 = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 2)]
    for (i, j), expected in [((0, 2), [0, 2, 2, 2]), ((0, 1), [0, 2, 8, 2]), ((2, 3), [0, 2, 8, 2])]:
        lhs, rhs, parts = analyse(5, E62, i, j)
        out.append(f"Ex6.2 edge {i+1}{j+1}: lhs={lhs} rhs={rhs} heights/A_s/hGamma_s="
                   f"{[(h, A, cur) for h, q, A, cur in parts]}")
        ex_ok &= lhs == expected == rhs
    lhs, rhs, parts = analyse(5, E62, 2, 3)
    ex_ok &= [(h, A) for h, q, A, cur in parts] == [(2, [1, 1]), (1, [0, 2])]
    # Example 6.3
    E63 = [(0, 1), (0, 5), (0, 6), (1, 2), (2, 3), (2, 7), (3, 4), (4, 5), (5, 6), (6, 7)]
    lhs, rhs, parts = analyse(8, E63, 0, 1)
    table = [(3, [1, 2, 2, 1], [1, 2, 2, 1]), (2, [1, 7, 10, 6], [0, 5, 8, 5]),
             (1, [1, 11, 30, 26, 4], [0, 4, 20, 20, 4])]
    got = [(h, cur, A) for h, q, A, cur in parts]
    out.append(f"Ex6.3 edge 12: lhs={lhs} rhs={rhs}")
    out.append(f"Ex6.3 (h_s, h_Gamma_s, A_s) computed: {got}")
    out.append(f"Ex6.3 Table 1 of paper:            {table}")
    ex_ok &= got == table and lhs == rhs == pmul([0, 2], [1, 12, 38, 38, 12, 1])
    out.append(f"paper examples reproduced: {ex_ok}")
    out.append("VEREDICTO: CONFIRMADO" if fails == 0 and ex_ok else "VEREDICTO: FALLA")
    print("\n".join(out))

if __name__ == "__main__":
    main()
