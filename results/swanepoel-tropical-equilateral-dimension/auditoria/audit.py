"""Auditoría independiente: métrica tropical en R^n (coordenada 0 añadida).
Todo con enteros exactos."""
import itertools, random, sys
from math import comb
import networkx as nx

def hat(p): return (0,) + tuple(p)
def dist(p, q):
    v = [a - b for a, b in zip(hat(p), hat(q))]
    return max(v) - min(v)

def P(x, y):
    v = [a - b for a, b in zip(hat(x), hat(y))]
    m = max(v)
    return frozenset(t for t, a in enumerate(v) if a == m)

def B(n): return comb(n + 1, (n + 1) // 2)

# 1) lema de conflicto en ternas equiláteras aleatorias/exhaustivas
def check_conflict(n, D, d):
    pts = list(itertools.product(range(-D, D + 1), repeat=n))
    z = (0,) * n
    sph = [p for p in pts if dist(p, z) == d]
    bad = tot = 0
    for p, q in itertools.combinations(sph, 2):
        if dist(p, q) != d: continue
        tri = [z, p, q]
        for a, b, e in itertools.permutations(tri):
            tot += 1
            if P(a, b) & P(b, e) and not P(b, a) <= P(b, e):
                bad += 1
    return tot, bad

# 2) construcción (U_i, D_i) y comprobación de Bollobás
def bollobas_check(S):
    m = len(S)
    Pm = {(i, j): P(S[i], S[j]) for i in range(m) for j in range(m) if i != j}
    U, Dd = [], []
    for i in range(m):
        fam = {Pm[i, j] for j in range(m) if j != i}
        mins = [M for M in fam if not any(T < M for T in fam)]
        Ui = frozenset().union(*mins)
        Di = frozenset().union(*[Pm[k, i] for k in range(m) if k != i]) - Ui
        U.append(Ui); Dd.append(Di)
    for i in range(m):
        assert not (U[i] & Dd[i])
        for j in range(m):
            if i != j: assert U[i] & Dd[j], (S, i, j)
    return True

# 3) máximo conjunto equilátero en una rejilla (sin pérdida: un punto = 0)
def max_equilateral(n, d):
    R = range(-d, d + 1)
    z = (0,) * n
    sph = [p for p in itertools.product(R, repeat=n) if dist(p, z) == d]
    G = nx.Graph(); G.add_nodes_from(sph)
    for p, q in itertools.combinations(sph, 2):
        if dist(p, q) == d: G.add_edge(p, q)
    best = []
    cnt = 0
    for c in nx.find_cliques(G):
        S = [z] + c
        cnt += 1
        bollobas_check(S)
        if len(S) > len(best): best = S
    return len(best), best, cnt

if __name__ == "__main__":
    # cota inferior
    for n in range(1, 8):
        N = n + 1; k = N // 2
        pts = []
        for T in itertools.combinations(range(N), k):
            chi = [1 if t in T else 0 for t in range(N)]
            pts.append(tuple(chi[t] - chi[0] for t in range(1, N)))
        ok = len(set(pts)) == B(n) and all(dist(p, q) == 2 for p, q in itertools.combinations(pts, 2))
        print(f"cota inferior n={n}: {len(pts)} puntos, equilátero={ok}, B={B(n)}")
    for n, D, d in [(2, 4, 1), (2, 4, 2), (2, 4, 3), (2, 4, 4), (3, 3, 1), (3, 3, 2), (3, 3, 3), (4, 2, 2)]:
        print("conflicto", n, d, check_conflict(n, D, d))
    for n, ds in [(1, [1, 2, 3]), (2, [1, 2, 3, 4, 5, 6]), (3, [1, 2, 3, 4, 5]), (4, [1, 2, 3])]:
        for d in ds:
            sz, best, cnt = max_equilateral(n, d)
            print(f"n={n} d={d}: máximo={sz} (B={B(n)}), cliques maximales={cnt}, Lema3 OK", flush=True)
            assert sz <= B(n)
    # aleatorio: conjuntos equiláteros grandes en R^4, R^5 por búsqueda voraz
    random.seed(1)
    for n, d in [(4, 4), (5, 2), (5, 4)]:
        R = range(-d, d + 1)
        for _ in range(300):
            S = [(0,) * n]
            cand = [p for p in itertools.product(R, repeat=n) if dist(p, S[0]) == d] if n == 4 or d == 2 else None
            if cand is None:
                cand = [tuple(random.randint(-d, d) for _ in range(n)) for _ in range(20000)]
            random.shuffle(cand)
            for p in cand:
                if p not in S and all(dist(p, q) == d for q in S): S.append(p)
            bollobas_check(S); assert len(S) <= B(n)
        print(f"aleatorio n={n} d={d}: OK")
