import sys, itertools
from fractions import Fraction as F
sys.path.insert(0, __file__.rsplit('\\', 1)[0])
from bakry import *
exec(open(__file__.rsplit("\\",1)[0]+"\infinito.py").read().split("if __name__")[0])

def dih(m, S):
    el = [(e, b) for e in (1, -1) for b in range(m)]
    return cayley(el, lambda g, s: (g[0] * s[0], (g[1] + g[0] * s[1]) % m), S)

def summary(name, G, verts=None):
    r = {}
    for o in (verts or list(G)):
        psd, n, f, B = n_opt(G, o); r.setdefault((psd, n), 0); r[(psd, n)] += 1
    d = {len(v) for v in G.values()} if not isinstance(G, Lazy) else {len(G[o]) for o in verts}
    print(f"{name}: grados={d} |V|={len(G) if not isinstance(G,Lazy) else 'inf'} resultados={r}")

# D14
S14 = [(-1, 0), (-1, 1), (-1, 8), (-1, 11), (-1, 13), (1, 7)]
G14 = dih(14, S14)
summary("Cay(D14)", G14); print("  tau", taus(G14), "conexo", len(ball(G14, (1, 0), 99)) == 28)

# A4 x Z2, permutaciones como tuplas, (p o q)(i) = p[q[i]]
def comp(p, q): return tuple(p[q[i]] for i in range(4))
A4 = set([(0, 1, 2, 3)]); r = (1, 2, 0, 3); a = (1, 0, 3, 2); b = (2, 3, 0, 1)
fr = [(0, 1, 2, 3)]
while fr:
    nf = []
    for p in fr:
        for s in (r, a):
            q = comp(p, s)
            if q not in A4: A4.add(q); nf.append(q)
    fr = nf
r2 = comp(r, r)
S7 = [(r, 0), (r2, 0), (r, 1), (r2, 1), (a, 0), (a, 1), (b, 0)]
el = [(p, z) for p in A4 for z in (0, 1)]
G7 = cayley(el, lambda g, s: (comp(g[0], s[0]), (g[1] + s[1]) % 2), S7)
summary("Cay(A4xZ2)", G7); print("  |A4|", len(A4), "tau", taus(G7), "conexo", len(ball(G7, ((0,1,2,3),0), 99)) == 24)
o7 = ((0, 1, 2, 3), 0)
B, M, Gm, v = matrices(G7, o7)
# testigo: f en ker(M) con v.f != 0
# buscar via solve de M x = 0 con fijacion: usar base del nucleo
n = len(B)
A = [row[:] for row in M]
# nucleo por eliminacion
piv = []; R = 0
for c in range(n):
    p = next((i for i in range(R, n) if A[i][c] != 0), None)
    if p is None: continue
    A[R], A[p] = A[p], A[R]
    for i in range(n):
        if i != R and A[i][c] != 0:
            k = A[i][c] / A[R][c]; A[i] = [x - k * y for x, y in zip(A[i], A[R])]
    piv.append(c); R += 1
free = [c for c in range(n) if c not in piv]
for fc in free:
    x = [F(0)] * n; x[fc] = F(1)
    for i, c in enumerate(piv): x[c] = -A[i][fc] / A[i][c]
    dv = sum(p * q for p, q in zip(v, x))
    if dv != 0:
        f = dict(zip(B, x))
        print("  testigo A4xZ2: Delta f(o) =", lap(G7, f, o7), " Gamma2(f,f)(o) =", gam2(G7, f, f, o7))
        break

# producto cartesiano Cay(D12) x Z (infinito, crecimiento lineal)
S12 = [(1, 4), (1, 8), (-1, 0), (-1, 4), (-1, 1), (-1, 10)]
G12 = dih(12, S12)
P = Lazy(lambda u: [(w, u[1]) for w in G12[u[0]]] + [(u[0], u[1] + 1), (u[0], u[1] - 1)])
summary("Cay(D12) x Z", P, [((1, 0), 0), ((-1, 3), 0)])
# Cay(D12) x Z^k? y A4xZ2 x Z
P7 = Lazy(lambda u: [(w, u[1]) for w in G7[u[0]]] + [(u[0], u[1] + 1), (u[0], u[1] - 1)])
summary("Cay(A4xZ2) x Z", P7, [(o7, 0)])
P14 = Lazy(lambda u: [(w, u[1]) for w in G14[u[0]]] + [(u[0], u[1] + 1), (u[0], u[1] - 1)])
summary("Cay(D14) x Z", P14, [((1, 0), 0)])
