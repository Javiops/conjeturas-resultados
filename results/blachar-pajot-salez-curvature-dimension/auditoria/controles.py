import itertools, sys
from fractions import Fraction as F
sys.path.insert(0, __file__.rsplit('\\', 1)[0])
from bakry import *

def cyc(n):
    return from_edges([(i, (i + 1) % n) for i in range(n)])

def torus(m, k):
    V = list(itertools.product(range(m), repeat=k))
    E = []
    for v in V:
        for i in range(k):
            w = list(v); w[i] = (w[i] + 1) % m; E.append((v, tuple(w)))
    return from_edges(E)

def complete(n):
    return from_edges(list(itertools.combinations(range(n), 2)))

def cube(k):
    V = list(itertools.product((0, 1), repeat=k))
    return from_edges([(v, w) for v, w in itertools.combinations(V, 2) if sum(a != b for a, b in zip(v, w)) == 1])

def rep(name, adj, o, kap=None):
    psd, n, f, B = n_opt(adj, o)
    d = len(adj[o]); t = taus(adj)
    s = f"{name}: d={d} tau={t} CD(0,inf)={psd} n_opt={n}"
    if kap is not None:
        s += f" | CD({kap},inf)={kappa_ok(adj,o,F(kap))} CD({kap}+1/100,inf)={kappa_ok(adj,o,F(kap)+F(1,100))}"
    print(s)

rep("C7 (~Z)", cyc(7), 0, 0)
rep("Z^2 (toro 7x7)", torus(7, 2), (0, 0), 0)
rep("Z^3 (toro 7^3)", torus(7, 3), (0, 0, 0), 0)
for n in (3, 4, 5, 6):
    rep(f"K{n} [esperado n=4(n-1)/(n+2)={F(4*(n-1),n+2)}, kappa=1+n/2]", complete(n), 0, F(2 + n, 2))
for k in (2, 3, 4):
    rep(f"Q{k} [kappa=2 esperado]", cube(k), (0,) * k, 2)

# grafo de 7 vertices del articulo (Seccion 3)
E7 = [("C","B"),("C","D"),("C","A"),("E","F"),("E","D"),("E","A"),("G","F"),("G","D"),("G","A"),("B","A")]
g7 = from_edges(E7)
kap = {"A": 0, "D": 1, "F": F(3, 2)}
for x, k in kap.items():
    print("7v", x, "CD(k,inf)", kappa_ok(g7, x, F(k)), "CD(k+1/100)", kappa_ok(g7, x, F(k) + F(1, 100)))
f = {"A": 0, "B": -2, "C": -1, "D": 2, "E": 2, "F": 4, "G": 2}
f = {k: F(v) for k, v in f.items()}
print("7v: Delta f(A) =", lap(g7, f, "A"), " Gamma2 f(A) =", gam2(g7, f, f, "A"))
for x in "ABCDEFG":
    print("7v", x, n_opt(g7, x)[:2])
