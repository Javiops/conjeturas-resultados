import sys, json
from fractions import Fraction as F
sys.path.insert(0, __file__.rsplit('\\', 1)[0])
from bakry import *

def dihedral_cayley(m, S):
    # elemento (e,b): x -> e x + b en Z_m ; producto g*s = g o s
    el = [(e, b) for e in (1, -1) for b in range(m)]
    mul = lambda g, s: (g[0] * s[0], (g[1] + g[0] * s[1]) % m)
    return cayley(el, mul, S)

def informe(nombre, adj, verts=None):
    d = {len(v) for v in adj.values()}
    E = sum(len(v) for v in adj.values()) // 2
    print(f"== {nombre}: |V|={len(adj)} |E|={E} grados={d} tau={taus(adj)}")
    res = set()
    for o in (verts or adj):
        psd, n, f, B = n_opt(adj, o)
        res.add((psd, n))
    print("   (CD(0,inf) en o, n_opt(o)) sobre vertices:", res)
    return res

S12 = [(1, 4), (1, 8), (-1, 0), (-1, 4), (-1, 1), (-1, 10)]
G = dihedral_cayley(12, S12)
informe("Cay(D12,S)", G)

# funcion test concreta en la identidad
o = (1, 0)
psd, n, f, B = n_opt(G, o)
# escalar a enteros
from math import lcm
L = lcm(*[x.denominator for x in f.values()])
fi = {k: v * L for k, v in f.items()}
D = lap(G, fi, o); g2 = gam2(G, fi, fi, o)
print("f entera (escala", L, "):", {k: int(v) for k, v in fi.items() if v})
print("Delta f(o) =", D, " Gamma2(f,f)(o) =", g2, " (Delta f)^2/6 =", D * D / 6, " diferencia =", g2 - D * D / 6)

# conectividad
seen = ball(G, o, 100); print("conexo:", len(seen) == len(G))

# comparar con aristas del JSON del caso (solo lectura)
import os
J = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "contraejemplo.json"), encoding="utf-8"))
lab = [tuple(x) for x in J["etiquetas"]]
EJ = {frozenset((lab[a], lab[b])) for a, b in J["aristas"]}
EM = {frozenset((a, b)) for a in G for b in G[a]}
print("aristas JSON == mias:", EJ == EM)
# funcion test del JSON
ft = {}
for k, v in J["funcion_test"]["valores"].items():
    e, b = map(int, k.split(",")); ft[(e, b)] = F(v)
print("JSON f: Delta =", lap(G, ft, o), "Gamma2 =", gam2(G, ft, ft, o))
