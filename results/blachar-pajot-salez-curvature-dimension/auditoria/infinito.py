import sys, itertools
from fractions import Fraction as F
sys.path.insert(0, __file__.rsplit('\\', 1)[0])
from bakry import *

class Lazy(dict):
    def __init__(self, nb):
        self.nb = nb
    def __missing__(self, k):
        v = sorted(set(self.nb(k)) - {k}, key=str); self[k] = v; return v

def dinf(S):
    mul = lambda g, s: (g[0] * s[0], g[1] + g[0] * s[1])
    # Cayley no dirigido: g ~ g s y g ~ g s^{-1}
    inv = lambda s: (s[0], -s[0] * s[1])
    SS = set(S) | {inv(s) for s in S}
    return Lazy(lambda g: [mul(g, s) for s in SS])

if __name__ != "__main__": raise SystemExit
o = (1, 0)
res = {}
for c in itertools.product((0, 12, -12), (4, -8, 16), (1, -11, 13), (10, -2, 22)):
    S = [(1, 4), (1, -4)] + [(-1, x) for x in c]
    G = dinf(S)
    if len(G[o]) != 6: continue
    psd, n, f, B = n_opt(G, o)
    res.setdefault((psd, n), []).append(c)
for k, v in res.items():
    print(k, v[:4], len(v))

# el levantamiento natural: c = (0,4,1,-2)
S = [(1, 4), (1, -4), (-1, 0), (-1, 4), (-1, 1), (-1, -2)]
G = dinf(S)
psd, n, f, B = n_opt(G, o)
print("D_inf, S={x+-4, -x, 4-x, 1-x, -2-x}: |B2|=", len(B), "psd", psd, "n_opt", n, "tau en o:", sorted(len(set(G[o]) & set(G[x])) for x in G[o]))
# comprobar que B2(o) del levantamiento es isomorfo localmente: tamanos de esferas
dist = ball(G, o, 3); print("esferas:", [sum(1 for v in dist.values() if v == r) for r in range(4)])
