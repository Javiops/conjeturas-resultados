# Exploracion: embeddings "canonicos" (invariantes por orden) de K_n.
# Base: embedding lineal en la curva de momentos P(t)=(t,t^2,t^3).
# Cambios de cruce: x_{ef} = beta[tipo(e,f)], tipo en {1: separadas, 2: entrelazadas, 3: anidadas}.
import itertools, math, sys
from fractions import Fraction

def P(t):
    return (t, t*t, t*t*t)

def sub(a, b):
    return (a[0]-b[0], a[1]-b[1], a[2]-b[2])

def det3(u, v, w):
    return (u[0]*(v[1]*w[2]-v[2]*w[1]) - u[1]*(v[0]*w[2]-v[2]*w[0]) + u[2]*(v[0]*w[1]-v[1]*w[0]))

def orient(p, q, r, s):
    d = det3(sub(q, p), sub(r, p), sub(s, p))
    assert d != 0
    return 1 if d > 0 else -1

def seg_tri_sign(u, v, a, b, c):
    """signo de la interseccion del segmento orientado u->v con el triangulo orientado abc (0 si no se cortan)."""
    su = orient(a, b, c, u)
    sv = orient(a, b, c, v)
    if su == sv:
        return 0
    s1 = orient(u, v, a, b)
    s2 = orient(u, v, b, c)
    s3 = orient(u, v, c, a)
    if s1 == s2 == s3:
        return sv
    return 0

def lk_tri(T1, T2, pos):
    """enlace de los triangulos T1=(a<b<c), T2=(d<e<f) orientados a->b->c->a con vertices pos[i]."""
    a, b, c = (pos[i] for i in T1)
    d, e, f = T2
    tot = 0
    for (u, v) in ((d, e), (e, f), (f, d)):
        tot += seg_tri_sign(pos[u], pos[v], a, b, c)
    return tot

def tri_edges(T):
    a, b, c = T
    return [((a, b), 1), ((b, c), 1), ((a, c), -1)]

def etype(e, f):
    pts = sorted(e + f)
    first = (pts[0], pts[1])
    if e == first or f == first:
        return 0  # separadas
    if e == (pts[0], pts[2]) or f == (pts[0], pts[2]):
        return 1  # entrelazadas
    return 2  # anidadas

def patterns6():
    pats = []
    for a, b in itertools.combinations(range(1, 6), 2):
        T1 = (0, a, b)
        T2 = tuple(sorted(set(range(6)) - set(T1)))
        pats.append((T1, T2))
    return pats

def main():
    pos = {i: P(i+1) for i in range(6)}
    pats = patterns6()
    rows = []
    for (T1, T2) in pats:
        c = lk_tri(T1, T2, pos)
        c2 = lk_tri(T2, T1, pos)
        assert c == c2, (T1, T2, c, c2)
        m = [0, 0, 0]
        for (e, se) in tri_edges(T1):
            for (f, sf) in tri_edges(T2):
                m[etype(e, f)] += se*sf
        rows.append((T1, T2, c, m))
        print(T1, T2, 'c=', c, 'M=', m)
    print('suma c =', sum(r[2] for r in rows))

if __name__ == '__main__':
    main()
