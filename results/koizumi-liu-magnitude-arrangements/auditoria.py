"""Second, independent check (separate code): both counterexamples to part (2).

Chambers are the sign vectors realized by integer points (two box sizes must agree). Vertex-transitivity
is excluded because chambers have different distance profiles. Mag(A,q) = sum of the entries of Z^{-1},
computed exactly over Q(q). Requires sympy.
"""
import itertools
from collections import Counter
import sympy as sp
from sympy.polys.matrices import DomainMatrix

q = sp.symbols("q")
F = sp.QQ.frac_field(q)


def topes(normals, m, R):
    out = set()
    for x in itertools.product(range(-R, R + 1), repeat=m):
        s = tuple((v > 0) - (v < 0) for v in (sum(a * b for a, b in zip(nv, x)) for nv in normals))
        if 0 not in s:
            out.add(s)
    return sorted(out)


def check(name, normals, m):
    V = topes(normals, m, 6)
    assert V == topes(normals, m, 9)
    n, N, r = len(normals), len(V), sp.Matrix(normals).rank()
    d = lambda a, b: sum(x != y for x, y in zip(a, b))
    profiles = {tuple(sorted(Counter(d(v, w) for w in V).items())) for v in V}
    Z = DomainMatrix([[F.from_sympy(q ** d(a, b)) for b in V] for a in V], (N, N), F)
    w = Z.lu_solve(DomainMatrix([[F.one] for _ in V], (N, 1), F))
    mag = sp.cancel(F.to_sympy(sum((w[i, 0].element for i in range(N)), F.zero)))
    den = sp.fraction(mag)[1]
    print(f"{name}: n={n}, rank={r}, chambers={N}, distance profiles={len(profiles)}")
    print(f"  Mag = {sp.factor(mag)}")
    print(f"  not vertex-transitive: {len(profiles) > 1};  Phi_{n} divides Q: {sp.rem(den, sp.cyclotomic_poly(n, q), q) == 0}")


check("reducible", [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1)], 4)
check("irreducible", [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)], 4)
