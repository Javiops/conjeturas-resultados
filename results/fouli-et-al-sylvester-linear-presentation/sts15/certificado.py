"""Certificado exacto sobre Z (luego sobre Q y todo cuerpo de caracteristica que no divida w(z))
de beta_{2,4}(GMA) >= 1 para el STS(15) dado:
  z en K_2 (grado 4) con d2 z = 0 (ciclo),
  w funcional en K_2 con w o d3 = 0 (anula bordes),
  w(z) != 0  =>  z no es borde  =>  H_2(K)_4 != 0.
"""
import sys, itertools, time
import numpy as np
from fractions import Fraction
from gma import *
from sts15 import B

def left_null(D, p):
    """base canonica (RREF) del espacio {w : w^T D = 0} mod p"""
    D = np.array(D, dtype=np.int64) % p
    m, n = D.shape
    A = np.concatenate([D, np.eye(m, dtype=np.int64)], axis=1)
    r = 0
    for c in range(n):
        if r == m: break
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + nz[0]
        if piv != r: A[[r, piv]] = A[[piv, r]]
        A[r] = (A[r] * pow(int(A[r, c]), p - 2, p)) % p
        below = np.nonzero(A[r + 1:, c])[0] + r + 1
        if below.size:
            f = A[below, c].copy()
            A[below] = (A[below] - (f[:, None] * A[r][None, :]) % p) % p
        r += 1
    N = A[r:, n:]
    # RREF de N (canonico)
    N = N.copy(); k, n2 = N.shape; rr = 0
    for c in range(n2):
        if rr == k: break
        nz = np.nonzero(N[rr:, c])[0]
        if nz.size == 0: continue
        piv = rr + nz[0]
        if piv != rr: N[[rr, piv]] = N[[piv, rr]]
        N[rr] = (N[rr] * pow(int(N[rr, c]), p - 2, p)) % p
        oth = np.nonzero(N[:, c])[0]; oth = oth[oth != rr]
        if oth.size:
            f = N[oth, c].copy()
            N[oth] = (N[oth] - (f[:, None] * N[rr][None, :]) % p) % p
        rr += 1
    return list(N[:rr])

def rref_null(A, p):
    """base canonica del nucleo de A (filas=ecuaciones) mod p, via RREF"""
    A = np.array(A, dtype=np.int64) % p
    m, n = A.shape
    pivcols = []
    r = 0
    for c in range(n):
        if r == m: break
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + nz[0]
        if piv != r: A[[r, piv]] = A[[piv, r]]
        A[r] = (A[r] * pow(int(A[r, c]), p - 2, p)) % p
        oth = np.nonzero(A[:, c])[0]
        oth = oth[oth != r]
        if oth.size:
            f = A[oth, c].copy()
            A[oth] = (A[oth] - (f[:, None] * A[r][None, :]) % p) % p
        pivcols.append(c); r += 1
    free = [c for c in range(n) if c not in set(pivcols)]
    basis = []
    for fc in free:
        v = np.zeros(n, dtype=np.int64); v[fc] = 1
        for i, pc in enumerate(pivcols):
            v[pc] = (-A[i, fc]) % p
        basis.append(v)
    return basis

def ratrec(a, m):
    # reconstruccion racional: a = num/den mod m, |num|,|den| <= sqrt(m/2)
    import math
    bound = math.isqrt(m // 2)
    r0, r1, s0, s1 = m, a % m, 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1, s0, s1 = r1, r0 - q * r1, s1, s0 - q * s1
    if s1 == 0 or abs(s1) > bound: return None
    return Fraction(r1, s1) if s1 > 0 else Fraction(-r1, -s1)

M = Matroid(15, paving3(15, B))
E = frozenset(range(15))
C2 = split(M, basis(M, 2, 4)); C3 = split(M, basis(M, 3, 4)); C1 = split(M, basis(M, 1, 4))
for G in C2:
    if len(G) == 15: break
src2 = C2[G]; src3 = C3[G]; tgt1 = C1[G]
print("bloque G=E: dim K3=%d K2=%d K1=%d" % (len(src3), len(src2), len(tgt1)))
d3 = diff_matrix(M, 3, 4, src3, src2)   # K3 -> K2
d2 = diff_matrix(M, 2, 4, src2, tgt1)   # K2 -> K1
assert not (d2 @ d3).any(), "d2 d3 != 0"

p1, p2 = 2147483647, 2147483629
t = time.time()
N1 = left_null(d3, p1); N2 = left_null(d3, p2)
print("nulidad de d3^T mod p1, p2:", len(N1), len(N2), "(%.1fs)" % (time.time() - t))
# ciclos exactos: nucleo de d2 sobre Z (d2 es pequena) -> usamos los vectores
# z_{L,a,b} combinados; mas facil: tomamos la base del nucleo mod p y verificamos exacto despues.
cert = None
m = p1 * p2
for v1, v2 in zip(N1, N2):
    # CRT
    w = []
    ok = True
    for a1, a2 in zip(v1.tolist(), v2.tolist()):
        x = (a1 + p1 * ((a2 - a1) * pow(p1, -1, p2) % p2)) % m
        q = ratrec(x, m)
        if q is None: ok = False; break
        w.append(q)
    if not ok: continue
    import math
    den = 1
    for q in w: den = den * q.denominator // math.gcd(den, q.denominator)
    wi = np.array([int(q * den) for q in w], dtype=object)
    # verificacion exacta: w o d3 = 0
    if any(sum(int(wi[i]) * int(d3[i, j]) for i in np.nonzero(d3[:, j])[0]) for j in range(d3.shape[1])):
        continue
    # buscar ciclo z con w(z) != 0: el nucleo de d2 sobre Z lo generan
    # z = y_L (x) e_a^e_b con a,b en L (d2 = 0 porque y_a y_L = 0) y diferencias. Probamos todos los de soporte 1 y 2.
    idx = {b: k for k, b in enumerate(src2)}
    for k, (F, T) in enumerate(src2):
        z = np.zeros(len(src2), dtype=np.int64); z[k] = 1
        if not (d2 @ z).any() and wi[k] != 0:
            cert = (wi, z, k); break
    if cert is None:
        # ciclos de dos terminos
        cols = [d2[:, k] for k in range(len(src2))]
        for k1, k2 in itertools.combinations(range(len(src2)), 2):
            for s in (1, -1):
                if not (cols[k1] + s * cols[k2]).any():
                    val = wi[k1] + s * wi[k2]
                    if val != 0:
                        z = np.zeros(len(src2), dtype=np.int64); z[k1] = 1; z[k2] = s
                        cert = (wi, z, (k1, k2)); break
            if cert: break
    if cert: break

if cert is None:
    print("SIN CERTIFICADO"); sys.exit(1)
wi, z, k = cert
assert not (d2 @ z).any()
wz = sum(int(a) * int(b) for a, b in zip(wi, z))
print("ciclo z:", [(sorted(src2[i][0]), src2[i][1], int(z[i])) for i in np.nonzero(z)[0]])
nzw = [(sorted(src2[i][0]), src2[i][1], int(wi[i])) for i in range(len(wi)) if wi[i] != 0]
print("w: %d entradas no nulas; valores distintos: %s" % (len(nzw), sorted(set(int(x) for x in wi if x != 0))))
print("w(z) =", wz, " (entero no nulo => z no es borde sobre Q ni sobre F_p si p no divide", wz, ")")
import json
json.dump({"w": [[sorted(F), list(T), int(c)] for (F, T), c in zip(src2, wi) if c != 0],
           "z": [[sorted(src2[i][0]), list(src2[i][1]), int(z[i])] for i in np.nonzero(z)[0]]},
          open("certificado_sts15.json", "w"))
