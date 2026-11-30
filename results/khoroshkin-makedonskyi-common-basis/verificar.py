"""
Verificacion independiente del supuesto contraejemplo a la conjetura de la base comun
(distributividad del reticulo generado por los modulos de Garsia-Haiman GH_lambda, lambda |- N).

Todo se recalcula desde cero a partir de: N, la terna de particiones y el bigrado.
Aritmetica exacta (enteros / Fraction / sympy Rational). No se usa ningun numero del JSON
salvo la descripcion del objeto (N, terna, bigrado).
"""
import json
import sys
import itertools
import random
from fractions import Fraction

import sympy

OK = True


def fallo(motivo):
    print(f"VEREDICTO: RECHAZADO {motivo}")
    sys.exit(1)


# ---------------------------------------------------------------- carga
with open("contraejemplo.json", encoding="utf-8") as f:
    obj = json.load(f)

N = obj["N"]
bigrado = tuple(obj["bigrado"])
terna = obj["terna"]
X_lam, Y_lam, Z_lam = (tuple(terna[k]) for k in ("X", "Y", "Z"))
print(f"Objeto: N={N}, bigrado={bigrado}, X={X_lam}, Y={Y_lam}, Z={Z_lam}")

# ---------------------------------------------------------------- hipotesis
if not (isinstance(N, int) and N >= 1):
    fallo("N no es entero >= 1")
for lam in (X_lam, Y_lam, Z_lam):
    if not all(isinstance(v, int) and v >= 1 for v in lam):
        fallo(f"{lam} tiene partes no enteras positivas")
    if list(lam) != sorted(lam, reverse=True):
        fallo(f"{lam} no es una particion (no es decreciente)")
    if sum(lam) != N:
        fallo(f"{lam} no es particion de N={N}")
if len({X_lam, Y_lam, Z_lam}) != 3:
    print("Aviso: particiones repetidas en la terna (la distributividad seria trivial)")
a0, b0 = bigrado
if not (isinstance(a0, int) and isinstance(b0, int) and a0 >= 0 and b0 >= 0):
    fallo("bigrado invalido")
print("Hipotesis: N entero >= 1, X, Y, Z particiones de N distintas, bigrado en Z_>=0^2: OK")

NV = 2 * N  # variables: indice 2i -> x_{i+1}, 2i+1 -> y_{i+1}


def celdas(lam):
    # (p, q): p = columna (exponente de x), q = fila (exponente de y)
    return [(p, q) for q in range(len(lam)) for p in range(lam[q])]


def perm_sign(perm):
    s = 1
    perm = list(perm)
    for i in range(len(perm)):
        while perm[i] != i:
            j = perm[i]
            perm[i], perm[j] = perm[j], perm[i]
            s = -s
    return s


def delta(lam):
    """Determinante det[x_i^{p_j} y_i^{q_j}] como dict exponentes -> coeficiente entero."""
    cs = celdas(lam)
    assert len(cs) == N
    poly = {}
    for perm in itertools.permutations(range(N)):
        e = [0] * NV
        for i in range(N):
            p, q = cs[perm[i]]
            e[2 * i] = p
            e[2 * i + 1] = q
        e = tuple(e)
        poly[e] = poly.get(e, 0) + perm_sign(perm)
    return {k: v for k, v in poly.items() if v != 0}


def evaluar(poly, punto):
    tot = 0
    for e, c in poly.items():
        t = c
        for k, ek in enumerate(e):
            if ek:
                t *= punto[k] ** ek
        tot += t
    return tot


def bideg(e):
    return (sum(e[0::2]), sum(e[1::2]))


def deriv(poly, var):
    out = {}
    for e, c in poly.items():
        if e[var] > 0:
            e2 = list(e)
            e2[var] -= 1
            e2 = tuple(e2)
            out[e2] = out.get(e2, 0) + c * e[var]
    return {k: v for k, v in out.items() if v != 0}


# ---------------------------------------------------------------- RREF exacta dispersa
class Espacio:
    """Subespacio dado por una RREF completamente reducida (filas dict monomio -> Fraction)."""

    def __init__(self):
        self.piv = {}  # columna pivote -> fila (coef pivote = 1, ceros en otros pivotes)

    def reducir(self, v):
        v = {k: Fraction(c) for k, c in v.items() if c != 0}
        for c in [c for c in v if c in self.piv]:
            if c in v and v[c] != 0:
                f = v[c]
                for k, val in self.piv[c].items():
                    nv = v.get(k, 0) - f * val
                    if nv == 0:
                        v.pop(k, None)
                    else:
                        v[k] = nv
        return v

    def insertar(self, v):
        v = self.reducir(v)
        if not v:
            return False
        c = min(v)
        f = v[c]
        v = {k: val / f for k, val in v.items()}
        for c2, fila in self.piv.items():
            if c in fila:
                g = fila[c]
                for k, val in v.items():
                    nv = fila.get(k, 0) - g * val
                    if nv == 0:
                        fila.pop(k, None)
                    else:
                        fila[k] = nv
        self.piv[c] = v
        return True

    def dim(self):
        return len(self.piv)

    def base(self):
        return list(self.piv.values())

    def contiene(self, v):
        return not self.reducir(v)


# ---------------------------------------------------------------- modulos GH por componentes
def modulo_GH(lam, objetivo):
    """Calcula GH_lam en todos los bigrados (a,b) >= objetivo (componente a componente),
    usando V_(a,b) = sum_i d/dx_i V_(a+1,b) + sum_i d/dy_i V_(a,b+1).
    Ademas comprueba que la via solo-x y la via solo-y dan el mismo espacio."""
    D = delta(lam)
    degs = {bideg(e) for e in D}
    assert len(degs) == 1, "Delta no es bihomogeneo"
    (Dx, Dy) = degs.pop()
    V = {}
    for a in range(Dx, objetivo[0] - 1, -1):
        for b in range(Dy, objetivo[1] - 1, -1):
            if (a, b) == (Dx, Dy):
                E = Espacio()
                E.insertar(D)
                V[(a, b)] = E
                continue
            Ex, Ey = Espacio(), Espacio()
            if a < Dx:
                for fila in V[(a + 1, b)].base():
                    for i in range(N):
                        Ex.insertar(deriv(fila, 2 * i))
            if b < Dy:
                for fila in V[(a, b + 1)].base():
                    for i in range(N):
                        Ey.insertar(deriv(fila, 2 * i + 1))
            if a < Dx and b < Dy:
                # comprobacion cruzada: ambas vias deben coincidir
                assert Ex.dim() == Ey.dim(), (lam, a, b, Ex.dim(), Ey.dim())
                for fila in Ex.base():
                    assert Ey.contiene(fila), (lam, a, b)
                V[(a, b)] = Ex
            else:
                V[(a, b)] = Ex if a < Dx else Ey
    return D, (Dx, Dy), V


def componente_fuerza_bruta(D, Dgrad, objetivo):
    """Todas las derivadas d_x^alpha d_y^beta Delta del bigrado objetivo, sin encadenar."""
    (Dx, Dy) = Dgrad
    kx, ky = Dx - objetivo[0], Dy - objetivo[1]
    E = Espacio()
    if kx < 0 or ky < 0:
        return E
    for ax in itertools.combinations_with_replacement(range(N), kx):
        P = D
        for i in ax:
            P = deriv(P, 2 * i)
        if not P:
            continue
        for ay in itertools.combinations_with_replacement(range(N), ky):
            Q = P
            for i in ay:
                Q = deriv(Q, 2 * i + 1)
                if not Q:
                    break
            if Q:
                E.insertar(Q)
    return E


# ---------------------------------------------------------------- comprobaciones de Delta
rng = random.Random(12345)
mods = {}
for nombre, lam in (("X", X_lam), ("Y", Y_lam), ("Z", Z_lam)):
    D, Dg, V = modulo_GH(lam, bigrado)
    # Delta = det evaluado con sympy en puntos enteros aleatorios
    cs = celdas(lam)
    for _ in range(3):
        pt = [rng.randint(-5, 5) for _ in range(NV)]
        M = sympy.Matrix(N, N, lambda i, j: sympy.Integer(pt[2 * i]) ** cs[j][0] * sympy.Integer(pt[2 * i + 1]) ** cs[j][1])
        assert M.det() == evaluar(D, pt), "Delta no coincide con el determinante"
    # Delta no nulo y antisimetrico bajo la transposicion diagonal (x1,y1)<->(x2,y2)
    assert D
    sw = {}
    for e, c in D.items():
        e2 = list(e)
        e2[0], e2[1], e2[2], e2[3] = e[2], e[3], e[0], e[1]
        sw[tuple(e2)] = c
    assert all(sw.get(e, 0) == -c for e, c in D.items()) and len(sw) == len(D)
    Vb = V[bigrado]
    # metodo independiente: fuerza bruta de todas las derivadas
    Fb = componente_fuerza_bruta(D, Dg, bigrado)
    assert Fb.dim() == Vb.dim() and all(Vb.contiene(r) for r in Fb.base()), "fuerza bruta != cadena"
    # S_N-estabilidad de la componente (generadores (12) y (12...N))
    def actuar(poly, sigma):
        out = {}
        for e, c in poly.items():
            e2 = [0] * NV
            for i in range(N):
                e2[2 * sigma[i]] = e[2 * i]
                e2[2 * sigma[i] + 1] = e[2 * i + 1]
            out[tuple(e2)] = c
        return out
    for sigma in ([1, 0] + list(range(2, N)), list(range(1, N)) + [0]):
        for r in Vb.base():
            assert Vb.contiene(actuar(r, sigma)), "componente no S_N-estable"
    print(f"GH_{lam}: deg(Delta)=(x:{Dg[0]}, y:{Dg[1]}), {len(D)} monomios; "
          f"dim componente {bigrado} = {Vb.dim()} (cadena = fuerza bruta, ambas vias x/y coinciden, S_N-estable)")
    mods[nombre] = Vb

# ---------------------------------------------------------------- dimension total N! (cordura)
def dim_total(lam):
    D, Dg, V = modulo_GH(lam, (0, 0))
    return sum(E.dim() for E in V.values()), {k: E.dim() for k, E in V.items() if E.dim()}


import math
for lam in (X_lam, Y_lam, Z_lam):
    tot, hs = dim_total(lam)
    # simetria de Hilbert (a,b) <-> (Dx-a, Dy-b) (dualidad por el producto apolar con Delta)
    Dx = max(k[0] for k in hs); Dy = max(k[1] for k in hs)
    sim = all(hs.get((Dx - a, Dy - b), 0) == d for (a, b), d in hs.items())
    print(f"dim total GH_{lam} = {tot} (N! = {math.factorial(N)}), simetria de Hilbert: {sim}")
    if tot != math.factorial(N) or not sim:
        fallo(f"comprobacion de cordura fallida para GH_{lam}")

# ---------------------------------------------------------------- algebra lineal en el bigrado
monos = sorted({k for E in mods.values() for r in E.base() for k in r})
idx = {m: i for i, m in enumerate(monos)}
for m in monos:
    assert bideg(m) == bigrado
n_amb = math.comb(N + a0 - 1, a0) * math.comb(N + b0 - 1, b0)
print(f"monomios usados: {len(monos)} (espacio ambiente de bigrado {bigrado}: {n_amb})")


def mat(E):
    return sympy.Matrix([[r.get(m, 0) for m in monos] for r in E.base()]) if E.dim() else sympy.zeros(0, len(monos))


def espacio_de(filas):
    E = Espacio()
    for f in filas:
        E.insertar(f)
    return E


def suma(*Es):
    return espacio_de([r for E in Es for r in E.base()])


def interseccion(A, B):
    """Interseccion exacta via nucleo con sympy (metodo independiente de la RREF propia)."""
    MA, MB = mat(A), mat(B)
    if MA.rows == 0 or MB.rows == 0:
        return Espacio()
    K = MA.T.row_join(-MB.T)  # columnas: coeficientes en A y en B
    filas = []
    for v in K.nullspace():
        coefA = v[:MA.rows, 0]
        w = (sympy.Matrix(coefA).T * MA)
        filas.append({monos[j]: Fraction(int(sympy.fraction(w[0, j])[0]), int(sympy.fraction(w[0, j])[1]))
                      for j in range(len(monos)) if w[0, j] != 0})
    return espacio_de(filas)


def rango_sympy(E):
    return mat(E).rank() if E.dim() else 0


X, Y, Z = mods["X"], mods["Y"], mods["Z"]
for nm, E in (("X", X), ("Y", Y), ("Z", Z)):
    assert rango_sympy(E) == E.dim()

resultados = {}
todo_distrib = True
for (nA, A), (nB, B), (nC, C) in [(("X", X), ("Y", Y), ("Z", Z)),
                                  (("Y", Y), ("X", X), ("Z", Z)),
                                  (("Z", Z), ("X", X), ("Y", Y))]:
    BC = suma(B, C)
    ABC = suma(A, B, C)
    # dim A∩(B+C) de dos formas: formula de Grassmann y nucleo explicito
    d1 = A.dim() + BC.dim() - ABC.dim()
    I1 = interseccion(A, BC)
    assert I1.dim() == d1, "Grassmann != nucleo"
    assert rango_sympy(BC) == BC.dim() and rango_sympy(ABC) == ABC.dim()
    AB = interseccion(A, B)
    AC = interseccion(A, C)
    assert AB.dim() == A.dim() + B.dim() - suma(A, B).dim()
    assert AC.dim() == A.dim() + C.dim() - suma(A, C).dim()
    S = suma(AB, AC)
    d2 = S.dim()
    assert rango_sympy(S) == d2
    # segunda forma: dim(AB+AC) = dim AB + dim AC - dim(AB∩AC)
    d2b = AB.dim() + AC.dim() - interseccion(AB, AC).dim()
    assert d2 == d2b
    # inclusion siempre cierta: (A∩B)+(A∩C) ⊂ A∩(B+C)
    assert all(I1.contiene(r) for r in S.base())
    print(f"{nA}∩({nB}+{nC}): dim = {d1};  ({nA}∩{nB})+({nA}∩{nC}): dim = {d2} "
          f"[dim {nA}∩{nB} = {AB.dim()}, dim {nA}∩{nC} = {AC.dim()}, dim {nB}+{nC} = {BC.dim()}, dim {nA}+{nB}+{nC} = {ABC.dim()}]")
    if d1 != d2:
        todo_distrib = False

print("Argumento: si existiera una base B con cada GH_lambda = span(B ∩ GH_lambda), sumas e intersecciones")
print("de la familia corresponderian a uniones e intersecciones de subconjuntos de B, y por tanto")
print("X∩(Y+Z) = (X∩Y)+(X∩Z). Como todos son bigraduados, la identidad deberia valer en cada bigrado.")
print("El calculo se hace sobre Q; las dimensiones de sumas/intersecciones no cambian al extender a C.")

if todo_distrib:
    fallo("la ley distributiva se cumple para la terna en el bigrado indicado")
print("VEREDICTO: CONFIRMADO")
sys.exit(0)
