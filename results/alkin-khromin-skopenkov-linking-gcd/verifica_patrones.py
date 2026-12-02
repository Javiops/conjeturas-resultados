# Verificacion independiente de la tabla de 10 patrones (curva de momentos) por dos metodos exactos:
#  (1) interseccion de las aristas de T2 con el disco triangular de T1 (determinantes enteros);
#  (2) diagrama: proyeccion (x,y,z)->(x,y), contando cruces donde T1 pasa por encima de T2 (Fractions).
# Ademas comprueba, para puntos t no consecutivos, que el resultado solo depende del patron de orden.
import itertools, random
from fractions import Fraction
from canon import P, lk_tri, tri_edges, etype, patterns6

def cross2(o, a, b):
    return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])

def lk_diagram(T1, T2, pos):
    """suma de signos de cruces (proyeccion xy) donde T1 pasa por encima de T2, y donde T2 pasa por encima de T1."""
    def edges(T):
        a, b, c = T
        return [(a, b), (b, c), (c, a)]
    over12 = 0
    over21 = 0
    for (u, v) in edges(T1):
        for (w, z) in edges(T2):
            A, B, C, D = pos[u], pos[v], pos[w], pos[z]
            d1 = cross2(A, B, C); d2 = cross2(A, B, D)
            d3 = cross2(C, D, A); d4 = cross2(C, D, B)
            assert d1 != 0 and d2 != 0 and d3 != 0 and d4 != 0
            if (d1 > 0) == (d2 > 0) or (d3 > 0) == (d4 > 0):
                continue
            # parametro s en AB y r en CD del punto de cruce
            denom = (B[0]-A[0])*(D[1]-C[1]) - (B[1]-A[1])*(D[0]-C[0])
            s = Fraction((C[0]-A[0])*(D[1]-C[1]) - (C[1]-A[1])*(D[0]-C[0]), denom)
            r = Fraction((C[0]-A[0])*(B[1]-A[1]) - (C[1]-A[1])*(B[0]-A[0]), denom)
            assert 0 < s < 1 and 0 < r < 1
            z1 = A[2] + s*(B[2]-A[2])
            z2 = C[2] + r*(D[2]-C[2])
            assert z1 != z2
            # signo del cruce: orientacion (sobre, bajo) con regla de la mano derecha
            if z1 > z2:
                sgn = 1 if denom > 0 else -1  # T1 encima
                over12 += sgn
            else:
                sgn = 1 if denom < 0 else -1  # T2 encima: (dir T2) x (dir T1) = -denom
                over21 += sgn
    return over12, over21

def main():
    pats = patterns6()
    pos = {i: P(i+1) for i in range(6)}
    print('patron | interseccion | diagrama(T1 encima, T2 encima)')
    tabla = {}
    for (T1, T2) in pats:
        a = lk_tri(T1, T2, pos)
        o12, o21 = lk_diagram(T1, T2, pos)
        print(T1, T2, a, (o12, o21))
        assert o12 == o21 and abs(o12) == abs(a)
        tabla[(T1, T2)] = a
    # invariancia: puntos t aleatorios crecientes
    rng = random.Random(1)
    for _ in range(200):
        ts = sorted(rng.sample(range(-40, 41), 6))
        pos2 = {i: P(ts[i]) for i in range(6)}
        for (T1, T2) in pats:
            assert lk_tri(T1, T2, pos2) == tabla[(T1, T2)]
            o12, o21 = lk_diagram(T1, T2, pos2)
            assert o12 == o21 and abs(o12) == abs(tabla[(T1, T2)])
    print('invariancia por orden: OK (200 muestras de parametros t)')
    # conteos sin signo de tipos de pares de aristas por patron
    for (T1, T2) in pats:
        cnt = [0, 0, 0]
        for (e, _) in tri_edges(T1):
            for (f, _) in tri_edges(T2):
                cnt[etype(e, f)] += 1
        print(T1, T2, 'n1,n2,n3 =', cnt, ' paridades', [c % 2 for c in cnt])

if __name__ == '__main__':
    main()
