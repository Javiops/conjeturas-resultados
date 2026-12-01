import itertools, sys, time
from gma import *

def run(name, n, cl, maxi=None, p=P):
    t = time.time()
    M = Matroid(n, cl, name)
    print("==", name, "n=%d rango=%d flats por rango=%s Sylvester=%s p=%d" % (
        n, M.rank, [len(L) for L in M.flats], is_sylvester(M), p))
    tab = betti_table(M, maxi if maxi is not None else n, p)
    show(tab)
    print("   (%.1fs)" % (time.time() - t))
    return tab

if __name__ == "__main__":
    # U_{2,n}: el articulo dice cuadratica y linealmente presentada
    for n in (3, 4, 5):
        run("U_{2,%d}" % n, n, uniform(2, n))
    run("U_{2,3} char 2", 3, uniform(2, 3), p=2)
    run("U_{2,3} char 3", 3, uniform(2, 3), p=3)
    # U_{3,5}, U_{3,6}: teorema del articulo
    run("U_{3,5}", 5, uniform(3, 5))
    # K4: figura del articulo: fila1 14 29 9; fila2 3 41 50 21 1; fila3 ... 1
    K4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    run("M(K4)", 6, graphic(K4, 4))
    # Fano: el articulo dice que cumple la conjetura (cuadratica y lin. presentada)
    fano = [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]]
    run("Fano", 7, paving3(7, fano))
    # AG(2,3) = STS(9)
    pts = [(a, b) for a in range(3) for b in range(3)]
    lines = set()
    for i, j in itertools.combinations(range(9), 2):
        a, b = pts[i], pts[j]
        c = ((-a[0] - b[0]) % 3, (-a[1] - b[1]) % 3)
        lines.add(frozenset({i, j, pts.index(c)}))
    run("AG(2,3)", 9, paving3(9, lines))
