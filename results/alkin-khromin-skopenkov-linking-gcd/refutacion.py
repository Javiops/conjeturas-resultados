# Verificacion exacta de la parte finita de la refutacion (ver refutacion.md).
#
# (1) Tabla de los 10 patrones de 6 puntos de la curva de momentos: enlace c(patron) con orientaciones canonicas,
#     calculado por dos metodos exactos (interseccion arista-disco y diagrama).
# (2) Para cada patron, numero n_t de los 9 pares de aristas (e en T1, f en T2) de cada tipo t
#     (t=1 separadas pq|rs, t=2 entrelazadas pr|qs, t=3 anidadas ps|qr) y sus paridades.
# (3) Para cada beta en GF(2)^3, en un 9-conjunto homogeneo: enlace mod 2 de cada par de triangulos disjuntos
#     = c + n1*b1 + n2*b2 + n3*b3; se exhibe una terna de triangulos disjuntos con los tres enlaces pares.
#     Se comprueba ademas con la suma directa de x_{ef} sobre los 9 pares (sin usar la tabla n_t).
# (4) Comprobacion empirica del Lema 1 (estructura de coclase mod 2): para embeddings lineales aleatorios g de K_9
#     (vertices en puntos enteros aleatorios), lk_g - c (mod 2) esta en el espacio columna de M (mod 2).
import itertools, random, json
from canon import P, lk_tri, tri_edges, etype, patterns6, orient
from verifica_patrones import lk_diagram

def pattern_of(T1, T2):
    U = sorted(T1 + T2)
    r = {v: i for i, v in enumerate(U)}
    A = tuple(r[v] for v in T1)
    B = tuple(r[v] for v in T2)
    return (A, B) if 0 in A else (B, A)

def key(e, f):
    return (e, f) if e < f else (f, e)

def main():
    out = {}
    pats = patterns6()
    pos = {i: P(i+1) for i in range(6)}
    tabla_c, tabla_n = {}, {}
    for (T1, T2) in pats:
        c = lk_tri(T1, T2, pos)
        o12, o21 = lk_diagram(T1, T2, pos)
        assert c == lk_tri(T2, T1, pos) and abs(c) == abs(o12) == abs(o21)
        n = [0, 0, 0]
        for (e, _) in tri_edges(T1):
            for (f, _) in tri_edges(T2):
                n[etype(e, f)] += 1
        tabla_c[(T1, T2)] = c
        tabla_n[(T1, T2)] = n
        print('patron', T1, T2, ' c =', c, ' (n1,n2,n3) =', n)
    assert sum(tabla_c.values()) % 2 == 1  # Conway-Gordon-Sachs en K_6
    alt = ((0, 2, 4), (1, 3, 5))
    for k, c in tabla_c.items():
        assert (c % 2 == 1) == (k == alt)
        assert [v % 2 for v in tabla_n[k]] == [1, 0, 0]
    print('(1)-(2) OK: c impar solo en el patron alternante; (n1,n2,n3) = (1,0,0) mod 2 en los 10 patrones')
    out['tabla_patrones'] = [{'T1': list(k[0]), 'T2': list(k[1]), 'c': tabla_c[k], 'n_tipos': tabla_n[k]} for k in pats]

    # (3) 9-conjunto homogeneo {0..8}
    S = list(range(9))
    filas = [(0, 1, 2), (3, 4, 5), (6, 7, 8)]
    columnas = [(0, 3, 6), (1, 4, 7), (2, 5, 8)]
    posS = {i: P(i+1) for i in S}
    triang = list(itertools.combinations(S, 3))
    res3 = []
    for beta in itertools.product((0, 1), repeat=3):
        def x(e, f):
            return beta[etype(*key(e, f))]
        def lk2(T1, T2):
            # suma directa: c (curva de momentos, calculado de nuevo con 9 puntos) + sum_{e,f} x_{ef}
            s = lk_tri(T1, T2, posS)
            for (e, _) in tri_edges(T1):
                for (f, _) in tri_edges(T2):
                    s += x(e, f)
            return s % 2
        # formula cerrada: [alternante] + beta1
        for T1 in triang:
            for T2 in triang:
                if set(T1) & set(T2) or T1 > T2:
                    continue
                pa = pattern_of(T1, T2)
                assert lk2(T1, T2) == (int(pa == alt) + beta[0]) % 2
        mala = filas if beta[0] == 0 else columnas
        vals = [lk2(mala[0], mala[1]), lk2(mala[0], mala[2]), lk2(mala[1], mala[2])]
        assert vals == [0, 0, 0]
        # todas las ternas malas del 9-conjunto
        nmalas = 0
        for A, B, C in itertools.combinations(triang, 3):
            if len(set(A) | set(B) | set(C)) == 9 and lk2(A, B) == lk2(A, C) == lk2(B, C) == 0:
                nmalas += 1
        print('beta =', beta, ' terna mala:', mala, ' enlaces mod 2:', vals, ' (ternas malas en total: %d de 280)' % nmalas)
        res3.append({'beta': list(beta), 'terna_mala': [list(t) for t in mala], 'enlaces_mod2': vals, 'ternas_malas': nmalas})
    out['conjunto_homogeneo'] = res3
    print('(3) OK: para los 8 valores de beta hay una terna con los tres enlaces pares')

    # (4) Lema 1 empiricamente: embeddings lineales aleatorios de K_9
    N = 9
    pairs = []
    for T1 in itertools.combinations(range(N), 3):
        for T2 in itertools.combinations(range(N), 3):
            if T1 < T2 and not set(T1) & set(T2):
                pairs.append((T1, T2))
    cols = {}
    for Q in itertools.combinations(range(N), 4):
        p, q, r, s = Q
        for (e, f) in (((p, q), (r, s)), ((p, r), (q, s)), ((p, s), (q, r))):
            cols[(e, f)] = len(cols)
    # base del espacio columna de M mod 2 (como bitsets sobre las filas = pares de triangulos)
    colvec = [0] * len(cols)
    for i, (T1, T2) in enumerate(pairs):
        for (e, _) in tri_edges(T1):
            for (f, _) in tri_edges(T2):
                colvec[cols[key(e, f)]] ^= (1 << i)
    piv = {}
    for v in colvec:
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                break
    def in_span(v):
        while v:
            h = v.bit_length() - 1
            if h not in piv:
                return False
            v ^= piv[h]
        return True
    posN = {i: P(i+1) for i in range(N)}
    cvec = 0
    for i, (T1, T2) in enumerate(pairs):
        if lk_tri(T1, T2, posN) % 2:
            cvec |= (1 << i)
    rng = random.Random(2026)
    ok = 0
    for trial in range(30):
        while True:
            pts = {i: (rng.randint(-50, 50), rng.randint(-50, 50), rng.randint(-50, 50)) for i in range(N)}
            try:
                for Q in itertools.combinations(range(N), 4):
                    orient(*(pts[i] for i in Q))
                break
            except AssertionError:
                continue
        gvec = 0
        for i, (T1, T2) in enumerate(pairs):
            l = lk_tri(T1, T2, pts)
            assert l == lk_tri(T2, T1, pts)
            if l % 2:
                gvec |= (1 << i)
        assert in_span(gvec ^ cvec)
        # control negativo: un vector aleatorio casi nunca esta en el subespacio
        ok += 1
    rnd_in = sum(in_span(rng.getrandbits(len(pairs))) for _ in range(30))
    print('(4) OK: %d embeddings lineales aleatorios de K_9 tienen lk mod 2 en c + im(M) mod 2; rango de M mod 2 = %d de %d filas; vectores aleatorios en el subespacio: %d/30' % (ok, len(piv), len(pairs), rnd_in))
    out['lema1_test'] = {'embeddings_aleatorios': ok, 'rango_M_mod2_K9': len(piv), 'pares_triangulos_K9': len(pairs)}
    with open('refutacion_salida.json', 'w', encoding='utf-8') as fh:
        json.dump(out, fh, indent=1)

if __name__ == '__main__':
    main()
