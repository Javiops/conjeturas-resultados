import itertools, time, sys
from gma import *
from controles import run

B = [[0,1,9],[0,2,8],[0,3,7],[0,4,11],[0,5,6],[0,10,14],[0,12,13],[1,2,14],[1,3,6],[1,4,12],[1,5,11],[1,7,8],[1,10,13],[2,3,5],[2,4,10],[2,6,11],[2,7,12],[2,9,13],[3,4,13],[3,8,14],[3,9,11],[3,10,12],[4,5,14],[4,6,7],[4,8,9],[5,7,13],[5,8,12],[5,9,10],[6,8,10],[6,9,12],[6,13,14],[7,9,14],[7,10,11],[8,11,13],[11,12,14]]
assert len(B) == 35 and all(len(set(b)) == 3 for b in B)
cnt = {}
for b in B:
    for pr in itertools.combinations(sorted(b), 2):
        cnt[pr] = cnt.get(pr, 0) + 1
assert len(cnt) == 105 and set(cnt.values()) == {1}, "no es STS"
print("STS(15) valido: 35 bloques, cada uno de los 105 pares en exactamente 1 bloque")

# Isomorfo a PG(3,2)? invariante: numero de cuadrilateros de Pasch (PG(3,2) tiene 105)
def pasch(B):
    Bs = [frozenset(b) for b in B]
    c = 0
    for q in itertools.combinations(Bs, 4):
        U = frozenset().union(*q)
        if len(U) == 6 and all(sum(x in b for b in q) == 2 for x in U):
            c += 1
    return c
print("Pasch en STS dado:", pasch(B))

# PG(3,2): truncacion (ejemplo 4.3 del articulo: NO cuadratica)
vecs = [v for v in itertools.product(range(2), repeat=4) if any(v)]
pg = set()
for i, j in itertools.combinations(range(15), 2):
    k = vecs.index(tuple((a + b) % 2 for a, b in zip(vecs[i], vecs[j])))
    pg.add(frozenset({i, j, k}))
print("Pasch en PG(3,2):", pasch(list(pg)))

if __name__ == "__main__":
  maxi = int(sys.argv[1]) if len(sys.argv) > 1 else 3
  t1 = run("Truncacion PG(3,2) (STS(15) #1)", 15, paving3(15, pg), maxi=maxi)
  t2 = run("STS(15) dado (A)", 15, paving3(15, B), maxi=maxi)
