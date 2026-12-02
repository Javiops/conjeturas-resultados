# Alkin–Khromin–Skopenkov's conjecture on gcd of linking numbers of three disjoint triangles

**Disproved (non-explicit counterexample: every complete graph $K_N$ with $N$ at least a Ramsey number).**
E. Alkin, Yu. Khromin, A. Skopenkov, *Linking invariants of spatial graphs*,
[arXiv:2608.15860](https://arxiv.org/abs/2608.15860) (v1, August 2026), conjecture labelled `t:div3mp`:

> For any graph $K$ there is an embedding $K\to\mathbb R^3$ such that for any three pairwise disjoint cycles of length
> 3, the greatest common divisor of their pairwise linking numbers is 1.

Status: ⬜ (written proof checked by agents, with supporting exact computations; **not yet in Lean**).

## Scope

- **What is shown.** Let $N_0=R^{(4)}(9;8)$, the Ramsey number for 4-element subsets, 8 colours and a monochromatic
  set of size 9 (finite by Ramsey's theorem). For every $N\ge N_0$ and **every** (PL, or tame topological) embedding
  of $K_N$ in $\mathbb R^3$ there are three pairwise disjoint triangles whose three pairwise linking numbers are all
  **even**. Three even integers never have gcd 1, so $K=K_{N_0}$ is a counterexample. The argument works mod 2, so it
  does not depend on orientations or on the convention for $\gcd(0,0,0)$.
- **What is not shown.** $N_0$ is a 4-uniform Ramsey number (tower-type), so this gives no small explicit
  counterexample. The smallest failing $N$ is unknown. Our computations found that $K_9$ and $K_{10}$ do satisfy the
  conjecture and $K_{11}$ satisfies at least the parity version; $N\ge 13$ was not decided by SAT within the time
  limit.

## The proof

**Notation.** Vertices of $K_N$ are $1,\dots,N$ with the usual order. Two disjoint edges $e,f$ span a 4-set
$\{w_1<w_2<w_3<w_4\}$ and form one of its three perfect matchings. The pair $\{e,f\}$ has **type 1** if it is
$\{w_1w_2,w_3w_4\}$ (separated), **type 2** if it is $\{w_1w_3,w_2w_4\}$ (crossing) and **type 3** if it is
$\{w_1w_4,w_2w_3\}$ (nested). Two disjoint triangles $T,T'$ with $T\cup T'=\{u_1<\dots<u_6\}$ are **separated** if
they are $\{u_1,u_2,u_3\},\{u_4,u_5,u_6\}$, and **alternating** if they are $\{u_1,u_3,u_5\},\{u_2,u_4,u_6\}$.

The base embedding $f_0$ sends vertex $i$ to $P(i)=(i,i^2,i^3)$ on the moment curve and each edge to a straight
segment. By the Vandermonde determinant no 4 of these points are coplanar, so $f_0$ is an embedding.

**Lemma 1 (linking numbers mod 2 of any embedding form a coset).** For every PL embedding $g$ of $K_N$ there is a
function $n$ from unordered pairs of disjoint edges to $\mathbb Z/2$ such that, for any two disjoint triangles
$T,T'$,
$$\mathrm{lk}(gT,gT')\equiv \mathrm{lk}(f_0T,f_0T')+\sum_{e\subset T,\ e'\subset T'} n(\{e,e'\})\pmod 2 .$$
This is the classical fact used in the Conway–Gordon–Sachs theorem. Move the vertices of a common subdivision from the
$f_0$ configuration to the $g$ configuration along a generic path. Linking numbers of disjoint cycles only change when
two segments pass through each other, and then they change by $\pm1$ exactly for the cycles that contain the two
edges involved, if these edges are disjoint. Take $n(\{e,e'\})$ to be the number of times (mod 2) that a segment of $e$
passes through a segment of $e'$. A tame topological embedding is isotopic to a PL one with the same linking numbers.

**Lemma 2 (moment curve).** For disjoint triangles $T,T'$: if they are separated, $\mathrm{lk}(f_0T,f_0T')=0$; if they
are alternating, it is $\pm1$. *Proof.* Mod 2 the linking number counts the crossings of $f_0(T')$ with the flat
triangle $f_0(T)$. On the moment curve the only affine dependence among five points $t_1<\dots<t_5$ has alternating
signs (Radon), so the segment $\{d<e\}$ crosses the triangle $\{a<b<c\}$ exactly when $a<d<b<e<c$. Separated
triangles give no such edge, and alternating triangles give exactly one, namely $u_2u_4$.

**Lemma 3 (types of the 9 edge pairs).** (a) If $T,T'$ are separated, all 9 pairs $\{e\subset T,e'\subset T'\}$ have
type 1. (b) If they are alternating, there is 1 pair of type 1, 6 of type 2 and 2 of type 3. (Direct check of the 9
pairs, written out in the table below with $T=\{1,3,5\}$, $T'=\{2,4,6\}$.)

| pair | 4-set | type | | pair | 4-set | type | | pair | 4-set | type |
|---|---|---|---|---|---|---|---|---|---|---|
| 13·24 | 1234 | 2 | | 35·24 | 2345 | 2 | | 15·24 | 1245 | 3 |
| 13·46 | 1346 | 1 | | 35·46 | 3456 | 2 | | 15·46 | 1456 | 2 |
| 13·26 | 1236 | 2 | | 35·26 | 2356 | 3 | | 15·26 | 1256 | 2 |

**Theorem.** Let $N\ge N_0$ and let $g$ be an embedding of $K_N$. Take $n$ from Lemma 1 and colour each 4-set
$\{w_1<w_2<w_3<w_4\}$ with the triple $\big(n(w_1w_2,w_3w_4),\ n(w_1w_3,w_2w_4),\ n(w_1w_4,w_2w_3)\big)$, one of 8
colours. By Ramsey's theorem there is a 9-set $s_1<\dots<s_9$ all of whose 4-subsets have the same colour
$(\beta_1,\beta_2,\beta_3)$, so $n=\beta_t$ on every pair of type $t$ inside it.

- If $\beta_1=0$, take the rows $\{s_1,s_2,s_3\},\{s_4,s_5,s_6\},\{s_7,s_8,s_9\}$. Each two of them are separated, so
  by Lemmas 1, 2 and 3(a) each linking number is $\equiv 0+9\beta_1\equiv 0$.
- If $\beta_1=1$, take the columns $\{s_1,s_4,s_7\},\{s_2,s_5,s_8\},\{s_3,s_6,s_9\}$. Each two of them are
  alternating (for example $s_1,s_2,s_4,s_5,s_7,s_8$ alternates between the first two), so each linking number is
  $\equiv 1+(\beta_1+6\beta_2+2\beta_3)\equiv 1+1\equiv 0$.

Either way there are three pairwise disjoint triangles with all three linking numbers even, so no embedding of $K_N$
has the property. Any graph containing $K_{N_0}$ is also a counterexample. $\blacksquare$

## Supporting computations

Run in this folder (Python 3, standard library only, exact integer and rational arithmetic):

```
python verifica_patrones.py
python refutacion.py
```

- `verifica_patrones.py` computes, by two independent methods (edge–disc intersection with integer determinants, and
  a plane diagram with exact rational crossings), the linking numbers of all 10 patterns of two disjoint triangles on
  6 points of the moment curve. They are $\pm1$ only for the alternating pattern (Lemma 2), and the counts of pair
  types match Lemma 3.
- `refutacion.py` ([output](salida.txt)) checks, for all 8 values of $\beta$, that the row or column triple has three
  even linking numbers. It also tests Lemma 1 empirically: for 30 random linear embeddings of $K_9$, the difference of
  linking vectors mod 2 lies in the predicted subspace (and 0 of 30 random vectors do).

These scripts check the finite ingredients of the proof. The proof itself (Lemma 1 and the Ramsey step) is on paper.

## How it was verified

- **Found** by an AI agent (Claude). The proof was re-checked by an independent audit that re-derived each lemma and
  confirmed the refutation. The exact statement was audited against the paper's LaTeX source.
- **No Lean yet.** This entry will be updated if a Lean proof is added.
- **Prior work** (searched 2026-12-02 and 2026-12-03: arXiv, DataCite/Zenodo, OpenAlex, Semantic Scholar, GitHub
  including other AI groups' repositories): no earlier resolution found. Another group has
  [a pull request](https://github.com/lefttosolve2/open-math-agents/pull/150200) (2026-11-30) that adds Lean
  statements for problems from this paper, with no solution. If you know of an earlier resolution, please open an
  issue.

This is verification by agents, not peer review.
