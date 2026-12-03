# Abdoli Masinan–Ataiy–Mehrabiun–Rahmani's conjecture on vertex-weighted graph burning

**Disproved.** A. Abdoli Masinan, A. Ataiy, H. Mehrabiun and M. R. Rahmani, *Vertex-Weighted Graph Burning: Bounds
and Algorithms*, [arXiv:2612.02839v1](https://arxiv.org/abs/2612.02839) (1 December 2026), Conjecture 3.3: every
connected vertex-weighted graph $G$ of order $n$ satisfies $b_w(G)\le\lceil\sqrt{n\,w_{\max}}\rceil$.
It fails for a tree with 20 vertices, all of weight 5: the bound is $\lceil\sqrt{100}\rceil=10$, but $b_w=11$.
The paper proves the conjecture for graphs with a Hamiltonian path and reports no computer checks.

- [Counterexample data](contraejemplo.json) (two trees, with an 11-round schedule for each)
- [Independent verification script](verificar.py) and its [output](salida.txt)
- Lean 4 + Mathlib: [statement](../../lean/Conjeturas/Arxiv26120283901/Enunciado.lean),
  [second, independent formalization](../../lean/Conjeturas/Arxiv26120283901/EnunciadoB.lean) with [sanity checks](../../lean/Conjeturas/Arxiv26120283901/ComprobacionesB.lean),
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26120283901/Equivalencia.lean), [refutation](../../lean/Conjeturas/Arxiv26120283901/Resultado.lean)

Status: ✅ (Lean with standard axioms only, statement double-formalized and proved equivalent).

## The process

From Definition 2.1 of the paper. Each vertex $v$ has a weight $w(v)\in\mathbb Z_{>0}$. The process runs in rounds
$1,2,\dots$. In each round, at most one vertex that is inactive at the start of the round may be chosen as a source,
and it is activated at once. A vertex first activated in round $t$ (as a source or by a neighbour) transmits in round
$t+w(v)$ and then activates all its inactive neighbours. The process is complete when every vertex is active.
$b_w(G)$ is the least completion round. With all weights equal to 1 this is classical graph burning.

## The counterexample

Take 4 *hubs* $h_0,h_1,h_2,h_3$ joined as a star (centre $h_0$) or as a path. Give each hub two pendant paths of
length 2, $h_i - m - \ell$. This gives $n=4+8+8=20$ vertices: 4 hubs, 8 middle vertices $m$ and 8 leaves $\ell$.
Give every vertex weight 5. Then $n\,w_{\max}=100$ and the conjectured bound is 10.

**No schedule finishes in 10 rounds.** With all weights 5, a source chosen in round $i$ reaches its neighbours in
round $i+5$ and nothing at distance 2 before round $i+10$. So within 10 rounds, the sources of rounds 1 to 5 cover
their closed neighbourhoods $N[x]$, and the sources of rounds 6 to 10 cover only themselves. That is 10 *pieces*:
5 closed neighbourhoods and 5 single vertices.

- Two leaves are at distance at least 4, and a piece has diameter at most 2, so each piece contains at most one leaf.
  Assign to each leaf one piece that covers it. Different leaves get different pieces, so 8 pieces are assigned and
  2 are not.
- Let $x$ be the number of leaves whose assigned piece is a single vertex. The other $8-x$ leaves are assigned closed
  neighbourhoods, so $8-x\le5$. A closed neighbourhood that contains a leaf $\ell$ is $N[\ell]$ or $N[m]$, where $m$ is
  the middle vertex next to $\ell$, and it contains no other middle vertex.
- Let $\ell$ be one of the $x$ leaves assigned a single vertex, and $m$ its middle vertex. No assigned piece covers
  $m$: an assigned single vertex is a leaf, and an assigned closed neighbourhood contains only the middle vertex of its
  own leaf. So these $x$ middle vertices are covered by the 2 unassigned pieces: $x-3$ closed neighbourhoods (each
  contains at most 2 middle vertices) and $5-x$ single vertices. Together they cover at most $2(x-3)+(5-x)=x-1<x$
  middle vertices.

So $b_w\ge11$. An explicit schedule finishes in round 11 (in [contraejemplo.json](contraejemplo.json)), so $b_w=11$.

The same count gives an infinite family: $h$ hubs as above ($n=5h$) with all weights $W$, whenever
$5h/4\le W<4h/3$, for example $h=4j$, $W=5j$, $n=20j$ for every $j\ge1$.

**Minimality.** An exact solver checked all trees with $n\le23$ and every common weight $1\le W<n$. The only failures
are these two trees with $W=5$. By the paper's own reduction (pass to a spanning tree and raise every weight to
$w_{\max}$; neither step can decrease $b_w$), the conjecture holds for every connected weighted graph with $n\le19$.

**Remark.** By Theorem 2.6 of the paper, with all weights equal to $q$ the weighted process is equivalent to the
$q$-burning of Mondal et al. ($q$ sources per round): $b_q=\lceil b_w/q\rceil$. So the same tree has $b_5=3$, while
$\lceil\sqrt{n/q}\rceil=2$. We found no published conjecture of the form $b_q(G)\le\lceil\sqrt{n/q}\rceil$.

To check it yourself: `uv run --with python-sat python verificar.py`.

## How it was verified

- **Found** by an AI agent (Claude) with an exact solver in C over all trees up to 23 vertices, checked by three
  methods: an exhaustive check of the cover characterization (Lemma 2.4 of the paper), a CP-SAT encoding written
  directly from Definition 2.1, and a literal round-by-round simulation of the 11-round schedule.
- **Re-verified** by a separate agent that did not see the search code ([verificar.py](verificar.py)). It read the
  definitions from the LaTeX source, reproduced the example in the paper's figure, ran a complete search over legal
  schedules and an exact cover search, and replayed an 11-round schedule. It also checked other readings of the rules:
  the counterexample needs the paper's literal timing (a vertex activated in round $t$ transmits in round $t+w(v)$,
  line 192 of the source). Under the reading "transmits in round $t+w(v)-1$", which contradicts that line, $b_w=9$.
- **Lean 4 + Mathlib.** `refutacion : ¬ Conjetura` with the tree with hubs joined as a star, all weights 5. The proof
  shows that within 10 rounds every active vertex is a source of rounds 6 to 10 or lies in the closed neighbourhood of
  a source of rounds 1 to 5, and then checks the covering bound with `decide` (no `native_decide`). The statement models
  Definition 2.1 directly, round by round (state `V → Option ℕ`: inactive, or remaining resistance), not through the
  cover lemma. A second formalization was written by a separate agent that did not see the first, and
  `equivalencia : Conjetura ↔ B.Conjetura` is proved in Lean. The two versions model a round of the process in the same
  way (both follow Definition 2.1 closely), so this cross-check mainly confirms the rest of the statement: the burning
  number as a minimum, the ceiling of the square root, connectedness and positive weights. As an independent check of
  the process model, the second formalization reproduces in Lean the four states of Figure 1 of the paper. Every
  theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
- **Prior work:** the paper has only v1. GitHub code search, Zenodo (by arXiv number, by author surnames and by topic)
  and arXiv found no earlier counterexample. One public scouting note (andyst-dev/conjecture-hunting, 3 December 2026)
  lists the paper as an unread lead. If you know of an earlier resolution, please open an issue.

This is verification by agents and by Lean, not peer review.
