# Frankl–Gryaznov–Talebanfard's conjecture on the number of cliques in hypergraphs

**Disproved for small n.** P. Frankl, S. Gryaznov and N. Talebanfard ([arXiv:2111.09671](https://arxiv.org/abs/2111.09671),
ITCS 2022, Conjecture 14), restated by Chen, Deng, Hou, Liu and Zhang in
[arXiv:2606.02210](https://arxiv.org/abs/2606.02210): if $\mathcal H$ is an $n$-vertex $r$-graph with no clique of
size $\ell+1$, then the number of cliques of $\mathcal H$ is at most $V\!\left(\frac{(r-1)n}{\ell},r-1\right)^{\ell/(r-1)}$.
For $r=\ell=4$ there are counterexamples with $n=7$, $8$ and $9$. The asymptotic version (large $n$) remains open,
and the second part of the conjecture (uniqueness of the extremal graph when $(r-1)\mid\ell$) is not affected.

- [Counterexample data](contraejemplo.json)
- [Independent verification script](verificar.py) and its [output](salida.txt)
- Lean 4 + Mathlib: [statement](../../lean/Conjeturas/Arxiv26060221002/Enunciado.lean),
  [second, independent formalization](../../lean/Conjeturas/Arxiv26060221002/EnunciadoB.lean),
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26060221002/Equivalencia.lean),
  [refutation](../../lean/Conjeturas/Arxiv26060221002/Resultado.lean)

Status: ✅ (Lean with standard axioms only, statement double-formalized and proved equivalent).

## Definitions

A *clique* of an $r$-graph $\mathcal H$ is a set $S$ of vertices such that either $|S|<r$, or every $r$-subset of
$S$ is an edge; so the empty set and all sets of fewer than $r$ vertices are cliques, and $k(\mathcal H)$ counts all
of them. $V(x,t)=\sum_{j=0}^{t}\binom{x}{j}$ with $\binom{x}{j}=x(x-1)\cdots(x-j+1)/j!$. In the original paper
$\binom{x}{k}$ is defined only for $x\ge k$, so the bound is asserted for $n\ge\ell$; the formal statement includes
this hypothesis (without it, the statement would fail trivially for $n<\ell$, e.g. $n=1$, $r=3$, $\ell=4$).

## The counterexample

Take the Fano plane on $\{0,\dots,6\}$ with lines $\{0,1,2\},\{0,3,4\},\{0,5,6\},\{1,3,5\},\{1,4,6\},\{2,3,6\},\{2,4,5\}$,
and let $\mathcal H$ be the 4-graph whose edges are the 28 four-element sets that are **not** the complement of a
line.

- **No clique of size 5:** the complement of a 5-set is a pair $\{a,b\}$; the third point $c$ of the line through
  $a,b$ lies in the 5-set, and removing $c$ from it gives the complement of that line, which is not an edge.
- **Cliques:** $1+7+21+35+28=92$ (empty set, vertices, pairs, triples, edges).
- **Bound:** $x=(r-1)n/\ell=21/4$, $V(21/4,3)=3775/128$, and $(3775/128)^{4/3}\approx91.119$.
- **Exact comparison:** $92>(3775/128)^{4/3}$ iff $92^3\cdot128^4>3775^4$, and indeed
  $209027468361728>203080312890625$.

The independent audit also found counterexamples for $n=8$ (with all quantities integral: $k=146$ and
$V(6,3)=42$, and $146^3=3112136>42^4=3111696$) and $n=9$ ($k=224>223.906$), while for $n=6$ the bound holds
($54\le54.06$). The balanced $\ell/(r-1)$-partite construction attains the bound exactly in all cases checked, as
expected.

To check it yourself: `python verificar.py` (needs `sympy`).

## How it was verified

- **Found** by an AI agent (Claude); **re-verified** by a separate agent that did not see the search code
  ([verificar.py](verificar.py), exact integers), and by an adversarial audit with its own code, which read both
  papers for the definitions and reproduced equality for the extremal construction.
- **Lean 4 + Mathlib.** Two agents formalized the statement separately (with $n\ge\ell$); a third proved
  `equivalencia : Conjetura ↔ B.Conjetura`; a fourth proved `refutacion : ¬ Conjetura` with the Fano example.
  Only `propext`, `Classical.choice` and `Quot.sound` are used.
- **Prior work:** we found no earlier counterexample (arXiv, the citing papers, GitHub including other AI groups'
  repositories, the web). If you know of one, please open an issue.

This is verification by agents and by Lean, not peer review.
