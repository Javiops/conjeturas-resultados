# Swanepoel's conjecture on the equilateral dimension of the tropical norm

**Proved.** For every $n\ge1$, the largest equilateral set in $\mathbb R^n$ with the tropical norm has
$\binom{n+1}{\lfloor (n+1)/2\rfloor}$ points. This was conjectured by K. J. Swanepoel in *The local Steiner problem in
finite-dimensional normed spaces* ([arXiv:math/0603616](https://arxiv.org/abs/math/0603616), Discrete Comput. Geom.
37 (2007)), where it was proved for points on the unit sphere at mutual distance 2; it was known for $n\le3$. A. Rosenmann
restates it as `conj:edim` in *On the chromatic number and equilateral dimension of $\mathbb R^n$ with the tropical norm*
([arXiv:2606.16642](https://arxiv.org/abs/2606.16642)), together with the lower bound.

- [Written proof](prueba.md) (in Spanish)
- [Independent audit code](auditoria/audit.py) (lower-bound construction, the key lemma on 29,376 triples, exact
  maxima for $n\le4$)
- Lean 4 + Mathlib: [statement](../../lean/Conjeturas/Arxiv26061664202/Enunciado.lean),
  [second formalization](../../lean/Conjeturas/Arxiv26061664202/EnunciadoB.lean),
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26061664202/Equivalencia.lean),
  [proof of the theorem](../../lean/Conjeturas/Arxiv26061664202/Resultado.lean)

Status: ✅ (Lean with standard axioms only). Caveat: the two formalizations of the statement are almost identical (they
differ only in how the extra coordinate is prepended), so the double formalization adds little independent evidence;
the statement is short and is reproduced below so that it can be checked by eye.

## Statement

For $x\in\mathbb R^n$ put $\hat x=(0,x_1,\dots,x_n)\in\mathbb R^{n+1}$ and
$\|x\|_{\mathrm{tr}}=\max_t\hat x_t-\min_t\hat x_t$. A set $S\subseteq\mathbb R^n$ is *equilateral* if all distances
$\|p-q\|_{\mathrm{tr}}$, $p\ne q\in S$, are equal to some $d>0$. The equilateral dimension $e_{\mathrm{tr}}(\mathbb R^n)$ is
the largest size of an equilateral set.

**Theorem.** $e_{\mathrm{tr}}(\mathbb R^n)=\binom{n+1}{\lfloor (n+1)/2\rfloor}$ for all $n\ge1$. In particular every
equilateral set is finite.

## Idea of the proof

*Lower bound* (known): the points $\chi_T$ for the $\lfloor (n+1)/2\rfloor$-subsets $T$ of the $n+1$ coordinates, with
the coordinate 0 normalized away, are pairwise at distance 2.

*Upper bound* (new). Scale so that the common distance is 1 and work with $\hat x^i\in\mathbb R^{n+1}$. For $i\ne j$ let
$P_{ij}$ be the set of coordinates where $\hat x^i-\hat x^j$ attains its maximum; it is non-empty and disjoint from
$P_{ji}$ (where it attains its minimum), because the oscillation is 1. A short *conflict lemma* says that for distinct
$a,b,e$, if $P_{ab}\cap P_{be}\neq\emptyset$ then $P_{ba}\subseteq P_{be}$. From it one assigns to each point $i$ a set
$U_i$ of coordinates such that no $U_i$ contains another, i.e. the $U_i$ form an antichain, and Sperner's theorem (or
Bollobás's inequality, as in the written proof) gives at most $\binom{n+1}{\lfloor (n+1)/2\rfloor}$ points. See
[prueba.md](prueba.md).

## How it was verified

- **Proof** written by an AI agent (Claude), accepted by two independent agent referees (step-by-step and adversarial),
  and audited again independently, line by line. The audit also checked computationally: the lower-bound construction
  for $n=1,\dots,7$; the conflict lemma on all 29,376 equilateral triples in small integer grids; and the exact maximum
  size of equilateral sets with integer coordinates for $n\le4$, which equals the bound.
- **Lean 4 + Mathlib.** `Resultado.lean` proves `Conjetura` (for every $n\ge1$, $e_{\mathrm{tr}}(\mathbb R^n)$ is the
  greatest size of an equilateral set and equals the binomial coefficient, with infinite sets excluded via `encard`),
  using `IsAntichain.sperner` from Mathlib. Only `propext`, `Classical.choice` and `Quot.sound` are used.
- **Prior work:** we found no earlier proof (the papers above, Swanepoel's 2018 survey
  [arXiv:1702.00066](https://arxiv.org/abs/1702.00066), arXiv, the web, GitHub including other AI groups' repositories).
  If you know of one, please open an issue.

This is verification by agents and by Lean, not peer review.
