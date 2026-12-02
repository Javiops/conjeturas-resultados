# Alderson's conjecture on direction sets of p² points in AG(4,p), part (i)

**Part (i) disproved (p = 7). Part (ii) remains open.** T. Alderson, *On the Maximality of Additive Codes*,
[arXiv:2607.22297](https://arxiv.org/abs/2607.22297) (v1, July 2026), Conjecture `conj:m2` in the section "The Prime
Case":

> Let $p$ be a prime. (i) Every set of $p^2$ points of $\mathrm{AG}(4,p)$ determines all points of some line of
> $\mathrm{PG}(3,p)$. (ii) Consequently, every extendable additive $(n,2,d)_{p^2/p}$-code admits an additive extension.

The paper notes that (i) holds for $p=2,3$ and that a non-exhaustive computer search found no counterexample for
$p=5$. We show that (i) is false for $p=7$. This removes the intended route to (ii), but **it does not disprove (ii)**,
which is the statement about codes that motivates the paper. The case $p=5$ is still open.

- [Counterexample data](contraejemplo.json)
- [Independent verification script](verificar.py) and its [output](salida.txt)
- Lean 4 + Mathlib: [statement](../../lean/Conjeturas/Arxiv26072229701/Enunciado.lean),
  [second, independent formalization](../../lean/Conjeturas/Arxiv26072229701/EnunciadoB.lean),
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26072229701/Equivalencia.lean),
  [refutation](../../lean/Conjeturas/Arxiv26072229701/Resultado.lean)

Status: ✅ for part (i) (Lean with standard axioms only, statement double-formalized and proved equivalent).

## Definitions

Identify $\mathrm{AG}(4,p)$ with $\mathbb F_p^4$ and its hyperplane at infinity with $\mathrm{PG}(3,p)$. A set
$T\subseteq\mathrm{AG}(4,p)$ *determines* the direction $[t-t']$ for every pair of distinct $t,t'\in T$; let
$D(T)\subseteq\mathrm{PG}(3,p)$ be the set of determined directions.

## The counterexample

$$T=\{(x,\ y,\ x+4y^2,\ 3x^5+y^3) : x,y\in\mathbb F_7\}\subseteq\mathbb F_7^4 .$$

$T$ has $49=7^2$ points (it is the graph of a function of the first two coordinates). It determines $258$ of the $400$
points of $\mathrm{PG}(3,7)$, and every one of the $2850$ lines of $\mathrm{PG}(3,7)$ contains at least one of the
$142$ undetermined directions. So no line is fully determined, and (i) fails for $p=7$.

To check it yourself: `python verificar.py` (exact integer arithmetic mod 7; it builds $T$, computes $D(T)$ and tests
all 2850 lines).

## How it was verified

- **Found** by an AI agent (Claude); **re-verified** by a separate agent that did not see the search code
  ([verificar.py](verificar.py)), and again by an independent audit with its own code, which also read the paper's
  LaTeX source to confirm the exact statement and that its only hypothesis is "$p$ prime".
- **Lean 4 + Mathlib.** `no_parteI : ¬ ParteI 7` and `refutacion : ¬ Conjetura`, where `Conjetura` is the conjunction of
  (i) and (ii) for all primes; the refutation uses only part (i). The proof splits on whether a 2-dimensional subspace
  meets the line $\{x_0=x_1=0\}$ and checks two finite certificates with `decide +kernel` (no `native_decide`). Only
  `propext`, `Classical.choice` and `Quot.sound` are used.
- **Prior work** (searched 2026-12-02: arXiv, DataCite/Zenodo, OpenAlex, Semantic Scholar citations, GitHub including
  other AI groups' repositories): no earlier counterexample. Another group has preregistrations on neighbouring
  problems of the same paper (non-prime $q$, $q=2$, the length-30 remark), not on this one. If you know of an earlier
  resolution, please open an issue.

This is verification by agents and by Lean, not peer review.
