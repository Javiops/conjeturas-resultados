# Zhu's orbit-harmonics containment conjecture (a strengthening of Foulkes' conjecture)

**Disproved for (a, b) = (5, 3).** H. Zhu, *Plethysm and orbit harmonics*,
[arXiv:2602.12623](https://arxiv.org/abs/2602.12623) (February 2026), Conjecture 3.2: for positive integers $a\ge b$,

$$\operatorname{gr} I(\Pi_{(b^a)})\subseteq \operatorname{gr} I(\Pi_{(a^b)}).$$

The paper proves the case $b=2$ and notes that the conjecture implies Foulkes' conjecture $h_a[h_b]\ge h_b[h_a]$.
It fails for $a=5$, $b=3$, in degree 4. **This does not disprove Foulkes' conjecture**: for $b=3$ Foulkes'
conjecture is a theorem (Dent–Siemons, 2000), so at $(5,3)$ the inequality of characters holds while the containment
of ideals fails. The ring-theoretic strengthening is false; we have not studied other $(a,b)$ with $b\ge3$.

- [Counterexample data](contraejemplo.json) (a larger, symmetrized certificate) and the
  [independent verification script](verificar.py) with its [output](salida.txt)
- Lean 4 + Mathlib: [statement](../../lean/Conjeturas/Arxiv26021262301/Enunciado.lean),
  [second, independent formalization](../../lean/Conjeturas/Arxiv26021262301/EnunciadoB.lean),
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26021262301/Equivalencia.lean),
  [refutation](../../lean/Conjeturas/Arxiv26021262301/Resultado.lean)

Status: ✅ (Lean with standard axioms only, statement double-formalized and proved equivalent).

## Definitions

A set partition $\pi$ of $[n]$ is the point $z(\pi)\in\mathbb C^{\binom{[n]}{2}}$ with $z_{\{i,j\}}=1$ if $i,j$ lie in
the same block and $0$ otherwise. $\Pi_{(b^a)}$ is the set of points of all partitions of $[ab]$ into $a$ blocks of
size $b$. $I(Z)$ is the ideal of polynomials vanishing on $Z$, and $\operatorname{gr} I$ is the ideal spanned by the
top-degree homogeneous components $\tau(f)$ of the nonzero $f\in I$.

## The counterexample (n = 15)

Let $A=\{0,1,2,3,4\}$, $x_{\{j,j\}}=1$, $c_j=\sum_{i\in A}x_{\{i,j\}}$ (at a partition: the number of elements of $A$
in the block of $j$), $P=\sum_{j\in A}c_j$, $T=\sum_{j\in A}c_j^2$, and

$$f=x_{\{5,6\}}\Big[(c_5-1)\big(3(P-7)(P-9)-4(T-3P+10)\big)+4(T-3P+10)(P-11)\Big],$$

a polynomial of degree 4.

1. **$f$ vanishes on $\Pi_{(3^5)}$.** If 5 and 6 are in different blocks, $x_{\{5,6\}}=0$. Otherwise their block has
   room for one more element, so $c_5\le1$. With $n_1,\dots,n_5\le3$ the numbers of elements of $A$ in each block
   ($\sum n_k=5$), $P=\sum n_k^2$ and $T=\sum n_k^3$, and the bracket is $0$ in every case (a short finite table).
   So $\tau(f)\in\operatorname{gr} I(\Pi_{(3^5)})$.
2. **$\tau(f)\notin\operatorname{gr} I(\Pi_{(5^3)})$.** Start from the partition $\{0,1,2,5,6\},\{3,4,7,8,9\},
   \{10,\dots,14\}$ and swap $w\leftrightarrow w+7$ for each $w$ in a subset $S\subseteq\{0,\dots,6\}$: this gives 128
   points of $\Pi_{(5^3)}$. Let $\mu$ be the sum of evaluations at them with sign $(-1)^{|S|}$. A monomial of degree
   $\le3$ involves at most 6 elements, so one of the 7 swaps does not affect it and pairs the 128 terms with opposite
   signs: $\mu$ kills every polynomial of degree $\le3$, and it kills $I(\Pi_{(5^3)})$. But $\mu(f)=-432\ne0$. If
   $\tau(f)$ were in $\operatorname{gr} I(\Pi_{(5^3)})$, some $F\in I(\Pi_{(5^3)})$ would differ from $f$ only in degree
   $\le3$, giving $\mu(f)=\mu(F)=0$.

## How it was verified

- **Found** by an AI agent (Claude); **re-verified** by a separate agent that did not see the search code
  ([verificar.py](verificar.py), exact arithmetic, a different certificate), and recomputed again from scratch:
  $f$ vanishes at all 1,401,400 points of $\Pi_{(3^5)}$ and $\mu(f)=-432$.
- **Lean 4 + Mathlib.** `refutacion : ¬ Conjetura`, with the argument above; the finite checks use `decide +kernel`
  (no `native_decide`). Only `propext`, `Classical.choice` and `Quot.sound` are used.
- **Prior work:** the paper has only v1 and no citations we could find; no later arXiv paper on orbit harmonics
  treats this conjecture, and we found nothing on GitHub or the web. If you know of an earlier resolution, please open
  an issue.

This is verification by agents and by Lean, not peer review.
