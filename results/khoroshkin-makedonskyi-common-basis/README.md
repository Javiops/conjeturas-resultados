# Khoroshkin–Makedonskyi's common-basis conjecture for Garsia–Haiman modules

**Disproved for N = 6.** Conjecture 1.2 of A. Khoroshkin and I. Makedonskyi, *Generalized parabolic Demazure
modules and the N!/2-conjecture for two-row diagrams*, [arXiv:2611.02749v1](https://arxiv.org/abs/2611.02749)
(November 2026), asks for a basis of bihomogeneous polynomials that spans every Garsia–Haiman module of size N
at once (equivalently, that these modules generate a distributive lattice of subspaces). For N = 6 there is no
such basis. The paper reports a computer check up to N ≤ 5; N = 6 is the first case beyond it.

- [Counterexample data](contraejemplo.json)
- [Independent verification script](verificar.py) and its [output](salida.txt)
- Lean 4 + Mathlib: [statement](../../lean/Conjeturas/Arxiv26110274901/Enunciado.lean),
  [second, independent formalization](../../lean/Conjeturas/Arxiv26110274901/EnunciadoB.lean),
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26110274901/Equivalencia.lean),
  [refutation](../../lean/Conjeturas/Arxiv26110274901/Resultado.lean)

Status: ✅ (Lean with standard axioms only, statement double-formalized and proved equivalent).

## Statement

As written in the paper (`conj:common-basis`):

> For every $N$ there is a basis of $\mathbb C[x_1,y_1,\dots,x_N,y_N]$, consisting of bihomogeneous
> polynomials, such that every Garsia–Haiman module $\mathrm{GH}^{\mathfrak S}_\lambda$, $\lambda\vdash N$, is
> spanned by a subset of this basis. Equivalently, the Garsia–Haiman modules $\mathrm{GH}^{\mathfrak S}_\lambda$,
> $\lambda\vdash N$, generate a distributive lattice of subspaces of $\mathbb C[x_1,y_1,\dots,x_N,y_N]$.

Here $\mathrm{GH}_\lambda$ is the $\mathbb C$-span of all partial derivatives of the Garsia–Haiman determinant
$\Delta_\lambda=\det\big[x_i^{p_j}y_i^{q_j}\big]_{i,j=1}^N$, where $(p_j,q_j)$ runs over the cells of the diagram
of $\lambda$ (column $p$, row $q$). It is bigraded by $x$-degree and $y$-degree and has dimension $N!$.

## The counterexample

If a common basis $B$ existed, every $\mathrm{GH}_\lambda$ would be the span of a subset of $B$, so sums and
intersections of these modules would correspond to unions and intersections of subsets, and in particular
$X\cap(Y+Z) = (X\cap Y)+(X\cap Z)$ for any three of them. Since all of them are bigraded, this identity would
also hold in every bihomogeneous component.

Take $N=6$, $X=\mathrm{GH}_{(3,3)}$, $Y=\mathrm{GH}_{(2,2,2)}$, $Z=\mathrm{GH}_{(4,1,1)}$, and the component of
$x$-degree 1 and $y$-degree 2 (a space spanned by 126 monomials). With exact rational arithmetic:

| | dimension |
| :--- | ---: |
| $X$, $Y$, $Z$ | 35, 55, 40 |
| $Y+Z$ | 64 |
| $X\cap Y$, $X\cap Z$ | 26, 16 |
| $X\cap(Y+Z)$ | **35** |
| $(X\cap Y)+(X\cap Z)$ | **26** |

So $X\cap(Y+Z)\neq(X\cap Y)+(X\cap Z)$ and no common basis exists. The other two orderings fail too
($50\neq41$ and $40\neq31$), and by the symmetry $x\leftrightarrow y$ with transposed diagrams the same happens in
bidegree (2,1). Dimensions over $\mathbb Q$ and over $\mathbb C$ agree, since everything is defined over $\mathbb Q$.

To check it yourself: `python verificar.py` (needs Python 3 and `sympy`; it reads `contraejemplo.json`, computes all
partial derivatives of each $\Delta_\lambda$ and does exact Gaussian elimination with fractions). The last line
of its output is `VEREDICTO: CONFIRMADO`.

## How it was verified

- **Found** by an AI agent (Claude) searching for counterexamples.
- **Re-verified** by a second agent that did not see the search code and wrote [verificar.py](verificar.py) from
  scratch, with exact arithmetic.
- **Lean 4 + Mathlib.** Two agents formalized the statement separately, without seeing each other's work
  ([Enunciado.lean](../../lean/Conjeturas/Arxiv26110274901/Enunciado.lean),
  [EnunciadoB.lean](../../lean/Conjeturas/Arxiv26110274901/EnunciadoB.lean)); a third proved
  `equivalencia : Conjetura ↔ B.Conjetura`; a fourth proved `refutacion : ¬ Conjetura` against the fixed
  statement. Both theorems use only `propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no
  `native_decide`). Double formalization guards against a mistranslated statement, but it cannot rule out
  that both formalizers misread the paper in the same way.
- **Prior work** was searched before publishing (arXiv and the only citing paper,
  [arXiv:2611.09638](https://arxiv.org/abs/2611.09638), which is about dimensions of intersections, not
  distributivity; Semantic Scholar, OpenAlex, Zenodo, GitHub including repositories of other AI groups,
  MathOverflow). Nothing was found. If you know of an earlier resolution, please open an issue and it will be
  credited or withdrawn.

This is verification by agents and by Lean, not peer review.
