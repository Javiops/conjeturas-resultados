# Blachar–Pajot–Salez's conjecture: CD(0,∞) implies CD(0,d) for d-regular graphs

**Disproved.** G. Blachar, H. Pajot and J. Salez, *Edge-regular graphs with non-negative curvature have polynomial
growth*, [arXiv:2606.11094](https://arxiv.org/abs/2606.11094) (June 2026), conjecture that "any $d$-regular graph
satisfying $\mathrm{CD}(0,\infty)$ satisfies $\mathrm{CD}(0,d)$" (Bakry–Émery curvature-dimension conditions). There
are finite connected regular Cayley graphs, and infinite ones of linear growth, that satisfy $\mathrm{CD}(0,\infty)$
but not $\mathrm{CD}(0,d)$. The strongest is a 7-regular Cayley graph of $A_4\times\mathbb Z_2$ that satisfies
$\mathrm{CD}(0,\infty)$ but fails $\mathrm{CD}(0,n)$ for **every** finite $n$; just before the conjecture the authors
remark that they were not able to produce a regular graph with that property.

- [6-regular counterexample, Cay(D₁₂, S)](contraejemplo.json) (used in Lean), with an
  [independent verification script](verificar.py) and its [output](salida.txt)
- [7-regular counterexample, Cay(A₄×Z₂, S)](contraejemplo_d7_infinito.json)
- [Independent audit code](auditoria/) (exact rational arithmetic; `python otros.py` checks the D₁₄ and A₄×Z₂
  examples and the products with ℤ, `python controles.py` reproduces known curvature values)
- Lean 4 + Mathlib: [statement](../../lean/Conjeturas/Arxiv26061109402/Enunciado.lean),
  [second formalization](../../lean/Conjeturas/Arxiv26061109402/EnunciadoB.lean),
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26061109402/Equivalencia.lean),
  [refutation](../../lean/Conjeturas/Arxiv26061109402/Resultado.lean)

Status: ✅ (Lean with standard axioms only). Caveat: here the two formalizations of the statement are almost
identical, so the double formalization adds little independent evidence of fidelity; the statement is short and
is reproduced below so that it can be checked by eye.

## Definitions (as in the paper)

For a locally finite simple graph, $\Delta f(x)=\sum_{y\sim x}(f(y)-f(x))$ (unnormalized),
$\Gamma(f,g)=\tfrac12(\Delta(fg)-f\Delta g-g\Delta f)$, $\Gamma_2(f,g)=\tfrac12(\Delta\Gamma(f,g)-\Gamma(f,\Delta g)-\Gamma(g,\Delta f))$,
and $G$ satisfies $\mathrm{CD}(0,n)$ if $\Gamma_2(f,f)(x)\ge\frac1n(\Delta f(x))^2$ for all $f$ and all vertices $x$
($\mathrm{CD}(0,\infty)$: $\Gamma_2(f,f)\ge0$). The paper allows finite graphs (its own example in Section 3 has 7
vertices). Lean does not require connectedness, but all the examples here are connected.

## The counterexamples

At each vertex $o$, $\Gamma_2(\cdot,\cdot)(o)$ is a quadratic form $M_o$ on the values of $f$ on the ball of radius 2, and
$\Delta f(o)=v\cdot f$. $\mathrm{CD}(0,\infty)$ holds at $o$ iff $M_o\succeq0$, and the best $n$ with
$\mathrm{CD}(0,n)$ at $o$ is $n_{\mathrm{opt}}=v^{\top}M_o^{+}v$ (or $\infty$ if $v\notin\mathrm{im}\,M_o$).

| Graph | degree | vertices | $\mathrm{CD}(0,\infty)$ | $n_{\mathrm{opt}}$ | fails |
| :--- | :---: | :---: | :---: | :---: | :--- |
| $\mathrm{Cay}(D_{12},S)$ | 6 | 24 | yes | $128/21\approx6.10$ | $\mathrm{CD}(0,6)$ |
| $\mathrm{Cay}(D_{14},S')$ | 6 | 28 | yes | $10$ | $\mathrm{CD}(0,6)$ |
| $\mathrm{Cay}(A_4\times\mathbb Z_2,S'')$ | 7 | 24 | yes | $\infty$ | $\mathrm{CD}(0,n)$ for all $n$ |
| $\mathrm{Cay}(A_4\times\mathbb Z_2,S'')\times\mathbb Z$ | 9 | infinite | yes | $\infty$ | $\mathrm{CD}(0,n)$ for all $n$ |

None of these graphs is edge-regular (edges lie in 0 or 2 triangles), so there is no conflict with the paper's
theorem for edge-regular graphs. For $\mathrm{Cay}(D_{12},S)$ the explicit test function in `contraejemplo.json` gives
$\Delta f(o)=128$ and $\Gamma_2(f,f)(o)=2688<128^2/6=8192/3$. For $A_4\times\mathbb Z_2$ there is $f$ with
$\Gamma_2(f,f)(o)=0$ and $\Delta f(o)=-1/3\neq0$, which rules out $\mathrm{CD}(0,n)$ for every finite $n$ and does not
depend on normalization conventions. The products with $\mathbb Z$ (the Cartesian product of the Cayley graph with the
infinite path) give infinite counterexamples of polynomial growth.

## How it was verified

- **Found** independently by two AI agents (Claude); **re-verified** by a separate agent that did not see the search
  code ([verificar.py](verificar.py)), and by an adversarial audit with its own exact code ([auditoria/](auditoria/)),
  which first reproduced known values (cycles, tori, complete graphs, hypercubes) and the 7-vertex example and
  Theorem 2 of the paper.
- **Lean 4 + Mathlib.** `refutacion : ¬ Conjetura` with $\mathrm{Cay}(D_{12},S)$, using a sum-of-squares identity for
  $\Gamma_2$ and vertex-transitivity; only `propext`, `Classical.choice` and `Quot.sound` are used.
- **Prior work:** the paper has only v1. We found no earlier counterexample (arXiv, including the later
  arXiv:2607.15522 on CD(0,∞) and volume doubling, which does not address this question; GitHub including other AI
  groups' repositories; the web). The non-regular example $K_{2,6}$ of Cushing–Liu–Peyerimhoff
  ([arXiv:1606.01496](https://arxiv.org/abs/1606.01496)) is the closest known phenomenon.

This is verification by agents and by Lean, not peer review.
