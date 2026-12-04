# Koizumi–Liu's conjecture on magnitude of real hyperplane arrangements, part (2)

**Part (2) disproved, also for an irreducible essential arrangement (r = 4, n = 6).** J. Koizumi, Y. Liu,
*Magnitude homology of real hyperplane arrangements*, [arXiv:2604.03718](https://arxiv.org/abs/2604.03718) (v5),
Conjecture `conjectures` in the section "Open problems":

> Let $\mathcal A$ be an arrangement of rank $r$ and $n=\#\mathcal A$. Let $\mathrm{Mag}(\mathcal A,q)=P(q)/Q(q)$ be
> the reduced form. Then
> 1. Suppose $r\ge3$ is odd. Then $\mathcal T(\mathcal A)$ is not vertex-transitive if and only if $\Phi_{2n}(q)$
>    divides $Q(q)$.
> 2. Suppose $r\ge4$ is even. Then $\mathcal T(\mathcal A)$ is not vertex-transitive if and only if $\Phi_n(q)$
>    divides $Q(q)$.
> 3. $(-1)^\ell\chi_\ell(\mathcal A)\ge0$ for sufficiently large $\ell$.
> 4. – 6. (statements on magnitude homology)

Status: ✅ for part (2) (Lean with standard axioms only, statement double-formalized and proved equivalent).

## Scope

- **New here: part (2) is false.** We give two counterexamples, both proved in Lean. The first is reducible and
  refutes part (2) as written. The second is irreducible and essential, so part (2) also fails if the authors
  implicitly meant irreducible arrangements.
- **Part (3) was already disproved** by Koizumi, [arXiv:2609.07977](https://arxiv.org/abs/2609.07977) (September
  2026), with a rank-six arrangement. So the conjecture as a whole was already known to be false; what is new is
  part (2).
- **Parts (4)–(6) are true:** Koizumi proved them in [arXiv:2607.11863](https://arxiv.org/abs/2607.11863).
- **Part (1)**: the reducible arrangement of the first example plus one more coordinate hyperplane $x_5=0$
  ($r=5$, $n=6$) violates it as written: its tope graph is not vertex-transitive and $\Phi_{12}\nmid Q$. We checked
  this by exact computation only, not in Lean, and it says nothing about irreducible arrangements. Part (1) for
  irreducible arrangements remains open as far as we know.

## Definitions

$\mathcal A$ is a central arrangement of $n$ distinct hyperplanes in $\mathbb R^m$ of rank $r$. Its chambers are the
connected components of the complement. The tope graph $\mathcal T(\mathcal A)$ has the chambers as vertices, with
two chambers adjacent when exactly one hyperplane separates them, so the graph distance $d(C,D)$ is the number of
separating hyperplanes. With $Z=(q^{d(C,D)})_{C,D}$, the magnitude is
$\mathrm{Mag}(\mathcal A,q)=\sum_{C,D}(Z^{-1})_{C,D}\in\mathbb Q(q)$, and $\Phi_k$ is the $k$-th cyclotomic
polynomial.

## The counterexamples

**Reducible ($r=4$, $n=5$).** The hyperplanes $x_1=0,\ x_2=0,\ x_3=0,\ x_1+x_2+x_3=0,\ x_4=0$ in $\mathbb R^4$. There
are 28 chambers, and they have two different distance profiles (the tope graph is not even regular), so it is not
vertex-transitive. But
$$\mathrm{Mag}(\mathcal A,q)=\frac{4(7q^2-10q+7)}{(q+1)^3(q^4+1)},$$
and $\Phi_5=q^4+q^3+q^2+q+1$ does not divide the denominator. So the left side of (2) is true and the right side is
false.

**Irreducible and essential ($r=4$, $n=6$).** Normal vectors $e_1,e_2,e_3,e_4,\ e_1+e_2+e_3,\ e_1+e_2+e_3+e_4$. Its
matroid is connected (the circuits $\{e_1,e_2,e_3,e_1+e_2+e_3\}$ and $\{e_4,e_1+e_2+e_3,e_1+e_2+e_3+e_4\}$ share an
element). There are 42 chambers with four different distance profiles, so the tope graph is not vertex-transitive.
But
$$\mathrm{Mag}(\mathcal A,q)=\frac{2(21q^6+32q^5+19q^4+19q^2+32q+21)}{(q+1)^4(q^4+1)(q^2+q+1)^2},$$
and $\Phi_6=q^2-q+1$ does not divide the denominator.

To check it yourself:

```
python verificar.py            # reducible example: exact arithmetic, Farkas certificates for chambers
python auditoria.py            # both examples, separate code, needs sympy
```

Outputs: [salida.txt](salida.txt), [auditoria_salida.txt](auditoria_salida.txt). Data:
[contraejemplo.json](contraejemplo.json).

## Lean

Lean 4 + Mathlib, in [`lean/Conjeturas/Arxiv26040371801/`](../../lean/Conjeturas/Arxiv26040371801/):
[statement](../../lean/Conjeturas/Arxiv26040371801/Enunciado.lean) (parts (1)–(3), for every arrangement, as
written), [second, independent formalization](../../lean/Conjeturas/Arxiv26040371801/EnunciadoB.lean),
[proof that both are equivalent](../../lean/Conjeturas/Arxiv26040371801/Equivalencia.lean), and
[the refutation](../../lean/Conjeturas/Arxiv26040371801/Resultado.lean).

- `refutacion : ¬ Conjetura` uses only part (2) and the reducible example. Lean checks the chambers from integer
  witness points, the distances, the exact magnitude and that $\Phi_5$ does not divide its denominator.
- `refutacion_irreducible` proves that part (2) fails even when restricted to irreducible, essential arrangements
  (`EsIrreducible`: no splitting of $\mathcal A$ into two nonempty parts whose ranks add up to $r$). This extra
  statement uses the same definitions but was not itself formalized twice.
- `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound` for `equivalencia`, `refutacion` and
  `refutacion_irreducible`.

## How it was verified

- **Found** by an AI agent (Claude). **Re-verified** by a separate agent that did not see the search code
  ([verificar.py](verificar.py)), and again by an independent check with its own code
  ([auditoria.py](auditoria.py)).
- **Prior work** (searched 2026-12-03: arXiv, DataCite/Zenodo, OpenAlex, GitHub including other AI groups'
  repositories and a search for the arXiv number across all of GitHub; Semantic Scholar did not respond): parts
  (3)–(6) were settled by Koizumi as described above. A Left to Solve issue on this paper is about its Proposition 2,
  not this conjecture. We found no earlier counterexample to part (2). If you know of one, please open an issue.

This is verification by agents and by Lean, not peer review.
