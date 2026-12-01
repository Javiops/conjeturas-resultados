# De Loera–McAllister's Ehrhart-positivity conjecture for stretched Clebsch–Gordan coefficients

**Disproved in type C₃.** De Loera and McAllister (2006, Conjecture 4.7 of
[math/0501446](https://arxiv.org/abs/math/0501446), *Experimental Mathematics* 15(1)) extended the
King–Tollu–Toumazet conjecture from type A to types B, C and D: for dominant weights λ, μ, ν, every coefficient
of the quasi-polynomial $t\mapsto c_{t\lambda,t\nu}^{t\mu}$ is nonnegative. Magnuson and McAllister restate it as
Conjecture 1 of [arXiv:2610.42038](https://arxiv.org/abs/2610.42038) (where they show it cannot extend to G₂).
In $\mathfrak{sp}_6$ there is a triple for which one constituent of the quasi-polynomial is $(t^2-1)/8$.

- [Counterexample data](contraejemplo.json)
- [Independent verification script](verificar.py) and its [output](salida.txt)
- Lean 4 + Mathlib: [statement](../../lean/Conjeturas/Arxiv26104203801/Enunciado.lean),
  [second, independent formalization](../../lean/Conjeturas/Arxiv26104203801/EnunciadoB.lean),
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26104203801/Equivalencia.lean),
  [refutation](../../lean/Conjeturas/Arxiv26104203801/Resultado.lean)

Status: ✅ (Lean with standard axioms only, statement double-formalized and proved equivalent).

## The counterexample

Type C₃ ($\mathfrak{sp}_6$), Bourbaki conventions: $\alpha_1=e_1-e_2$, $\alpha_2=e_2-e_3$, $\alpha_3=2e_3$ (long),
$\omega_k=e_1+\dots+e_k$. Take

- $\lambda=\omega_2+2\omega_3$ (Dynkin labels (0,1,2), i.e. $(3,3,2)$ in $\varepsilon$-coordinates),
- $\nu=2\omega_1+2\omega_2+\omega_3$ ((2,2,1), i.e. $(5,3,1)$),
- $\mu=3\omega_3$ ((0,0,3), i.e. $(3,3,3)$),

and let $c(t)$ be the multiplicity of $V_{t\mu}$ in $V_{t\lambda}\otimes V_{t\nu}$. Then

| t | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| c(t) | 0 | 3 | 1 | 6 | 3 | 10 | 6 | 15 | 10 | 21 | 15 |

which fits $c(t)=(t+2)(t+4)/8$ for even $t$ and $c(t)=(t^2-1)/8$ for odd $t$. The odd constituent has constant
term $-1/8$.

The failure does not depend on fitting the quasi-polynomial. Whatever the period $p$, the constituent $f$ of
the class of $1$ satisfies $f(1)=c(1)=0$, i.e. the sum of its coefficients is $0$; and $f$ is not zero because
$c(1+p)>0$ (nonzero multiplicities form a semigroup, and $c(2),c(3)>0$ give $c(t)>0$ for all $t\ge2$). A
nonzero polynomial whose coefficients sum to $0$ has a negative coefficient.

In $\mathfrak{sp}_6$ every representation is self-dual, so $c$ is symmetric in the three weights and the roles of
λ, μ, ν do not matter. The example does depend on the type: the same Dynkin labels in type B₃ give $c\equiv0$.
A second counterexample, in type B₄ ($\mathfrak{so}_9$), is $\lambda=(1,0,1,0)$, $\nu=(1,1,1,0)$,
$\mu=(1,1,2,0)$ in Dynkin labels, with $c(1),\dots,c(6)=0,9,1,45,9,165$.

To check it yourself: `python verificar.py` (Python 3 with `sympy`, `numpy`, `networkx`).

## How it was verified

- **Found** independently by two AI agents (Claude), one searching for counterexamples and one trying to prove
  the conjecture.
- **Re-verified** by a separate agent that did not see the search code ([verificar.py](verificar.py)), with three
  methods (Brauer–Klimyk with Freudenthal, Kostant's partition function, Kashiwara–Nakashima crystals), and
  again by an adversarial audit with its own code (Freudenthal + Racah–Speiser), with checks on Weyl dimensions,
  known products in B₂, B₃ and C₃, and the symmetry in the three weights.
- **Lean 4 + Mathlib.** The tensor-product multiplicity is defined by Steinberg's formula with Kostant's
  partition function. Two agents formalized the statement separately; a third proved
  `equivalencia : Conjetura ↔ B.Conjetura`; a fourth proved `refutacion : ¬ Conjetura`. Only `propext`,
  `Classical.choice` and `Quot.sound` are used (no `sorry`, no `native_decide`).
- **Prior work:** we found no earlier counterexample in types B, C or D (De Loera–McAllister 2006; King 2022,
  [arXiv:2101.00984](https://arxiv.org/abs/2101.00984), which still lists the conjecture as open; Magnuson–McAllister
  2026; GitHub and other AI groups' repositories). A search over all triples with Dynkin labels ≤ 3 in C₂ found no
  triple with $c(1)=0<c(3)$, which suggests such odd gaps first appear in rank 3. If you know of an earlier
  example, please open an issue.

This is verification by agents and by Lean, not peer review.
