# Liao–Precup–Shareshian's conjecture on restricting the dot action to parabolic subgroups

**Proved on paper for every $J\subseteq\Delta$, assuming standard published facts about regular semisimple
Hessenberg varieties; the conditional statement is proved in Lean.** H.-C. Liao, M. Precup, J. Shareshian,
*Restrictions of the dot action representation*, [arXiv:2610.04110](https://arxiv.org/abs/2610.04110) (v1, October
2026), Conjecture `maincon`:

> If $s\in\mathfrak t$ is regular semisimple, $H\subseteq\mathfrak g$ is a Hessenberg space, and $J\subseteq\Delta$,
> then for each $j\ge0$ we have an isomorphism of $W_J$-representations (with respect to the various dot actions)
> $$H^{2j}(\mathrm{Hess}(s,H))\big\downarrow^W_{W_J}\;\cong\;\bigoplus_{v\in{}^JW}H^{2(j-\ell_H(v))}(\mathrm{Hess}(s,H_v)).$$

Status: ⬜ (paper proof checked by agents; Lean proves only the conditional statement described below, so this is
**not** a ✅ result).

## Scope

- **What is shown on paper** ([written proof, in Spanish](prueba.md)): the conjecture holds for every connected
  complex reductive $G$, every regular semisimple $s$, every Hessenberg space $H$ and every $J\subseteq\Delta$, with no
  restriction on the type of the root subsystem $\Phi_J$. The paper proves the case where every component of
  $\Phi_J$ is of type A; the new part is when $\Phi_J$ has a component not of type A.
- **External input ("Fact A").** The proof uses these published facts about $X=\mathrm{Hess}(s,H')$ for $G$ and for
  the Levi factors $L_J$:
  - (A1) restriction to $T$-fixed points identifies $H_T^*(X)$ with the GKM ring;
  - (A2) $H_T^*(X)$ is a free module over $S=\mathrm{Sym}(\mathfrak t^*)$;
  - (A3) the Betti numbers are $\sum_j\dim H^{2j}(X)\,t^j=\sum_{x\in W}t^{\ell_H(x)}$.

  Sources: De Mari–Procesi–Shayman (1992), Białynicki-Birula (1973, 1976), Goresky–Kottwitz–MacPherson (1998),
  Tymoczko (2007, 2008). The statement itself presupposes them: the dot action on ordinary cohomology is defined
  through (A1) and (A2).
- **What is in Lean.** The cohomology is modelled by the GKM ring (that is, (A1) is built into the definitions).
  (A2) and (A3) enter as an explicit hypothesis `HechoA`, never as an axiom. Lean proves
  `theorem demostracion_condicional : HechoA → Conjetura` using only the standard axioms.
- **What is not in Lean.** (A2) and (A3) themselves, and the identification (A1) of singular cohomology with the GKM
  model, are geometry that Mathlib does not have.

## Idea of the proof

Work in the GKM ring $R_H\subseteq\bigoplus_{x\in W}S$, which is $H_T^*(\mathrm{Hess}(s,H))$. Order the cosets
$W_Jv$ by a linear functional and filter $R_H$ by "vanishing on the first cosets". The dot action of $W_J$
preserves each coset, so it preserves the filtration. Each graded piece is identified, $W_J$-equivariantly, with the
GKM ring of $\mathrm{Hess}(s,H_v)$ shifted by $\ell_H(v)$: one divides by an explicit "Euler class"
$e_v(uv)=u(\varepsilon_v)$. Injectivity is combinatorial, and surjectivity follows by comparing Hilbert series (this
is where (A2) and (A3) are used). Finally one passes from equivariant to ordinary cohomology by dividing graded
characters by $\det(1-tw)^{-1}$. This is the algebraic (GKM) form of the Białynicki-Birula decomposition for a
cocharacter of $Z(L_J)^\circ$.

## Lean files

Lean 4 + Mathlib, in [`lean/Conjeturas/Arxiv26100411001/`](../../lean/Conjeturas/Arxiv26100411001/):

- [statement](../../lean/Conjeturas/Arxiv26100411001/Enunciado.lean) and a
  [second, independent formalization](../../lean/Conjeturas/Arxiv26100411001/EnunciadoB.lean), with a
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26100411001/Equivalencia.lean);
- [the hypothesis `HechoA`](../../lean/Conjeturas/Arxiv26100411001/Hipotesis.lean) ((A2) and (A3) for $G$ and
  for each Levi factor $L_J$ with $H_v$), with comments citing each published source;
- [the conditional proof](../../lean/Conjeturas/Arxiv26100411001/ResultadoCondicional.lean) of
  `HechoA → Conjetura`;
- [partial unconditional results](../../lean/Conjeturas/Arxiv26100411001/Resultado.lean) (the easy cases
  $J=\Delta$ and $H=\mathfrak b$, Coxeter combinatorics) used by the conditional proof.

`#print axioms demostracion_condicional` shows only `propext`, `Classical.choice` and `Quot.sound`.

## How it was verified

- **Found** by an AI agent (Claude). The written proof was reviewed by two independent agent referees (step-by-step
  check and adversarial re-derivation) and again by a separate audit. The exact statement was audited against the
  paper's LaTeX source.
- **The hypothesis was audited separately.** Before the conditional proof, an agent that could not edit files
  checked that `HechoA` states only the published facts (A2) and (A3), is not stronger than needed, and does not
  contain the conclusion. It accepted it.
- **Limits.** The two formalizations of the statement were written independently but both use the GKM model, so the
  equivalence proof does not check that modelling choice. A shared misreading is possible.
- **Prior work** (searched 2026-12-02 and 2026-12-03: arXiv, DataCite/Zenodo, OpenAlex, Semantic Scholar, GitHub
  including other AI groups' repositories): no earlier resolution found. Related: Brosnan–Hong,
  [*Hessenberg character*](https://arxiv.org/abs/2611.06852) (November 2026), give a character formula that computes
  the graded $W$-characters in all types up to rank 10; it does not state this conjecture as proved. If you know of an
  earlier resolution, please open an issue.

This is verification by agents and a conditional Lean proof, not peer review.
