# Maki's conjecture on minimum subtraction sets with common P-positions

**Disproved.** T. Maki, *Extremal elements of the family of subtraction sets with common P-positions in subtraction
games*, [arXiv:2612.03786v1](https://arxiv.org/abs/2612.03786) (2 December 2026), Conjecture 4.2: if $S$ is minimum in
$\mathscr S(W)$, then $(S-M)\cap W=\{0\}$, where $M=(W-W)^c$. It fails for the subtraction game with moves $S=\{2,3\}$.
The paper proves the converse (Theorem 1.3) and uses the conjecture in Theorem 4.3 and Corollaries 4.4 and 4.5.

- [Counterexample data](contraejemplo.json)
- [Independent verification script](verificar.py) and its [output](salida.txt)
- Lean 4 + Mathlib: [statement](../../lean/Conjeturas/Arxiv26120378601/Enunciado.lean),
  [second, independent formalization](../../lean/Conjeturas/Arxiv26120378601/EnunciadoB.lean) with
  [sanity checks](../../lean/Conjeturas/Arxiv26120378601/ComprobacionesB.lean),
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26120378601/Equivalencia.lean),
  [refutation](../../lean/Conjeturas/Arxiv26120378601/Resultado.lean)

Status: ✅ (Lean with standard axioms only, statement double-formalized and proved equivalent).

## Definitions

From Sections 1 to 4 of the paper. Positions are $\mathcal X=\mathbb N_0^n$. For $U,V\subseteq\mathcal X$,
$U-V=\{x\in\mathcal X : x=u-v,\ u\in U,\ v\in V\}$: only differences that lie in $\mathcal X$ count. A subtraction set
is a set $S\subseteq\mathcal X\setminus\{0\}$, finite or infinite. In the game $G(S)$ a move goes from $x$ to $x-s$ with
$s\in S$ and $x-s\in\mathcal X$, under normal play. $P(S)$ is its set of P-positions.
$\mathscr S(W)=\{S : P(S)=W\}$, and $S$ is minimum in $\mathscr S(W)$ if $S\in\mathscr S(W)$ and $S\subseteq S_1$ for
every $S_1\in\mathscr S(W)$.

## The counterexample

Take $n=1$ and $S=\{2,3\}$.

- **P-positions.** $W=P(S)=\{0,1,5,6,10,11,\dots\}=5\mathbb N_0+\{0,1\}$. Positions 0 and 1 have no move. Positions 2,
  3 and 4 can move to 0 or 1. Positions 5 and 6 can only move to 2, 3 or 4. The pattern repeats with period 5.
- **The set M.** $W-W=5\mathbb N_0+\{0,1,4\}$, so $M=5\mathbb N_0+\{2,3\}$.
- **S is minimum.** Let $P(S_1)=W$. Position 2 is not in $W$, so it has a move to 0 or 1. The move 1 is impossible,
  because it would go from 1 to 0, both P-positions. So $2\in S_1$. Position 4 is not in $W$, so it has a move to 0 or
  1. The move 4 is impossible, because it would go from 5 to 1. So $3\in S_1$. Hence $\{2,3\}\subseteq S_1$.
- **The conclusion fails.** $3-2=1$ with $3\in S$ and $2\in M$, and $1\in W$. So $(S-M)\cap W=\{0,1\}\neq\{0\}$.

The same happens for $S=\{2,4\}$, with $W=6\mathbb N_0+\{0,1\}$ and $4-3=1$. A search over all nonempty
$S\subseteq\{1,\dots,12\}$ finds 319 sets that are minimum in $\mathscr S(P(S))$, and 237 of them break the conjecture.

**Consequence for the paper.** $W=5\mathbb N_0+\{0,1\}$ is the paper's own example after Theorem 4.3. There the paper
concludes, assuming the conjecture, that $\mathscr S(W)$ has no minimum. It has one: $\{2,3\}$. So Theorem 4.3 (which
is stated as conditional on the conjecture) fails for this $W$.

**The empty set.** Read literally, the conjecture also fails for $S=\varnothing$: then every position is a P-position,
$\mathscr S(\mathcal X)=\{\varnothing\}$, and $(\varnothing-M)\cap W=\varnothing\neq\{0\}$. This case is surely not
intended. The Lean statement therefore assumes $S\neq\varnothing$, and $\{2,3\}$ refutes this reading. It also refutes
the weaker form $(S-M)\cap W\subseteq\{0\}$.

To check it yourself: `python3 verificar.py`.

## How it was verified

- **Found** by an AI agent (Claude) with an exact computation of P-positions (periodicity proved by a repeated window)
  over all subtraction sets $S\subseteq\{1,\dots,12\}$.
- **Re-verified** by a separate agent that did not see the search code ([verificar.py](verificar.py)). It read the
  definitions from the LaTeX source, proved the period of $P(S)$, computed $M$ by brute force, proved minimality in two
  ways (forced moves, and a search over all $T\subseteq\{1,\dots,40\}$), and checked every reasonable reading:
  differences in $\mathcal X$ or in $\mathbb Z$, and "minimum" as least, minimal or smallest. All give a counterexample.
- **Lean 4 + Mathlib.** `refutacion : ¬ Conjetura` with $n=1$ and $S=\{2,3\}$. The statement covers every dimension
  $n$ and every $W$ and $S$ (finite or infinite). P-positions are defined by well-founded recursion. A second
  formalization was written by a separate agent that did not see the first: it defines P- and N-positions as a pair of
  inductive predicates and found the $S=\varnothing$ issue. `equivalencia : Conjetura ↔ B.Conjetura` is proved
  structurally: the two definitions of P-positions, of set differences, of $\mathscr S(W)$, of the minimum and of $M$
  agree for every input. Every theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
- **Prior work:** the paper has only v1. GitHub code search, Zenodo (by arXiv number, by author and by topic) and arXiv
  found no earlier resolution. If you know of one, please open an issue.

This is verification by agents and by Lean, not peer review.
