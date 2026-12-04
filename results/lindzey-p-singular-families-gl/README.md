# Lindzey's conjecture on extremal p-singular families of GL_n(q)

**The characterization as written is false (minor; already in GL₂(𝔽₃)).** N. Lindzey, *An Eventown Result for
Permutations*, [arXiv:2601.12613](https://arxiv.org/abs/2601.12613) (January 2026; Proc. AMS,
doi:10.1090/proc/17883), Conjecture 17: for a prime $p$ and a power $q$ of $p$, *the Sylow $p$-subgroups and their
double-translates are the extremal $p$-singular families of $GL_{n,q}$ for all $n\ge2$.*

We read "are the extremal families" as "the $p$-singular families of maximum size are exactly the sets $gPh$", and
this fails. **The interesting part is untouched**: that the maximum size of a $p$-singular family of $GL_n(q)$ is
$q^{\binom n2}$, the order of a Sylow $p$-subgroup, remains open (it holds in every case we computed). The failure is
elementary: multiplying the elements of a Sylow subgroup by suitable scalars gives families of the same size that are
not double-translates, for every $q>2$. Computations (not formalized) suggest uniqueness also fails modulo the centre:
in $PGL_3(3)$ there are 1612 maximum families containing the identity versus 52 Sylow subgroups.

The sister conjecture in the same paper, on even-cycle-intersecting families of $S_n$, was disproved independently by
others ($S_7$ has such a family of size 32): see
[8xp4jtb47i5h/eventown7-lean](https://github.com/8xp4jtb47i5h/eventown7-lean).

- [Counterexample data](contraejemplo.json), [independent verification script](verificar.py) and its
  [output](salida.txt)
- Lean 4 + Mathlib: [statement](../../lean/Conjeturas/Arxiv26011261302/Enunciado.lean),
  [second, independent formalization](../../lean/Conjeturas/Arxiv26011261302/EnunciadoB.lean),
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26011261302/Equivalencia.lean),
  [refutation](../../lean/Conjeturas/Arxiv26011261302/Resultado.lean)

Status: ✅ (Lean with standard axioms only, statement double-formalized and proved equivalent).

## Definitions

An element is *$p$-singular* if its order is divisible by $p$. A family $F\subseteq G$ is *$p$-singular* if
$\sigma\pi^{-1}$ is $p$-singular for all distinct $\sigma,\pi\in F$ (Definition 1 of the paper: the independent sets of
the Cayley graph $\Gamma_{p'}(G)$). A double-translate of $P$ is a set $gPh$ with $g,h\in G$.

## The counterexample

In $G=GL_2(\mathbb F_3)$ (48 elements; Sylow 3-subgroups have 3 elements), let $u=\begin{pmatrix}1&1\\0&1\end{pmatrix}$
(order 3) and $c=-u^{-1}=\begin{pmatrix}2&1\\0&2\end{pmatrix}$ (order 6). Then $c^2=u$ and $F=\{I,u,c\}=\{1,c,c^2\}$.

1. **$F$ is 3-singular**: the quotients are $c^{\pm1}$ (order 6) and $c^{\pm2}$ (order 3).
2. **$F$ has maximum size**: a Sylow 2-subgroup $Q$ has index 3 and no element of order divisible by 3, so two members
   of a 3-singular family cannot lie in the same coset $Qg$; hence every 3-singular family has at most 3 elements.
3. **$F$ is not a double-translate**: if $I\in gPh$ then $gPh=gPg^{-1}$ is a Sylow 3-subgroup, all of whose elements
   have order 1 or 3, but $c\in F$ has order 6.

## How it was verified

- **Found** by an AI agent (Claude); **re-verified** by a separate agent that did not see the search code
  ([verificar.py](verificar.py)), and recomputed again from scratch by enumerating $GL_2(\mathbb F_3)$.
- **Lean 4 + Mathlib.** `refutacion : ¬ Conjetura`, a symbolic proof following steps 1–3 (no brute force, no
  `native_decide`). Only `propext`, `Classical.choice` and `Quot.sound` are used.
- **Prior work:** the paper has only v1 on arXiv; the three papers citing it use only its $S_n$ results. We found no
  earlier discussion of Conjecture 17. If you know of one, please open an issue.

This is verification by agents and by Lean, not peer review.
