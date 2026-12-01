# Allen–Böttcher–Clemens–Hamann–Skokan–Taraz's conjecture on Hamilton cycles with few colour changes

**The statement as written is false; the disproof is elementary.** In *On Ramsey-type problems for paths and
cycles with few colour changes*, [arXiv:2607.03243v1](https://arxiv.org/abs/2607.03243) (July 2026), P. Allen,
J. Böttcher, D. Clemens, F. Hamann, J. Skokan and A. Taraz conjecture (`conj:spanning.good.cycle`) that
$R_k^k(C_n)=n$ for all $k,n$: every $k$-colouring of the edges of $K_n$ contains a Hamilton cycle with at most
$k$ colour-change vertices. This fails for $k=3$ and **every** $n\ge4$, so it is not a small-$n$ artefact. But
the construction is a balanced blow-up of the colouring of $K_4$ by its three perfect matchings, and the authors
probably intended a different number of colour changes. We report it so that the statement can be corrected.

- [Counterexample data](contraejemplo.json)
- [Independent verification script](verificar.py) and its [output](salida.txt)
- Lean 4 + Mathlib: [statement](../../lean/Conjeturas/Arxiv26070324303/Enunciado.lean),
  [second, independent formalization](../../lean/Conjeturas/Arxiv26070324303/EnunciadoB.lean),
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26070324303/Equivalencia.lean),
  [refutation](../../lean/Conjeturas/Arxiv26070324303/Resultado.lean)

Status: ✅ (Lean with standard axioms only, statement double-formalized and proved equivalent).

## Definitions (from the paper)

For a subgraph $G$ of an edge-coloured $K_N$, a vertex is a *colour change* of $G$ if two of its edges in $G$ have
different colours. $R_q^k(G)$ is the least $N$ such that every $q$-colouring of the edges of $K_N$ contains a copy
of $G$ with at most $k$ colour changes. For a Hamilton cycle, the colour changes are the vertices where the colour
switches as you go around the cycle.

## The counterexample

Split the $n\ge4$ vertices into four non-empty parts $P_{00},P_{01},P_{10},P_{11}$ of sizes as equal as possible,
and colour the edges as follows (the colour of an edge depends only on the parts of its ends):

- colour 0: inside parts, and $P_{00}P_{01}$, $P_{10}P_{11}$;
- colour 1: $P_{00}P_{10}$, $P_{01}P_{11}$;
- colour 2: $P_{00}P_{11}$, $P_{01}P_{10}$.

Each colour class has two components, each covering two parts, and components of different colours meet in
exactly one part. A Hamilton cycle with $c$ colour changes splits into $c$ monochromatic paths, each inside one
component, and must visit all four parts:

- $c\le1$ is impossible (no colour class is connected, and a cycle cannot have exactly one change);
- $c=2$: two paths with common ends cover at most three parts;
- $c=3$: the three components must form a star centred at one part $a$, and counting vertices along the paths
  forces $|a|\ge|b|+|c|+1$ for the two leaves $b,c$, which balanced parts do not allow.

So every Hamilton cycle has at least $4>3$ colour changes, and $R_3^3(C_n)>n$ for every $n\ge4$; in particular
the conjecture also fails for "$n$ sufficiently large". For $n=4$ this is the 1-factorization of $K_4$.

The exact minimum (4) was also computed by dynamic programming over subsets for $n=4,\dots,12$, by brute force for
$n\le9$, and with a count-based dynamic programme for $n\le60$. The sibling conjecture for paths,
$R_k^{k-1}(P_n)=n$, is not affected.

## How it was verified

- **Found** by an AI agent (Claude); **re-verified** by a separate agent with its own script
  ([verificar.py](verificar.py)), and by an adversarial audit with independent code and the hand proof above.
- **Lean 4 + Mathlib.** The literal statement was formalized twice independently and the two versions proved
  equivalent. `Resultado.lean` proves `refutacion : ¬ Conjetura`, and also that $R_3^3(C_n)\neq n$ for every
  $n\ge4$ (`numeroRamseyCambios_tres_ne`) and that the conjecture fails for all large $n$ (`no_eventualmente`).
  Only `propext`, `Classical.choice` and `Quot.sound` are used.
- **Prior work:** the paper has only v1 and does not mention this colouring. We found no earlier report (web,
  GitHub including other AI groups' repositories; two repositories cite the paper for other problems).

This is verification by agents and by Lean, not peer review.
