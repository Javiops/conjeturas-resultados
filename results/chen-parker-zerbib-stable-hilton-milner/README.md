# Chen–Parker–Zerbib's Hilton–Milner conjecture for s-stable families (large n)

**Proved for n sufficiently large.** W.-C. Chen, A. Parker and S. Zerbib, *The chromatic number of 3-stable Kneser
graphs*, [arXiv:2607.12912](https://arxiv.org/abs/2607.12912) (July 2026), conjecture in their concluding remarks a
Hilton–Milner theorem for $s$-stable sets: for $k\ge4$ and $n$ large enough, every non-star intersecting family of
$s$-stable $k$-subsets of $\mathbb Z_n$ has at most $\max\{|\mathcal F| : \mathcal F\in\mathcal G_{s,k}\}$ members. The
paper proves the case $k=3$ exactly and gives a non-sharp bound for $s=3$, $k\ge4$, and says the exact maximum
"remains an interesting open problem". We prove the conjecture for every $s\ge1$, $k\ge4$ and
$n\ge N_0(s,k)=2+(k-2)\big(k^3+k(k-1)/2+2k(k-1)(s-1)\big)$.

**Caveats.** This settles only the asymptotic reading. The sharper threshold the authors suggest with a question
mark, $n\ge k(2s-1)+1$, remains open (our exact computations for small cases are consistent with it). The argument
is a fairly standard adaptation of Frankl's covering method; it is a correct and new, but modest, contribution.
The uniqueness statement in the written proof ("a family of maximum size is one of the
$\mathcal F_{s,k}(x,Y)$") is not formalized, and the Lean proof uses a larger explicit threshold than $N_0$.

- [Note in English (PDF)](note/stable-hilton-milner.pdf), with its [LaTeX source](note/stable-hilton-milner.tex)
- [Written proof](prueba.md) (in Spanish, more detailed)
- Lean 4 + Mathlib: [statement](../../lean/Conjeturas/Arxiv26071291202/Enunciado.lean),
  [second, independent formalization](../../lean/Conjeturas/Arxiv26071291202/EnunciadoB.lean),
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26071291202/Equivalencia.lean),
  [proof of the conjecture](../../lean/Conjeturas/Arxiv26071291202/Resultado.lean)

Status: ✅ (Lean with standard axioms only, statement double-formalized and proved equivalent).

## Statement

Identify $[n]$ with $\mathbb Z_n$. A set is *$s$-stable* if any two of its elements are at cyclic distance at least
$s$. A family is *intersecting* if any two members meet, and a *star* if one element lies in all members (for an
intersecting family, non-star is the same as covering number $\tau\ge2$). For $x\notin Y$ with $Y$ an $s$-stable
$k$-set, let $\mathcal F_{s,k}(x,Y)=\{Y\}\cup\{F\ s\text{-stable} : x\in F,\ F\cap Y\neq\emptyset\}$, and let
$\mathcal G_{s,k}$ be the set of these families. (The paper writes "$F\subseteq$", a typo for "$F\in$".)

**Theorem.** For all $s\ge2$ and $k\ge4$ there is $N$ such that for all $n\ge N$, every non-star intersecting family
$\mathcal F$ of $s$-stable $k$-subsets of $\mathbb Z_n$ satisfies $|\mathcal F|\le\max_{\mathcal G\in\mathcal G_{s,k}}|\mathcal G|$.
(The written proof gives $N=N_0(s,k)$ and also covers $s=1$; Lean certifies
$N=k(k^3+k(k+8s)+4sk^2)+(4s+1)k+k+8$.)

## Idea of the proof

Pass to a maximal intersecting family. Every member contains a 2-element cover of the family or is controlled by
few sets; the useful 2-covers pairwise intersect, so they form a star or a triangle and there are at most $k-1$ of
them. Counting through these covers gives $|\mathcal F|\le(k-1)\binom{n-2}{k-2}+O(k^3)\binom{n-3}{k-3}$-type bounds,
and comparing with an explicit lower bound for $\max|\mathcal G|$ (inclusion–exclusion over "bad" sets that are not
$s$-stable) shows that either the family is contained in some $\mathcal F_{s,k}(x,Y)$ or it is smaller. See
[prueba.md](prueba.md) for all details.

## How it was verified

- **Proof** written by an AI agent (Claude), accepted by two independent agent referees (step-by-step and
  adversarial), and audited again independently: every lemma was checked, the key inequality was tested with exact
  integers for $s,k\le14$, and the exact maximum of a non-star intersecting family was computed with CP-SAT for
  $(s,k)=(2,4)$, $n=10,\dots,14$; $(3,4)$, $n=15,\dots,18$; $(2,5)$, $n=12,13$, matching $\max|\mathcal G|$.
- **Lean 4 + Mathlib.** Two agents formalized the statement separately (cyclic distance on $\mathbb Z_n$, "there is
  $N$ such that for all $n\ge N$"); a third proved them equivalent; a fourth proved `demostracion : Conjetura`. Only
  `propext`, `Classical.choice` and `Quot.sound` are used.
- **Prior work:** we found no earlier resolution (arXiv; GitHub including other AI groups' repositories, where the
  related work concerns Meunier's chromatic-number conjecture; the literature on stable sets, where only the
  Erdős–Ko–Rado version is known, e.g. Talbot 2003). If you know of one, please open an issue.

This is verification by agents and by Lean, not peer review.
