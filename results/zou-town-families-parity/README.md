# Zou's parity conjecture for (a,a)-town (mod k) families

**Disproved.** H. Zou, *On the maximum size of (a,b)-town (mod k) families*,
[arXiv:2606.03613](https://arxiv.org/abs/2606.03613) (June 2026), Conjecture in Section 5.1: if $n\ge k+a$, then
$m_{k,n}(a,a)$ is even. For $k=6$, $a=3$ it fails: $m_{6,20}(3,3)=5$ and $m_{6,25}(3,3)=25$. The paper proves the case
$a=0$, $k\mid n$, and says the conjecture is based on computational evidence for small parameters. The disproof is
elementary (counting and Cauchy–Schwarz); it is a genuine counterexample to the stated conjecture, but a modest one.

- [Counterexample data](contraejemplo.json), [explanation for n = 20](contraejemplo.md) and
  [upper bound for n = 25](cota_superior.md) (in Spanish)
- [Independent verification script](verificar.py) and its [output](salida.txt)
- Lean 4 + Mathlib (n = 20): [statement](../../lean/Conjeturas/Arxiv26060361303/Enunciado.lean),
  [second, independent formalization](../../lean/Conjeturas/Arxiv26060361303/EnunciadoB.lean),
  [proof that both are equivalent](../../lean/Conjeturas/Arxiv26060361303/Equivalencia.lean),
  [refutation](../../lean/Conjeturas/Arxiv26060361303/Resultado.lean)

Status: ✅ (Lean with standard axioms only, statement double-formalized and proved equivalent).

## Definitions

For integers $n\ge k\ge2$ and $0\le a,b\le k-1$, a family $\mathcal F$ of distinct subsets of $[n]$ is an
*$(a,b)$-town (mod $k$)* family if $|F|\equiv a\pmod k$ for all $F\in\mathcal F$ and $|F\cap F'|\equiv b\pmod k$ for all
distinct $F,F'\in\mathcal F$. $m_{k,n}(a,b)$ is the largest size of such a family.

## The counterexample for n = 20

The five 9-sets

```
B0 = {1,3,5,6,10,11,15,16,19}   B1 = {1,2,4,6,7,11,12,17,20}   B2 = {2,3,5,7,8,12,13,16,18}
B3 = {1,3,4,8,9,13,14,17,19}    B4 = {2,4,5,9,10,14,15,18,20}
```

pairwise meet in exactly 3 points, so they form a $(3,3)$-town (mod 6) family in $[20]$. No such family has 6 members:

- members have size 3, 9 or 15, and the possible intersections force: two 3-sets or two 15-sets never fit; two 9-sets
  meet in exactly 3; a 9-set meets a 15-set in 9 (it is contained in it); a 3-set is contained in every other member;
- with a 15-set, the other members are 9-sets inside it meeting pairwise in 3 points, and three of them would already
  need $9+6+3=18>15$ points, so there are at most 4 members;
- with a 3-set (and no 15-set), three 9-sets would need more than 20 points, so there are at most 3 members;
- with only 9-sets: if there were 6, let $r_x$ be the number of sets containing the point $x$. Then $\sum_x r_x=54$ and
  $\sum_x r_x(r_x-1)=6\cdot5\cdot3=90$, so $\sum_x r_x^2=144$, but Cauchy–Schwarz needs $54^2=2916\le20\cdot144=2880$.

So $m_{6,20}(3,3)=5$, which is odd, while $n=20\ge k+a=9$.

For $n=25$, the 25 blocks of a symmetric $2$-$(25,9,3)$ design give a $(3,3)$-town (mod 6) family, and
[cota_superior.md](cota_superior.md) proves (by counting, Cauchy–Schwarz and an orthogonality argument) that no family
is larger, so $m_{6,25}(3,3)=25$.

To check it yourself: `python verificar.py`.

## How it was verified

- **Found** by an AI agent (Claude); **re-verified** by a separate agent that did not see the search code
  ([verificar.py](verificar.py)), and by an adversarial audit with its own integer code: it checked the families, the
  table of possible intersections, the absence of degree sequences for 6 sets when $n=20$, the non-extendability of the
  $n=25$ design over all $2^{25}$ subsets, and every inequality in the $n=25$ bound.
- **Lean 4 + Mathlib.** `refutacion : ¬ Conjetura` with the $n=20$ family, proving maximality by the argument above
  (no `native_decide`). Only `propext`, `Classical.choice` and `Quot.sound` are used.
- **Prior work:** the paper has only v1. A preregistration by another group
  ([the-omega-institute/trureturing#12397](https://github.com/the-omega-institute/trureturing/issues/12397), October 2026)
  targets this conjecture but reports it as still open. We found no earlier counterexample. If you know of one, please
  open an issue.

This is verification by agents and by Lean, not peer review.
