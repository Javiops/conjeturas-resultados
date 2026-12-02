import Mathlib

namespace Conjeturas.Arxiv26060361303

/-- A family `𝓕` of subsets of `[n]` (the ground set `[n] = {1, …, n}` is modelled by `Fin n`;
since `𝓕` is a `Finset`, its members are automatically pairwise distinct) is an
*`(a,b)`-town family (mod `k`)* if `|F| ≡ a (mod k)` for every `F ∈ 𝓕` and
`|F ∩ F'| ≡ b (mod k)` for all distinct `F, F' ∈ 𝓕`. -/
def IsTownFamily (k a b : ℕ) {n : ℕ} (𝓕 : Finset (Finset (Fin n))) : Prop :=
  (∀ F ∈ 𝓕, F.card ≡ a [MOD k]) ∧
    ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, F ≠ F' → (F ∩ F').card ≡ b [MOD k]

/-- `m_{k,n}(a,b)`: the maximum size of an `(a,b)`-town family (mod `k`) of subsets of `[n]`.
The set of attained sizes contains `0` (the empty family) and is bounded above by `2 ^ n`
(every family is contained in the power set of `Fin n`), so this `sSup` in `ℕ` is a genuine
maximum. Equivalently, it is the clique number of the graph whose vertices are the subsets of
`[n]` of size `≡ a (mod k)`, two distinct vertices being adjacent when their intersection has
size `≡ b (mod k)`. -/
noncomputable def maxTown (k n a b : ℕ) : ℕ :=
  sSup {s : ℕ | ∃ 𝓕 : Finset (Finset (Fin n)), IsTownFamily k a b 𝓕 ∧ 𝓕.card = s}

/-- **Conjecture (Zou, 2026).** Standing assumptions of the paper: `k ≥ 2`, `n ≥ k` and
`0 ≤ a ≤ k - 1` are integers. Original statement:

> If $n\geq k+a$, then $m_{k,n}(a,a)$ is even.

Formalization:
* `k n a : ℕ` (so `0 ≤ a` is automatic); the hypotheses `2 ≤ k`, `k ≤ n`, `a < k`
  (i.e. `a ≤ k - 1`) are the standing assumptions, and `k + a ≤ n` is the hypothesis of the
  conjecture (it already implies `k ≤ n`, which is kept only for faithfulness);
* `maxTown k n a a` is `m_{k,n}(a,a)`, the maximum size of a family of pairwise distinct
  subsets of `[n]` (here `Fin n`) all of size `≡ a (mod k)` whose pairwise intersections
  have size `≡ a (mod k)`;
* "is even" is `Even` in `ℕ`. -/
def Conjetura : Prop :=
  ∀ k n a : ℕ, 2 ≤ k → k ≤ n → a < k → k + a ≤ n → Even (maxTown k n a a)

end Conjeturas.Arxiv26060361303
