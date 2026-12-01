import Mathlib

namespace Conjeturas.Arxiv26060221002.B

open Finset

/-- Generalized binomial coefficient `C(x, j) = x (x-1) ⋯ (x-j+1) / j!` for real `x`. -/
noncomputable def binomR (x : ℝ) (j : ℕ) : ℝ :=
  (∏ i ∈ range j, (x - (i : ℝ))) / (j.factorial : ℝ)

/-- `V(x, t) = ∑_{j=0}^{t} C(x, j)`. -/
noncomputable def Vol (x : ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ range (t + 1), binomR x j

/-- A set `S` of vertices is a clique of the `r`-graph `H` if every `r`-subset of `S` is an
edge (vacuous when `|S| < r`, so every set of size `< r`, including `∅`, is a clique). -/
def IsCliqueR {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∀ T ⊆ S, T.card = r → T ∈ H

/-- `k(H)`: the total number of cliques of `H` (including the empty set). -/
noncomputable def numCliques {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact ((univ : Finset (Fin n)).powerset.filter (fun S => IsCliqueR r H S)).card

/-- The `r`-graph associated to a partition `f : Fin n → Fin m` of the vertices into `m`
parts: all `r`-sets meeting every part in at most `r - 1` vertices. -/
def partiteGraph {n m : ℕ} (r : ℕ) (f : Fin n → Fin m) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powerset.filter
    (fun T => T.card = r ∧ ∀ i : Fin m, (T.filter (fun v => f v = i)).card ≤ r - 1)

/-- Conjecture (Frankl–Gryaznov–Talebanfard, FGT22), as quoted:

"Suppose that `𝓗` is an `n`-vertex `r`-graph containing no clique of size `ℓ+1`.
Then the total number of cliques in `𝓗` is bounded by
`k(𝓗) ≤ V((r-1)n/ℓ, r-1)^{ℓ/(r-1)}`.
Furthermore, when `r-1 ∣ ℓ` and `ℓ ∣ (r-1)n`, the unique extremal case is the `n`-vertex
`ℓ/(r-1)`-partite `r`-graph whose edge set consists of all `r`-sets that intersect each part
in at most `r-1` vertices."

Formalization:
* Vertex set `Fin n`; an `r`-graph is `H : Finset (Finset (Fin n))` all of whose members have
  cardinality `r`.
* Clique: `IsCliqueR` (every `r`-subset is an edge); `k(H)` = `numCliques r H`.
* "No clique of size `ℓ+1`": no `(ℓ+1)`-subset of `Fin n` is a clique.
* `V(x,t)` uses the polynomial generalized binomial `binomR`; the bound is computed in `ℝ`
  with real exponent `ℓ/(r-1)` (`Real.rpow`; the base is `≥ 1` in the domain considered).
* Domain restriction: `n ≥ ℓ`, i.e. `(r-1)n/ℓ ≥ r-1`, since FGT22 define `C(x,k)` only for
  `x ≥ k` (with the polynomial binomial the inequality fails e.g. for `r=3, ℓ=4, n=1`).
* Uniqueness of the extremal graph: under the divisibility conditions, for every
  `K_{ℓ+1}`-free `r`-graph `H`, `k(H)` equals the bound iff `H` is the graph of some partition
  of the vertices into `m = ℓ/(r-1)` parts each of size `(r-1)n/ℓ` (all such graphs are
  isomorphic, so "up to isomorphism" is captured by quantifying over the partition). -/
def Conjetura : Prop :=
  ∀ (r ℓ n : ℕ), 2 ≤ r → 1 ≤ ℓ → 1 ≤ n → ℓ ≤ n →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) →
      (∀ S : Finset (Fin n), S.card = ℓ + 1 → ¬ IsCliqueR r H S) →
        ((numCliques r H : ℝ) ≤
            Vol (((r : ℝ) - 1) * (n : ℝ) / (ℓ : ℝ)) (r - 1) ^ ((ℓ : ℝ) / ((r : ℝ) - 1))) ∧
        ((r - 1) ∣ ℓ → ℓ ∣ (r - 1) * n →
          ((numCliques r H : ℝ) =
              Vol (((r : ℝ) - 1) * (n : ℝ) / (ℓ : ℝ)) (r - 1) ^ ((ℓ : ℝ) / ((r : ℝ) - 1)) ↔
            ∃ f : Fin n → Fin (ℓ / (r - 1)),
              (∀ i, (univ.filter (fun v => f v = i)).card = (r - 1) * n / ℓ) ∧
              H = partiteGraph r f))

end Conjeturas.Arxiv26060221002.B
