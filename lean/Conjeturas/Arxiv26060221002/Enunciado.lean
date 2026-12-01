import Mathlib

namespace Conjeturas.Arxiv26060221002

open Finset

/-- An `r`-graph on the vertex set `Fin n`: a family of `r`-subsets. -/
def EsRGrafo (n r : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ H, e.card = r

/-- `S` is a clique of the `r`-graph `H`: every `r`-subset of `S` is an edge.
(If `|S| < r` this is vacuous, so every set of size `< r`, including `∅`, is a clique.) -/
def EsClique {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∀ T ⊆ S, T.card = r → T ∈ H

/-- `k(H)`: the total number of cliques of `H` (including `∅`). -/
noncomputable def numCliques {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => EsClique r H S)).card

/-- `H` contains no clique of size `ℓ + 1`. -/
def SinCliqueDeTam {n : ℕ} (r ℓ : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  ∀ S : Finset (Fin n), S.card = ℓ + 1 → ¬ EsClique r H S

/-- `V(x,t) = ∑_{j=0}^{t} binom(x, j)` with the polynomial binomial
`binom(x,j) = x(x-1)⋯(x-j+1)/j!`. -/
noncomputable def Vol (x : ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (t + 1), (descPochhammer ℝ j).eval x / (j.factorial : ℝ)

/-- The conjectured upper bound `V((r-1)n/ℓ, r-1)^{ℓ/(r-1)}` (real arithmetic, real power). -/
noncomputable def Cota (n r ℓ : ℕ) : ℝ :=
  (Vol (((r : ℝ) - 1) * (n : ℝ) / (ℓ : ℝ)) (r - 1)) ^ ((ℓ : ℝ) / ((r : ℝ) - 1))

/-- The extremal construction: given a map `f : Fin n → Fin m` (the partition into parts
`f⁻¹(i)`), the edges are all `r`-sets meeting every part in at most `r-1` vertices. -/
noncomputable def Construccion {n m : ℕ} (r : ℕ) (f : Fin n → Fin m) :
    Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin n)).powerset.filter
    (fun e => e.card = r ∧ ∀ i : Fin m, (e.filter (fun v => f v = i)).card ≤ r - 1)

/-- **Conjecture (Frankl–Gryaznov–Talebanfard, FGT22).**

"Suppose that `𝓗` is an `n`-vertex `r`-graph containing no clique of size `ℓ+1`.
Then the total number of cliques in `𝓗` is bounded by
`k(𝓗) ≤ V((r-1)n/ℓ, r-1)^{ℓ/(r-1)}`.
Furthermore, when `r-1 ∣ ℓ` and `ℓ ∣ (r-1)n`, the unique extremal case is the `n`-vertex
`ℓ/(r-1)`-partite `r`-graph whose edge set consists of all `r`-sets that intersect each part
in at most `r-1` vertices."

Formalization:
* integers `r ≥ 2`, `ℓ ≥ 1`, `n ≥ 1`; vertex set `Fin n`; an `r`-graph is a
  `Finset (Finset (Fin n))` all of whose members have cardinality `r`;
* a clique is a set all of whose `r`-subsets are edges (vacuous for sets of size `< r`);
  `k(𝓗)` counts all cliques including `∅`;
* `V(x,t) = ∑_{j ≤ t} x(x-1)⋯(x-j+1)/j!` (via `descPochhammer`), all in `ℝ`;
  the exponent `ℓ/(r-1)` is a real exponent (`Real.rpow`);
* domain restriction `n ≥ ℓ` (i.e. `(r-1)n/ℓ ≥ r-1`), since FGT22 uses `binom(x,k)` only for
  `x ≥ k`; without it the inequality fails, e.g. `r=3, ℓ=4, n=1`;
* "unique extremal case": an `r`-graph is a maximizer of `k` among `n`-vertex `r`-graphs
  without a clique of size `ℓ+1` if and only if it is (up to relabelling the vertices) the
  construction, i.e. it equals `Construccion r f` for some map `f : Fin n → Fin (ℓ/(r-1))`
  all of whose fibres have size `(r-1)n/ℓ` (these divisions are exact by hypothesis). -/
def Conjetura : Prop :=
  ∀ (r ℓ n : ℕ), 2 ≤ r → 1 ≤ ℓ → 1 ≤ n → ℓ ≤ n →
    (∀ H : Finset (Finset (Fin n)), EsRGrafo n r H → SinCliqueDeTam r ℓ H →
        (numCliques r H : ℝ) ≤ Cota n r ℓ) ∧
    ((r - 1) ∣ ℓ → ℓ ∣ (r - 1) * n →
      ∀ H : Finset (Finset (Fin n)), EsRGrafo n r H →
        ((SinCliqueDeTam r ℓ H ∧
            ∀ H' : Finset (Finset (Fin n)), EsRGrafo n r H' → SinCliqueDeTam r ℓ H' →
              numCliques r H' ≤ numCliques r H) ↔
          ∃ f : Fin n → Fin (ℓ / (r - 1)),
            (∀ i, (Finset.univ.filter (fun v => f v = i)).card = (r - 1) * n / ℓ) ∧
            H = Construccion r f))

end Conjeturas.Arxiv26060221002
