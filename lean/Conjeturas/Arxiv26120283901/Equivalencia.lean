import Conjeturas.Arxiv26120283901.Enunciado
import Conjeturas.Arxiv26120283901.EnunciadoB
import Conjeturas.Arxiv26120283901.ComprobacionesB

/-!
# The two formalizations of Conjecture 3.3 of arXiv:2612.02839 agree

Correspondence between `Statement.lean` (A) and `StatementB.lean` (B):

* Process. Both use the state `V → Option ℕ` (`none` = inactive, `some r` = remaining resistance
  `r`) and a schedule `σ : ℕ → Option V`. In both, `state 0` is the initial state (all inactive),
  `σ (t + 1)` is the source of round `t + 1`, one round maps `some r` to `some (r - 1)`, and an
  inactive vertex is activated with resistance `w v` when it is the source of the round or a
  neighbour has resistance `1` at the start of the round. So the round numbering, the decrement
  and the transmission test are the same, and the states agree for every schedule and every
  round (`state_eq`). Legality agrees (`isLegal_iff`).
* Completion. A asks `(state t v).isSome`, B asks `state t v ≠ none` (`completesBy_iff`).
* Burning number. A takes `sInf` in `ℕ` (which would be `0` on the empty set), B takes `sInf` in
  `ℕ∞` (which would be `⊤`). The set is nonempty for every finite graph (B's lemma
  `burningNumber_le_card`, the paper's `b_w(G) ≤ n`), so `B.burningNumber G w = bw G w`
  (`burningNumber_eq`).
* Bound. A uses the least `B` with `n * w_max ≤ B * B`, B uses `ceilSqrt (n * w_max)`, the least
  `k` with `n * w_max ≤ k ^ 2`; they are equal (`find_eq_ceilSqrt`).
* Quantifiers. Both range over `V : Type` with `[Fintype V]`, `G : SimpleGraph V` with
  `G.Connected`, and `w : V → ℕ`; A asks `1 ≤ w v`, B asks `0 < w v` (the same for `ℕ`), and the
  hypotheses come in a different order.
-/

namespace Conjeturas.Arxiv26120283901

section Process

variable {V : Type} (G : SimpleGraph V) (w : V → ℕ)

/-- One round is the same map in both formalizations. -/
theorem step_eq (src : Option V) (s : V → Option ℕ) : step G w src s = B.step G w src s := by
  funext v
  unfold step B.step
  cases s v <;> rfl

/-- Simulation: for every schedule, the two states agree at the end of every round. -/
theorem state_eq (σ : ℕ → Option V) : ∀ t, state G w σ t = B.state G w σ t
  | 0 => rfl
  | t + 1 => by
    show step G w (σ (t + 1)) (state G w σ t) = B.step G w (σ (t + 1)) (B.state G w σ t)
    rw [state_eq σ t, step_eq]

theorem isLegal_iff (σ : ℕ → Option V) : IsLegal G w σ ↔ B.IsLegal G w σ := by
  simp only [IsLegal, B.IsLegal, state_eq]

theorem completesBy_iff (t : ℕ) :
    CompletesBy G w t ↔ ∃ σ, B.IsLegal G w σ ∧ B.AllActive G w σ t := by
  simp only [CompletesBy, B.AllActive, isLegal_iff, state_eq, Option.isSome_iff_ne_none]

/-- The burning numbers agree. B's value is finite because some legal schedule completes within
`n` rounds (`B.burningNumber_le_card`). -/
theorem burningNumber_eq [Fintype V] : B.burningNumber G w = (bw G w : ℕ∞) := by
  have hne : {t | CompletesBy G w t}.Nonempty := by
    obtain ⟨x, ⟨σ, t, hσ, ht, rfl⟩, -⟩ := sInf_lt_iff.mp
      ((B.burningNumber_le_card (G := G) (w := w)).trans_lt (ENat.natCast_lt_top _))
    exact ⟨t, (completesBy_iff G w t).mpr ⟨σ, hσ, ht⟩⟩
  apply le_antisymm
  · obtain ⟨σ, hσ, ht⟩ := (completesBy_iff G w _).mp (Nat.sInf_mem hne)
    exact B.burningNumber_le hσ ht
  · apply B.le_burningNumber
    intro σ t hσ ht
    exact Nat.sInf_le ((completesBy_iff G w t).mpr ⟨σ, hσ, ht⟩)

end Process

/-- The two integer forms of `⌈√m⌉` agree. -/
theorem find_eq_ceilSqrt (m : ℕ) (h : ∃ k : ℕ, m ≤ k * k) : Nat.find h = B.ceilSqrt m := by
  apply le_antisymm
  · apply Nat.find_min'
    rw [← sq]
    exact B.ceilSqrt_le_iff.mp le_rfl
  · rw [B.ceilSqrt_le_iff, sq]
    exact Nat.find_spec h

/-- The two formalizations of Conjecture 3.3 of arXiv:2612.02839 say the same thing. -/
theorem equivalence : statement ↔ B.statement := by
  constructor
  · intro h V _ G hG w hw
    rw [burningNumber_eq, ← find_eq_ceilSqrt _ ⟨_, Nat.le_mul_self _⟩, ENat.natCast_le_natCast]
    exact h V G w hG hw
  · intro h V _ G w hG hw
    have := h V G hG w hw
    rwa [burningNumber_eq, ← find_eq_ceilSqrt _ ⟨_, Nat.le_mul_self _⟩,
      ENat.natCast_le_natCast] at this

/-- `equivalence` under the name used in this repository. -/
theorem equivalencia : Conjetura ↔ B.Conjetura := equivalence

end Conjeturas.Arxiv26120283901
