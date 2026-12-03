import Mathlib

/-!
# arXiv:2612.02839, Conjecture 3.3 (vertex-weighted burning)

Source: A. Abdoli Masinan, A. Ataiy, H. Mehrabiun, M. R. Rahmani,
"Vertex-Weighted Graph Burning: Bounds and Algorithms", arXiv:2612.02839 (1 Dec 2026),
Section 3 (`\label{conj:1}`). The process is Definition 2.1 (`\label{def:weighted-burning}`).

The arXiv text is under the arXiv non-exclusive license, so the definition below is a close
paraphrase with pointers to the paper, and only the conjecture itself is quoted.

## The burning process (Definition 2.1, paraphrased)

* The graph is finite, simple and nonempty, with weights `w : V → ℤ_{>0}`.
* All vertices start inactive. The process runs in rounds `1, 2, …`.
* In each round at most one vertex that is inactive at the start of the round may be chosen as a
  source; it is activated at once.
* A vertex that is activated for the first time (as a source or by fire from a neighbour) gets
  remaining resistance `w(v)`. The resistance is not decreased in the activation round, and it
  drops by one in each later round until it is zero. In the round where it reaches zero the vertex
  is burned and sends fire to all its neighbours, which activates the inactive ones. So a vertex
  first activated in round `t` transmits in round `t + w(v)`.
* Source choice and transmission in one round happen at the same time. An active vertex stays
  active, later fire does not change its resistance, and a burned vertex keeps resistance `0`.
* A legal burning schedule names the source of each round (or none). The process is complete
  when every vertex is active (burned is not required). `b_w(G)` is the least completion round
  over all legal schedules.

## Modelling choices

* Graphs: `G : SimpleGraph V` on a finite type `V : Type` (`[Fintype V]`). "Connected" is
  Mathlib's `G.Connected`, which also gives `Nonempty V` (the paper's nonempty graph).
  The order is `n = Fintype.card V`.
* Weights: `w : V → ℕ` with `1 ≤ w v` for all `v` (the paper's `w : V → ℤ_{>0}`).
  `w_max = Finset.univ.sup w`, which is the maximum weight because `V` is nonempty.
* State: at the end of each round, every vertex has `none` (inactive) or `some k` (active with
  remaining resistance `k`; `k = 0` means burned). `state G w σ 0` is all `none`.
* One round (`step`): an active vertex with resistance `k` goes to `k - 1` (truncated, so a
  burned vertex stays at `0`). A vertex whose resistance was `1` at the start of the round is
  exactly a vertex that reaches zero in this round, so it transmits in this round. An inactive
  vertex becomes active with resistance `w v` if it is the source of the round or if a
  neighbour transmits in this round (this is the "concurrent" rule). Because `w ≥ 1`, a vertex
  activated in a round never transmits in that same round, so this matches "a vertex first
  activated in round `t` transmits in round `t + w(v)`".
* Schedule: `σ : ℕ → Option V`, where `σ t` is the source of round `t` for `t ≥ 1` (`none` = no
  source). The value `σ 0` is never used. Legality (`IsLegal`): the source of round `t + 1` is
  inactive at the end of round `t`, which is the start of round `t + 1`. At most one source per
  round is built into the type `Option V`.
* `CompletesBy G w t`: some legal schedule has every vertex active at the end of round `t`.
  Since active vertices stay active, this is "the completion round is at most `t`".
  `bw G w = sInf {t | CompletesBy G w t}` is the least completion round. The set is nonempty for
  every nonempty finite graph (the paper notes `b_w(G) ≤ n`), so `sInf` is a true minimum.
  (If the set were empty, `sInf` would be `0` and the inequality would hold trivially, so this
  choice can only make the statement easier to prove, never easier to refute.)
* Bound: `⌈√(n·w_max)⌉` in exact integer form is the least natural number `B` with
  `n·w_max ≤ B·B`, written with `Nat.find`.
-/

namespace Conjeturas.Arxiv26120283901

open Classical in
/-- One round of the vertex-weighted burning process, applied to the state `s` at the end of the
previous round, with `src` the source chosen in this round (if any).

`s v = none` means `v` is inactive and `s v = some k` means `v` is active with remaining
resistance `k` (`k = 0`: burned). A vertex with resistance `1` at the start of the round reaches
`0` in this round and transmits fire to all its neighbours in this round. -/
noncomputable def step {V : Type} (G : SimpleGraph V) (w : V → ℕ) (src : Option V)
    (s : V → Option ℕ) : V → Option ℕ := fun v =>
  match s v with
  | some k => some (k - 1)
  | none => if src = some v ∨ ∃ u, G.Adj u v ∧ s u = some 1 then some (w v) else none

/-- The state at the end of round `t` under the schedule `σ` (`σ t` is the source of round `t`,
for `t ≥ 1`). Before round `1` every vertex is inactive. -/
noncomputable def state {V : Type} (G : SimpleGraph V) (w : V → ℕ) (σ : ℕ → Option V) :
    ℕ → V → Option ℕ
  | 0 => fun _ => none
  | t + 1 => step G w (σ (t + 1)) (state G w σ t)

/-- A schedule is legal when the source of each round `t + 1` is inactive at the start of that
round, that is, at the end of round `t`. -/
def IsLegal {V : Type} (G : SimpleGraph V) (w : V → ℕ) (σ : ℕ → Option V) : Prop :=
  ∀ t v, σ (t + 1) = some v → state G w σ t v = none

/-- Some legal schedule has every vertex active at the end of round `t`. -/
def CompletesBy {V : Type} (G : SimpleGraph V) (w : V → ℕ) (t : ℕ) : Prop :=
  ∃ σ : ℕ → Option V, IsLegal G w σ ∧ ∀ v, (state G w σ t v).isSome

/-- The vertex-weighted burning number `b_w(G)`: the least completion round over all legal
schedules. -/
noncomputable def bw {V : Type} (G : SimpleGraph V) (w : V → ℕ) : ℕ :=
  sInf {t | CompletesBy G w t}

/-- **Conjecture 3.3 of arXiv:2612.02839.** Quoted from the paper (Section 3):
"Let $G$ be a connected vertex-weighted graph of order $n$. Then
$b_w(G)\leq\lceil\sqrt{nw_{\max}}\rceil$."

Formal version: for every finite connected simple graph `G` on `V`, every weight function
`w : V → ℕ` with all weights at least `1`, `bw G w ≤ B`, where `B` is the least natural number
with `n * w_max ≤ B * B`, `n = Fintype.card V` and `w_max = Finset.univ.sup w`. For natural
numbers, `B ≥ ⌈√m⌉ ↔ m ≤ B * B`, so this `B` is exactly `⌈√(n·w_max)⌉`. See the module
docstring for the model of the burning process (Definition 2.1). -/
def statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (w : V → ℕ),
    G.Connected → (∀ v, 1 ≤ w v) →
      bw G w ≤ Nat.find (⟨Fintype.card V * Finset.univ.sup w, Nat.le_mul_self _⟩ :
        ∃ B : ℕ, Fintype.card V * Finset.univ.sup w ≤ B * B)

/-- The conjecture under the name used in this repository. -/
def Conjetura : Prop := statement

end Conjeturas.Arxiv26120283901
