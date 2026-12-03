import Mathlib

namespace Conjeturas.Arxiv26120283901.B

section Process

variable {V : Type*}

open Classical in
/-- One round of the vertex-weighted burning process (Definition 2.1 of arXiv:2612.02839).

A state `s : V → Option ℕ` gives `none` for an inactive vertex and `some r` for an active vertex
whose remaining resistance is `r` (`some 0` is a burned vertex). `src` is the source selected in
this round, if any. Everything on the right is read off the state `s` at the start of the round,
so source selection and transmission happen at the same time. -/
noncomputable def step (G : SimpleGraph V) (w : V → ℕ) (src : Option V) (s : V → Option ℕ) :
    V → Option ℕ := fun v =>
  match s v with
  | some r => some (r - 1)
  | none => if src = some v ∨ ∃ u, G.Adj u v ∧ s u = some 1 then some (w v) else none

/-- `state G w σ t` is the state at the end of round `t`, which is also the state at the start
of round `t + 1`. Here `σ t` is the source selected in round `t` (rounds are `1, 2, …`, so
`σ 0` is never used). Before round `1` every vertex is inactive. -/
noncomputable def state (G : SimpleGraph V) (w : V → ℕ) (σ : ℕ → Option V) :
    ℕ → V → Option ℕ
  | 0 => fun _ => none
  | t + 1 => step G w (σ (t + 1)) (state G w σ t)

/-- A schedule is legal when every selected source is inactive at the start of its round. -/
def IsLegal (G : SimpleGraph V) (w : V → ℕ) (σ : ℕ → Option V) : Prop :=
  ∀ t v, σ (t + 1) = some v → state G w σ t v = none

/-- Every vertex has been activated by the end of round `t`. -/
def AllActive (G : SimpleGraph V) (w : V → ℕ) (σ : ℕ → Option V) (t : ℕ) : Prop :=
  ∀ v, state G w σ t v ≠ none

/-- The vertex-weighted burning number `b_w(G)`: the least round `t` such that some legal
schedule has activated every vertex by the end of round `t`. It takes values in `ℕ∞`, so it would
be `⊤` if no legal schedule ever activated every vertex (this does not happen for finite graphs,
see `burningNumber_le_card`). -/
noncomputable def burningNumber (G : SimpleGraph V) (w : V → ℕ) : ℕ∞ :=
  sInf {x : ℕ∞ | ∃ (σ : ℕ → Option V) (t : ℕ), IsLegal G w σ ∧ AllActive G w σ t ∧ x = t}

end Process

/-- `ceilSqrt m` is the least natural number `k` with `m ≤ k ^ 2`, that is `⌈√m⌉`
(see `ceilSqrt_eq_ceil_sqrt`). -/
def ceilSqrt (m : ℕ) : ℕ := Nat.find (⟨m, Nat.le_self_pow (by norm_num) m⟩ : ∃ k : ℕ, m ≤ k ^ 2)

/-- **Conjecture 3.3 of arXiv:2612.02839** (A. Abdoli Masinan, A. Ataiy, H. Mehrabiun,
M. R. Rahmani, "Vertex-Weighted Graph Burning: Bounds and Algorithms", label `conj:1`).
Original text: "Let $G$ be a connected vertex-weighted graph of order $n$. Then
$b_w(G)\leq\left\lceil\sqrt{nw_{\max}}\right\rceil$."

Modelling choices, each checked against Section 2 of the paper.

* Graphs. The paper says "All graphs considered throughout the paper are simple, undirected and
  finite". A graph is `G : SimpleGraph V` on a type `V : Type` with `[Fintype V]`, and its order
  `n` is `Fintype.card V`. "Connected" is Mathlib's `G.Connected`, which includes that `V` is
  nonempty (Definition 2.1 is stated for "a nonempty graph").
* Weights. The paper says "Vertex weights are given by a function $w\colon V\to\mathbb{Z}_{>0}$"
  and "$w_{\max}=\max_{v\in V}w(v)$". We take `w : V → ℕ` with `∀ v, 0 < w v`, and
  `w_max = Finset.univ.sup w`, which is the maximum because `V` is nonempty.
* The process. We model Definition 2.1 itself, round by round, and not the cover
  characterization of Lemma 2.5 (`lem:weighted-cover-normalization`). The state at the end of
  round `t` is `state G w σ t : V → Option ℕ`: `none` means inactive, `some r` means active with
  remaining resistance `r`, and `some 0` means burned. The rules, with the paper's words:
  - "Initially, all vertices are inactive, and the process proceeds in rounds $1,2,\ldots$":
    `state G w σ 0` is `none` everywhere and round `t + 1` turns `state t` into `state (t + 1)`.
  - "When a vertex $v$ is first activated, either as a source or by transmission from a
    neighbor, it is assigned remaining resistance $w(v)$": a vertex that is `none` at the start
    of the round and is activated becomes `some (w v)`.
  - "This resistance decreases by one in each subsequent round until it reaches zero. In that
    round, $v$ becomes burned and transmits fire to all its neighbors, activating any that are
    still inactive.": an active vertex goes from `some r` to `some (r - 1)`, and a vertex
    transmits in a round exactly when its resistance is `1` at the start of that round (it
    reaches `0` in that round). This gives the paper's own check "a vertex first activated in
    round $t$ transmits in round $t+w(v)$; its resistance is not decreased in its activation
    round", and the lemma `figure_one_states` reproduces the example of Figure 1 of the paper.
  - "Once activated, a vertex remains active, and subsequent arrivals of fire do not change its
    remaining resistance. A burned vertex remains burned, with zero resistance.": an active
    vertex only follows `r ↦ r - 1` (truncated subtraction keeps `0` at `0`).
  - "In each round, at most one vertex that is inactive at the start of the round may be
    selected as a source and activated immediately." and "Source selection and transmission in a
    round occur concurrently.": a schedule is `σ : ℕ → Option V`, where `σ t = none` means no
    source in round `t`. It is legal (`IsLegal`) when `σ (t + 1) = some v` forces `v` to be
    inactive in `state t`, the state at the start of round `t + 1`. In `step`, the source test
    and the transmission test both read the state at the start of the round. A source that also
    receives fire in the same round is simply activated in that round.
* The burning number. The paper says "The process is complete when all vertices have been
  activated. The vertex-weighted burning number $b_w(G)$ is the minimum completion round over
  all legal burning schedules. Completion does not require every vertex to be burned."
  `burningNumber G w` is the infimum in `ℕ∞` of the rounds `t` such that some legal schedule has
  every vertex `≠ none` (active or burned) at the end of round `t`. Activity is monotone in `t`
  (`allActive_mono`), so for each schedule the least such `t` is its completion round, and the
  infimum over pairs `(σ, t)` is the minimum completion round over schedules. A schedule is an
  infinite sequence that must be legal in every round. This loses nothing, because choosing no
  source is always legal, so a schedule can be continued with `none` after completion. The value
  `⊤` for an empty set makes the statement false, not vacuous, if no schedule completes; in
  `SanityB.lean`, `burningNumber_le_card` shows `b_w(G) ≤ n` as in the paper.
* The bound. `⌈√(n w_max)⌉` is written in exact integer form as `ceilSqrt (n * w_max)`, the least
  `k : ℕ` with `n * w_max ≤ k ^ 2`. The lemma `ceilSqrt_eq_ceil_sqrt` proves that it equals
  `⌈Real.sqrt (n * w_max)⌉₊`. The inequality is taken in `ℕ∞`. -/
def statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ w : V → ℕ, (∀ v, 0 < w v) →
      burningNumber G w ≤ (ceilSqrt (Fintype.card V * Finset.univ.sup w) : ℕ∞)

/-- The second formalization under the name used in this repository. -/
def Conjetura : Prop := statement

end Conjeturas.Arxiv26120283901.B
