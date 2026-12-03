import Conjeturas.Arxiv26120283901.EnunciadoB

/-! Sanity checks for the second formalization (`StatementB.lean`): basic properties of the process,
small exact values, and the states of Figure 1 of arXiv:2612.02839. They live in their own file because
`StatementB.lean` may only hold definitions. -/

namespace Conjeturas.Arxiv26120283901.B

section Sanity

variable {V : Type*} {G : SimpleGraph V} {w : V → ℕ} {σ : ℕ → Option V}

theorem ceilSqrt_le_iff {m k : ℕ} : ceilSqrt m ≤ k ↔ m ≤ k ^ 2 := by
  unfold ceilSqrt
  rw [Nat.find_le_iff]
  constructor
  · rintro ⟨j, hj, hm⟩
    exact hm.trans (Nat.pow_le_pow_left hj 2)
  · intro h
    exact ⟨k, le_rfl, h⟩

/-- The integer form of the bound is the ceiling of the real square root. -/
theorem ceilSqrt_eq_ceil_sqrt (m : ℕ) : ceilSqrt m = ⌈Real.sqrt m⌉₊ := by
  apply eq_of_forall_ge_iff
  intro k
  rw [ceilSqrt_le_iff, Nat.ceil_le, Real.sqrt_le_left (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

theorem state_zero (v : V) : state G w σ 0 v = none := rfl

theorem state_succ_of_some {t : ℕ} {v : V} {r : ℕ} (h : state G w σ t v = some r) :
    state G w σ (t + 1) v = some (r - 1) := by
  simp [state, step, h]

open Classical in
theorem state_succ_of_none {t : ℕ} {v : V} (h : state G w σ t v = none) :
    state G w σ (t + 1) v =
      if σ (t + 1) = some v ∨ ∃ u, G.Adj u v ∧ state G w σ t u = some 1 then some (w v)
      else none := by
  simp only [state, step, h]

theorem state_succ_ne_none {t : ℕ} {v : V} (h : state G w σ t v ≠ none) :
    state G w σ (t + 1) v ≠ none := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp h
  simp [state_succ_of_some hr]

theorem state_ne_none_mono {s t : ℕ} {v : V} (h : state G w σ s v ≠ none) (hst : s ≤ t) :
    state G w σ t v ≠ none := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact state_succ_ne_none ih

theorem allActive_mono {s t : ℕ} (h : AllActive G w σ s) (hst : s ≤ t) : AllActive G w σ t :=
  fun v => state_ne_none_mono (h v) hst

/-- A selected source is active at the end of its round. -/
theorem state_succ_ne_none_of_src {t : ℕ} {v : V} (h : σ (t + 1) = some v) :
    state G w σ (t + 1) v ≠ none := by
  rcases hv : state G w σ t v with _ | r
  · rw [state_succ_of_none hv]
    split_ifs with hc
    · simp
    · exact absurd (Or.inl h) hc
  · exact state_succ_ne_none (by simp [hv])

/-- A vertex with resistance `1` at the start of a round activates its neighbours. -/
theorem state_succ_ne_none_of_adj {t : ℕ} {u v : V} (hu : state G w σ t u = some 1)
    (huv : G.Adj u v) : state G w σ (t + 1) v ≠ none := by
  rcases hv : state G w σ t v with _ | r
  · rw [state_succ_of_none hv]
    split_ifs with hc
    · simp
    · exact absurd (Or.inr ⟨u, huv, hu⟩) hc
  · exact state_succ_ne_none (by simp [hv])

open Classical in
theorem state_one (v : V) :
    state G w σ 1 v = if σ 1 = some v then some (w v) else none := by
  rw [state_succ_of_none (state_zero v)]
  simp [state_zero]

theorem burningNumber_le {σ : ℕ → Option V} {t : ℕ} (hσ : IsLegal G w σ)
    (ht : AllActive G w σ t) : burningNumber G w ≤ t :=
  sInf_le ⟨σ, t, hσ, ht, rfl⟩

theorem le_burningNumber {b : ℕ}
    (h : ∀ (σ : ℕ → Option V) (t : ℕ), IsLegal G w σ → AllActive G w σ t → b ≤ t) :
    (b : ℕ∞) ≤ burningNumber G w := by
  apply le_sInf
  rintro x ⟨σ, t, hσ, ht, rfl⟩
  exact_mod_cast h σ t hσ ht

open Classical in
/-- Turn any sequence of choices into a legal schedule, by dropping the choices of vertices that
are already active. -/
noncomputable def legalize (G : SimpleGraph V) (w : V → ℕ) (τ : ℕ → Option V) : ℕ → Option V
  | 0 => none
  | t + 1 => if ∃ v, τ (t + 1) = some v ∧ state G w τ t v = none then τ (t + 1) else none

theorem state_legalize (τ : ℕ → Option V) (t : ℕ) :
    state G w (legalize G w τ) t = state G w τ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext v
    simp only [state] at ih ⊢
    rw [ih]
    simp only [step]
    rcases hv : state G w τ t v with _ | r
    · have key : legalize G w τ (t + 1) = some v ↔ τ (t + 1) = some v := by
        simp only [legalize]
        split_ifs with hc
        · rfl
        · constructor
          · intro h; cases h
          · intro h; exact absurd ⟨v, h, hv⟩ hc
      split_ifs <;> first
        | rfl
        | (exfalso
           rename_i ha hb
           first
             | exact hb (ha.imp_left key.mp)
             | exact ha (hb.imp_left key.mpr))
    · rfl

theorem isLegal_legalize (τ : ℕ → Option V) : IsLegal G w (legalize G w τ) := by
  intro t v h
  rw [state_legalize]
  simp only [legalize] at h
  split_ifs at h with hc
  obtain ⟨v', hv', hn⟩ := hc
  rw [hv'] at h
  cases h
  exact hn

/-- The paper's remark `b_w(G) ≤ n`: on a finite graph some legal schedule activates every
vertex. In particular `burningNumber` is never `⊤` for finite graphs. -/
theorem burningNumber_le_card [Fintype V] : burningNumber G w ≤ Fintype.card V := by
  set n := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let τ : ℕ → Option V := fun t => if h : t - 1 < n then some (e ⟨t - 1, h⟩) else none
  apply burningNumber_le (σ := legalize G w τ) (isLegal_legalize τ)
  intro v
  rw [state_legalize]
  set i := e.symm v with hi
  have hτ : τ (i.val + 1) = some v := by
    simp only [τ, Nat.add_sub_cancel, i.isLt, dite_true]
    simp [hi]
  exact state_ne_none_mono (state_succ_ne_none_of_src hτ) i.isLt

/-- The paper's remark `1 ≤ b_w(G)` for a nonempty graph. -/
theorem one_le_burningNumber [Nonempty V] : 1 ≤ burningNumber G w := by
  have := le_burningNumber (G := G) (w := w) (b := 1) (by
    intro σ t _ ht
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      exact absurd (state_zero (Classical.arbitrary V)) (ht _)
    · exact h)
  simpa using this

/-- With two distinct vertices, one round is not enough (one source per round). -/
theorem two_le_burningNumber {a b : V} (hab : a ≠ b) : 2 ≤ burningNumber G w := by
  have := le_burningNumber (G := G) (w := w) (b := 2) (by
    intro σ t _ ht
    by_contra hlt
    have ht1 : AllActive G w σ 1 := allActive_mono ht (by omega)
    have ha := ht1 a
    have hb := ht1 b
    rw [state_one] at ha hb
    split_ifs at ha hb with h1 h2
    · rw [h1] at h2
      exact hab (Option.some.inj h2)
    · exact hb rfl
    · exact ha rfl
    · exact ha rfl)
  simpa using this

/-- A single vertex (of any weight) has burning number `1`. -/
theorem burningNumber_single (w : Fin 1 → ℕ) :
    burningNumber (⊥ : SimpleGraph (Fin 1)) w = 1 := by
  apply le_antisymm
  · simpa using (burningNumber_le_card (G := (⊥ : SimpleGraph (Fin 1))) (w := w))
  · exact one_le_burningNumber

/-- The path on two vertices with unit weights has burning number `2` (classical burning). -/
theorem burningNumber_path_two : burningNumber (SimpleGraph.pathGraph 2) (fun _ => 1) = 2 := by
  apply le_antisymm
  · let σ : ℕ → Option (Fin 2) := fun t => if t = 1 then some 0 else none
    have hσ : IsLegal (SimpleGraph.pathGraph 2) (fun _ => 1) σ := by
      intro t v h
      have : t = 0 := by
        by_contra ht
        simp [σ, ht] at h
      subst this
      rfl
    have h10 : state (SimpleGraph.pathGraph 2) (fun _ => 1) σ 1 0 = some 1 := by
      simp [state_one, σ]
    have := burningNumber_le (σ := σ) hσ (t := 2) (by
      intro v
      fin_cases v
      · exact state_succ_ne_none (by simp [h10])
      · exact state_succ_ne_none_of_adj h10 (by simp [SimpleGraph.pathGraph_adj]))
    simpa using this
  · exact two_le_burningNumber (a := (0 : Fin 2)) (b := 1) (by decide)

/-- The path on three vertices with unit weights has burning number `2`. -/
theorem burningNumber_path_three_one :
    burningNumber (SimpleGraph.pathGraph 3) (fun _ => 1) = 2 := by
  apply le_antisymm
  · let σ : ℕ → Option (Fin 3) := fun t => if t = 1 then some 1 else none
    have hσ : IsLegal (SimpleGraph.pathGraph 3) (fun _ => 1) σ := by
      intro t v h
      have : t = 0 := by
        by_contra ht
        simp [σ, ht] at h
      subst this
      rfl
    have h11 : state (SimpleGraph.pathGraph 3) (fun _ => 1) σ 1 1 = some 1 := by
      simp [state_one, σ]
    have := burningNumber_le (σ := σ) hσ (t := 2) (by
      intro v
      fin_cases v
      · exact state_succ_ne_none_of_adj h11 (by simp [SimpleGraph.pathGraph_adj])
      · exact state_succ_ne_none (by simp [h11])
      · exact state_succ_ne_none_of_adj h11 (by simp [SimpleGraph.pathGraph_adj]))
    simpa using this
  · exact two_le_burningNumber (a := (0 : Fin 3)) (b := 1) (by decide)

/-- When every weight is at least `2`, nothing transmits in rounds `1` and `2`, so only the two
selected sources can be active at the end of round `2`. -/
theorem src_of_state_two (hw : ∀ v, 2 ≤ w v) {v : V} (h : state G w σ 2 v ≠ none) :
    σ 1 = some v ∨ σ 2 = some v := by
  have h1 : ∀ u, state G w σ 1 u ≠ some 1 := by
    intro u
    rw [state_one]
    split_ifs
    · have := hw u
      simp only [ne_eq, Option.some.injEq]
      omega
    · simp
  rcases hv : state G w σ 1 v with _ | r
  · rw [state_succ_of_none hv] at h
    split_ifs at h with hc
    · rcases hc with hc | ⟨u, _, hu⟩
      · exact Or.inr hc
      · exact absurd hu (h1 u)
    · exact absurd rfl h
  · left
    rw [state_one] at hv
    split_ifs at hv with hc
    exact hc

/-- The path on three vertices with all weights `2` has burning number `3`, while it is `2` with
unit weights: the delays matter. Here `n * w_max = 6` and `⌈√6⌉ = 3`, so the conjectured bound
is attained. -/
theorem burningNumber_path_three_two :
    burningNumber (SimpleGraph.pathGraph 3) (fun _ => 2) = 3 := by
  apply le_antisymm
  · let σ : ℕ → Option (Fin 3) := fun t => if t = 1 then some 1 else if t = 2 then some 0 else none
    have h10 : state (SimpleGraph.pathGraph 3) (fun _ => 2) σ 1 0 = none := by
      simp [state_one, σ]
    have h11 : state (SimpleGraph.pathGraph 3) (fun _ => 2) σ 1 1 = some 2 := by
      simp [state_one, σ]
    have h21 : state (SimpleGraph.pathGraph 3) (fun _ => 2) σ 2 1 = some 1 :=
      state_succ_of_some h11
    have hσ : IsLegal (SimpleGraph.pathGraph 3) (fun _ => 2) σ := by
      intro t v h
      rcases t with _ | _ | t
      · rfl
      · simp only [σ] at h
        simp only [zero_add, Nat.reduceAdd, OfNat.ofNat_ne_one, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact h10
      · simp [σ] at h
    have := burningNumber_le (σ := σ) hσ (t := 3) (by
      intro v
      fin_cases v
      · exact state_succ_ne_none (state_succ_ne_none_of_src (by simp [σ]))
      · exact state_succ_ne_none (by simp [h21])
      · exact state_succ_ne_none_of_adj h21 (by simp [SimpleGraph.pathGraph_adj]))
    simpa using this
  · have := le_burningNumber (G := SimpleGraph.pathGraph 3) (w := fun _ => 2) (b := 3) (by
      intro σ t _ ht
      by_contra hlt
      have ht2 : AllActive _ _ σ 2 := allActive_mono ht (by omega)
      have hw : ∀ v : Fin 3, 2 ≤ (fun _ => 2 : Fin 3 → ℕ) v := fun _ => le_rfl
      have h0 := src_of_state_two hw (ht2 0)
      have h1 := src_of_state_two hw (ht2 1)
      have h2 := src_of_state_two hw (ht2 2)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        simp_all)
    simpa using this

theorem ceilSqrt_six : ceilSqrt (3 * 2) = 3 := by
  apply le_antisymm
  · exact ceilSqrt_le_iff.mpr (by norm_num)
  · by_contra h
    have := ceilSqrt_le_iff.mp (show ceilSqrt (3 * 2) ≤ 2 by omega)
    norm_num at this

/-- Figure 1 of the paper: the path `v₁ ⋯ v₇` (here `0, …, 6`) with `w(v₄) = 1` and all other
weights `2`, with sources `v₃, v₇, v₁` in rounds `1, 2, 3` and no source in round `4`. The
states at the end of rounds `1` to `4` are the ones drawn in the figure (`none` is inactive and
`some r` is remaining resistance `r`). In particular the process is complete after round `4`
although `v₁, v₂, v₅, v₆` have not burned yet. -/
theorem figure_one_states :
    let G := SimpleGraph.pathGraph 7
    let w : Fin 7 → ℕ := fun i => if i = 3 then 1 else 2
    let σ : ℕ → Option (Fin 7) := fun t =>
      if t = 1 then some 2 else if t = 2 then some 6 else if t = 3 then some 0 else none
    IsLegal G w σ ∧
    state G w σ 1 = ![none, none, some 2, none, none, none, none] ∧
    state G w σ 2 = ![none, none, some 1, none, none, none, some 2] ∧
    state G w σ 3 = ![some 2, some 2, some 0, some 1, none, none, some 1] ∧
    state G w σ 4 = ![some 1, some 1, some 0, some 0, some 2, some 2, some 0] := by
  intro G w σ
  have h1 : state G w σ 1 = ![none, none, some 2, none, none, none, none] := by
    funext v
    rw [state_one]
    fin_cases v <;> simp [σ, w]
  have h2 : state G w σ 2 = ![none, none, some 1, none, none, none, some 2] := by
    funext v
    rw [show state G w σ 2 v = step G w (σ 2) (state G w σ 1) v from rfl, h1]
    fin_cases v <;> simp [step, σ, w, G, SimpleGraph.pathGraph_adj, Fin.exists_fin_succ]
  have h3 : state G w σ 3 = ![some 2, some 2, some 0, some 1, none, none, some 1] := by
    funext v
    rw [show state G w σ 3 v = step G w (σ 3) (state G w σ 2) v from rfl, h2]
    fin_cases v <;> simp [step, σ, w, G, SimpleGraph.pathGraph_adj, Fin.exists_fin_succ]
  have h4 : state G w σ 4 = ![some 1, some 1, some 0, some 0, some 2, some 2, some 0] := by
    funext v
    rw [show state G w σ 4 v = step G w (σ 4) (state G w σ 3) v from rfl, h3]
    fin_cases v <;> simp [step, σ, w, G, SimpleGraph.pathGraph_adj, Fin.exists_fin_succ]
  refine ⟨?_, h1, h2, h3, h4⟩
  intro t v h
  rcases t with _ | _ | _ | t
  · rfl
  · have hv : v = 6 := by simp [σ] at h; exact h.symm
    subst hv
    show state G w σ 1 6 = none
    rw [h1]
    rfl
  · have hv : v = 0 := by simp [σ] at h; exact h.symm
    subst hv
    show state G w σ 2 0 = none
    rw [h2]
    rfl
  · simp [σ] at h

/-- The weighted path of Figure 1 burns within `4` rounds (`⌈√(7 · 2)⌉ = 4`). -/
theorem figure_one_le_four :
    burningNumber (SimpleGraph.pathGraph 7) (fun i => if i = 3 then 1 else 2) ≤ 4 := by
  obtain ⟨hσ, -, -, -, h4⟩ := figure_one_states
  have := burningNumber_le hσ (t := 4) (by
    intro v
    rw [h4]
    fin_cases v <;> simp)
  simpa using this

end Sanity

end Conjeturas.Arxiv26120283901.B
