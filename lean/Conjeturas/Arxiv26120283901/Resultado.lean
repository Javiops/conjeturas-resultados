import Conjeturas.Arxiv26120283901.Enunciado

/-!
# Counterexample to Conjecture 3.3 of arXiv:2612.02839

The graph is the tree `T` on the vertices `0, …, 19` with the edges

  (0,1) (0,6) (0,11) (0,16) (0,18) (1,2) (1,4) (2,3) (4,5) (6,7) (6,9) (7,8) (9,10)
  (11,12) (11,14) (12,13) (14,15) (16,17) (18,19),

and every vertex has weight `5`. Then `n * w_max = 100` and the conjectured bound is `10`.

* `cover_of_active`: with all weights `5`, a vertex that is active at the end of a round
  `t ≤ 10` is a source of one of the rounds `1, …, t`, or is a neighbour of a source of one of the
  rounds `1, …, 5`. (Fire from a source of round `r` arrives in round `r + 5`, and nothing that
  was activated by fire can transmit before round `11`.)
* `card_U_le`: every closed neighbourhood in `T` has at most `2` vertices outside
  `H = {0, 1, 6, 11}`, so the vertices described above are at most `4 + 5 * 2 + 5 = 19 < 20`.
* `completesBy_16`: one source at `0` in round `1` activates the whole tree by round `16`, so
  the set in the definition of `bw` is nonempty and `bw` is attained.
-/

namespace Conjeturas.Arxiv26120283901

/-! ## General facts about the process -/

section General

variable {V : Type} (G : SimpleGraph V) {w : V → ℕ} {σ : ℕ → Option V}

theorem state_succ (t : ℕ) (v : V) :
    state G w σ (t + 1) v = step G w (σ (t + 1)) (state G w σ t) v := rfl

/-- An active vertex stays active and its resistance goes down by one. -/
theorem state_succ_of_some {t : ℕ} {v : V} {k : ℕ} (h : state G w σ t v = some k) :
    state G w σ (t + 1) v = some (k - 1) := by
  rw [state_succ]
  unfold step
  rw [h]

theorem state_add_of_some {t : ℕ} {v : V} {k : ℕ} (h : state G w σ t v = some k) :
    ∀ j, state G w σ (t + j) v = some (k - j)
  | 0 => by simpa using h
  | j + 1 => by
    rw [← Nat.add_assoc, state_succ_of_some G (state_add_of_some h j), Nat.sub_sub]

theorem isSome_mono {t t' : ℕ} {v : V} (h : (state G w σ t v).isSome) (htt : t ≤ t') :
    (state G w σ t' v).isSome := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le htt
  rw [state_add_of_some G hk j]
  rfl

/-- A vertex with resistance `1` at the end of round `t` transmits in round `t + 1`. -/
theorem transmit {t : ℕ} {u v : V} (hu : state G w σ t u = some 1) (hadj : G.Adj u v) :
    (state G w σ (t + 1) v).isSome := by
  rw [state_succ]
  unfold step
  rcases h : state G w σ t v with _ | k
  · simp only
    split_ifs with hc
    · rfl
    · exact absurd (Or.inr ⟨u, hadj, hu⟩) hc
  · rfl

/-- Main invariant, all weights `5`: up to round `10`, every active vertex is a source, or a
neighbour of a source of rounds `1, …, 5`; the resistance bounds say when it was activated. -/
theorem cover_of_active (t : ℕ) (ht : t ≤ 10) : ∀ v k,
    state G (fun _ => 5) σ t v = some k →
      (∃ r, 1 ≤ r ∧ r ≤ t ∧ σ r = some v ∧ 5 + r ≤ k + t) ∨
      (∃ r u, 1 ≤ r ∧ r ≤ 5 ∧ σ r = some u ∧ G.Adj u v ∧ 11 ≤ k + t) := by
  induction t with
  | zero =>
    intro v k h
    simp [state] at h
  | succ t IH =>
    intro v k h
    have IH := IH (by omega)
    rw [state_succ] at h
    unfold step at h
    rcases hv : state G (fun _ => 5) σ t v with _ | k0
    · rw [hv] at h
      simp only at h
      split_ifs at h with hc
      · have hk : k = 5 := by simpa using h.symm
        subst hk
        rcases hc with hs | ⟨u, hadj, hu⟩
        · exact Or.inl ⟨t + 1, by omega, le_rfl, hs, by omega⟩
        · rcases IH u 1 hu with ⟨r, hr1, _, hsr, hle⟩ | ⟨_, _, _, _, _, _, hle⟩
          · exact Or.inr ⟨r, u, hr1, by omega, hsr, hadj, by omega⟩
          · omega
    · rw [hv] at h
      simp only [Option.some.injEq] at h
      subst h
      rcases IH v k0 hv with ⟨r, h1, h2, h3, h4⟩ | ⟨r, u, h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨r, h1, by omega, h3, by omega⟩
      · exact Or.inr ⟨r, u, h1, h2, h3, h4, by omega⟩

/-- With all weights `5`, every resistance is at most `5`. -/
theorem resistance_le (t : ℕ) : ∀ v k, state G (fun _ => 5) σ t v = some k → k ≤ 5 := by
  induction t with
  | zero =>
    intro v k h
    simp [state] at h
  | succ t IH =>
    intro v k h
    rw [state_succ] at h
    unfold step at h
    rcases hv : state G (fun _ => 5) σ t v with _ | k0
    · rw [hv] at h
      simp only at h
      split_ifs at h
      · have hk : k = 5 := by simpa using h.symm
        omega
    · rw [hv] at h
      simp only [Option.some.injEq] at h
      have := IH v k0 hv
      omega

/-- With all weights `5`, the neighbours of a burned vertex are active. -/
theorem burned_spread (t : ℕ) : ∀ u v, state G (fun _ => 5) σ t u = some 0 → G.Adj u v →
    (state G (fun _ => 5) σ t v).isSome := by
  induction t with
  | zero =>
    intro u v h
    simp [state] at h
  | succ t IH =>
    intro u v h hadj
    have h' := h
    rw [state_succ] at h'
    unfold step at h'
    rcases hu : state G (fun _ => 5) σ t u with _ | k0
    · rw [hu] at h'
      simp only at h'
      split_ifs at h'
      · simp at h'
    · rw [hu] at h'
      simp only [Option.some.injEq] at h'
      rcases Nat.lt_or_ge k0 1 with hk | hk
      · have hk0 : k0 = 0 := by omega
        subst hk0
        exact isSome_mono G (IH u v hu hadj) (Nat.le_succ t)
      · have hk1 : k0 = 1 := by omega
        subst hk1
        exact transmit G hu hadj

/-- With all weights `5`, fire spreads from an active vertex to its neighbours within `5`
rounds. -/
theorem spread {t : ℕ} {u v : V} (hu : (state G (fun _ => 5) σ t u).isSome) (hadj : G.Adj u v) :
    (state G (fun _ => 5) σ (t + 5) v).isSome := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hu
  have hk5 := resistance_le G t u k hk
  have h0 : state G (fun _ => 5) σ (t + k) u = some 0 := by
    rw [state_add_of_some G hk k, Nat.sub_self]
  exact isSome_mono G (burned_spread G (t + k) u v h0 hadj) (by omega)

end General

/-! ## The tree -/

/-- The edges of the counterexample tree. -/
def E : List (ℕ × ℕ) :=
  [(0, 1), (0, 6), (0, 11), (0, 16), (0, 18), (1, 2), (1, 4), (2, 3), (4, 5), (6, 7), (6, 9),
    (7, 8), (9, 10), (11, 12), (11, 14), (12, 13), (14, 15), (16, 17), (18, 19)]

/-- The counterexample tree on `Fin 20`. -/
def T : SimpleGraph (Fin 20) where
  Adj a b := (a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel T.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E))

/-- A parent of each vertex in the tree rooted at `0`. -/
def par : Fin 20 → Fin 20 := ![0, 0, 1, 2, 1, 4, 0, 6, 7, 6, 9, 0, 11, 12, 11, 14, 0, 16, 0, 18]

/-- The depth of each vertex in the tree rooted at `0`. -/
def depth : Fin 20 → ℕ := ![0, 1, 2, 3, 2, 3, 1, 2, 3, 2, 3, 1, 2, 3, 2, 3, 1, 2, 1, 2]

theorem par_spec : ∀ v : Fin 20, v ≠ 0 →
    T.Adj (par v) v ∧ (par v).val < v.val ∧ depth v = depth (par v) + 1 := by
  decide

theorem depth_le : ∀ v : Fin 20, depth v ≤ 3 := by decide

theorem reachable_zero (v : Fin 20) : T.Reachable 0 v := by
  induction' h : v.val using Nat.strong_induction_on with n ih generalizing v
  by_cases hv : v = 0
  · subst hv
    rfl
  · obtain ⟨hadj, hlt, -⟩ := par_spec v hv
    exact (ih _ (h ▸ hlt) (par v) rfl).trans hadj.reachable

theorem T_connected : T.Connected :=
  ⟨fun u v => (reachable_zero u).symm.trans (reachable_zero v)⟩

/-! ## The bound is attained: one source at `0` completes by round `16` -/

/-- The schedule with the single source `0` in round `1`. -/
def σ₀ : ℕ → Option (Fin 20) := fun t => if t = 1 then some 0 else none

theorem σ₀_legal : IsLegal T (fun _ => 5) σ₀ := by
  intro t v h
  have ht : t = 0 := by
    by_contra ht
    simp [σ₀, ht] at h
  subst ht
  rfl

theorem σ₀_active (v : Fin 20) : (state T (fun _ => 5) σ₀ (1 + 5 * depth v) v).isSome := by
  induction' h : v.val using Nat.strong_induction_on with n ih generalizing v
  by_cases hv : v = 0
  · subst hv
    show (step T (fun _ => 5) (σ₀ 1) (state T (fun _ => 5) σ₀ 0) 0).isSome
    unfold step
    have h0 : state T (fun _ => 5) σ₀ 0 0 = none := rfl
    rw [h0]
    simp only
    split_ifs with hc
    · rfl
    · exact absurd (Or.inl rfl) hc
  · obtain ⟨hadj, hlt, hd⟩ := par_spec v hv
    have := spread T (ih _ (h ▸ hlt) (par v) rfl) hadj
    have e : 1 + 5 * depth v = 1 + 5 * depth (par v) + 5 := by rw [hd]; omega
    rw [e]
    exact this

theorem completesBy_16 : CompletesBy T (fun _ => 5) 16 :=
  ⟨σ₀, σ₀_legal, fun v => isSome_mono T (σ₀_active v) (by have := depth_le v; omega)⟩

/-! ## Counting: no schedule completes by round `10` -/

/-- The closed neighbourhood of `a`. -/
def cl (a : Fin 20) : Finset (Fin 20) := Finset.univ.filter (fun v => v = a ∨ T.Adj a v)

/-- The four vertices `0, 1, 6, 11`. -/
def H : Finset (Fin 20) := {0, 1, 6, 11}

/-- Every closed neighbourhood has at most two vertices outside `H` (kernel computation). -/
theorem cl_sdiff_card : ∀ a : Fin 20, (cl a \ H).card ≤ 2 := by decide

/-- The part outside `H` of the closed neighbourhood of a source. -/
def F : Option (Fin 20) → Finset (Fin 20)
  | none => ∅
  | some a => cl a \ H

theorem F_card (o : Option (Fin 20)) : (F o).card ≤ 2 := by
  cases o with
  | none => simp [F]
  | some a => exact cl_sdiff_card a

theorem toFinset_card (o : Option (Fin 20)) : o.toFinset.card ≤ 1 := by
  cases o <;> simp

/-- Everything a schedule can have activated by the end of round `10`. -/
def U (σ : ℕ → Option (Fin 20)) : Finset (Fin 20) :=
  H ∪ F (σ 1) ∪ F (σ 2) ∪ F (σ 3) ∪ F (σ 4) ∪ F (σ 5) ∪
    (σ 6).toFinset ∪ (σ 7).toFinset ∪ (σ 8).toFinset ∪ (σ 9).toFinset ∪ (σ 10).toFinset

theorem card_union_le' {A B : Finset (Fin 20)} {a b : ℕ} (hA : A.card ≤ a) (hB : B.card ≤ b) :
    (A ∪ B).card ≤ a + b :=
  (Finset.card_union_le A B).trans (Nat.add_le_add hA hB)

theorem card_U_le (σ : ℕ → Option (Fin 20)) : (U σ).card ≤ 19 := by
  have hH : H.card ≤ 4 := by decide
  have := card_union_le' (card_union_le' (card_union_le' (card_union_le' (card_union_le'
    (card_union_le' (card_union_le' (card_union_le' (card_union_le' (card_union_le' hH
    (F_card (σ 1))) (F_card (σ 2))) (F_card (σ 3))) (F_card (σ 4))) (F_card (σ 5)))
    (toFinset_card (σ 6))) (toFinset_card (σ 7))) (toFinset_card (σ 8)))
    (toFinset_card (σ 9))) (toFinset_card (σ 10))
  exact this

theorem mem_U_of_cl {σ : ℕ → Option (Fin 20)} {r : ℕ} {a x : Fin 20} (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (hσ : σ r = some a) (hx : x ∈ cl a) : x ∈ U σ := by
  by_cases hxH : x ∈ H
  · simp [U, hxH]
  · have hF : x ∈ F (σ r) := by
      rw [hσ]
      simp [F, hx, hxH]
    interval_cases r <;> simp [U, hF]

theorem mem_U_of_source {σ : ℕ → Option (Fin 20)} {r : ℕ} {x : Fin 20} (hr1 : 1 ≤ r)
    (hr10 : r ≤ 10) (hσ : σ r = some x) : x ∈ U σ := by
  rcases Nat.lt_or_ge r 6 with h | h
  · exact mem_U_of_cl hr1 (by omega) hσ (by simp [cl])
  · have hS : x ∈ (σ r).toFinset := by simp [hσ]
    interval_cases r <;> simp [U, hS]

theorem not_completesBy {t : ℕ} (ht : t ≤ 10) : ¬ CompletesBy T (fun _ => 5) t := by
  rintro ⟨σ, -, hall⟩
  have key : ∀ v, v ∈ U σ := by
    intro v
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hall v)
    rcases cover_of_active T t ht v k hk with ⟨r, h1, h2, h3, -⟩ | ⟨r, u, h1, h2, h3, h4, -⟩
    · exact mem_U_of_source h1 (by omega) h3
    · exact mem_U_of_cl h1 h2 h3 (by simp [cl, h4])
  have h20 : (Finset.univ : Finset (Fin 20)).card ≤ 19 :=
    (Finset.card_le_card (fun v _ => key v)).trans (card_U_le σ)
  simp at h20

theorem solution : ¬ statement := by
  intro h
  have hb := h (Fin 20) T (fun _ => 5) T_connected (fun _ => by norm_num)
  have h10 : bw T (fun _ => 5) ≤ 10 := hb.trans (Nat.find_min' _ (by decide))
  have hmem : bw T (fun _ => 5) ∈ {t | CompletesBy T (fun _ => 5) t} :=
    Nat.sInf_mem ⟨16, completesBy_16⟩
  exact not_completesBy h10 hmem

/-- `solution` under the name used in this repository. -/
theorem refutacion : ¬ Conjetura := solution

end Conjeturas.Arxiv26120283901
