import Conjeturas.Arxiv26120378601.EnunciadoB

/-!
Sanity checks for `StatementB.lean`: the definitions are not vacuous.

* the usual recursive description of P-positions (Remark in Section 2 of the paper),
  and uniqueness of the set satisfying it (the content of Theorem 2.1);
* `0` is always a P-position; `𝒫(∅) = 𝒳`;
* `n = 1`: `𝒫({1})` is the even numbers, `𝒫({1, 2})` is the multiples of `3`;
* the literal reading of the conjecture is false (`S = ∅`), while for nonempty `S` the
  inclusion `{0} ⊆ (S - M) ∩ W` always holds, so `statement` is equivalent to the
  `⊆ {0}` form without the nonemptiness hypothesis;
* a non-vacuous instance: `{1}` is the minimum of `𝒮(2ℕ₀)` and satisfies the conclusion.
-/

namespace Conjeturas.Arxiv26120378601.B

open Finset

variable {n : ℕ}

/-- When `0 ∉ S`, a move strictly lowers the coordinate sum, so every play of `G(S)` is finite. -/
theorem sum_lt_of_isMove {S : Set (Position n)} (h0 : (0 : Position n) ∉ S) {x y : Position n}
    (h : IsMove S x y) : ∑ i, y i < ∑ i, x i := by
  obtain ⟨s, hs, rfl⟩ := h
  have hs0 : s ≠ 0 := fun h => h0 (h ▸ hs)
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hs0 (funext hc)
  have hpos : 0 < ∑ j, s j :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i))
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  omega

theorem sum_induction {C : Position n → Prop}
    (h : ∀ x, (∀ y, ∑ i, y i < ∑ i, x i → C y) → C x) (x : Position n) : C x :=
  (measure fun x : Position n => ∑ i, x i).wf.induction x h

theorem not_isPPos_and_isNPos {S : Set (Position n)} (h0 : (0 : Position n) ∉ S)
    (x : Position n) : ¬ (IsPPos S x ∧ IsNPos S x) := by
  refine sum_induction (C := fun x => ¬ (IsPPos S x ∧ IsNPos S x)) (fun x ih => ?_) x
  rintro ⟨hP, hN⟩
  cases hN with
  | intro _ y hxy hyP =>
    cases hP with
    | intro _ hall => exact ih y (sum_lt_of_isMove h0 hxy) ⟨hyP, hall y hxy⟩

theorem isPPos_or_isNPos {S : Set (Position n)} (h0 : (0 : Position n) ∉ S)
    (x : Position n) : IsPPos S x ∨ IsNPos S x := by
  refine sum_induction (C := fun x => IsPPos S x ∨ IsNPos S x) (fun x ih => ?_) x
  by_cases h : ∃ y, IsMove S x y ∧ IsPPos S y
  · obtain ⟨y, hxy, hy⟩ := h
    exact Or.inr (IsNPos.intro x y hxy hy)
  · push Not at h
    exact Or.inl (IsPPos.intro x fun y hxy =>
      (ih y (sum_lt_of_isMove h0 hxy)).resolve_left (h y hxy))

/-- The paper's Remark in Section 2, conditions (i) and (ii): `x` is a P-position iff no move
from `x` reaches a P-position. -/
theorem isPPos_iff {S : Set (Position n)} (h0 : (0 : Position n) ∉ S) (x : Position n) :
    IsPPos S x ↔ ∀ y, IsMove S x y → ¬ IsPPos S y := by
  constructor
  · intro hx y hxy hy
    cases hx with
    | intro _ hall => exact not_isPPos_and_isNPos h0 y ⟨hy, hall y hxy⟩
  · intro h
    exact IsPPos.intro x fun y hxy => (isPPos_or_isNPos h0 y).resolve_left (h y hxy)

theorem isNPos_iff_not_isPPos {S : Set (Position n)} (h0 : (0 : Position n) ∉ S)
    (x : Position n) : IsNPos S x ↔ ¬ IsPPos S x :=
  ⟨fun hN hP => not_isPPos_and_isNPos h0 x ⟨hP, hN⟩,
   fun hP => (isPPos_or_isNPos h0 x).resolve_left hP⟩

/-- Uniqueness (Theorem 2.1 of the paper): a set `A` with `x ∈ A ↔ (no move from x lands in A)`
is `𝒫(S)`. -/
theorem pPositions_eq_of_kernel {S : Set (Position n)} (h0 : (0 : Position n) ∉ S)
    (A : Set (Position n)) (hA : ∀ x, x ∈ A ↔ ∀ y, IsMove S x y → y ∉ A) :
    PPositions S = A := by
  ext x
  refine sum_induction (C := fun x => x ∈ PPositions S ↔ x ∈ A) (fun x ih => ?_) x
  show IsPPos S x ↔ x ∈ A
  rw [isPPos_iff h0, hA x]
  exact forall_congr' fun y => imp_congr_right fun hxy =>
    not_congr (ih y (sum_lt_of_isMove h0 hxy))

/-- `0` is always a P-position. -/
theorem zero_mem_pPositions {S : Set (Position n)} (h0 : (0 : Position n) ∉ S) :
    (0 : Position n) ∈ PPositions S := by
  refine IsPPos.intro 0 fun y ⟨s, hs, hys⟩ => ?_
  exfalso
  apply h0
  have hs0 : s = 0 := by
    funext i
    have := congrFun hys i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    show s i = 0
    omega
  exact hs0 ▸ hs

/-- With no move at all, every position is a P-position. -/
theorem pPositions_empty : PPositions (∅ : Set (Position n)) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  exact IsPPos.intro x fun y ⟨s, hs, _⟩ => by simp at hs

/-! ### Dimension 1 -/

theorem isMove_one (x y : Position 1) : IsMove {![1]} x y ↔ y 0 + 1 = x 0 := by
  constructor
  · rintro ⟨s, hs, h⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    simpa using congrFun h 0
  · intro h
    refine ⟨![1], Set.mem_singleton _, ?_⟩
    rw [funext_iff, Fin.forall_fin_one]
    simpa using h

theorem isMove_one_two (x y : Position 1) :
    IsMove {![1], ![2]} x y ↔ y 0 + 1 = x 0 ∨ y 0 + 2 = x 0 := by
  constructor
  · rintro ⟨s, hs, h⟩
    have e := congrFun h 0
    rcases hs with hs | hs
    · subst hs
      left
      simpa using e
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      right
      simpa using e
  · rintro (h | h)
    · refine ⟨![1], Set.mem_insert _ _, ?_⟩
      rw [funext_iff, Fin.forall_fin_one]
      simpa using h
    · refine ⟨![2], Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_⟩
      rw [funext_iff, Fin.forall_fin_one]
      simpa using h

theorem zero_not_mem_one : (0 : Position 1) ∉ ({![1]} : Set (Position 1)) := by
  intro h
  have := congrFun (Set.mem_singleton_iff.mp h) 0
  simp at this

theorem zero_not_mem_one_two : (0 : Position 1) ∉ ({![1], ![2]} : Set (Position 1)) := by
  intro h
  rcases h with h | h
  · have := congrFun h 0
    simp at this
  · have := congrFun (Set.mem_singleton_iff.mp h) 0
    simp at this

/-- `S = {1}`: the P-positions are the even numbers. -/
theorem pPositions_one : PPositions ({![1]} : Set (Position 1)) = {x | Even (x 0)} := by
  apply pPositions_eq_of_kernel zero_not_mem_one
  intro x
  simp only [Set.mem_ofPred_eq, isMove_one]
  constructor
  · intro hx y hy hy'
    rw [Nat.even_iff] at hx hy'
    omega
  · intro h
    rw [Nat.even_iff]
    by_contra hx
    apply h (fun _ => x 0 - 1) (by show x 0 - 1 + 1 = x 0; omega)
    show Even (x 0 - 1)
    rw [Nat.even_iff]
    omega

/-- `S = {1, 2}`: the P-positions are the multiples of `3`. -/
theorem pPositions_one_two :
    PPositions ({![1], ![2]} : Set (Position 1)) = {x | 3 ∣ x 0} := by
  apply pPositions_eq_of_kernel zero_not_mem_one_two
  intro x
  simp only [Set.mem_ofPred_eq, isMove_one_two]
  constructor
  · intro hx y hy hy'
    omega
  · intro h
    by_contra hx
    rcases Nat.lt_or_ge (x 0 % 3) 2 with h' | h'
    · exact h (fun _ => x 0 - 1) (Or.inl (by show x 0 - 1 + 1 = x 0; omega))
        (by show 3 ∣ x 0 - 1; omega)
    · exact h (fun _ => x 0 - 2) (Or.inr (by show x 0 - 2 + 2 = x 0; omega))
        (by show 3 ∣ x 0 - 2; omega)

/-! ### The statement -/

/-- The word-for-word reading fails for `S = ∅`, `W = 𝒳`. -/
theorem statementLiteral_false : ¬ statementLiteral := by
  intro h
  have hmin : IsLeast (subtractionSets (Set.univ : Set (Position 1))) ∅ := by
    refine ⟨⟨Set.empty_subset _, pPositions_empty⟩, ?_⟩
    intro T _
    exact Set.empty_subset T
  have h1 := h 1 le_rfl Set.univ ∅ hmin
  have h2 : (0 : Position 1) ∈ setSub ∅ (maxSet Set.univ) ∩ Set.univ := by
    rw [h1]
    exact Set.mem_singleton 0
  obtain ⟨⟨u, hu, _⟩, _⟩ := h2
  simp at hu

/-- Every member of `𝒮(W)` lies inside `M = (W - W)ᶜ` (part of Theorem 2.2). -/
theorem subset_maxSet {W S : Set (Position n)} (hS : S ∈ subtractionSets W) :
    S ⊆ maxSet W := by
  obtain ⟨hS0, hSW⟩ := hS
  have h0 : (0 : Position n) ∉ S := fun h => hS0 h (Set.mem_singleton 0)
  rintro s hs ⟨u, hu, w, hw, hsw⟩
  rw [← hSW] at hu hw
  exact (isPPos_iff h0 u).mp hu w ⟨s, hs, by rw [add_comm]; exact hsw⟩ hw

/-- For nonempty `S ∈ 𝒮(W)`, `0 ∈ (S - M) ∩ W`. -/
theorem zero_mem_inter {W S : Set (Position n)} (hS : S ∈ subtractionSets W)
    (hne : S.Nonempty) : (0 : Position n) ∈ setSub S (maxSet W) ∩ W := by
  obtain ⟨s, hs⟩ := hne
  refine ⟨⟨s, hs, s, subset_maxSet hS hs, zero_add s⟩, ?_⟩
  rw [← hS.2]
  exact zero_mem_pPositions (fun h => hS.1 h (Set.mem_singleton 0))

/-- `statement` is the same as the `⊆ {0}` form without the nonemptiness hypothesis. -/
theorem statement_iff_subset : statement ↔
    ∀ n : ℕ, 1 ≤ n → ∀ W S : Set (Position n),
      IsLeast (subtractionSets W) S → setSub S (maxSet W) ∩ W ⊆ {0} := by
  constructor
  · intro h n hn W S hmin
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst hS
      rintro x ⟨⟨u, hu, _⟩, _⟩
      simp at hu
    · exact (h n hn W S hmin hS).le
  · intro h n hn W S hmin hne
    exact Set.Subset.antisymm (h n hn W S hmin)
      (Set.singleton_subset_iff.mpr (zero_mem_inter hmin.1 hne))

/-- A non-vacuous instance of the hypotheses: `{1}` is the minimum of `𝒮(2ℕ₀)`. -/
theorem isLeast_one : IsLeast (subtractionSets {x : Position 1 | Even (x 0)}) {![1]} := by
  refine ⟨⟨?_, pPositions_one⟩, ?_⟩
  · intro s hs h
    rw [Set.mem_singleton_iff] at hs h
    subst hs
    have := congrFun h 0
    simp at this
  · intro T hT
    obtain ⟨hT0, hTW⟩ := hT
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    have h0 : (0 : Position 1) ∉ T := fun h => hT0 h (Set.mem_singleton 0)
    have hnot : ¬ IsPPos T ![1] := by
      intro h
      have h' : ![1] ∈ PPositions T := h
      rw [hTW] at h'
      simp at h'
    rw [isPPos_iff h0] at hnot
    push Not at hnot
    obtain ⟨y, ⟨t, ht, hyt⟩, hy⟩ := hnot
    have hyW : y ∈ PPositions T := hy
    rw [hTW] at hyW
    have e := congrFun hyt 0
    have hyW' : Even (y 0) := hyW
    simp only [Pi.add_apply, Matrix.cons_val_zero] at e
    rw [Nat.even_iff] at hyW'
    have htt : t = ![1] := by
      rw [funext_iff, Fin.forall_fin_one]
      simp only [Matrix.cons_val_zero]
      omega
    exact htt ▸ ht

/-- ... and it satisfies the conclusion of the conjecture: `({1} - M) ∩ 2ℕ₀ = {0}`. -/
theorem conclusion_one :
    setSub {![1]} (maxSet {x : Position 1 | Even (x 0)}) ∩ {x | Even (x 0)} = {0} := by
  ext x
  constructor
  · rintro ⟨⟨u, hu, v, -, hxv⟩, hx⟩
    rw [Set.mem_singleton_iff] at hu ⊢
    subst hu
    have e := congrFun hxv 0
    simp only [Pi.add_apply, Matrix.cons_val_zero] at e
    have hx' : Even (x 0) := hx
    rw [Nat.even_iff] at hx'
    rw [funext_iff, Fin.forall_fin_one]
    show x 0 = 0
    omega
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨⟨![1], Set.mem_singleton _, ![1], ?_, zero_add _⟩, ?_⟩
    · rintro ⟨u, hu, w, hw, huw⟩
      have hu' : Even (u 0) := hu
      have hw' : Even (w 0) := hw
      have e := congrFun huw 0
      simp only [Pi.add_apply, Matrix.cons_val_zero] at e
      rw [Nat.even_iff] at hu' hw'
      omega
    · show Even ((0 : Position 1) 0)
      simp

end Conjeturas.Arxiv26120378601.B
