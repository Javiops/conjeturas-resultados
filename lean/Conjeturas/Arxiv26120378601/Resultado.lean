import Conjeturas.Arxiv26120378601.Enunciado

/-!
# Counterexample to Conjecture 4.2 of arXiv:2612.03786

Take `n = 1` (positions are natural numbers), `S = {2, 3}` and `W = {x : x % 5 ∈ {0, 1}}`.

* `PPos_S0`: the P-positions of `G({2, 3})` are exactly `W`, by strong induction. A position
  with residue `2`, `3` or `4` mod `5` has a move to residue `0` or `1`, and from residue `0` or
  `1` the moves `2` and `3` only reach residues `2`, `3` and `4`.
* `S0_min`: every `S₁ ∈ 𝒮(W)` contains `2` and `3`, so `S` is the minimum of `𝒮(W)`.
  - `1 ∉ S₁`: otherwise the P-position `1` has a move to the P-position `0`.
  - `4 ∉ S₁`: otherwise the P-position `5` has a move to the P-position `1`.
  - `2 ∈ S₁`: the N-position `2` has a move to a P-position, that is to `0` or `1`, so `2` or
    `1` lies in `S₁`.
  - `3 ∈ S₁`: the N-position `4` has a move to `0` or `1`, so `4` or `3` lies in `S₁`.
* `c2_mem_M`: `2 ∉ W - W`, because `u = 2 + v` is impossible when `u` and `v` both have
  residue `0` or `1` mod `5`. So `2 ∈ M`.
* `S` is nonempty (`2 ∈ S`), as `statement` requires.
* Then `1 = 3 - 2 ∈ (S - M) ∩ W`, and `1 ≠ 0`, so `(S - M) ∩ W ≠ {0}`.
-/

namespace Conjeturas.Arxiv26120378601

/-! ## Unfolding the recursive definition of the P-positions -/

theorem mem_PPos {n : ℕ} (S : Set (Fin n → ℕ)) (x : Fin n → ℕ) :
    x ∈ PPos S ↔ ∀ y, y < x → x - y ∈ S → y ∉ PPos S := by
  show (wellFounded_lt (α := Fin n → ℕ)).fix (C := fun _ => Prop)
    (fun x rec => ∀ y (h : y < x), x - y ∈ S → ¬ rec y h) x ↔ _
  rw [WellFounded.fix_eq]
  rfl

/-! ## One pile: positions `Fin 1 → ℕ` -/

/-- The position of `Fin 1 → ℕ` with value `k`. -/
def c (k : ℕ) : Fin 1 → ℕ := fun _ => k

theorem eq_c (x : Fin 1 → ℕ) : x = c (x 0) := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem c_lt {a b : ℕ} : c a < c b ↔ a < b := by
  simp [Pi.lt_def, Pi.le_def, c]
  omega

theorem c_sub (a b : ℕ) : c a - c b = c (a - b) := rfl

/-- The subtraction set `{2, 3}`. -/
def S0 : Set (Fin 1 → ℕ) := {x | x 0 = 2 ∨ x 0 = 3}

/-- The positions with residue `0` or `1` mod `5`. -/
def W0 : Set (Fin 1 → ℕ) := {x | x 0 % 5 = 0 ∨ x 0 % 5 = 1}

theorem S0_zero : (0 : Fin 1 → ℕ) ∉ S0 := by
  simp [S0]

theorem PPos_S0_c (k : ℕ) : c k ∈ PPos S0 ↔ k % 5 = 0 ∨ k % 5 = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rw [mem_PPos]
  constructor
  · intro h
    by_contra hk
    obtain ⟨j, hj, hs, hw⟩ :
        ∃ j, j < k ∧ (k - j = 2 ∨ k - j = 3) ∧ (j % 5 = 0 ∨ j % 5 = 1) := by
      rcases (show k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 by omega) with h5 | h5 | h5
      · exact ⟨k - 2, by omega, by omega, by omega⟩
      · exact ⟨k - 2, by omega, by omega, by omega⟩
      · exact ⟨k - 3, by omega, by omega, by omega⟩
    exact h (c j) (c_lt.2 hj) hs ((ih j hj).2 hw)
  · intro hk y hy hs hyP
    obtain ⟨j, rfl⟩ : ∃ j, y = c j := ⟨y 0, eq_c y⟩
    have hj := c_lt.1 hy
    have hw := (ih j hj).1 hyP
    change k - j = 2 ∨ k - j = 3 at hs
    omega

theorem PPos_S0 : PPos S0 = W0 := by
  ext x
  conv_lhs => rw [eq_c x]
  exact PPos_S0_c (x 0)

/-! ## `{2, 3}` is the minimum of `𝒮(W0)` -/

theorem S0_min : ∀ S₁ ∈ SW W0, S0 ⊆ S₁ := by
  rintro S₁ ⟨-, hP⟩
  have memP : ∀ k, c k ∈ PPos S₁ ↔ k % 5 = 0 ∨ k % 5 = 1 := fun k => by
    rw [hP]
    rfl
  -- `1 ∉ S₁`: the P-position `1` would have a move to the P-position `0`.
  have h1 : c 1 ∉ S₁ := by
    intro h1
    have hP1 := (memP 1).2 (by norm_num)
    rw [mem_PPos] at hP1
    exact hP1 (c 0) (c_lt.2 (by norm_num)) h1 ((memP 0).2 (by norm_num))
  -- `4 ∉ S₁`: the P-position `5` would have a move to the P-position `1`.
  have h4 : c 4 ∉ S₁ := by
    intro h4
    have hP5 := (memP 5).2 (by norm_num)
    rw [mem_PPos] at hP5
    exact hP5 (c 1) (c_lt.2 (by norm_num)) h4 ((memP 1).2 (by norm_num))
  -- The N-position `2` has a move to `0` or `1`.
  have h2 : c 2 ∈ S₁ := by
    have hn : c 2 ∉ PPos S₁ := by
      rw [memP]
      omega
    rw [mem_PPos] at hn
    push Not at hn
    obtain ⟨y, hy, hs, hyP⟩ := hn
    obtain ⟨j, rfl⟩ : ∃ j, y = c j := ⟨y 0, eq_c y⟩
    rw [c_lt] at hy
    rw [memP] at hyP
    rw [c_sub] at hs
    interval_cases j
    · exact hs
    · exact absurd hs h1
  -- The N-position `4` has a move to `0` or `1`.
  have h3 : c 3 ∈ S₁ := by
    have hn : c 4 ∉ PPos S₁ := by
      rw [memP]
      omega
    rw [mem_PPos] at hn
    push Not at hn
    obtain ⟨y, hy, hs, hyP⟩ := hn
    obtain ⟨j, rfl⟩ : ∃ j, y = c j := ⟨y 0, eq_c y⟩
    rw [c_lt] at hy
    rw [memP] at hyP
    rw [c_sub] at hs
    interval_cases j
    · exact absurd hs h4
    · exact hs
    · omega
    · omega
  intro s hs
  rw [eq_c s]
  rcases hs with h | h
  · rw [h]
    exact h2
  · rw [h]
    exact h3

/-! ## `2 ∈ M` and the failure of the conclusion -/

theorem c2_mem_M : c 2 ∈ M W0 := by
  rintro ⟨u, hu, v, hv, huv⟩
  have h := congrFun huv 0
  change u 0 = 2 + v 0 at h
  change u 0 % 5 = 0 ∨ u 0 % 5 = 1 at hu
  change v 0 % 5 = 0 ∨ v 0 % 5 = 1 at hv
  omega

theorem solution : ¬ statement := by
  intro h
  have key := h 1 le_rfl W0 S0 ⟨⟨S0_zero, PPos_S0⟩, S0_min⟩ ⟨c 2, Or.inl rfl⟩
  have hmem : c 1 ∈ setSub S0 (M W0) ∩ W0 :=
    ⟨⟨c 3, Or.inr rfl, c 2, c2_mem_M, rfl⟩, Or.inr rfl⟩
  rw [key, Set.mem_singleton_iff] at hmem
  have h10 := congrFun hmem 0
  change (1 : ℕ) = 0 at h10
  omega

/-- `solution` under the name used in this repository. -/
theorem refutacion : ¬ Conjetura := solution

end Conjeturas.Arxiv26120378601
