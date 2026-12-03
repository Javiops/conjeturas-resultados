import Conjeturas.Arxiv26120378601.Enunciado
import Conjeturas.Arxiv26120378601.EnunciadoB
import Conjeturas.Arxiv26120378601.ComprobacionesB

/-!
# The two formalizations of Conjecture 4.2 of arXiv:2612.03786 agree

Correspondence between `Statement.lean` (A) and `StatementB.lean` (B). Both use the positions
`Fin n → ℕ` (B's `Position n` is an abbreviation for this type). Everything below holds for
every `n`, including `n = 0`.

* Set difference. A writes `u = x + v`, B writes `x + v = u` (`setSub_eq`). So A's `M W` and
  B's `maxSet W` are the same set (`M_eq`).
* Moves. A counts a move from `x` to `y` when `y < x` in the pointwise order and `x - y ∈ S`
  (truncated subtraction). B counts it when `y + s = x` for some `s ∈ S`. When `0 ∉ S` these
  are the same moves (`move_iff`).
* P-positions. A defines `PPos S` by well-founded recursion on `<`, so that
  `x ∈ PPos S ↔ ∀ y, y < x → x - y ∈ S → y ∉ PPos S` (`mem_PPos_iff`). B defines `IsPPos` and
  `IsNPos` as a pair of inductive predicates. `SanityB.lean` proves that, when `0 ∉ S`, B's
  `PPositions S` is the only set `A` with `x ∈ A ↔ ∀ y, IsMove S x y → y ∉ A`
  (`B.pPositions_eq_of_kernel`). By `move_iff`, A's `PPos S` is such a set. So
  `PPos S = B.PPositions S` for every `n` and every `S` with `0 ∉ S` (`PPos_eq`).
* The P-positions differ when `0 ∈ S`. A never counts the move `s = 0` (it needs `y < x`). In B
  the move `x ↦ x` is a move, and since B's predicates are the least solution, no position is
  then a P-position. For `S = {0}`: `PPos {0} = univ` (`PPos_zero`) and
  `B.PPositions {0} = ∅` (`B_PPositions_zero`). This does not reach the statements, because
  both definitions of `𝒮(W)` require `0 ∉ S`.
* `𝒮(W)`. A asks `0 ∉ S`, B asks `S ⊆ {0}ᶜ`. With `PPos_eq` the two families are equal
  (`SW_eq`).
* Minimum. A's `IsMinimum W S` is B's `IsLeast (subtractionSets W) S` (`isMinimum_iff`).
* Quantifiers. Both statements range over `n ≥ 1` and `W S : Set (Fin n → ℕ)`, and both assume
  `S.Nonempty`, in the same order. So the two conclusions agree for every `n`, `W` and `S`
  (`conjecture_iff`), and `equivalence` follows.
-/

namespace Conjeturas.Arxiv26120378601

variable {n : ℕ}

/-! ## Set difference and `M` -/

theorem setSub_eq (U V : Set (Fin n → ℕ)) : setSub U V = B.setSub U V := by
  ext x
  exact ⟨fun ⟨u, hu, v, hv, h⟩ => ⟨u, hu, v, hv, h.symm⟩,
    fun ⟨u, hu, v, hv, h⟩ => ⟨u, hu, v, hv, h.symm⟩⟩

theorem M_eq (W : Set (Fin n → ℕ)) : M W = B.maxSet W := by
  show (setSub W W)ᶜ = (B.setSub W W)ᶜ
  rw [setSub_eq]

/-! ## Moves and P-positions -/

/-- Unfolding A's recursive definition of the P-positions. -/
theorem mem_PPos_iff (S : Set (Fin n → ℕ)) (x : Fin n → ℕ) :
    x ∈ PPos S ↔ ∀ y, y < x → x - y ∈ S → y ∉ PPos S := by
  show (wellFounded_lt (α := Fin n → ℕ)).fix (C := fun _ => Prop)
    (fun x rec => ∀ y (h : y < x), x - y ∈ S → ¬ rec y h) x ↔ _
  rw [WellFounded.fix_eq]
  rfl

/-- When `0 ∉ S`, A's moves (`y < x` and `x - y ∈ S`) are B's moves (`y + s = x`, `s ∈ S`). -/
theorem move_iff {S : Set (Fin n → ℕ)} (h0 : (0 : Fin n → ℕ) ∉ S) (x y : Fin n → ℕ) :
    (y < x ∧ x - y ∈ S) ↔ B.IsMove S x y := by
  constructor
  · rintro ⟨hlt, hs⟩
    refine ⟨x - y, hs, ?_⟩
    funext i
    have : y i ≤ x i := hlt.le i
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  · rintro ⟨s, hs, rfl⟩
    have hsub : y + s - y = s := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    refine ⟨Pi.lt_def.2 ⟨fun i => by simp, ?_⟩, by rw [hsub]; exact hs⟩
    by_contra hc
    push Not at hc
    apply h0
    convert hs using 1
    funext i
    have := hc i
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    omega

/-- The P-positions agree for every `n` and every `S` with `0 ∉ S`. -/
theorem PPos_eq {S : Set (Fin n → ℕ)} (h0 : (0 : Fin n → ℕ) ∉ S) :
    PPos S = B.PPositions S := by
  symm
  apply B.pPositions_eq_of_kernel h0
  intro x
  rw [mem_PPos_iff]
  constructor
  · intro h y hm
    obtain ⟨hlt, hs⟩ := (move_iff h0 x y).2 hm
    exact h y hlt hs
  · intro h y hlt hs
    exact h y ((move_iff h0 x y).1 ⟨hlt, hs⟩)

/-- The hypothesis `0 ∉ S` in `PPos_eq` is needed: for `S = {0}`, A's definition makes every
position a P-position, since it ignores the move `s = 0`. -/
theorem PPos_zero : PPos ({0} : Set (Fin n → ℕ)) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [mem_PPos_iff]
  intro y hlt hs
  exfalso
  obtain ⟨-, i, hi⟩ := Pi.lt_def.1 hlt
  have := congrFun (Set.mem_singleton_iff.1 hs) i
  simp only [Pi.sub_apply, Pi.zero_apply] at this
  omega

/-- ... while B's definition makes no position a P-position, since `x ↦ x` is a move. -/
theorem B_PPositions_zero : B.PPositions ({0} : Set (Fin n → ℕ)) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  exact B.IsPPos.rec (motive_1 := fun _ _ => False) (motive_2 := fun _ _ => False)
    (fun x _ ih => ih x ⟨0, rfl, add_zero x⟩) (fun _ _ _ _ ih => ih) hx

/-! ## `𝒮(W)` and its minimum -/

theorem SW_eq (W : Set (Fin n → ℕ)) : SW W = B.subtractionSets W := by
  ext S
  simp only [SW, B.subtractionSets, Set.mem_ofPred_eq, Set.subset_compl_singleton_iff]
  constructor
  · rintro ⟨h0, hP⟩
    exact ⟨h0, (PPos_eq h0).symm.trans hP⟩
  · rintro ⟨h0, hP⟩
    exact ⟨h0, (PPos_eq h0).trans hP⟩

theorem isMinimum_iff (W S : Set (Fin n → ℕ)) :
    IsMinimum W S ↔ IsLeast (B.subtractionSets W) S := by
  rw [← SW_eq]
  exact Iff.rfl

/-! ## The statements -/

/-- For every `n`, `W` and `S`, the two conclusions say the same thing. -/
theorem conjecture_iff (W S : Set (Fin n → ℕ)) :
    (IsMinimum W S → S.Nonempty → setSub S (M W) ∩ W = {0}) ↔
      (IsLeast (B.subtractionSets W) S → S.Nonempty →
        B.setSub S (B.maxSet W) ∩ W = {0}) := by
  rw [isMinimum_iff, M_eq, setSub_eq]

/-- The two formalizations of Conjecture 4.2 of arXiv:2612.03786 say the same thing. -/
theorem equivalence : statement ↔ B.statement :=
  forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun W => forall_congr' fun S =>
    conjecture_iff W S

/-- `equivalence` under the name used in this repository. -/
theorem equivalencia : Conjetura ↔ B.Conjetura := equivalence

end Conjeturas.Arxiv26120378601
