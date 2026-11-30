import Conjeturas.Arxiv26110274901.Enunciado
import Conjeturas.Arxiv26110274901.EnunciadoB

namespace Conjeturas.Arxiv26110274901

open MvPolynomial

/-- The ordering of the cells used in `Enunciado`. -/
noncomputable def c0 (N : ℕ) (μ : YoungDiagram) (h : μ.cells.card = N) : Fin N → ℕ × ℕ :=
  fun j => (μ.cells.equivFin.symm (Fin.cast h.symm j)).1

lemma c0_injective (N : ℕ) (μ : YoungDiagram) (h : μ.cells.card = N) :
    Function.Injective (c0 N μ h) := by
  intro a b hab
  have := Subtype.val_injective hab
  have := μ.cells.equivFin.symm.injective this
  exact Fin.cast_injective _ this

lemma c0_range (N : ℕ) (μ : YoungDiagram) (h : μ.cells.card = N) :
    ∀ x, x ∈ μ.cells ↔ ∃ j, c0 N μ h j = x := by
  intro x
  constructor
  · intro hx
    refine ⟨Fin.cast h (μ.cells.equivFin ⟨x, hx⟩), ?_⟩
    simp [c0]
  · rintro ⟨j, rfl⟩
    exact (μ.cells.equivFin.symm (Fin.cast h.symm j)).2

lemma ghDet_eq (N : ℕ) (μ : YoungDiagram) (h : μ.cells.card = N) :
    ghDet N μ h = B.ghDet N (c0 N μ h) := rfl

/-- The derivative sets coincide. -/
lemma derivSet_eq (N : ℕ) (Δ : R N) :
    {f | ∃ l : List (Fin N ⊕ Fin N), f = l.foldr (fun v g => pderiv v g) Δ} =
    {f | ∃ D ∈ Submonoid.closure
            (Set.range fun v : Fin N ⊕ Fin N =>
              ((pderiv v : Derivation ℂ (R N) (R N)).toLinearMap : Module.End ℂ (R N))),
          f = D Δ} := by
  ext f
  constructor
  · rintro ⟨l, rfl⟩
    induction l with
    | nil => exact ⟨1, Submonoid.one_mem _, rfl⟩
    | cons v l ih =>
      obtain ⟨D, hD, hDe⟩ := ih
      refine ⟨((pderiv v : Derivation ℂ (R N) (R N)).toLinearMap : Module.End ℂ (R N)) * D,
        Submonoid.mul_mem _ (Submonoid.subset_closure ⟨v, rfl⟩) hD, ?_⟩
      simp [hDe]
  · rintro ⟨D, hD, rfl⟩
    have key : ∃ l : List (Fin N ⊕ Fin N), ∀ g : R N,
        D g = l.foldr (fun v g => pderiv v g) g := by
      induction hD using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨v, rfl⟩ := hx
        exact ⟨[v], fun g => by simp⟩
      | one => exact ⟨[], fun g => by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨l1, h1⟩ := hx
        obtain ⟨l2, h2⟩ := hy
        exact ⟨l1 ++ l2, fun g => by simp [List.foldr_append, h1, h2]⟩
    obtain ⟨l, hl⟩ := key
    exact ⟨l, hl Δ⟩

lemma GH_eq (N : ℕ) (μ : YoungDiagram) (h : μ.cells.card = N) :
    GH N μ h = B.ghModule N (c0 N μ h) := by
  unfold GH B.ghModule
  rw [ghDet_eq, derivSet_eq]

/-- Two injective orderings with the same range differ by a permutation. -/
lemma exists_perm {N : ℕ} (c c' : Fin N → ℕ × ℕ) (hc : Function.Injective c)
    (hc' : Function.Injective c') (hr : Set.range c = Set.range c') :
    ∃ σ : Equiv.Perm (Fin N), ∀ j, c' j = c (σ j) := by
  have hrx : ∀ x, x ∈ Set.range c' ↔ x ∈ Set.range c := fun x => by rw [hr]
  let e : Fin N ≃ Fin N :=
    ((Equiv.ofInjective c' hc').trans (Equiv.subtypeEquivRight hrx)).trans
      (Equiv.ofInjective c hc).symm
  refine ⟨e, fun j => ?_⟩
  have := (Equiv.ofInjective c hc).apply_symm_apply
    ((Equiv.subtypeEquivRight hrx) ((Equiv.ofInjective c' hc') j))
  have h2 := congrArg Subtype.val this
  simp only [Equiv.ofInjective_apply, Equiv.subtypeEquivRight_apply_coe] at h2
  exact h2.symm

lemma ghDet_perm {N : ℕ} (c : Fin N → ℕ × ℕ) (σ : Equiv.Perm (Fin N)) :
    B.ghDet N (fun j => c (σ j)) = ((Equiv.Perm.sign σ : ℤ) : R N) * B.ghDet N c := by
  unfold B.ghDet
  rw [← Matrix.det_permute']
  rfl

lemma ghModule_le {N : ℕ} (c c' : Fin N → ℕ × ℕ) (hc : Function.Injective c)
    (hc' : Function.Injective c') (hr : Set.range c = Set.range c') :
    B.ghModule N c' ≤ B.ghModule N c := by
  obtain ⟨σ, hσ⟩ := exists_perm c c' hc hc' hr
  have hc'eq : c' = fun j => c (σ j) := funext hσ
  have hdet : B.ghDet N c' = ((Equiv.Perm.sign σ : ℤ) : ℂ) • B.ghDet N c := by
    rw [hc'eq, ghDet_perm, MvPolynomial.smul_eq_C_mul]
    simp
  unfold B.ghModule
  rw [Submodule.span_le]
  rintro f ⟨D, hD, rfl⟩
  rw [hdet, LinearMap.map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hD, rfl⟩)

lemma ghModule_eq_GH {N : ℕ} (μ : YoungDiagram) (c : Fin N → ℕ × ℕ)
    (hc : Function.Injective c) (hr : ∀ x, x ∈ μ.cells ↔ ∃ j, c j = x)
    (h : μ.cells.card = N) : B.ghModule N c = GH N μ h := by
  rw [GH_eq]
  have hr' : Set.range c = Set.range (c0 N μ h) := by
    ext x
    rw [Set.mem_range, Set.mem_range, ← hr, ← c0_range]
  exact le_antisymm (ghModule_le _ _ (c0_injective N μ h) hc hr'.symm)
    (ghModule_le _ _ hc (c0_injective N μ h) hr')

lemma card_of_ordering {N : ℕ} (μ : YoungDiagram) (c : Fin N → ℕ × ℕ)
    (hc : Function.Injective c) (hr : ∀ x, x ∈ μ.cells ↔ ∃ j, c j = x) :
    μ.cells.card = N := by
  have : μ.cells = Finset.univ.image c := by
    ext x
    rw [hr]
    simp
  rw [this, Finset.card_image_of_injective _ hc]
  simp

theorem equivalencia : Conjetura ↔ B.Conjetura := by
  constructor
  · intro hA N
    obtain ⟨ι, Bs, hB, hGH⟩ := hA N
    refine ⟨ι, Bs, hB, fun μ c hc hr => ?_⟩
    have h := card_of_ordering μ c hc hr
    refine ⟨{i | Bs i ∈ GH N μ h}, ?_⟩
    rw [ghModule_eq_GH μ c hc hr h]
    exact hGH μ h
  · intro hB N
    obtain ⟨ι, Bs, hBh, hGH⟩ := hB N
    refine ⟨ι, Bs, hBh, fun μ h => ?_⟩
    obtain ⟨S, hS⟩ := hGH μ (c0 N μ h) (c0_injective N μ h) (c0_range N μ h)
    rw [← GH_eq] at hS
    apply le_antisymm
    · refine le_trans hS.le ?_
      apply Submodule.span_mono
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨i, ?_, rfl⟩
      show Bs i ∈ GH N μ h
      rw [hS]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact hi

end Conjeturas.Arxiv26110274901
