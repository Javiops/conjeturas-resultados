import Conjeturas.Arxiv26100411001.Enunciado
import Conjeturas.Arxiv26100411001.EnunciadoB

namespace Conjeturas.Arxiv26100411001

namespace EquivAux

open MvPolynomial

noncomputable section

variable {M : Type} [AddCommGroup M] [Module ℂ M] {n : ℕ}

lemma lin_single (i : Fin n) : B.lin n (Pi.single i 1) = X i := by
  simp [B.lin, Pi.single_apply]

/-- `Sym(M) ≃ ℂ[x_0, …, x_{n-1}]` inducida por `f : M ≃ ℂ^n`. -/
def polEquiv (f : M ≃ₗ[ℂ] (Fin n → ℂ)) : Pol M ≃ₐ[ℂ] B.Pol n :=
  AlgEquiv.ofAlgHom (SymmetricAlgebra.lift (B.lin n ∘ₗ f.toLinearMap))
    (MvPolynomial.aeval fun i => SymmetricAlgebra.ι ℂ M (f.symm (Pi.single i 1)))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp [lin_single])
    (by
      apply SymmetricAlgebra.algHom_ext
      ext m
      have h : (MvPolynomial.aeval fun i => SymmetricAlgebra.ι ℂ M (f.symm (Pi.single i 1)) :
          B.Pol n →ₐ[ℂ] Pol M).toLinearMap ∘ₗ B.lin n =
          SymmetricAlgebra.ι ℂ M ∘ₗ f.symm.toLinearMap := by
        apply LinearMap.pi_ext'
        intro i
        apply LinearMap.ext_ring
        simp [lin_single]
      have := LinearMap.congr_fun h (f m)
      simpa using this)

@[simp]
lemma polEquiv_ι (f : M ≃ₗ[ℂ] (Fin n → ℂ)) (m : M) :
    polEquiv f (SymmetricAlgebra.ι ℂ M m) = B.lin n (f m) := by
  simp [polEquiv]

lemma polEquiv_symm_X (f : M ≃ₗ[ℂ] (Fin n → ℂ)) (i : Fin n) :
    (polEquiv f).symm (X i) = SymmetricAlgebra.ι ℂ M (f.symm (Pi.single i 1)) := by
  rw [AlgEquiv.symm_apply_eq, polEquiv_ι, LinearEquiv.apply_symm_apply, lin_single]

/-- Compatibilidad de `polEquiv` con las acciones sobre polinomios. -/
lemma polEquiv_polAct (f : M ≃ₗ[ℂ] (Fin n → ℂ)) (g : M ≃ₗ[ℂ] M)
    (h : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hgh : ∀ m, f (g m) = h (f m)) (x : Pol M) :
    polEquiv f (polAct g x) = (B.polAct h).1 (polEquiv f x) := by
  have : ((polEquiv f).toAlgHom.comp (polAct g) : Pol M →ₐ[ℂ] B.Pol n) =
      (B.polAct h).1.comp (polEquiv f).toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    ext m
    simp [polAct, (B.polAct h).2, hgh]
  exact congrArg (fun φ : Pol M →ₐ[ℂ] B.Pol n => φ x) this

lemma range_lin : LinearMap.range (B.lin n) = homogeneousSubmodule (Fin n) ℂ 1 := by
  rw [homogeneousSubmodule_one_eq_span_X]
  apply le_antisymm
  · rintro _ ⟨m, rfl⟩
    show ∑ i, m i • (X i : B.Pol n) ∈ _
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, lin_single i⟩

lemma map_polDeg (f : M ≃ₗ[ℂ] (Fin n → ℂ)) (j : ℕ) :
    (polDeg M j).map (polEquiv f).toAlgHom.toLinearMap = homogeneousSubmodule (Fin n) ℂ j := by
  rw [polDeg, Submodule.map_pow, ← homogeneousSubmodule_one_pow, ← range_lin]
  congr 1
  apply le_antisymm
  · rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨f m, by simp⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨SymmetricAlgebra.ι ℂ M (f.symm m), ⟨f.symm m, rfl⟩, by simp⟩

lemma mem_polDeg_iff (f : M ≃ₗ[ℂ] (Fin n → ℂ)) (j : ℕ) (x : Pol M) :
    x ∈ polDeg M j ↔ polEquiv f x ∈ homogeneousSubmodule (Fin n) ℂ j := by
  rw [← map_polDeg f j]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = x := (polEquiv f).injective hyx
    exact this ▸ hy

lemma constantCoeff_lin (m : Fin n → ℂ) : constantCoeff (B.lin n m) = 0 := by
  simp [B.lin]

lemma mem_aug_iff (f : M ≃ₗ[ℂ] (Fin n → ℂ)) (x : Pol M) :
    x ∈ aug M ↔ constantCoeff (polEquiv f x) = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      rw [polEquiv_ι, constantCoeff_lin]
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
    | smul a y _ hy => rw [smul_eq_mul, map_mul, map_mul, hy, mul_zero]
  · intro hx
    have hmem : polEquiv f x ∈ Ideal.span (X '' Set.univ : Set (B.Pol n)) := by
      rw [mem_ideal_span_X_image]
      intro m hm
      by_contra hcon
      have hm0 : m = 0 := Finsupp.ext fun i => by
        by_contra hi
        exact hcon ⟨i, Set.mem_univ i, hi⟩
      rw [hm0, mem_support_iff, ← constantCoeff_eq] at hm
      exact hm hx
    have key : ∀ y ∈ Ideal.span (X '' Set.univ : Set (B.Pol n)), (polEquiv f).symm y ∈ aug M := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, -, rfl⟩ := hz
        rw [polEquiv_symm_X]
        exact Ideal.subset_span ⟨_, rfl⟩
      | zero => simp
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul a y _ hy => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hy
    simpa using key _ hmem

/-! ### Grupos -/

section Groups

variable {ι N N' : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']

open RootPairing

/-- `ψ g = f⁻¹ ∘ w(g) ∘ f`: la acción de `g ∈ Aut(P')` sobre `𝔱^* = ℂ^n`, llevada a `M`. -/
def conjHom (P' : RootPairing ι ℂ (Fin n → ℂ) N') (f : M ≃ₗ[ℂ] (Fin n → ℂ)) :
    P'.Aut →* (M ≃ₗ[ℂ] M) where
  toFun g := f.trans ((Equiv.weightHom P' g).trans f.symm)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

variable (P' : RootPairing ι ℂ (Fin n → ℂ) N') (f : M ≃ₗ[ℂ] (Fin n → ℂ))

lemma conjHom_apply (g : P'.Aut) (x : M) :
    conjHom P' f g x = f.symm (Equiv.weightHom P' g (f x)) := rfl

lemma f_conjHom_apply (g : P'.Aut) (x : M) :
    f (conjHom P' f g x) = Equiv.weightHom P' g (f x) := by
  simp [conjHom_apply]

lemma conjHom_injective : Function.Injective (conjHom P' f) := by
  intro g h hgh
  apply Equiv.weightHom_injective P'
  refine LinearEquiv.ext fun y => ?_
  have := congrArg (fun φ : M ≃ₗ[ℂ] M => f (φ (f.symm y))) hgh
  simpa [f_conjHom_apply] using this

variable (P : RootPairing ι ℂ M N)

lemma conjHom_reflection (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x)) (i : ι) :
    conjHom P' f (Equiv.reflection P' i) = P.reflection i := by
  ext x
  simp [conjHom_apply, hrefl]

lemma weightHom_root (g : P'.Aut) (i : ι) :
    Equiv.weightHom P' g (P'.root i) = P'.root (Equiv.indexHom P' g i) := by
  have := Equiv.root_indexEquiv_eq_smul (P := P') i g
  exact this.symm

lemma conjHom_root (hroot : ∀ i, P'.root i = f (P.root i)) (g : P'.Aut) (i : ι) :
    conjHom P' f g (P.root i) = P.root (Equiv.indexHom P' g i) := by
  apply f.injective
  rw [f_conjHom_apply, ← hroot, ← hroot, weightHom_root]

lemma map_weylJ (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x)) (S : Set ι) :
    (B.weylJ P' S).map (conjHom P' f) = weylSub P S := by
  rw [B.weylJ, MonoidHom.map_closure, weylSub, ← Set.image_comp]
  congr 2
  funext i
  exact conjHom_reflection P' f P hrefl i

lemma map_weylGroup (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x)) :
    P'.weylGroup.map (conjHom P' f) = weylSub P Set.univ := by
  rw [weylGroup, MonoidHom.map_closure, weylSub, Set.image_univ, ← Set.range_comp]
  congr 2
  funext i
  exact conjHom_reflection P' f P hrefl i

/-- `W_J(P') ≃ W_J(P)`. -/
def φJ (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x)) (S : Set ι) :
    B.weylJ P' S ≃* weylSub P S :=
  ((B.weylJ P' S).equivMapOfInjective _ (conjHom_injective P' f)).trans
    (MulEquiv.subgroupCongr (map_weylJ P' f P hrefl S))

lemma φJ_coe (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x)) (S : Set ι)
    (g : B.weylJ P' S) : (φJ P' f P hrefl S g : M ≃ₗ[ℂ] M) = conjHom P' f g := rfl

/-- `W(P') ≃ W(P)`. -/
def φW (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x)) :
    P'.weylGroup ≃* weylSub P Set.univ :=
  (P'.weylGroup.equivMapOfInjective _ (conjHom_injective P' f)).trans
    (MulEquiv.subgroupCongr (map_weylGroup P' f P hrefl))

lemma φW_coe (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x))
    (g : P'.weylGroup) : (φW P' f P hrefl g : M ≃ₗ[ℂ] M) = conjHom P' f g := rfl

end Groups

/-! ### Cohomología -/

section Coh

variable {ι N N' : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']
  (P : RootPairing ι ℂ M N) (P' : RootPairing ι ℂ (Fin n → ℂ) N') (f : M ≃ₗ[ℂ] (Fin n → ℂ))
  (G₁ : Subgroup (M ≃ₗ[ℂ] M)) (G₂ : Subgroup P'.Aut) (φ : G₂ ≃* G₁)

open RootPairing

/-- `T p = (u ↦ Ψ (p (φ u)))`. -/
def tupleEquiv : (G₁ → Pol M) ≃ₗ[ℂ] (G₂ → B.Pol n) :=
  (LinearEquiv.piCongrRight fun _ => (polEquiv f).toLinearEquiv).trans
    (LinearEquiv.funCongrLeft ℂ (B.Pol n) φ.toEquiv)

lemma tupleEquiv_apply (p : G₁ → Pol M) (u : G₂) :
    tupleEquiv P' f G₁ G₂ φ p u = polEquiv f (p (φ u)) := rfl

lemma tupleEquiv_smul (a : Pol M) (p : G₁ → Pol M) :
    tupleEquiv P' f G₁ G₂ φ (a • p) = polEquiv f a • tupleEquiv P' f G₁ G₂ φ p := by
  funext u
  simp [tupleEquiv_apply]

variable {P P' f G₁ G₂ φ}

lemma mem_gkm_iff (hroot : ∀ i, P'.root i = f (P.root i))
    (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x))
    (hφ : ∀ g, (φ g : M ≃ₗ[ℂ] M) = conjHom P' f g) (E : Set ι) (p : G₁ → Pol M) :
    p ∈ gkm P G₁ E ↔ tupleEquiv P' f G₁ G₂ φ p ∈ B.gkm P' G₂ E := by
  simp only [gkm, Submodule.mem_iInf, Submodule.mem_comap, Ideal.mem_span_singleton,
    LinearMap.sub_apply, LinearMap.proj_apply]
  show _ ↔ ∀ (v v' : G₂) (γ : ι), γ ∈ E → (v' : P'.Aut) = v * Equiv.reflection P' γ →
    B.lin n (Equiv.weightHom P' v (P'.root γ)) ∣
      tupleEquiv P' f G₁ G₂ φ p v - tupleEquiv P' f G₁ G₂ φ p v'
  constructor
  · intro hp v v' γ hγ h
    have h' : ((φ v' : G₁) : M ≃ₗ[ℂ] M) = (φ v : M ≃ₗ[ℂ] M) * P.reflection γ := by
      rw [hφ, hφ, h, map_mul, conjHom_reflection P' f P hrefl]
    have := map_dvd (polEquiv f) (hp (φ v) (φ v') γ hγ h')
    rw [map_sub, polEquiv_ι, hφ, f_conjHom_apply, ← hroot] at this
    exact this
  · intro hp u u' i hi h
    have h' : ((φ.symm u' : G₂) : P'.Aut) = (φ.symm u : P'.Aut) * Equiv.reflection P' i := by
      apply conjHom_injective P' f
      rw [map_mul, conjHom_reflection P' f P hrefl, ← hφ, ← hφ, MulEquiv.apply_symm_apply,
        MulEquiv.apply_symm_apply, h]
    have := map_dvd (polEquiv f).symm (hp (φ.symm u) (φ.symm u') i hi h')
    simp only [tupleEquiv_apply, MulEquiv.apply_symm_apply] at this
    rw [map_sub, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at this
    convert this using 1
    rw [AlgEquiv.eq_symm_apply, polEquiv_ι, hroot, ← f_conjHom_apply, ← hφ,
      MulEquiv.apply_symm_apply]

lemma mem_pi_deg_iff (k : ℕ) (p : G₁ → Pol M) :
    p ∈ Submodule.pi Set.univ (fun _ => polDeg M k) ↔
      tupleEquiv P' f G₁ G₂ φ p ∈
        Submodule.pi Set.univ (fun _ => homogeneousSubmodule (Fin n) ℂ k) := by
  simp only [Submodule.mem_pi, Set.mem_univ, true_implies, tupleEquiv_apply]
  constructor
  · intro hp u
    exact (mem_polDeg_iff f k _).1 (hp _)
  · intro hp u
    have := hp (φ.symm u)
    rw [MulEquiv.apply_symm_apply] at this
    exact (mem_polDeg_iff f k _).2 this

omit [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N'] in
lemma mem_aug_smul_iff (W' : Subgroup (M ≃ₗ[ℂ] M)) (K : Submodule (Pol M) (W' → Pol M))
    (x : W' → Pol M) :
    x ∈ aug M • K ↔ x ∈ Submodule.span ℂ {q | ∃ a ∈ aug M, ∃ p ∈ K, q = a • p} := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha p hp
      exact Submodule.subset_span ⟨a, ha, p, hp, rfl⟩
    · intro x y hx hy
      exact add_mem hx hy
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, p, hp, rfl⟩ := hy
      exact Submodule.smul_mem_smul ha hp
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact Submodule.smul_of_tower_mem _ c hx

lemma mem_augSmul_iff (hroot : ∀ i, P'.root i = f (P.root i))
    (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x))
    (hφ : ∀ g, (φ g : M ≃ₗ[ℂ] M) = conjHom P' f g) (E : Set ι) (p : G₁ → Pol M) :
    p ∈ aug M • gkm P G₁ E ↔
      tupleEquiv P' f G₁ G₂ φ p ∈ (B.augSub P' G₂ E).toSubmodule := by
  rw [mem_aug_smul_iff]
  show _ ↔ tupleEquiv P' f G₁ G₂ φ p ∈ Submodule.span ℂ
    {q | ∃ a : B.Pol n, constantCoeff a = 0 ∧ ∃ r ∈ B.gkm P' G₂ E, q = a • r}
  have hS : (tupleEquiv P' f G₁ G₂ φ) '' {q | ∃ a ∈ aug M, ∃ r ∈ gkm P G₁ E, q = a • r} =
      {q | ∃ a : B.Pol n, constantCoeff a = 0 ∧ ∃ r ∈ B.gkm P' G₂ E, q = a • r} := by
    ext q
    constructor
    · rintro ⟨_, ⟨a, ha, r, hr, rfl⟩, rfl⟩
      exact ⟨polEquiv f a, (mem_aug_iff f a).1 ha, tupleEquiv P' f G₁ G₂ φ r,
        (mem_gkm_iff hroot hrefl hφ E r).1 hr, tupleEquiv_smul P' f G₁ G₂ φ a r⟩
    · rintro ⟨a, ha, r, hr, rfl⟩
      refine ⟨(polEquiv f).symm a • (tupleEquiv P' f G₁ G₂ φ).symm r,
        ⟨(polEquiv f).symm a, (mem_aug_iff f _).2 (by simpa using ha),
          (tupleEquiv P' f G₁ G₂ φ).symm r,
          (mem_gkm_iff hroot hrefl hφ E _).2 (by simpa using hr), rfl⟩, ?_⟩
      rw [tupleEquiv_smul]
      simp
  rw [← hS]
  have key := Submodule.map_span (tupleEquiv P' f G₁ G₂ φ).toLinearMap
    {q | ∃ a ∈ aug M, ∃ r ∈ gkm P G₁ E, q = a • r}
  rw [LinearEquiv.coe_coe] at key
  rw [← key, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

lemma tupleEquiv_dot (hφ : ∀ g, (φ g : M ≃ₗ[ℂ] M) = conjHom P' f g) (g : G₂)
    (p : G₁ → Pol M) :
    tupleEquiv P' f G₁ G₂ φ (dot G₁ (φ g) p) =
      B.dotRep P' G₂ g (tupleEquiv P' f G₁ G₂ φ p) := by
  funext u
  rw [tupleEquiv_apply]
  show polEquiv f (polAct (φ g : M ≃ₗ[ℂ] M) (p ((φ g)⁻¹ * φ u))) =
    B.wAct P' g (polEquiv f (p (φ (g⁻¹ * u))))
  rw [map_mul, map_inv]
  rw [polEquiv_polAct f _ (Equiv.weightHom P' g).toLinearMap
    (fun m => by rw [hφ]; exact f_conjHom_apply P' f g m)]
  rfl

lemma map_gkmDeg (hroot : ∀ i, P'.root i = f (P.root i))
    (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x))
    (hφ : ∀ g, (φ g : M ≃ₗ[ℂ] M) = conjHom P' f g) (E : Set ι) (k : ℕ) :
    (gkmDeg P G₁ E k).map (tupleEquiv P' f G₁ G₂ φ : (G₁ → Pol M) →ₗ[ℂ] (G₂ → B.Pol n)) =
      (B.gkmDegSub P' G₂ E k).toSubmodule := by
  ext q
  rw [Submodule.mem_map_equiv]
  show ((tupleEquiv P' f G₁ G₂ φ).symm q ∈ gkm P G₁ E ∧
      (tupleEquiv P' f G₁ G₂ φ).symm q ∈ Submodule.pi Set.univ (fun _ => polDeg M k)) ↔
    (q ∈ B.gkm P' G₂ E ∧
      q ∈ Submodule.pi Set.univ (fun _ => homogeneousSubmodule (Fin n) ℂ k))
  rw [mem_gkm_iff hroot hrefl hφ, mem_pi_deg_iff (P' := P') (f := f) (φ := φ),
    LinearEquiv.apply_symm_apply]

/-- `H_T^{2k}` del lado A `≃` `H_T^{2k}` del lado B. -/
def gkmDegEquiv (hroot : ∀ i, P'.root i = f (P.root i))
    (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x))
    (hφ : ∀ g, (φ g : M ≃ₗ[ℂ] M) = conjHom P' f g) (E : Set ι) (k : ℕ) :
    gkmDeg P G₁ E k ≃ₗ[ℂ] (B.gkmDegSub P' G₂ E k).toSubmodule :=
  (tupleEquiv P' f G₁ G₂ φ).ofSubmodules (gkmDeg P G₁ E k) (B.gkmDegSub P' G₂ E k).toSubmodule
    (map_gkmDeg hroot hrefl hφ E k)

/-- `H^{2k}` del lado A `≃` `H^{2k}` del lado B. -/
def cohEquiv (hroot : ∀ i, P'.root i = f (P.root i))
    (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x))
    (hφ : ∀ g, (φ g : M ≃ₗ[ℂ] M) = conjHom P' f g) (E : Set ι) (k : ℕ) :
    Coh P G₁ E k ≃ₗ[ℂ] ((B.gkmDegSub P' G₂ E k).toSubmodule ⧸
      (B.augSub P' G₂ E).toSubmodule.comap (B.gkmDegSub P' G₂ E k).toSubmodule.subtype) :=
  Submodule.Quotient.equiv ((augGkmDeg P G₁ E k).comap (gkmDeg P G₁ E k).subtype)
    ((B.augSub P' G₂ E).toSubmodule.comap (B.gkmDegSub P' G₂ E k).toSubmodule.subtype)
    (gkmDegEquiv hroot hrefl hφ E k) (by
    ext y
    rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.subtype_apply]
    show ((tupleEquiv P' f G₁ G₂ φ).symm y ∈ aug M • gkm P G₁ E ∧
        (tupleEquiv P' f G₁ G₂ φ).symm y ∈ Submodule.pi Set.univ (fun _ => polDeg M k)) ↔ _
    rw [mem_augSmul_iff hroot hrefl hφ, mem_pi_deg_iff (P' := P') (f := f) (φ := φ),
      LinearEquiv.apply_symm_apply]
    exact ⟨fun h => h.1, fun h => ⟨h, y.2.2⟩⟩)

lemma cohEquiv_comm (hroot : ∀ i, P'.root i = f (P.root i))
    (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x))
    (hφ : ∀ g, (φ g : M ≃ₗ[ℂ] M) = conjHom P' f g) (E : Set ι) (k : ℕ) (g : G₂)
    (c : Coh P G₁ E k) :
    cohEquiv hroot hrefl hφ E k (cohAct P G₁ E k (φ g) c) =
      B.cohRep P' G₂ E k g (cohEquiv hroot hrefl hφ E k c) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact congrArg Submodule.Quotient.mk (Subtype.ext (tupleEquiv_dot hφ g x.1))

/-- Versión con conjuntos de aristas y grados iguales (pero no sintácticamente). -/
def cohEquiv' (hroot : ∀ i, P'.root i = f (P.root i))
    (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x))
    (hφ : ∀ g, (φ g : M ≃ₗ[ℂ] M) = conjHom P' f g) (E₁ E₂ : Set ι) (hE : E₁ = E₂)
    (k₁ k₂ : ℕ) (hk : k₁ = k₂) :
    Coh P G₁ E₁ k₁ ≃ₗ[ℂ] ((B.gkmDegSub P' G₂ E₂ k₂).toSubmodule ⧸
      (B.augSub P' G₂ E₂).toSubmodule.comap (B.gkmDegSub P' G₂ E₂ k₂).toSubmodule.subtype) := by
  subst hE hk
  exact cohEquiv hroot hrefl hφ E₁ k₁

lemma cohEquiv'_comm (hroot : ∀ i, P'.root i = f (P.root i))
    (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x))
    (hφ : ∀ g, (φ g : M ≃ₗ[ℂ] M) = conjHom P' f g) (E₁ E₂ : Set ι) (hE : E₁ = E₂)
    (k₁ k₂ : ℕ) (hk : k₁ = k₂) (g : G₂) (c : Coh P G₁ E₁ k₁) :
    cohEquiv' hroot hrefl hφ E₁ E₂ hE k₁ k₂ hk (cohAct P G₁ E₁ k₁ (φ g) c) =
      B.cohRep P' G₂ E₂ k₂ g (cohEquiv' hroot hrefl hφ E₁ E₂ hE k₁ k₂ hk c) := by
  subst hE hk
  exact cohEquiv_comm hroot hrefl hφ E₁ k₁ g c

end Coh

/-! ### Raíces positivas, longitudes, `^J W`, `ℓ_H`, `Φ_{H_v}^-` -/

section Roots

variable {ι N N' : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']

open RootPairing

lemma closure_nat_repr (P : RootPairing ι ℂ M N) (b : P.Base) (m : M)
    (hm : m ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι))) :
    ∃ c : ι → ℕ, m = ∑ j ∈ b.support, c j • P.root j := by
  classical
  induction hm using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨Pi.single j 1, ?_⟩
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro k _ hk
      simp [hk]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib]⟩

lemma isPositive_iff (P : RootPairing ι ℂ M N) (b : P.Base) (k : ι) :
    IsPositive P b (P.root k) ↔ b.IsPos k := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := closure_nat_repr P b _ h
    have hc' : P.root k = ∑ j ∈ b.support, ((c j : ℤ)) • P.root j := by
      rw [hc]
      simp [natCast_zsmul]
    rw [Base.isPos_iff', Base.height_eq_sum hc']
    exact Finset.sum_nonneg fun j _ => Int.natCast_nonneg _
  · intro h
    rcases b.root_mem_or_neg_mem k with h' | h'
    · exact h'
    · exfalso
      obtain ⟨c, hc⟩ := closure_nat_repr P b _ h'
      have hc' : P.root k = ∑ j ∈ b.support, (-(c j : ℤ)) • P.root j := by
        rw [← neg_neg (P.root k), hc]
        simp [neg_smul, Finset.sum_neg_distrib, natCast_zsmul]
      rw [Base.isPos_iff, Base.height_eq_sum hc'] at h
      have : ∑ j ∈ b.support, (-(c j : ℤ)) ≤ 0 := Finset.sum_nonpos fun j _ => by simp
      omega

lemma not_isPositive_iff (P : RootPairing ι ℂ M N) (b : P.Base) (k : ι) :
    ¬ IsPositive P b (P.root k) ↔ b.height k < 0 := by
  rw [isPositive_iff, Base.isPos_iff]
  have := b.height_ne_zero k
  omega

lemma not_isPos_iff {P : RootPairing ι ℂ M N} (b : P.Base) (k : ι) :
    ¬ b.IsPos k ↔ b.height k < 0 := by
  rw [Base.isPos_iff]
  have := b.height_ne_zero k
  omega

omit [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N'] in
lemma mem_mclosure_image_iff (f : M ≃ₗ[ℂ] (Fin n → ℂ)) (S : Set M) (m : M) :
    f m ∈ AddSubmonoid.closure (f '' S) ↔ m ∈ AddSubmonoid.closure S := by
  have h := AddMonoidHom.map_mclosure (f : M →+ (Fin n → ℂ)) S
  simp only [AddMonoidHom.coe_ofClass] at h
  rw [← h]
  constructor
  · rintro ⟨x, hx, hxm⟩
    have : x = m := f.injective hxm
    exact this ▸ hx
  · intro hm
    exact ⟨m, hm, rfl⟩

omit [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N'] in
lemma mem_closure_image_iff (f : M ≃ₗ[ℂ] (Fin n → ℂ)) (S : Set M) (m : M) :
    f m ∈ AddSubgroup.closure (f '' S) ↔ m ∈ AddSubgroup.closure S := by
  have h := AddMonoidHom.map_closure (f : M →+ (Fin n → ℂ)) S
  simp only [AddMonoidHom.coe_ofClass] at h
  rw [← h]
  constructor
  · rintro ⟨x, hx, hxm⟩
    have : x = m := f.injective hxm
    exact this ▸ hx
  · intro hm
    exact ⟨m, hm, rfl⟩

variable {P : RootPairing ι ℂ M N} {P' : RootPairing ι ℂ (Fin n → ℂ) N'}
  {f : M ≃ₗ[ℂ] (Fin n → ℂ)} {b : P.Base} {b' : P'.Base}

lemma image_root (hroot : ∀ i, P'.root i = f (P.root i)) (S : Set ι) :
    P'.root '' S = f '' (P.root '' S) := by
  rw [Set.image_image]
  exact Set.image_congr fun i _ => hroot i

lemma isPositive_transfer (hroot : ∀ i, P'.root i = f (P.root i))
    (hsupp : b'.support = b.support) (m : M) :
    IsPositive P' b' (f m) ↔ IsPositive P b m := by
  unfold IsPositive
  rw [hsupp, image_root hroot, mem_mclosure_image_iff]

lemma pos_iff (hroot : ∀ i, P'.root i = f (P.root i)) (hsupp : b'.support = b.support)
    (k : ι) : IsPositive P b (P.root k) ↔ b'.IsPos k := by
  rw [← isPositive_iff, hroot, isPositive_transfer hroot hsupp]

lemma neg_iff (hroot : ∀ i, P'.root i = f (P.root i)) (hsupp : b'.support = b.support)
    (k : ι) : ¬ IsPositive P b (P.root k) ↔ b'.height k < 0 := by
  rw [← not_isPositive_iff, hroot, isPositive_transfer hroot hsupp]

lemma mem_closure_transfer (hroot : ∀ i, P'.root i = f (P.root i)) (J : Set ι) (k : ι) :
    P'.root k ∈ AddSubgroup.closure (P'.root '' J) ↔
      P.root k ∈ AddSubgroup.closure (P.root '' J) := by
  rw [image_root hroot, hroot, mem_closure_image_iff]

lemma isHessenberg_iff (hroot : ∀ i, P'.root i = f (P.root i))
    (hsupp : b'.support = b.support) (ΦH : Set ι) :
    IsHessenberg P b ΦH ↔ B.IsHessenberg P' b' ΦH := by
  unfold IsHessenberg B.IsHessenberg
  have hadd : ∀ i k l : ι, P'.root l = P'.root i + P'.root k ↔
      P.root l = P.root i + P.root k := by
    intro i k l
    rw [hroot, hroot, hroot, ← map_add]
    exact f.injective.eq_iff
  simp only [pos_iff hroot hsupp, not_isPos_iff, hadd]

variable (P P' f b b')

lemma len_conjHom (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x))
    (hsupp : b'.support = b.support) (g : P'.Aut) :
    len P b (conjHom P' f g) = B.coxLength P' b' g := by
  unfold len B.coxLength
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  rw [hsupp]
  refine exists_congr fun l => and_congr_right fun _ => and_congr_right fun _ => ?_
  have : (l.map P.reflection).prod = conjHom P' f ((l.map (Equiv.reflection P')).prod) := by
    rw [map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => (conjHom_reflection P' f P hrefl i).symm
  rw [this]
  exact (conjHom_injective P' f).eq_iff

lemma ellH_conjHom (hroot : ∀ i, P'.root i = f (P.root i)) (hsupp : b'.support = b.support)
    (ΦH : Set ι) (g : P'.Aut) :
    ellH P b ΦH (conjHom P' f g) = B.lengthH P' b' ΦH g := by
  unfold ellH B.lengthH
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq]
  rw [conjHom_root P' f P hroot, pos_iff hroot hsupp]

lemma leviHess_conjHom (hroot : ∀ i, P'.root i = f (P.root i))
    (hsupp : b'.support = b.support) (ΦH J : Set ι) (g : P'.Aut) :
    leviHess P b ΦH J (conjHom P' f g) = B.negRootsHv P' b' ΦH J g := by
  ext k
  simp only [leviHess, B.negRootsHv, Set.mem_ofPred_eq]
  have h1 : (conjHom P' f g).symm (P.root k) = P.root (Equiv.indexHom P' g⁻¹ k) := by
    rw [← conjHom_root P' f P hroot, map_inv]
    rfl
  rw [h1, mem_closure_transfer hroot, neg_iff hroot hsupp, pos_iff hroot hsupp]
  have h2 : (∃ m ∈ ΦH, P.root m = P.root (Equiv.indexHom P' g⁻¹ k)) ↔
      Equiv.indexHom P' g⁻¹ k ∈ ΦH := by
    constructor
    · rintro ⟨m, hm, hmk⟩
      have : m = Equiv.indexHom P' g⁻¹ k := P.root.injective hmk
      exact this ▸ hm
    · intro h
      exact ⟨_, h, rfl⟩
  rw [h2]

lemma conjHom_mem_minReps_iff (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x))
    (hsupp : b'.support = b.support) (J : Set ι) (v : P'.weylGroup) :
    (conjHom P' f v : M ≃ₗ[ℂ] M) ∈ minReps P b J ↔ v ∈ B.minReps P' b' J := by
  have hmem : (conjHom P' f v : M ≃ₗ[ℂ] M) ∈ weylSub P Set.univ := by
    rw [← map_weylGroup P' f P hrefl]
    exact ⟨v, v.2, rfl⟩
  simp only [minReps, B.minReps, Set.mem_ofPred_eq, hmem, true_and]
  refine forall₂_congr fun i _ => ?_
  rw [← conjHom_reflection P' f P hrefl i, ← map_mul, len_conjHom P P' f b b' hrefl hsupp,
    len_conjHom P P' f b b' hrefl hsupp]

end Roots

/-! ### Finitud del grupo de Weyl -/

section FiniteWeyl

variable {ι V N' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup N'] [Module ℂ N']

open RootPairing

lemma weyl_sub_mem_rootSpan (Q : RootPairing ι ℂ V N') {g : Q.Aut} (hg : g ∈ Q.weylGroup)
    (x : V) : Equiv.weightHom Q g x - x ∈ Q.rootSpan ℂ := by
  induction hg using RootPairing.weylGroup.induction generalizing x with
  | mem i =>
    simp only [Equiv.weightHom_apply, Equiv.reflection_weightEquiv, reflection_apply]
    rw [sub_sub_cancel_left]
    exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  | one => simp
  | mul g h _ _ hg' hh' =>
    rw [map_mul]
    have := add_mem (hg' (Equiv.weightHom Q h x)) (hh' x)
    rw [sub_add_sub_cancel] at this
    exact this

lemma finite_weylGroup [Finite ι] (Q : RootPairing ι ℂ V N') [Q.IsCrystallographic] :
    Finite Q.weylGroup := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine Finite.of_injective (fun g : Q.weylGroup => Equiv.indexHom Q (g : Q.Aut)) ?_
  intro g h hgh
  simp only at hgh
  have hk : ((g⁻¹ * h : Q.weylGroup) : Q.Aut) = 1 := by
    apply Equiv.weightHom_injective Q
    refine LinearEquiv.ext fun x => ?_
    set k : Q.Aut := ((g⁻¹ * h : Q.weylGroup) : Q.Aut) with hk_def
    have hidx : ∀ i, k.indexEquiv i = i := by
      intro i
      have h0 : Equiv.indexHom Q k = 1 := by
        rw [hk_def, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hgh, inv_mul_cancel]
      have := congrArg (fun σ : ι ≃ ι => σ i) h0
      simpa using this
    have h1 : Equiv.weightHom Q k x - x ∈ Q.rootSpan ℂ :=
      weyl_sub_mem_rootSpan Q (g⁻¹ * h).2 x
    have h2 : Equiv.weightHom Q k x - x ∈ LinearMap.ker Q.RootForm := by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun y => ?_
      rw [rootForm_apply_apply, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := Equiv.coroot'_weightEquiv k i x
      rw [hidx] at this
      rw [map_sub, Equiv.weightHom_apply, this, sub_self, zero_mul]
    have h3 := (Submodule.disjoint_def.1 Q.disjoint_rootSpan_ker_rootForm) _ h1 h2
    rw [sub_eq_zero] at h3
    simpa using h3
  have : g⁻¹ * h = 1 := Subtype.ext hk
  exact inv_mul_eq_one.1 this

end FiniteWeyl

/-! ### Ensamblaje: producto `Π` frente a suma directa -/

section Generic

theorem generic_iff {H₁ H₂ : Type*} [Group H₁] [Group H₂] (φ : H₂ ≃* H₁)
    {VA VB : Type*} [AddCommGroup VA] [Module ℂ VA] [AddCommGroup VB] [Module ℂ VB]
    (ρA : H₁ → VA →ₗ[ℂ] VA) (ρB : Representation ℂ H₂ VB)
    {IA IB : Type*} [Finite IB] (σ : IB ≃ IA)
    (FA : IA → Type*) [∀ i, AddCommGroup (FA i)] [∀ i, Module ℂ (FA i)]
    (τA : ∀ i, H₁ → FA i →ₗ[ℂ] FA i)
    (FB : IB → Type*) [∀ i, AddCommGroup (FB i)] [∀ i, Module ℂ (FB i)]
    (τB : ∀ i, Representation ℂ H₂ (FB i))
    (α : VA ≃ₗ[ℂ] VB) (hα : ∀ g c, α (ρA (φ g) c) = ρB g (α c))
    (β : ∀ v, FA (σ v) ≃ₗ[ℂ] FB v) (hβ : ∀ v g c, β v (τA (σ v) (φ g) c) = τB v g (β v c)) :
    (∃ e : VA ≃ₗ[ℂ] ((i : IA) → FA i), ∀ x c i, e (ρA x c) i = τA i x (e c i)) ↔
      Nonempty (Representation.Equiv ρB (Representation.directSum τB)) := by
  classical
  have : Fintype IB := Fintype.ofFinite IB
  have hαs : ∀ g c, α.symm (ρB g c) = ρA (φ g) (α.symm c) := by
    intro g c
    rw [LinearEquiv.symm_apply_eq, hα, LinearEquiv.apply_symm_apply]
  have hβs : ∀ v g d, (β v).symm (τB v g d) = τA (σ v) (φ g) ((β v).symm d) := by
    intro v g d
    rw [LinearEquiv.symm_apply_eq, hβ, LinearEquiv.apply_symm_apply]
  constructor
  · rintro ⟨e, he⟩
    let E : VB ≃ₗ[ℂ] (DirectSum IB FB) :=
      α.symm ≪≫ₗ e ≪≫ₗ (LinearEquiv.piCongrLeft ℂ FA σ).symm ≪≫ₗ
        LinearEquiv.piCongrRight β ≪≫ₗ (DirectSum.linearEquivFunOnFintype ℂ IB FB).symm
    have hE : ∀ c v, E c v = β v (e (α.symm c) (σ v)) := by
      intro c v
      rfl
    refine ⟨Representation.Equiv.mk E fun g => ?_⟩
    refine LinearMap.ext fun c => ?_
    refine DFinsupp.ext fun v => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [hE, Representation.directSum_apply, DirectSum.lmap_apply, hE, hαs, he, hβ]
  · rintro ⟨E⟩
    let e : VA ≃ₗ[ℂ] ((i : IA) → FA i) :=
      α ≪≫ₗ E.toLinearEquiv ≪≫ₗ DirectSum.linearEquivFunOnFintype ℂ IB FB ≪≫ₗ
        (LinearEquiv.piCongrRight β).symm ≪≫ₗ LinearEquiv.piCongrLeft ℂ FA σ
    have he : ∀ c v, e c (σ v) = (β v).symm (E (α c) v) := by
      intro c v
      exact Equiv.piCongrLeft_apply_apply FA σ _ v
    have hEi : ∀ g x, E (ρB g x) = Representation.directSum τB g (E x) := by
      intro g x
      exact LinearMap.congr_fun (E.isIntertwining' g) x
    refine ⟨e, fun x c i => ?_⟩
    obtain ⟨g, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := σ.surjective i
    rw [he, he, hα, hEi, Representation.directSum_apply, DirectSum.lmap_apply, hβs]

end Generic

/-! ### Lema clave: la conclusión de A para `P` equivale a la de B para `P'` -/

section Key

variable {ι N N' : Type} [Finite ι] [AddCommGroup N] [Module ℂ N] [AddCommGroup N']
  [Module ℂ N']

theorem key_iff (P : RootPairing ι ℂ M N) (P' : RootPairing ι ℂ (Fin n → ℂ) N')
    [P'.IsCrystallographic] (b : P.Base) (b' : P'.Base) (f : M ≃ₗ[ℂ] (Fin n → ℂ))
    (hroot : ∀ i, P'.root i = f (P.root i))
    (hrefl : ∀ i x, P'.reflection i (f x) = f (P.reflection i x))
    (hsupp : b'.support = b.support) (ΦH J : Set ι) (j : ℕ) :
    (∃ e : Coh P (weylSub P Set.univ) ΦH j ≃ₗ[ℂ]
          ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}) →
            Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1)),
        ∀ (x : weylSub P J) (c : Coh P (weylSub P Set.univ) ΦH j) v,
          e (cohAct P (weylSub P Set.univ) ΦH j (inclJ P J x) c) v =
            cohAct P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) x (e c v)) ↔
    Nonempty (Representation.Equiv
        ((B.cohRep P' P'.weylGroup ΦH j).comp (B.inclJ P' J))
        (Representation.directSum
          fun v : {v : P'.weylGroup // v ∈ B.minReps P' b' J ∧ B.lengthH P' b' ΦH v ≤ j} =>
            B.cohRep P' (B.weylJ P' J) (B.negRootsHv P' b' ΦH J v)
              (j - B.lengthH P' b' ΦH v))) := by
  have : Finite P'.weylGroup := finite_weylGroup P'
  let σ : {v : P'.weylGroup // v ∈ B.minReps P' b' J ∧ B.lengthH P' b' ΦH v ≤ j} ≃
      {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j} :=
    Equiv.ofBijective
      (fun v => ⟨conjHom P' f v.1,
        (conjHom_mem_minReps_iff P P' f b b' hrefl hsupp J v.1).2 v.2.1,
        by rw [ellH_conjHom P P' f b b' hroot hsupp]; exact v.2.2⟩)
      (by
        constructor
        · intro v w hvw
          have h1 : conjHom P' f (v.1 : P'.Aut) = conjHom P' f (w.1 : P'.Aut) :=
            congrArg Subtype.val hvw
          exact Subtype.ext (Subtype.ext (conjHom_injective P' f h1))
        · intro w
          let g : P'.weylGroup := (φW P' f P hrefl).symm ⟨w.1, w.2.1.1⟩
          have hg : conjHom P' f (g : P'.Aut) = w.1 := by
            rw [← φW_coe P' f P hrefl, MulEquiv.apply_symm_apply]
          refine ⟨⟨g, (conjHom_mem_minReps_iff P P' f b b' hrefl hsupp J g).1 (hg ▸ w.2.1),
            ?_⟩, ?_⟩
          · rw [← ellH_conjHom P P' f b b' hroot hsupp, hg]
            exact w.2.2
          · exact Subtype.ext hg)
  have hα := fun (g : B.weylJ P' J) (c : Coh P (weylSub P Set.univ) ΦH j) =>
    (show inclJ P J (φJ P' f P hrefl J g) = φW P' f P hrefl (B.inclJ P' J g) from
      Subtype.ext rfl) ▸
    cohEquiv_comm (G₁ := weylSub P Set.univ) (G₂ := P'.weylGroup) (φ := φW P' f P hrefl)
      hroot hrefl (φW_coe P' f P hrefl) ΦH j (B.inclJ P' J g) c
  exact generic_iff (φJ P' f P hrefl J)
    (fun x => cohAct P (weylSub P Set.univ) ΦH j (inclJ P J x))
    ((B.cohRep P' P'.weylGroup ΦH j).comp (B.inclJ P' J)) σ
    (fun v => Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1))
    (fun v x => cohAct P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) x)
    (fun v => (B.gkmDegSub P' (B.weylJ P' J) (B.negRootsHv P' b' ΦH J v)
        (j - B.lengthH P' b' ΦH v)).toSubmodule ⧸
      (B.augSub P' (B.weylJ P' J) (B.negRootsHv P' b' ΦH J v)).toSubmodule.comap
        (B.gkmDegSub P' (B.weylJ P' J) (B.negRootsHv P' b' ΦH J v)
          (j - B.lengthH P' b' ΦH v)).toSubmodule.subtype)
    (fun v => B.cohRep P' (B.weylJ P' J) (B.negRootsHv P' b' ΦH J v)
      (j - B.lengthH P' b' ΦH v))
    (cohEquiv (G₁ := weylSub P Set.univ) (G₂ := P'.weylGroup) (φ := φW P' f P hrefl)
      hroot hrefl (φW_coe P' f P hrefl) ΦH j) hα
    (fun v => cohEquiv' (G₁ := weylSub P J) (G₂ := B.weylJ P' J) (φ := φJ P' f P hrefl J)
      hroot hrefl (φJ_coe P' f P hrefl J) _ _
      (leviHess_conjHom P P' f b b' hroot hsupp ΦH J v.1) _ _
      (congrArg (j - ·) (ellH_conjHom P P' f b b' hroot hsupp ΦH v.1)))
    (fun v g c => cohEquiv'_comm hroot hrefl (φJ_coe P' f P hrefl J) _ _ _ _ _ _ g c)

end Key

/-! ### Transporte de un sistema de raíces sobre `M` a `ℂ^n` -/

section Map

variable {ι N : Type} [AddCommGroup N] [Module ℂ N] (P : RootPairing ι ℂ M N)
  (f : M ≃ₗ[ℂ] (Fin n → ℂ))

open RootPairing

/-- El emparejamiento de raíces `P` transportado a `𝔱^* = ℂ^n` mediante `f`. -/
abbrev mapP : RootPairing ι ℂ (Fin n → ℂ) N := P.map (Equiv.refl ι) f (LinearEquiv.refl ℂ N)

lemma mapP_root (i : ι) : (mapP P f).root i = f (P.root i) := rfl

lemma mapP_coroot (i : ι) : (mapP P f).coroot i = P.coroot i := rfl

lemma mapP_toLinearMap (x : Fin n → ℂ) (y : N) :
    (mapP P f).toLinearMap x y = P.toLinearMap (f.symm x) y := rfl

lemma mapP_pairing (i j : ι) : (mapP P f).pairing i j = P.pairing i j := by
  rw [← root_coroot_eq_pairing, ← root_coroot_eq_pairing, mapP_toLinearMap, mapP_root,
    mapP_coroot, LinearEquiv.symm_apply_apply]

lemma mapP_reflection (i : ι) (x : M) :
    (mapP P f).reflection i (f x) = f (P.reflection i x) := by
  rw [reflection_apply, reflection_apply, map_sub, map_smul, mapP_root]
  congr 2
  show (mapP P f).toLinearMap (f x) ((mapP P f).coroot i) = P.toLinearMap x (P.coroot i)
  rw [mapP_toLinearMap, mapP_coroot, LinearEquiv.symm_apply_apply]

instance mapP_isCrystallographic [P.IsCrystallographic] : (mapP P f).IsCrystallographic :=
  ⟨fun i j => by
    obtain ⟨s, hs⟩ := P.exists_value (S := ℤ) i j
    exact ⟨s, by rw [hs, mapP_pairing]⟩⟩

instance mapP_isReduced [P.IsReduced] : (mapP P f).IsReduced :=
  ⟨fun i j h => by
    have h' : ¬ LinearIndependent ℂ ![P.root i, P.root j] := by
      intro hli
      apply h
      have := hli.map' f.toLinearMap f.ker
      convert this using 1
      ext k
      fin_cases k <;> rfl
    rcases IsReduced.eq_or_eq_neg i j h' with h1 | h1
    · left
      rw [mapP_root, mapP_root, h1]
    · right
      rw [mapP_root, mapP_root, h1, map_neg]⟩

/-- La base de `P` transportada. -/
def mapBase (b : P.Base) : (mapP P f).Base where
  support := b.support
  linearIndepOn_root := b.linearIndepOn_root.map_injOn f.toLinearMap f.injective.injOn
  linearIndepOn_coroot := b.linearIndepOn_coroot
  root_mem_or_neg_mem i := by
    have himg : (mapP P f).root '' (b.support : Set ι) = f '' (P.root '' (b.support : Set ι)) :=
      image_root (P' := mapP P f) (f := f) (mapP_root P f) _
    rw [himg, mapP_root, ← map_neg, mem_mclosure_image_iff, mem_mclosure_image_iff]
    exact b.root_mem_or_neg_mem i
  coroot_mem_or_neg_mem i := b.coroot_mem_or_neg_mem i

lemma mapBase_support (b : P.Base) : (mapBase P f b).support = b.support := rfl

end Map

end

end EquivAux

open EquivAux in
theorem equivalencia : Conjetura ↔ B.Conjetura := by
  constructor
  · intro hA n ι N _ _ _ P _ _ b s hs ΦH hH J hJ j
    have hH' : IsHessenberg P b ΦH :=
      (isHessenberg_iff (P' := P) (f := LinearEquiv.refl ℂ _) (fun _ => rfl) rfl ΦH).2 hH
    exact (key_iff P P b b (LinearEquiv.refl ℂ _) (fun _ => rfl) (fun _ _ => rfl) rfl ΦH J j).1
      (hA ι (Fin n → ℂ) N P b s hs ΦH hH' J hJ j)
  · intro hB ι M N _ _ _ _ _ P _ _ b s hs ΦH hH J hJ j
    have : Module.IsReflexive ℂ M := .of_isPerfPair P.toLinearMap
    have hs' : ∀ i, (mapP P (Module.finBasis ℂ M).equivFun).toLinearMap
        ((mapP P (Module.finBasis ℂ M).equivFun).root i) s ≠ 0 := by
      intro i
      rw [mapP_toLinearMap, mapP_root, LinearEquiv.symm_apply_apply]
      exact hs i
    have hH' : B.IsHessenberg (mapP P (Module.finBasis ℂ M).equivFun)
        (mapBase P (Module.finBasis ℂ M).equivFun b) ΦH :=
      (isHessenberg_iff (mapP_root P _) (mapBase_support P _ b) ΦH).1 hH
    exact (key_iff P (mapP P (Module.finBasis ℂ M).equivFun) b
      (mapBase P (Module.finBasis ℂ M).equivFun b) (Module.finBasis ℂ M).equivFun
      (mapP_root P _) (mapP_reflection P _) (mapBase_support P _ b) ΦH J j).2
      (hB (Module.finrank ℂ M) ι N (mapP P (Module.finBasis ℂ M).equivFun)
        (mapBase P (Module.finBasis ℂ M).equivFun b) s hs' ΦH hH' J hJ j)

end Conjeturas.Arxiv26100411001
