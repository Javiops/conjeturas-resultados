import Conjeturas.Arxiv26104203801.Enunciado
import Conjeturas.Arxiv26104203801.EnunciadoB

namespace Conjeturas.Arxiv26104203801

open Matrix

/-! ## Las definiciones comunes coinciden -/

theorem posRootsA_eq (n : ℕ) : B.posRootsA n = posRootsA n := rfl

theorem posRootsD_eq (n : ℕ) : B.posRootsD n = posRootsD n := by
  ext x
  simp only [B.posRootsD, posRootsD, pairsLt, B.ε, eps, Finset.mem_biUnion, Finset.mem_union,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, h | h⟩
    · exact Or.inl ⟨p, hp, h.symm⟩
    · exact Or.inr ⟨p, hp, h.symm⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, hp, Or.inl h.symm⟩
    · exact ⟨p, hp, Or.inr h.symm⟩

theorem posRootsB_eq (n : ℕ) : B.posRootsB n = posRootsB n := by
  rw [B.posRootsB, posRootsB, posRootsD_eq]; rfl

theorem posRootsC_eq (n : ℕ) : B.posRootsC n = posRootsC n := by
  rw [B.posRootsC, posRootsC, posRootsD_eq]; rfl

/-! ## Finitud del grupo de Weyl de los cuatro sistemas clásicos -/

/-- Matrices cuyas filas son, cada una, `± ε_j`. Es un submonoide finito. -/
def signedRows (m : ℕ) : Submonoid (Matrix (Fin m) (Fin m) ℚ) where
  carrier := {M | ∀ i, ∃ j : Fin m, ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ M i = Pi.single j s}
  mul_mem' := by
    intro M N hM hN i
    obtain ⟨j, s, hs, hMi⟩ := hM i
    obtain ⟨j', s', hs', hNj⟩ := hN j
    refine ⟨j', s * s', ?_, ?_⟩
    · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> norm_num
    · rw [mul_apply_eq_vecMul, hMi, single_vecMul]
      funext k
      simp only [Pi.smul_apply, Matrix.row, hNj, Pi.single_apply, smul_eq_mul]
      split_ifs <;> simp
  one_mem' := fun i => ⟨i, 1, Or.inl rfl, by
    funext k; simp [Matrix.one_apply, Pi.single_apply, eq_comm]⟩

theorem signedRows_finite (m : ℕ) :
    (signedRows m : Set (Matrix (Fin m) (Fin m) ℚ)).Finite := by
  apply (Set.finite_range (fun g : Fin m → Fin m × Bool =>
    (fun i => Pi.single (g i).1 (if (g i).2 then (1 : ℚ) else -1) :
      Matrix (Fin m) (Fin m) ℚ))).subset
  intro M hM
  choose j s hs hM using hM
  refine ⟨fun i => (j i, decide (s i = 1)), ?_⟩
  funext i
  rw [hM i]
  rcases hs i with h | h <;> norm_num [h]

variable {m : ℕ}

theorem reflection_row (α : Fin m → ℚ) (i : Fin m) :
    reflection α i = Pi.single i 1 - (2 / (α ⬝ᵥ α) * α i) • α := by
  funext k
  simp [reflection, vecMulVec, Matrix.one_apply, Pi.single_apply, eq_comm, mul_assoc]

theorem eps_apply (a i : Fin m) : eps a i = if i = a then 1 else 0 := Pi.single_apply _ _ _

theorem dot_eps_sub {a b : Fin m} (hab : a ≠ b) : (eps a - eps b) ⬝ᵥ (eps a - eps b) = 2 := by
  simp only [eps, sub_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_apply, hab,
    hab.symm, ite_true, ite_false]
  norm_num

theorem dot_eps_add {a b : Fin m} (hab : a ≠ b) : (eps a + eps b) ⬝ᵥ (eps a + eps b) = 2 := by
  simp only [eps, add_dotProduct, dotProduct_add, single_dotProduct, Pi.single_apply, hab,
    hab.symm, ite_true, ite_false]
  norm_num

theorem dot_eps (a : Fin m) : eps a ⬝ᵥ eps a = 1 := by
  simp [eps]

theorem dot_two_eps (a : Fin m) : ((2 : ℚ) • eps a) ⬝ᵥ ((2 : ℚ) • eps a) = 4 := by
  simp [eps, dotProduct_smul]; norm_num

theorem reflection_sub_mem {a b : Fin m} (hab : a ≠ b) :
    reflection (eps a - eps b) ∈ signedRows m := by
  intro i
  rw [reflection_row, dot_eps_sub hab]
  by_cases hia : i = a
  · subst hia
    refine ⟨b, 1, Or.inl rfl, ?_⟩
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, eps_apply, smul_eq_mul, Pi.single_apply, hab,
      ite_true, ite_false]
    split_ifs <;> simp_all
  · by_cases hib : i = b
    · subst hib
      refine ⟨a, 1, Or.inl rfl, ?_⟩
      funext k
      simp only [Pi.sub_apply, Pi.smul_apply, eps_apply, smul_eq_mul, Pi.single_apply, hia,
        ite_true, ite_false]
      split_ifs <;> simp_all
    · refine ⟨i, 1, Or.inl rfl, ?_⟩
      funext k
      simp [eps_apply, hia, hib]

theorem reflection_add_mem {a b : Fin m} (hab : a ≠ b) :
    reflection (eps a + eps b) ∈ signedRows m := by
  intro i
  rw [reflection_row, dot_eps_add hab]
  by_cases hia : i = a
  · subst hia
    refine ⟨b, -1, Or.inr rfl, ?_⟩
    funext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, eps_apply, smul_eq_mul,
      Pi.single_apply, hab, ite_true, ite_false]
    split_ifs <;> simp_all
  · by_cases hib : i = b
    · subst hib
      refine ⟨a, -1, Or.inr rfl, ?_⟩
      funext k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, eps_apply, smul_eq_mul,
        Pi.single_apply, hia, ite_true, ite_false]
      split_ifs <;> simp_all
    · refine ⟨i, 1, Or.inl rfl, ?_⟩
      funext k
      simp [eps_apply, hia, hib]

theorem reflection_eps_mem (a : Fin m) : reflection (eps a) ∈ signedRows m := by
  intro i
  rw [reflection_row, dot_eps]
  by_cases hia : i = a
  · subst hia
    refine ⟨i, -1, Or.inr rfl, ?_⟩
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, eps_apply, smul_eq_mul, Pi.single_apply,
      ite_true]
    split_ifs <;> norm_num
  · refine ⟨i, 1, Or.inl rfl, ?_⟩
    funext k
    simp [eps_apply, hia]

theorem reflection_two_eps_mem (a : Fin m) :
    reflection ((2 : ℚ) • eps a) ∈ signedRows m := by
  intro i
  rw [reflection_row, dot_two_eps]
  by_cases hia : i = a
  · subst hia
    refine ⟨i, -1, Or.inr rfl, ?_⟩
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, eps_apply, smul_eq_mul, Pi.single_apply,
      ite_true]
    split_ifs <;> norm_num
  · refine ⟨i, 1, Or.inl rfl, ?_⟩
    funext k
    simp [eps_apply, hia]

theorem weylGroup_finite {Φ : Finset (Fin m → ℚ)} (h : ∀ α ∈ Φ, reflection α ∈ signedRows m) :
    (weylGroup Φ : Set (Matrix (Fin m) (Fin m) ℚ)).Finite :=
  (signedRows_finite m).subset
    (Submonoid.closure_le.mpr (by rintro _ ⟨α, hα, rfl⟩; exact h α hα))

theorem posRootsD_refl (n : ℕ) : ∀ α ∈ posRootsD n, reflection α ∈ signedRows n := by
  intro α hα
  simp only [posRootsD, pairsLt, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hα
  rcases hα with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact reflection_sub_mem hp.ne
  · exact reflection_add_mem hp.ne

theorem finite_A (n : ℕ) :
    (weylGroup (posRootsA n) : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)).Finite := by
  refine weylGroup_finite fun α hα => ?_
  simp only [posRootsA, pairsLt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hα
  obtain ⟨p, hp, rfl⟩ := hα
  exact reflection_sub_mem hp.ne

theorem finite_D (n : ℕ) :
    (weylGroup (posRootsD n) : Set (Matrix (Fin n) (Fin n) ℚ)).Finite :=
  weylGroup_finite (posRootsD_refl n)

theorem finite_B (n : ℕ) :
    (weylGroup (posRootsB n) : Set (Matrix (Fin n) (Fin n) ℚ)).Finite := by
  refine weylGroup_finite fun α hα => ?_
  rcases Finset.mem_union.mp hα with h | h
  · exact posRootsD_refl n α h
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h
    exact reflection_eps_mem a

theorem finite_C (n : ℕ) :
    (weylGroup (posRootsC n) : Set (Matrix (Fin n) (Fin n) ℚ)).Finite := by
  refine weylGroup_finite fun α hα => ?_
  rcases Finset.mem_union.mp hα with h | h
  · exact posRootsD_refl n α h
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h
    exact reflection_two_eps_mem a

/-! ## Steinberg = Racah–Speiser cuando `W` es finito -/

theorem tensorMult_eq (Φ : Finset (Fin m → ℚ))
    (hW : (weylGroup Φ : Set (Matrix (Fin m) (Fin m) ℚ)).Finite) (lam nu mu : Fin m → ℚ) :
    B.tensorMultiplicity Φ lam nu mu = tensorMult Φ lam nu mu := by
  change (∑ᶠ w ∈ (weylGroup Φ : Set (Matrix (Fin m) (Fin m) ℚ)), w.det *
      ∑ᶠ w' ∈ (weylGroup Φ : Set (Matrix (Fin m) (Fin m) ℚ)), w'.det *
        (kostant Φ (w' *ᵥ (lam + rho Φ) - (mu + rho Φ - w *ᵥ (nu + rho Φ) + rho Φ)) : ℚ)) =
    ∑ᶠ w ∈ (weylGroup Φ : Set (Matrix (Fin m) (Fin m) ℚ)),
      ∑ᶠ w' ∈ (weylGroup Φ : Set (Matrix (Fin m) (Fin m) ℚ)), w.det * w'.det *
        (kostant Φ (w *ᵥ (lam + rho Φ) + w' *ᵥ (nu + rho Φ) - (mu + (2 : ℚ) • rho Φ)) : ℚ)
  simp_rw [mul_finsum_mem]
  rw [finsum_mem_comm _ hW hW]
  refine finsum_mem_congr rfl fun a _ => finsum_mem_congr rfl fun b _ => ?_
  rw [show a *ᵥ (lam + rho Φ) - (mu + rho Φ - b *ᵥ (nu + rho Φ) + rho Φ) =
      a *ᵥ (lam + rho Φ) + b *ᵥ (nu + rho Φ) - (mu + (2 : ℚ) • rho Φ) by
    rw [two_smul]; abel]
  ring

theorem ehrhart_iff (Φ : Finset (Fin m → ℚ))
    (hW : (weylGroup Φ : Set (Matrix (Fin m) (Fin m) ℚ)).Finite) :
    B.EhrhartPositive Φ ↔ EhrhartPositivity Φ := by
  constructor
  · intro h lam mu nu hl hm hn
    obtain ⟨p, hp, f, hc, hf⟩ := h lam mu nu hl hm hn
    refine ⟨p, hp, f, hf, fun t ht => ?_⟩
    rw [← hc t ht, tensorMult_eq Φ hW]
    simp only [Nat.cast_smul_eq_nsmul]
  · intro h lam mu nu hl hm hn
    obtain ⟨p, hp, f, hf, hc⟩ := h lam mu nu hl hm hn
    refine ⟨p, hp, f, fun t ht => ?_, hf⟩
    rw [← hc t ht, tensorMult_eq Φ hW]
    simp only [Nat.cast_smul_eq_nsmul]

/-! ## Transporte por una semejanza `φ : ℚ^m → ℚ^{m'}` con `φᵀ φ = κ • 1`, `κ ≠ 0` -/

section Transport

variable {m' : ℕ} {φ : Matrix (Fin m') (Fin m) ℚ} {ψ : Matrix (Fin m) (Fin m') ℚ}

/-- `Θ(w) = φ w ψ + (1 - φ ψ)`; si `ψ φ = 1`, es un morfismo de monoides inyectivo. -/
def theta (φ : Matrix (Fin m') (Fin m) ℚ) (ψ : Matrix (Fin m) (Fin m') ℚ) (hψ : ψ * φ = 1) :
    Matrix (Fin m) (Fin m) ℚ →* Matrix (Fin m') (Fin m') ℚ where
  toFun w := φ * w * ψ + (1 - φ * ψ)
  map_one' := by simp
  map_mul' w v := by
    have h1 : ∀ {k : Type} [Fintype k] (X : Matrix (Fin m) k ℚ), ψ * (φ * X) = X :=
      fun X => by rw [← Matrix.mul_assoc, hψ, Matrix.one_mul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc, h1]
    abel

theorem theta_apply (hψ : ψ * φ = 1) (w : Matrix (Fin m) (Fin m) ℚ) :
    theta φ ψ hψ w = φ * w * ψ + (1 - φ * ψ) := rfl

theorem theta_injective (hψ : ψ * φ = 1) : Function.Injective (theta φ ψ hψ) := by
  have key : ∀ u, ψ * theta φ ψ hψ u * φ = u := by
    intro u
    simp only [theta_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.mul_assoc, hψ]
    rw [sub_self, add_zero, ← Matrix.mul_assoc, hψ, Matrix.one_mul]
  intro w v h
  rw [← key w, ← key v, h]

theorem theta_mulVec (hψ : ψ * φ = 1) (w : Matrix (Fin m) (Fin m) ℚ) (x : Fin m → ℚ) :
    theta φ ψ hψ w *ᵥ (φ *ᵥ x) = φ *ᵥ (w *ᵥ x) := by
  rw [theta_apply, mulVec_mulVec, mulVec_mulVec]
  congr 1
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hψ,
    Matrix.mul_one, sub_self, add_zero]

variable (κ : ℚ)

theorem psi_mul (hκ : κ ≠ 0) (hφ : φᵀ * φ = κ • 1) : (κ⁻¹ • φᵀ) * φ = 1 := by
  rw [Matrix.smul_mul, hφ, smul_smul, inv_mul_cancel₀ hκ, one_smul]

theorem dot_mulVec (hφ : φᵀ * φ = κ • 1) (x y : Fin m → ℚ) :
    (φ *ᵥ x) ⬝ᵥ (φ *ᵥ y) = κ * (x ⬝ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hφ, smul_mulVec,
    one_mulVec, smul_dotProduct, smul_eq_mul, dotProduct_comm]

theorem mulVec_injective (hκ : κ ≠ 0) (hφ : φᵀ * φ = κ • 1) :
    Function.Injective (φ *ᵥ ·) := by
  intro x y h
  have := congrArg (φᵀ *ᵥ ·) h
  simp only [mulVec_mulVec, hφ, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hκ this

theorem theta_reflection (hκ : κ ≠ 0) (hφ : φᵀ * φ = κ • 1) (α : Fin m → ℚ) :
    theta φ (κ⁻¹ • φᵀ) (psi_mul κ hκ hφ) (reflection α) = reflection (φ *ᵥ α) := by
  have hV : φ * vecMulVec α α * (κ⁻¹ • φᵀ) = κ⁻¹ • vecMulVec (φ *ᵥ α) (φ *ᵥ α) := by
    rw [mul_vecMulVec, vecMulVec_mul, vecMul_smul, vecMul_transpose, vecMulVec_smul]
  rw [theta_apply, reflection, reflection, dot_mulVec κ hφ, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, Matrix.mul_smul φ (2 / (α ⬝ᵥ α)) (vecMulVec α α),
    Matrix.smul_mul (2 / (α ⬝ᵥ α)) (φ * vecMulVec α α) (κ⁻¹ • φᵀ), hV, smul_smul,
    show 2 / (α ⬝ᵥ α) * κ⁻¹ = 2 / (κ * (α ⬝ᵥ α)) by ring]
  abel

theorem det_reflection (α : Fin m → ℚ) :
    (reflection α).det = 1 - 2 / (α ⬝ᵥ α) * (α ⬝ᵥ α) := by
  rw [reflection, sub_eq_add_neg, ← neg_smul, ← smul_vecMulVec, vecMulVec_eq (ι := Unit),
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  ring

theorem det_reflection_mulVec (hκ : κ ≠ 0) (hφ : φᵀ * φ = κ • 1) (α : Fin m → ℚ) :
    (reflection (φ *ᵥ α)).det = (reflection α).det := by
  rw [det_reflection, det_reflection, dot_mulVec κ hφ]
  by_cases hd : α ⬝ᵥ α = 0
  · simp [hd]
  · rw [div_mul_cancel₀ _ (mul_ne_zero hκ hd), div_mul_cancel₀ _ hd]

theorem det_theta (hκ : κ ≠ 0) (hφ : φᵀ * φ = κ • 1) (Φ : Finset (Fin m → ℚ))
    {w : Matrix (Fin m) (Fin m) ℚ} (hw : w ∈ weylGroup Φ) :
    (theta φ (κ⁻¹ • φᵀ) (psi_mul κ hκ hφ) w).det = w.det := by
  induction hw using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨α, -, rfl⟩ := hx
    rw [theta_reflection κ hκ hφ, det_reflection_mulVec κ hκ hφ]
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, det_mul, det_mul, hx, hy]

theorem weylGroup_image (hκ : κ ≠ 0) (hφ : φᵀ * φ = κ • 1) (Φ : Finset (Fin m → ℚ)) :
    weylGroup (Φ.image (φ *ᵥ ·)) =
      (weylGroup Φ).map (theta φ (κ⁻¹ • φᵀ) (psi_mul κ hκ hφ)) := by
  rw [weylGroup, weylGroup, MonoidHom.map_mclosure, Finset.coe_image, Set.image_image,
    Set.image_image]
  congr 1
  exact Set.image_congr fun α _ => (theta_reflection κ hκ hφ α).symm

theorem rho_image (hκ : κ ≠ 0) (hφ : φᵀ * φ = κ • 1) (Φ : Finset (Fin m → ℚ)) :
    rho (Φ.image (φ *ᵥ ·)) = φ *ᵥ rho Φ := by
  rw [rho, rho, Finset.sum_image (fun x _ y _ h => mulVec_injective κ hκ hφ h), mulVec_smul,
    mulVec_sum]

theorem kostant_image (hκ : κ ≠ 0) (hφ : φᵀ * φ = κ • 1) (Φ : Finset (Fin m → ℚ))
    (γ : Fin m → ℚ) : kostant (Φ.image (φ *ᵥ ·)) (φ *ᵥ γ) = kostant Φ γ := by
  classical
  have hinj := mulVec_injective κ hκ hφ
  let e : Φ ≃ Φ.image (φ *ᵥ ·) := Equiv.ofBijective
    (fun a => ⟨φ *ᵥ (a : Fin m → ℚ), Finset.mem_image_of_mem _ a.2⟩)
    ⟨fun a b h => Subtype.ext (hinj (congrArg Subtype.val h)), fun b => by
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.2
      exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
  unfold kostant
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.arrowCongr e (Equiv.refl ℕ)) fun k => ?_
  rw [← e.sum_comp]
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id,
    Equiv.symm_apply_apply]
  change _ ↔ ∑ α : Φ, k α • (φ *ᵥ (α : Fin m → ℚ)) = φ *ᵥ γ
  simp only [← mulVec_smul, ← mulVec_sum]
  exact hinj.eq_iff.symm

theorem tensorMult_image (hκ : κ ≠ 0) (hφ : φᵀ * φ = κ • 1) (Φ : Finset (Fin m → ℚ))
    (lam nu mu : Fin m → ℚ) :
    tensorMult (Φ.image (φ *ᵥ ·)) (φ *ᵥ lam) (φ *ᵥ nu) (φ *ᵥ mu) = tensorMult Φ lam nu mu := by
  have hΘ := theta_injective (psi_mul κ hκ hφ)
  unfold tensorMult
  rw [rho_image κ hκ hφ, weylGroup_image κ hκ hφ]
  change ∑ᶠ w ∈ (theta φ (κ⁻¹ • φᵀ) (psi_mul κ hκ hφ) ''
        (weylGroup Φ : Set (Matrix (Fin m) (Fin m) ℚ))),
      ∑ᶠ w' ∈ (theta φ (κ⁻¹ • φᵀ) (psi_mul κ hκ hφ) ''
        (weylGroup Φ : Set (Matrix (Fin m) (Fin m) ℚ))), _ =
    ∑ᶠ w ∈ (weylGroup Φ : Set (Matrix (Fin m) (Fin m) ℚ)),
      ∑ᶠ w' ∈ (weylGroup Φ : Set (Matrix (Fin m) (Fin m) ℚ)), _
  rw [finsum_mem_image hΘ.injOn]
  refine finsum_mem_congr rfl fun w hw => ?_
  rw [finsum_mem_image hΘ.injOn]
  refine finsum_mem_congr rfl fun v hv => ?_
  rw [det_theta κ hκ hφ Φ hw, det_theta κ hκ hφ Φ hv, ← mulVec_add φ lam (rho Φ),
    ← mulVec_add φ nu (rho Φ), theta_mulVec, theta_mulVec,
    show φ *ᵥ (w *ᵥ (lam + rho Φ)) + φ *ᵥ (v *ᵥ (nu + rho Φ)) - (φ *ᵥ mu + (2 : ℚ) • φ *ᵥ rho Φ) =
      φ *ᵥ (w *ᵥ (lam + rho Φ) + v *ᵥ (nu + rho Φ) - (mu + (2 : ℚ) • rho Φ)) by
        simp only [mulVec_add, mulVec_sub, mulVec_smul],
    kostant_image κ hκ hφ]

/-- Los pesos dominantes se transportan. -/
theorem dominant_image (hκ : κ ≠ 0) (hφ : φᵀ * φ = κ • 1) (Φ : Finset (Fin m → ℚ))
    {lam : Fin m → ℚ} (h : IsDominantWeight Φ lam) :
    IsDominantWeight (Φ.image (φ *ᵥ ·)) (φ *ᵥ lam) := by
  obtain ⟨hspan, hint⟩ := h
  refine ⟨?_, ?_⟩
  · have h1 : Matrix.mulVecLin φ lam ∈
        (Submodule.span ℚ (Φ : Set (Fin m → ℚ))).map (Matrix.mulVecLin φ) :=
      Submodule.mem_map_of_mem hspan
    rw [Submodule.map_span] at h1
    rw [Finset.coe_image]
    exact h1
  · intro β hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
    obtain ⟨k, hk⟩ := hint α hα
    refine ⟨k, ?_⟩
    rw [← hk, corootPairing, corootPairing, dot_mulVec κ hφ, dot_mulVec κ hφ, mul_left_comm,
      mul_div_mul_left _ _ hκ]

theorem ehrhart_of_image (hκ : κ ≠ 0) (hφ : φᵀ * φ = κ • 1) (Φ : Finset (Fin m → ℚ))
    (h : EhrhartPositivity (Φ.image (φ *ᵥ ·))) : EhrhartPositivity Φ := by
  intro lam mu nu hl hm hn
  obtain ⟨p, hp, f, hf, hc⟩ := h _ _ _ (dominant_image κ hκ hφ Φ hl)
    (dominant_image κ hκ hφ Φ hm) (dominant_image κ hκ hφ Φ hn)
  refine ⟨p, hp, f, hf, fun t ht => ?_⟩
  have h2 := hc t ht
  beta_reduce at h2 ⊢
  rw [← h2, ← mulVec_smul, ← mulVec_smul, ← mulVec_smul, tensorMult_image κ hκ hφ]

end Transport

/-! ## Los isomorfismos excepcionales `B₁ ≅ A₁`, `C₁ ≅ A₁`, `C₂ ≅ B₂`, `D₃ ≅ A₃` -/

theorem pairsLt_one : pairsLt 1 = ∅ := by decide
theorem pairsLt_two : pairsLt 2 = {(0, 1)} := by decide
theorem pairsLt_three : pairsLt 3 = {(0, 1), (0, 2), (1, 2)} := by decide
theorem pairsLt_four : pairsLt 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide

theorem posRootsA_one : posRootsA 1 = {eps 0 - eps 1} := by
  rw [posRootsA, pairsLt_two, Finset.image_singleton]

theorem posRootsB_one : posRootsB 1 = {eps 0} := by
  rw [posRootsB, posRootsD, pairsLt_one, Finset.image_empty, Finset.image_empty,
    Finset.empty_union, Finset.empty_union]
  rfl

theorem posRootsC_one : posRootsC 1 = {(2 : ℚ) • eps 0} := by
  rw [posRootsC, posRootsD, pairsLt_one, Finset.image_empty, Finset.image_empty,
    Finset.empty_union, Finset.empty_union]
  rfl

theorem univ_fin_two : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide

theorem posRootsD_two : posRootsD 2 = {eps 0 - eps 1} ∪ {eps 0 + eps 1} := by
  rw [posRootsD, pairsLt_two, Finset.image_singleton, Finset.image_singleton]

theorem posRootsB_two : posRootsB 2 = ({eps 0 - eps 1} ∪ {eps 0 + eps 1}) ∪ {eps 0, eps 1} := by
  rw [posRootsB, posRootsD_two, univ_fin_two, Finset.image_insert, Finset.image_singleton]

theorem posRootsC_two :
    posRootsC 2 = ({eps 0 - eps 1} ∪ {eps 0 + eps 1}) ∪ {(2 : ℚ) • eps 0, (2 : ℚ) • eps 1} := by
  rw [posRootsC, posRootsD_two, univ_fin_two, Finset.image_insert, Finset.image_singleton]

theorem posRootsD_three : posRootsD 3 =
    {eps 0 - eps 1, eps 0 - eps 2, eps 1 - eps 2} ∪ {eps 0 + eps 1, eps 0 + eps 2, eps 1 + eps 2} := by
  rw [posRootsD, pairsLt_three]
  simp only [Finset.image_insert, Finset.image_singleton]

theorem posRootsA_three : posRootsA 3 =
    {eps 0 - eps 1, eps 0 - eps 2, eps 0 - eps 3, eps 1 - eps 2, eps 1 - eps 3, eps 2 - eps 3} := by
  rw [posRootsA, pairsLt_four]
  simp only [Finset.image_insert, Finset.image_singleton]

/-- `B₁ → A₁`: `x ↦ (x, -x)`; `φᵀ φ = 2`. -/
def phiB1 : Matrix (Fin 2) (Fin 1) ℚ := !![1; -1]

/-- `C₁ → A₁`: `x ↦ (x/2, -x/2)`; `φᵀ φ = 1/2`. -/
def phiC1 : Matrix (Fin 2) (Fin 1) ℚ := !![1/2; -1/2]

/-- `C₂ → B₂`: `(x, y) ↦ ((x+y)/2, (x-y)/2)`; `φᵀ φ = 1/2`. -/
def phiC2 : Matrix (Fin 2) (Fin 2) ℚ := !![1/2, 1/2; 1/2, -1/2]

/-- `D₃ → A₃` (isometría sobre el hiperplano `∑ xᵢ = 0`). -/
def phiD3 : Matrix (Fin 4) (Fin 3) ℚ :=
  !![1/2, 1/2, -1/2; 1/2, -1/2, 1/2; -1/2, 1/2, 1/2; -1/2, -1/2, -1/2]

theorem phiB1_sim : phiB1ᵀ * phiB1 = (2 : ℚ) • 1 := by
  ext i j; fin_cases i; fin_cases j; simp [phiB1, Matrix.mul_apply, Fin.sum_univ_succ]; norm_num

theorem phiC1_sim : phiC1ᵀ * phiC1 = (1/2 : ℚ) • 1 := by
  ext i j; fin_cases i; fin_cases j; simp [phiC1, Matrix.mul_apply, Fin.sum_univ_succ]; norm_num

theorem phiC2_sim : phiC2ᵀ * phiC2 = (1/2 : ℚ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phiC2, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    norm_num

theorem phiD3_sim : phiD3ᵀ * phiD3 = (1 : ℚ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phiD3, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    norm_num

theorem image_B1 : (posRootsB 1).image (phiB1 *ᵥ ·) = posRootsA 1 := by
  rw [posRootsB_one, posRootsA_one, Finset.image_singleton]
  congr 1
  funext i; fin_cases i <;> simp [phiB1, eps, mulVec, dotProduct, Pi.single_apply]

theorem image_C1 : (posRootsC 1).image (phiC1 *ᵥ ·) = posRootsA 1 := by
  rw [posRootsC_one, posRootsA_one, Finset.image_singleton]
  congr 1
  funext i; fin_cases i <;> simp [phiC1, eps, mulVec, dotProduct, Pi.single_apply]

theorem image_C2 : (posRootsC 2).image (phiC2 *ᵥ ·) = posRootsB 2 := by
  have h1 : phiC2 *ᵥ (eps 0 - eps 1) = eps 1 := by
    funext i; fin_cases i <;> norm_num [phiC2, eps, mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply]
  have h2 : phiC2 *ᵥ (eps 0 + eps 1) = eps 0 := by
    funext i; fin_cases i <;> norm_num [phiC2, eps, mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply]
  have h3 : phiC2 *ᵥ ((2 : ℚ) • eps 0) = eps 0 + eps 1 := by
    funext i; fin_cases i <;> norm_num [phiC2, eps, mulVec, dotProduct, Pi.single_apply]
  have h4 : phiC2 *ᵥ ((2 : ℚ) • eps 1) = eps 0 - eps 1 := by
    funext i; fin_cases i <;> norm_num [phiC2, eps, mulVec, dotProduct, Pi.single_apply]
  rw [posRootsC_two, posRootsB_two]
  simp only [Finset.image_union, Finset.image_insert, Finset.image_singleton, h1, h2, h3, h4]
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem image_D3 : (posRootsD 3).image (phiD3 *ᵥ ·) = posRootsA 3 := by
  have h1 : phiD3 *ᵥ (eps 0 - eps 1) = eps 1 - eps 2 := by
    funext i; fin_cases i <;> simp [phiD3, eps, mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply] <;> norm_num
  have h2 : phiD3 *ᵥ (eps 0 - eps 2) = eps 0 - eps 2 := by
    funext i; fin_cases i <;> simp [phiD3, eps, mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply] <;> norm_num
  have h3 : phiD3 *ᵥ (eps 1 - eps 2) = eps 0 - eps 1 := by
    funext i; fin_cases i <;> simp [phiD3, eps, mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply] <;> norm_num
  have h4 : phiD3 *ᵥ (eps 0 + eps 1) = eps 0 - eps 3 := by
    funext i; fin_cases i <;> simp [phiD3, eps, mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply] <;> norm_num
  have h5 : phiD3 *ᵥ (eps 0 + eps 2) = eps 1 - eps 3 := by
    funext i; fin_cases i <;> simp [phiD3, eps, mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply] <;> norm_num
  have h6 : phiD3 *ᵥ (eps 1 + eps 2) = eps 2 - eps 3 := by
    funext i; fin_cases i <;> simp [phiD3, eps, mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply] <;> norm_num
  rw [posRootsD_three, posRootsA_three]
  simp only [Finset.image_union, Finset.image_insert, Finset.image_singleton, h1, h2, h3, h4, h5,
    h6]
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem ehrhart_B1 (h : EhrhartPositivity (posRootsA 1)) : EhrhartPositivity (posRootsB 1) :=
  ehrhart_of_image 2 two_ne_zero phiB1_sim _ (by rw [image_B1]; exact h)

theorem ehrhart_C1 (h : EhrhartPositivity (posRootsA 1)) : EhrhartPositivity (posRootsC 1) :=
  ehrhart_of_image (1/2) (by norm_num) phiC1_sim _ (by rw [image_C1]; exact h)

theorem ehrhart_C2 (h : EhrhartPositivity (posRootsB 2)) : EhrhartPositivity (posRootsC 2) :=
  ehrhart_of_image (1/2) (by norm_num) phiC2_sim _ (by rw [image_C2]; exact h)

theorem ehrhart_D3 (h : EhrhartPositivity (posRootsA 3)) : EhrhartPositivity (posRootsD 3) :=
  ehrhart_of_image 1 one_ne_zero phiD3_sim _ (by rw [image_D3]; exact h)

/-! ## La equivalencia -/

theorem equivalencia : Conjetura ↔ B.Conjetura := by
  have eA : ∀ n, B.EhrhartPositive (B.posRootsA n) ↔ EhrhartPositivity (posRootsA n) :=
    fun n => by rw [posRootsA_eq]; exact ehrhart_iff _ (finite_A n)
  have eB : ∀ n, B.EhrhartPositive (B.posRootsB n) ↔ EhrhartPositivity (posRootsB n) :=
    fun n => by rw [posRootsB_eq]; exact ehrhart_iff _ (finite_B n)
  have eC : ∀ n, B.EhrhartPositive (B.posRootsC n) ↔ EhrhartPositivity (posRootsC n) :=
    fun n => by rw [posRootsC_eq]; exact ehrhart_iff _ (finite_C n)
  have eD : ∀ n, B.EhrhartPositive (B.posRootsD n) ↔ EhrhartPositivity (posRootsD n) :=
    fun n => by rw [posRootsD_eq]; exact ehrhart_iff _ (finite_D n)
  constructor
  · rintro ⟨hA, hB, hC, hD⟩
    exact ⟨fun n hn => (eA n).2 (hA n hn), fun n hn => (eB n).2 (hB n (by omega)),
      fun n hn => (eC n).2 (hC n (by omega)), fun n hn => (eD n).2 (hD n (by omega))⟩
  · rintro ⟨hA, hB, hC, hD⟩
    have hA' : ∀ n, 1 ≤ n → EhrhartPositivity (posRootsA n) := fun n hn => (eA n).1 (hA n hn)
    have hB' : ∀ n, 2 ≤ n → EhrhartPositivity (posRootsB n) := fun n hn => (eB n).1 (hB n hn)
    refine ⟨hA', fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
    · rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h
      · exact ehrhart_B1 (hA' 1 le_rfl)
      · exact hB' n h
    · rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h
      · exact ehrhart_C1 (hA' 1 le_rfl)
      · exact ehrhart_C2 (hB' 2 le_rfl)
      · exact (eC n).1 (hC n h)
    · rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | h
      · exact ehrhart_D3 (hA' 3 (by norm_num))
      · exact (eD n).1 (hD n h)

end Conjeturas.Arxiv26104203801
