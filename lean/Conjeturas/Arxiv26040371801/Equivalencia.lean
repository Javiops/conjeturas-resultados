import Conjeturas.Arxiv26040371801.Enunciado
import Conjeturas.Arxiv26040371801.EnunciadoB

/-!
# Equivalencia de las dos formalizaciones de `conjectures` (arXiv 2604.03718)

`Conjetura` cuantifica sobre conjuntos finitos `A` de hiperplanos lineales de `ℝ^m` y toma como
cámaras las componentes conexas de `ℝ^m ∖ ⋃ A`; `B.Conjetura` cuantifica sobre familias inyectivas
`f : Fin n → Dual ℝ (ℝ^m)` de formas lineales no nulas y toma como cámaras los vectores de signos
realizables. El puente entre ambas es el arreglo `arregloDe f = {ker (f i)}`:

* todo `A` de `Conjetura` es `arregloDe f` para alguna `f` de `B.Conjetura`, y recíprocamente
  (`exists_formas`, `finrank_of_mem_arregloDe`);
* el vector de signos es constante en cada componente conexa del complemento
  (`sign_eq_of_mk_eq`) y dos puntos con el mismo vector de signos están unidos por un segmento
  contenido en el complemento (`mk_eq_of_sign_eq`), así que `aSignos` es una biyección entre las
  cámaras de un enunciado y las del otro (`aSignos_bijective`);
* `ker (f i)` separa dos cámaras, en el sentido de `AffineSubspace.SOppSide`, si y solo si sus
  signos `i`-ésimos difieren (`separa_ker_iff`), luego las dos distancias coinciden
  (`distancia_eq_separacion`) y con ellas el grafo de topes (`isoTopes`), la magnitud
  (`magnitud_arregloDe`) y `χ_ℓ` (`chi_arregloDe`); el rango y `n` coinciden por
  `rango_arregloDe` y `card_arregloDe`.

La instancia `[Fintype (Camara A)]` de `Conjetura` se obtiene, en el sentido `Conjetura →
B.Conjetura`, transportando la de `B.Camara f` por la biyección.
-/

namespace Conjeturas.Arxiv26040371801

open Polynomial

noncomputable section

/-- Dos reales no nulos tienen signos distintos si y solo si su producto es negativo. -/
lemma sign_ne_sign_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    SignType.sign a ≠ SignType.sign b ↔ a * b < 0 := by
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · simp [sign_neg ha, sign_neg hb, not_lt.2 (mul_pos_of_neg_of_neg ha hb).le]
  · simp [sign_neg ha, sign_pos hb, mul_neg_of_neg_of_pos ha hb]
  · simp [sign_pos ha, sign_neg hb, mul_neg_of_pos_of_neg ha hb]
  · simp [sign_pos ha, sign_pos hb, not_lt.2 (mul_pos ha hb).le]

/-- Dos puntos fuera del hiperplano `ker g` están estrictamente en lados opuestos de él si y solo
si `g` toma en ellos signos distintos. -/
lemma sOppSide_ker_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (g : Module.Dual ℝ V) {x y : V}
    (hx : g x ≠ 0) (hy : g y ≠ 0) :
    (LinearMap.ker g).toAffineSubspace.SOppSide x y ↔
      SignType.sign (g x) ≠ SignType.sign (g y) := by
  rw [sign_ne_sign_iff hx hy]
  constructor
  · rintro ⟨⟨p₁, hp₁, p₂, hp₂, hray⟩, -, -⟩
    have hp₁' : g p₁ = 0 := hp₁
    have hp₂' : g p₂ = 0 := hp₂
    have h := hray.map g
    simp only [vsub_eq_sub, map_sub, hp₁', hp₂', sub_zero, zero_sub] at h
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := h.exists_pos hx (neg_ne_zero.2 hy)
    simp only [smul_eq_mul] at hr
    have h1 : r₂ * (g x * g y) = -(r₁ * (g x * g x)) := by linear_combination g x * hr
    have h2 : 0 < r₁ * (g x * g x) := mul_pos hr₁ (mul_self_pos.2 hx)
    by_contra hneg
    have h3 : 0 ≤ r₂ * (g x * g y) := mul_nonneg hr₂.le (not_lt.1 hneg)
    linarith
  · intro h
    have h0 : (0 : V) ∈ (LinearMap.ker g).toAffineSubspace := (LinearMap.ker g).zero_mem
    rw [AffineSubspace.sOppSide_iff_exists_left h0]
    refine ⟨hx, hy, y + (-(g y / g x)) • x, ?_, ?_⟩
    · change g (y + (-(g y / g x)) • x) = 0
      rw [map_add, map_smul, smul_eq_mul]
      field_simp
      ring
    · have hc : 0 < -(g y / g x) := by
        rw [neg_pos, div_neg_iff]
        rw [mul_neg_iff] at h
        tauto
      simpa using SameRay.sameRay_pos_smul_right x hc

variable {m n : ℕ}

open Classical in
/-- El arreglo de `Enunciado` (conjunto finito de hiperplanos) definido por la familia de formas
lineales `f` de `EnunciadoB`. -/
def arregloDe (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) : Finset (Submodule ℝ (Fin m → ℝ)) :=
  Finset.univ.image fun i => LinearMap.ker (f i)

lemma mem_arregloDe {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} {H : Submodule ℝ (Fin m → ℝ)} :
    H ∈ arregloDe f ↔ ∃ i, LinearMap.ker (f i) = H := by
  simp [arregloDe]

lemma mem_complemento_arregloDe {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} {x : Fin m → ℝ} :
    x ∈ complemento (arregloDe f) ↔ ∀ i, f i x ≠ 0 := by
  simp [complemento, arregloDe]

lemma card_arregloDe {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} (hf : B.EsArreglo f) :
    (arregloDe f).card = n := by
  rw [arregloDe, Finset.card_image_of_injective _ hf.2, Finset.card_univ, Fintype.card_fin]

lemma finrank_of_mem_arregloDe {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} (hf : B.EsArreglo f) :
    ∀ H ∈ arregloDe f, Module.finrank ℝ H + 1 = m := by
  intro H hH
  obtain ⟨i, rfl⟩ := mem_arregloDe.1 hH
  rw [Module.Dual.finrank_ker_add_one_of_ne_zero (hf.1 i), Module.finrank_fin_fun]

lemma rango_arregloDe (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) :
    rango (arregloDe f) = B.rango f := by
  have h : (⨅ H ∈ arregloDe f, H) = ⨅ i, LinearMap.ker (f i) := by
    rw [arregloDe, Finset.iInf_finset_image]
    simp
  unfold rango B.rango
  rw [h]

/-- Todo arreglo de `Enunciado` proviene de una familia de formas lineales de `EnunciadoB`. -/
lemma exists_formas (A : Finset (Submodule ℝ (Fin m → ℝ)))
    (hA : ∀ H ∈ A, Module.finrank ℝ H + 1 = m) :
    ∃ (n : ℕ) (f : Fin n → Module.Dual ℝ (Fin m → ℝ)), B.EsArreglo f ∧ A = arregloDe f := by
  have hne : ∀ H ∈ A, H ≠ ⊤ := by
    rintro H hH rfl
    have := hA ⊤ hH
    rw [finrank_top, Module.finrank_fin_fun] at this
    omega
  have key : ∀ H : ↥A, ∃ g : Module.Dual ℝ (Fin m → ℝ), g ≠ 0 ∧ LinearMap.ker g = H.val := by
    rintro ⟨H, hH⟩
    obtain ⟨g, hg0, hle⟩ := Submodule.exists_le_ker_of_lt_top H (lt_top_iff_ne_top.2 (hne H hH))
    refine ⟨g, hg0, (Submodule.eq_of_le_of_finrank_eq hle ?_).symm⟩
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hg0
    have h2 := hA H hH
    rw [Module.finrank_fin_fun] at h1
    omega
  choose g hg0 hg using key
  refine ⟨A.card, fun i => g (A.equivFin.symm i), ⟨fun i => hg0 _, ?_⟩, ?_⟩
  · intro i j hij
    simp only [hg] at hij
    exact A.equivFin.symm.injective (Subtype.ext hij)
  · ext H
    rw [mem_arregloDe]
    constructor
    · intro hH
      exact ⟨A.equivFin ⟨H, hH⟩, by simp [hg]⟩
    · rintro ⟨i, rfl⟩
      rw [hg]
      exact (A.equivFin.symm i).property

/-- En cada componente conexa del complemento, el signo de cada forma `f i` es constante. -/
lemma sign_eq_of_mk_eq {f : Fin n → Module.Dual ℝ (Fin m → ℝ)}
    {x y : ↥(complemento (arregloDe f))}
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y) (i : Fin n) :
    SignType.sign (f i x) = SignType.sign (f i y) := by
  have hcont : Continuous fun z : ↥(complemento (arregloDe f)) => SignType.sign (f i z) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    exact ContinuousAt.comp (f := fun z : ↥(complemento (arregloDe f)) => f i z)
      (continuousAt_sign_of_ne_zero (mem_complemento_arregloDe.1 z.property i))
      ((f i).continuous_of_finiteDimensional.comp continuous_subtypeVal).continuousAt
  exact isPreconnected_connectedComponent.constant hcont.continuousOn
    (ConnectedComponents.coe_eq_coe'.1 h) mem_connectedComponent

/-- Dos puntos del complemento con el mismo vector de signos están en la misma componente conexa:
el segmento que los une no corta a ningún hiperplano. -/
lemma mk_eq_of_sign_eq {f : Fin n → Module.Dual ℝ (Fin m → ℝ)}
    {x y : ↥(complemento (arregloDe f))}
    (h : ∀ i, SignType.sign (f i x) = SignType.sign (f i y)) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  have hseg : segment ℝ (x : Fin m → ℝ) y ⊆ complemento (arregloDe f) := by
    intro z hz
    rw [mem_complemento_arregloDe]
    intro i
    rcases (mem_complemento_arregloDe.1 x.property i).lt_or_gt with hx | hx
    · have hy : f i y < 0 := by
        rw [← sign_eq_neg_one_iff, ← h i, sign_eq_neg_one_iff]
        exact hx
      exact ((convex_halfSpace_lt (f i).isLinear 0).segment_subset hx hy hz).ne
    · have hy : 0 < f i y := by
        rw [← sign_eq_one_iff, ← h i, sign_eq_one_iff]
        exact hx
      exact ((convex_halfSpace_gt (f i).isLinear 0).segment_subset hx hy hz).ne'
  have hpre : IsPreconnected
      (Subtype.val ⁻¹' segment ℝ (x : Fin m → ℝ) y : Set ↥(complemento (arregloDe f))) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 hseg]
    exact (convex_segment _ _).isPreconnected
  rw [ConnectedComponents.coe_eq_coe']
  exact hpre.subset_connectedComponent (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)

/-- El vector de signos de un punto del complemento, como cámara de `EnunciadoB`. -/
def camaraDe (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) (x : ↥(complemento (arregloDe f))) :
    B.Camara f :=
  ⟨fun i => SignType.sign (f i x), x, fun i => ⟨mem_complemento_arregloDe.1 x.property i, rfl⟩⟩

/-- De las cámaras de `Enunciado` (componentes conexas del complemento) a las de `EnunciadoB`
(vectores de signos realizables): la componente de `x` va al vector de signos de `x`. -/
def aSignos (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) : Camara (arregloDe f) → B.Camara f :=
  Quotient.lift (camaraDe f) fun _ _ hxy =>
    Subtype.ext (funext fun i => sign_eq_of_mk_eq (Quotient.sound hxy) i)

lemma aSignos_bijective (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) :
    Function.Bijective (aSignos f) := by
  constructor
  · intro C D h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe D
    exact mk_eq_of_sign_eq fun i => congrFun (congrArg Subtype.val h) i
  · rintro ⟨σ, x, hx⟩
    refine ⟨ConnectedComponents.mk ⟨x, mem_complemento_arregloDe.2 fun i => (hx i).1⟩, ?_⟩
    exact Subtype.ext (funext fun i => ((hx i).2).symm)

/-- La biyección entre las cámaras de los dos enunciados. -/
def equivCamara (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) : Camara (arregloDe f) ≃ B.Camara f :=
  Equiv.ofBijective (aSignos f) (aSignos_bijective f)

/-- `ker (f i)` separa dos cámaras si y solo si sus signos `i`-ésimos difieren. -/
lemma separa_ker_iff {f : Fin n → Module.Dual ℝ (Fin m → ℝ)}
    (x y : ↥(complemento (arregloDe f))) (i : Fin n) :
    Separa (LinearMap.ker (f i)) (ConnectedComponents.mk x) (ConnectedComponents.mk y) ↔
      SignType.sign (f i x) ≠ SignType.sign (f i y) := by
  have hne : ∀ z : ↥(complemento (arregloDe f)), f i z ≠ 0 :=
    fun z => mem_complemento_arregloDe.1 z.property i
  constructor
  · intro h
    exact (sOppSide_ker_iff (f i) (hne x) (hne y)).1 (h x y rfl rfl)
  · intro h x' y' hx' hy'
    rw [sOppSide_ker_iff (f i) (hne x') (hne y'), sign_eq_of_mk_eq hx' i, sign_eq_of_mk_eq hy' i]
    exact h

/-- Las dos distancias entre cámaras coinciden a través de `aSignos`. -/
lemma distancia_eq_separacion {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} (hf : B.EsArreglo f)
    (C D : Camara (arregloDe f)) :
    distancia C D = B.separacion (aSignos f C) (aSignos f D) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe D
  classical
  unfold distancia B.separacion arregloDe
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf.2]
  congr 1
  exact Finset.filter_congr fun i _ => separa_ker_iff x y i

/-- Los dos grafos de topes son isomorfos. -/
def isoTopes {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} (hf : B.EsArreglo f) :
    grafoTopes (arregloDe f) ≃g B.grafoTopes f where
  toEquiv := equivCamara f
  map_rel_iff' := by
    intro C D
    simp only [grafoTopes, B.grafoTopes, SimpleGraph.fromRel_adj, equivCamara,
      Equiv.ofBijective_apply, distancia_eq_separacion hf, (aSignos_bijective f).1.ne_iff]

/-- La transitividad en vértices se conserva por isomorfismos de grafos. -/
lemma esVerticeTransitivo_iff {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : EsVerticeTransitivo G ↔ B.VerticeTransitivo G' := by
  constructor
  · intro h u v
    obtain ⟨φ, hφ⟩ := h (e.symm u) (e.symm v)
    exact ⟨(e.symm.trans φ).trans e, by simp [hφ]⟩
  · intro h u v
    obtain ⟨φ, hφ⟩ := h (e u) (e v)
    exact ⟨(e.trans φ).trans e.symm, by simp [hφ]⟩

/-- La suma de las entradas de la inversa de una matriz no cambia al reindexarla. -/
lemma sum_inv_submatrix_equiv {α β K : Type*} [Field K] [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (M : Matrix β β K) :
    ∑ a, ∑ b, (M.submatrix e e)⁻¹ a b = ∑ a, ∑ b, M⁻¹ a b := by
  rw [Matrix.inv_submatrix_equiv]
  simp only [Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e fun a => ∑ b, M⁻¹ a b]
  exact Finset.sum_congr rfl fun a _ => Equiv.sum_comp e fun b => M⁻¹ (e a) b

lemma magnitud_arregloDe {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} (hf : B.EsArreglo f)
    [Fintype (Camara (arregloDe f))] : magnitud (arregloDe f) = B.magnitud f := by
  have hZ : (Matrix.of fun C D : Camara (arregloDe f) => (RatFunc.X : RatFunc ℚ) ^ distancia C D) =
      (Matrix.of fun C' D' : B.Camara f => (RatFunc.X : RatFunc ℚ) ^ B.separacion C' D').submatrix
        (equivCamara f) (equivCamara f) := by
    ext C D
    simp [equivCamara, distancia_eq_separacion hf]
  classical
  unfold magnitud B.magnitud
  rw [hZ]
  exact sum_inv_submatrix_equiv (equivCamara f) _

lemma chi_arregloDe {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} (hf : B.EsArreglo f)
    [Fintype (Camara (arregloDe f))] : chi (arregloDe f) = B.caracteristica f := by
  funext ℓ
  rw [chi, B.caracteristica, magnitud_arregloDe hf]

/-- Para `A = arregloDe f`, las conclusiones de los dos enunciados son equivalentes. -/
lemma puente {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} (hf : B.EsArreglo f)
    [Fintype (Camara (arregloDe f))] :
    ((3 ≤ rango (arregloDe f) → Odd (rango (arregloDe f)) →
        (¬ EsVerticeTransitivo (grafoTopes (arregloDe f)) ↔
          cyclotomic (2 * (arregloDe f).card) ℚ ∣ (magnitud (arregloDe f)).denom)) ∧
      (4 ≤ rango (arregloDe f) → Even (rango (arregloDe f)) →
        (¬ EsVerticeTransitivo (grafoTopes (arregloDe f)) ↔
          cyclotomic (arregloDe f).card ℚ ∣ (magnitud (arregloDe f)).denom)) ∧
      ∃ L : ℕ, ∀ ℓ : ℕ, L ≤ ℓ → 0 ≤ (-1 : ℚ) ^ ℓ * chi (arregloDe f) ℓ) ↔
    ((3 ≤ B.rango f → Odd (B.rango f) →
        (¬ B.VerticeTransitivo (B.grafoTopes f) ↔
          cyclotomic (2 * n) ℚ ∣ (B.magnitud f).denom)) ∧
      (4 ≤ B.rango f → Even (B.rango f) →
        (¬ B.VerticeTransitivo (B.grafoTopes f) ↔
          cyclotomic n ℚ ∣ (B.magnitud f).denom)) ∧
      ∃ L : ℕ, ∀ ℓ : ℕ, L ≤ ℓ → 0 ≤ (-1 : ℚ) ^ ℓ * B.caracteristica f ℓ) := by
  rw [rango_arregloDe, card_arregloDe hf, magnitud_arregloDe hf, chi_arregloDe hf,
    esVerticeTransitivo_iff (isoTopes hf)]

/-- **Equivalencia** de las dos formalizaciones. -/
theorem equivalencia : Conjetura ↔ B.Conjetura := by
  constructor
  · intro h m n f hf
    classical
    let _ : Fintype (Camara (arregloDe f)) := Fintype.ofEquiv _ (equivCamara f).symm
    exact (puente hf).1 (h m (arregloDe f) (finrank_of_mem_arregloDe hf))
  · intro h m A hA _
    obtain ⟨n, f, hf, rfl⟩ := exists_formas A hA
    exact (puente hf).2 (h m n f hf)

end

end Conjeturas.Arxiv26040371801
