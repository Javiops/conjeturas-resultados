import Conjeturas.Arxiv26040371801.Enunciado

/-!
# Refutación de la conjetura de Koizumi–Liu, puntos (1)–(3), tal como está enunciada

## Resultado principal: `refutacion : ¬ Conjetura`

Contraejemplo de `casos/arxiv-2604-03718-01/contraejemplo.json` al punto (2): el arreglo central de
`ℝ⁴` formado por los cinco hiperplanos

  `x₁ = 0`, `x₂ = 0`, `x₃ = 0`, `x₁ + x₂ + x₃ = 0`, `x₄ = 0`

(`n = 5`, rango `r = 4`, `28` cámaras). Su grafo de topes no es regular, luego no es transitivo en
vértices (`no_transitivo`), y `Mag = (28q² - 40q + 28) / ((q + 1)³(q⁴ + 1))` (`magnitud_arreglo`),
de modo que el denominador reducido divide a `(q + 1)³(q⁴ + 1)`, que no es divisible por `Φ₅`
(`cyclotomic_cinco_not_dvd`).

Esquema de la prueba:

* *Cámaras.* El signo de cada forma lineal es constante en cada componente conexa del complemento,
  y dos puntos con los mismos signos se unen por un segmento que no corta a ningún hiperplano. Por
  eso las cámaras están en biyección con los vectores de signos realizables, que aquí son los `28`
  vectores de `{+,-}⁵` distintos de `+++-·` y `---+·` (`tabla`, con un punto entero `testigo` en
  cada cámara). Un hiperplano separa dos cámaras si y solo si sus signos difieren, luego `d(C, D)`
  es la distancia de Hamming entre las filas de la tabla (`EsCarta`).
* *Transitividad.* Un automorfismo conserva el número de vecinos, y las filas `0` y `1` de la tabla
  tienen `4` y `5` filas a distancia `1`.
* *Magnitud.* `Z = (q ^ d(C, D))` es la identidad en `q = 0`, luego es invertible sobre `ℚ(q)`. Si
  un vector de polinomios `w` cumple `Z w = Q · (1, …, 1)`, entonces `Mag = (∑ w) / Q`
  (`sum_inv_eq_div`). Aquí `w` vale `q² - q + 1` en las cámaras con `4` vecinas y `(q - 1)²` en las
  que tienen `5`, y `Q = (q + 1)³(q⁴ + 1)`. Las identidades `Z w = Q · (1, …, 1)` y `∑ w = 28q² -
  40q + 28` se comprueban sobre listas de coeficientes enteros (`filaLista`).
* *Ciclotómico.* El resto de `(q + 1)³(q⁴ + 1)` entre `Φ₅ = q⁴ + q³ + q² + q + 1` es
  `3q² + 5q + 3 ≠ 0`.

Las comprobaciones finitas (signos de los puntos testigo, inyectividad y exhaustividad de la tabla,
número de vecinos y coeficientes de `Z w`) se hacen con `decide`, es decir, las evalúa el núcleo
de Lean.

## Resultado adicional: `refutacion_irreducible`

El arreglo anterior es reducible (`arreglo_no_irreducible`): es el producto de cuatro planos
genéricos de `ℝ³` por un hiperplano de `ℝ¹`. `Conjetura` no pide irreducibilidad, igual que el
enunciado original. Por si la fuente la supone implícitamente, se demuestra además que el
punto (2) falla para un arreglo esencial e irreducible (`EsIrreducible`: ninguna partición en dos
subarreglos no vacíos tiene rangos que sumen el rango total), el de los seis hiperplanos de `ℝ⁴`

  `x₁ = 0`, `x₂ = 0`, `x₃ = 0`, `x₄ = 0`, `x₁ + x₂ + x₃ = 0`, `x₁ + x₂ + x₃ + x₄ = 0`

(`n = 6`, `r = 4`, `42` cámaras; es el de `ataque_corta/contraejemplo_irreducible.json`). Su grafo
de topes tampoco es regular (`Irr.no_transitivo`) y
`Mag = (42q⁶ + 64q⁵ + 38q⁴ + 38q² + 64q + 42) / ((q + 1)⁴(q⁴ + 1)(q² + q + 1)²)`
(`Irr.magnitud_arreglo`), cuyo denominador no es divisible por `Φ₆ = q² - q + 1`
(`Irr.cyclotomic_seis_not_dvd`). La prueba sigue el mismo esquema, con dos diferencias: la
ponderación que se usa tiene denominador `Φ₆ · (q + 1)⁴(q⁴ + 1)(q² + q + 1)²` y el factor `Φ₆` se
cancela al sumar; y la irreducibilidad se deduce de que toda partición de los hiperplanos corta a
una de las dependencias `n₁ + n₂ + n₃ = n₅` o `n₄ + n₅ = n₆` entre los vectores normales
(`esIrreducible_of_dependencias`).

Los puntos (1) y (3) de la conjetura no se tratan en este archivo.
-/

namespace Conjeturas.Arxiv26040371801

open Polynomial
open scoped Matrix

noncomputable section

/-! ### Lados de un hiperplano -/

/-- El producto de dos reales no nulos es negativo si y solo si tienen signos distintos. -/
lemma mul_neg_iff_not_pos_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b < 0 ↔ ¬(0 < a ↔ 0 < b) := by
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · simp [not_lt.2 ha.le, not_lt.2 hb.le, not_lt.2 (mul_pos_of_neg_of_neg ha hb).le]
  · simp [not_lt.2 ha.le, hb, mul_neg_of_neg_of_pos ha hb]
  · simp [ha, not_lt.2 hb.le, mul_neg_of_pos_of_neg ha hb]
  · simp [ha, hb, not_lt.2 (mul_pos ha hb).le]

/-- Dos puntos fuera del hiperplano `ker g` están estrictamente en lados opuestos de él si y solo
si `g` toma en ellos valores de signos distintos. -/
lemma sOppSide_ker_iff_mul_neg {V : Type*} [AddCommGroup V] [Module ℝ V] (g : Module.Dual ℝ V)
    {x y : V} (hx : g x ≠ 0) (hy : g y ≠ 0) :
    (LinearMap.ker g).toAffineSubspace.SOppSide x y ↔ g x * g y < 0 := by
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

/-! ### El arreglo definido por una familia de formas lineales y sus cámaras -/

section Arreglo

variable {m n : ℕ}

open Classical in
/-- El arreglo `{ker (f i)}` definido por una familia de formas lineales `f`. -/
def arregloNucleos (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) : Finset (Submodule ℝ (Fin m → ℝ)) :=
  Finset.univ.image fun i => LinearMap.ker (f i)

lemma mem_arregloNucleos {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} {H : Submodule ℝ (Fin m → ℝ)} :
    H ∈ arregloNucleos f ↔ ∃ i, LinearMap.ker (f i) = H := by
  simp [arregloNucleos]

lemma mem_complemento_arregloNucleos {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} {x : Fin m → ℝ} :
    x ∈ complemento (arregloNucleos f) ↔ ∀ i, f i x ≠ 0 := by
  simp [complemento, arregloNucleos]

lemma card_arregloNucleos {f : Fin n → Module.Dual ℝ (Fin m → ℝ)}
    (hf : Function.Injective fun i => LinearMap.ker (f i)) : (arregloNucleos f).card = n := by
  rw [arregloNucleos, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

lemma finrank_of_mem_arregloNucleos {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} (hf : ∀ i, f i ≠ 0) :
    ∀ H ∈ arregloNucleos f, Module.finrank ℝ H + 1 = m := by
  intro H hH
  obtain ⟨i, rfl⟩ := mem_arregloNucleos.1 hH
  rw [Module.Dual.finrank_ker_add_one_of_ne_zero (hf i), Module.finrank_fin_fun]

lemma rango_arregloNucleos (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) :
    rango (arregloNucleos f) =
      Module.finrank ℝ ((Fin m → ℝ) ⧸ (⨅ i, LinearMap.ker (f i))) := by
  have h : (⨅ H ∈ arregloNucleos f, H) = ⨅ i, LinearMap.ker (f i) := by
    rw [arregloNucleos, Finset.iInf_finset_image]
    simp
  unfold rango
  rw [h]

/-- En cada componente conexa del complemento, el signo de cada forma `f i` es constante. -/
lemma pos_iff_of_mk_eq {f : Fin n → Module.Dual ℝ (Fin m → ℝ)}
    {x y : ↥(complemento (arregloNucleos f))}
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y) (i : Fin n) :
    0 < f i x ↔ 0 < f i y := by
  have hcont : Continuous fun z : ↥(complemento (arregloNucleos f)) => SignType.sign (f i z) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    exact ContinuousAt.comp (f := fun z : ↥(complemento (arregloNucleos f)) => f i z)
      (continuousAt_sign_of_ne_zero (mem_complemento_arregloNucleos.1 z.property i))
      ((f i).continuous_of_finiteDimensional.comp continuous_subtypeVal).continuousAt
  have hs : SignType.sign (f i x) = SignType.sign (f i y) :=
    isPreconnected_connectedComponent.constant hcont.continuousOn
      (ConnectedComponents.coe_eq_coe'.1 h) mem_connectedComponent
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, hs]

/-- Dos puntos del complemento en los que todas las formas tienen el mismo signo están en la misma
componente conexa: el segmento que los une no corta a ningún hiperplano. -/
lemma mk_eq_of_pos_iff {f : Fin n → Module.Dual ℝ (Fin m → ℝ)}
    {x y : ↥(complemento (arregloNucleos f))} (h : ∀ i, 0 < f i x ↔ 0 < f i y) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  have hseg : segment ℝ (x : Fin m → ℝ) y ⊆ complemento (arregloNucleos f) := by
    intro z hz
    rw [mem_complemento_arregloNucleos]
    intro i
    rcases (mem_complemento_arregloNucleos.1 x.property i).lt_or_gt with hx | hx
    · have hy : f i y < 0 :=
        lt_of_le_of_ne (not_lt.1 fun hy => not_lt.2 hx.le ((h i).2 hy))
          (mem_complemento_arregloNucleos.1 y.property i)
      exact ((convex_halfSpace_lt (f i).isLinear 0).segment_subset hx hy hz).ne
    · exact ((convex_halfSpace_gt (f i).isLinear 0).segment_subset hx ((h i).1 hx) hz).ne'
  have hpre : IsPreconnected
      (Subtype.val ⁻¹' segment ℝ (x : Fin m → ℝ) y : Set ↥(complemento (arregloNucleos f))) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 hseg]
    exact (convex_segment _ _).isPreconnected
  rw [ConnectedComponents.coe_eq_coe']
  exact hpre.subset_connectedComponent (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)

/-- `ker (f i)` separa las cámaras de `x` y de `y` si y solo si `f i` tiene signos distintos en
`x` y en `y`. -/
lemma separa_ker_iff_pos {f : Fin n → Module.Dual ℝ (Fin m → ℝ)}
    (x y : ↥(complemento (arregloNucleos f))) (i : Fin n) :
    Separa (LinearMap.ker (f i)) (ConnectedComponents.mk x) (ConnectedComponents.mk y) ↔
      ¬(0 < f i x ↔ 0 < f i y) := by
  have hne : ∀ z : ↥(complemento (arregloNucleos f)), f i z ≠ 0 :=
    fun z => mem_complemento_arregloNucleos.1 z.property i
  constructor
  · intro h
    exact (mul_neg_iff_not_pos_iff (hne x) (hne y)).1
      ((sOppSide_ker_iff_mul_neg (f i) (hne x) (hne y)).1 (h x y rfl rfl))
  · intro h x' y' hx' hy'
    rw [sOppSide_ker_iff_mul_neg (f i) (hne x') (hne y'),
      mul_neg_iff_not_pos_iff (hne x') (hne y'), pos_iff_of_mk_eq hx' i, pos_iff_of_mk_eq hy' i]
    exact h

/-- `d(C, D)` es el número de formas que tienen signos distintos en un punto de `C` y en uno de
`D`. -/
lemma distancia_mk {f : Fin n → Module.Dual ℝ (Fin m → ℝ)}
    (hf : Function.Injective fun i => LinearMap.ker (f i))
    (x y : ↥(complemento (arregloNucleos f))) :
    distancia (ConnectedComponents.mk x) (ConnectedComponents.mk y) =
      (Finset.univ.filter fun i => ¬(0 < f i x ↔ 0 < f i y)).card := by
  classical
  unfold distancia arregloNucleos
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf]
  congr 1
  exact Finset.filter_congr fun i _ => separa_ker_iff_pos x y i

/-- `tabla` y `pt` son una carta de las cámaras del arreglo `{ker (f i)}`: las filas de `tabla`
son, sin repetición, los vectores de signos (`true` = positivo) de los puntos del complemento, y
`pt t` es un punto con el vector de signos de la fila `t`. -/
structure EsCarta {N : ℕ} (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) (tabla : Fin N → Fin n → Bool)
    (pt : Fin N → Fin m → ℝ) : Prop where
  /-- Los hiperplanos `ker (f i)` son distintos dos a dos. -/
  nucleos : Function.Injective fun i => LinearMap.ker (f i)
  /-- `pt t` no está en ningún hiperplano. -/
  no_nulo : ∀ t i, f i (pt t) ≠ 0
  /-- El vector de signos de `pt t` es la fila `t`. -/
  signo : ∀ t i, 0 < f i (pt t) ↔ tabla t i = true
  /-- Filas distintas son vectores de signos distintos. -/
  inyectiva : Function.Injective tabla
  /-- Todo punto del complemento tiene el vector de signos de alguna fila. -/
  cubre : ∀ x : Fin m → ℝ, (∀ i, f i x ≠ 0) → ∃ t, ∀ i, 0 < f i x ↔ tabla t i = true

namespace EsCarta

variable {N : ℕ} {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} {tabla : Fin N → Fin n → Bool}
  {pt : Fin N → Fin m → ℝ}

/-- La cámara que contiene a `pt t`. -/
def camara (h : EsCarta f tabla pt) (t : Fin N) : Camara (arregloNucleos f) :=
  ConnectedComponents.mk ⟨pt t, mem_complemento_arregloNucleos.2 (h.no_nulo t)⟩

lemma camara_injective (h : EsCarta f tabla pt) : Function.Injective h.camara := by
  intro s t hst
  refine h.inyectiva (funext fun i => ?_)
  have hpos := pos_iff_of_mk_eq hst i
  exact Bool.coe_iff_coe.1 ((h.signo s i).symm.trans (hpos.trans (h.signo t i)))

lemma camara_surjective (h : EsCarta f tabla pt) : Function.Surjective h.camara := by
  intro C
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨t, ht⟩ := h.cubre x (mem_complemento_arregloNucleos.1 x.property)
  exact ⟨t, mk_eq_of_pos_iff fun i => (h.signo t i).trans (ht i).symm⟩

/-- La biyección entre las filas de la tabla y las cámaras. -/
def equivCamara (h : EsCarta f tabla pt) : Fin N ≃ Camara (arregloNucleos f) :=
  Equiv.ofBijective h.camara ⟨h.camara_injective, h.camara_surjective⟩

lemma equivCamara_apply (h : EsCarta f tabla pt) (t : Fin N) : h.equivCamara t = h.camara t :=
  rfl

/-- La distancia entre dos cámaras es la distancia de Hamming entre sus filas. -/
lemma distancia_camara (h : EsCarta f tabla pt) (s t : Fin N) :
    distancia (h.camara s) (h.camara t) = hammingDist (tabla s) (tabla t) := by
  refine (distancia_mk h.nucleos _ _).trans ?_
  unfold hammingDist
  congr 1
  exact Finset.filter_congr fun i _ =>
    not_congr ((iff_congr (h.signo s i) (h.signo t i)).trans Bool.coe_iff_coe)

/-- Dos cámaras son adyacentes en el grafo de topes si y solo si sus filas están a distancia de
Hamming `1`. -/
lemma adj_camara_iff (h : EsCarta f tabla pt) (s t : Fin N) :
    (grafoTopes (arregloNucleos f)).Adj (h.camara s) (h.camara t) ↔
      hammingDist (tabla s) (tabla t) = 1 := by
  simp only [grafoTopes, SimpleGraph.fromRel_adj, h.distancia_camara]
  constructor
  · rintro ⟨-, h1 | h1⟩
    · exact h1
    · rwa [hammingDist_comm]
  · intro h1
    refine ⟨fun heq => ?_, Or.inl h1⟩
    rw [h.camara_injective heq, hammingDist_self] at h1
    exact zero_ne_one h1

/-- Si el grafo de topes es transitivo en vértices, todas las filas tienen el mismo número de filas
a distancia de Hamming `1`. -/
lemma card_vecinos_eq_of_transitivo (h : EsCarta f tabla pt)
    (hvt : EsVerticeTransitivo (grafoTopes (arregloNucleos f))) (s t : Fin N) :
    (Finset.univ.filter fun u => hammingDist (tabla s) (tabla u) = 1).card =
      (Finset.univ.filter fun u => hammingDist (tabla t) (tabla u) = 1).card := by
  obtain ⟨φ, hφ⟩ := hvt (h.camara s) (h.camara t)
  refine Finset.card_equiv ((h.equivCamara.trans φ.toEquiv).trans h.equivCamara.symm) fun u => ?_
  have hψ : h.camara (((h.equivCamara.trans φ.toEquiv).trans h.equivCamara.symm) u) =
      φ (h.camara u) := h.equivCamara.apply_symm_apply _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← h.adj_camara_iff, ← h.adj_camara_iff, hψ, ← hφ, φ.map_adj_iff]

end EsCarta

end Arreglo

/-! ### La magnitud a partir de una ponderación polinómica -/

/-- La suma de las entradas de la inversa de una matriz no cambia al reindexarla. -/
lemma sum_inv_submatrix {α β K : Type*} [Field K] [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (M : Matrix β β K) :
    ∑ a, ∑ b, (M.submatrix e e)⁻¹ a b = ∑ a, ∑ b, M⁻¹ a b := by
  rw [Matrix.inv_submatrix_equiv]
  simp only [Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e fun a => ∑ b, M⁻¹ a b]
  exact Finset.sum_congr rfl fun a _ => Equiv.sum_comp e fun b => M⁻¹ (e a) b

/-- La magnitud de un arreglo con una carta es la suma de las entradas de la inversa de la matriz
`(q ^ d(s, t))`, donde `d` es la distancia de Hamming entre las filas de la tabla. -/
lemma EsCarta.magnitud_eq {m n N : ℕ} {f : Fin n → Module.Dual ℝ (Fin m → ℝ)}
    {tabla : Fin N → Fin n → Bool} {pt : Fin N → Fin m → ℝ} (h : EsCarta f tabla pt)
    [Fintype (Camara (arregloNucleos f))] :
    magnitud (arregloNucleos f) = ∑ s, ∑ t, (Matrix.of fun s t : Fin N =>
      (RatFunc.X : RatFunc ℚ) ^ hammingDist (tabla s) (tabla t))⁻¹ s t := by
  have hZ : (Matrix.of fun s t : Fin N =>
      (RatFunc.X : RatFunc ℚ) ^ hammingDist (tabla s) (tabla t)) =
      (Matrix.of fun C D : Camara (arregloNucleos f) =>
        (RatFunc.X : RatFunc ℚ) ^ distancia C D).submatrix h.equivCamara h.equivCamara := by
    ext s t
    simp [h.equivCamara_apply, h.distancia_camara]
  classical
  unfold magnitud
  rw [hZ]
  exact (sum_inv_submatrix h.equivCamara _).symm

/-- Sea `d` con `d s t = 0 ↔ s = t`, de modo que `Z = (q ^ d s t)` es la identidad en `q = 0` y es
invertible sobre `ℚ(q)`. Si un vector de polinomios `w` cumple `Z w = (Q, …, Q)` con `Q ≠ 0`,
entonces la suma de las entradas de `Z⁻¹` es `(∑ w) / Q`. -/
lemma sum_inv_eq_div {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℕ)
    (hd : ∀ s t, d s t = 0 ↔ s = t) (w : ι → ℚ[X]) (Q : ℚ[X]) (hQ : Q ≠ 0)
    (hw : ∀ s, ∑ t, X ^ d s t * w t = Q) :
    ∑ s, ∑ t, (Matrix.of fun s t : ι => (RatFunc.X : RatFunc ℚ) ^ d s t)⁻¹ s t =
      algebraMap ℚ[X] (RatFunc ℚ) (∑ s, w s) / algebraMap ℚ[X] (RatFunc ℚ) Q := by
  have ha : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) :=
    IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have hZ : (Matrix.of fun s t : ι => (RatFunc.X : RatFunc ℚ) ^ d s t) =
      (algebraMap ℚ[X] (RatFunc ℚ)).mapMatrix (Matrix.of fun s t : ι => (X : ℚ[X]) ^ d s t) := by
    ext s t
    simp
  -- `Z` es la identidad en `q = 0`, luego `det Z ≠ 0`.
  have hdet₀ : (Matrix.of fun s t : ι => (X : ℚ[X]) ^ d s t).det ≠ 0 := by
    intro h0
    have h1 : (Polynomial.evalRingHom (0 : ℚ))
        (Matrix.of fun s t : ι => (X : ℚ[X]) ^ d s t).det = 1 := by
      rw [RingHom.map_det]
      have hI : (Polynomial.evalRingHom (0 : ℚ)).mapMatrix
          (Matrix.of fun s t : ι => (X : ℚ[X]) ^ d s t) = 1 := by
        ext s t
        rw [Matrix.one_apply]
        by_cases hst : s = t
        · subst hst
          simp [(hd s s).2 rfl]
        · simp [hst, (hd s t).not.2 hst]
      rw [hI, Matrix.det_one]
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  rw [hZ]
  set Z := (algebraMap ℚ[X] (RatFunc ℚ)).mapMatrix (Matrix.of fun s t : ι => (X : ℚ[X]) ^ d s t)
    with hZdef
  have hdet : IsUnit Z.det := by
    rw [hZdef, ← RingHom.map_det, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ ha).2 hdet₀
  -- `Z w = (Q, …, Q)` sobre `ℚ(q)`, luego `w = Z⁻¹ (Q, …, Q)`.
  have hZw : Z *ᵥ (fun t => algebraMap ℚ[X] (RatFunc ℚ) (w t)) =
      fun _ => algebraMap ℚ[X] (RatFunc ℚ) Q := by
    funext s
    rw [← hw s, map_sum]
    simp [hZdef, Matrix.mulVec, dotProduct]
  have hsol : (fun t => algebraMap ℚ[X] (RatFunc ℚ) (w t)) =
      Z⁻¹ *ᵥ (fun _ => algebraMap ℚ[X] (RatFunc ℚ) Q) := by
    rw [← hZw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hsum : (∑ s, ∑ t, Z⁻¹ s t) * algebraMap ℚ[X] (RatFunc ℚ) Q =
      algebraMap ℚ[X] (RatFunc ℚ) (∑ s, w s) := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    exact (congrFun hsol s).symm
  rw [eq_div_iff ((map_ne_zero_iff _ ha).2 hQ), hsum]

/-- Si `w` es un vector de polinomios con `Z w = (Q, …, Q)` y `Q ≠ 0`, donde `Z = (q ^ d(s, t))`
es la matriz de un arreglo con una carta, entonces la magnitud del arreglo es `(∑ w) / Q`. -/
theorem EsCarta.magnitud_eq_div {m n N : ℕ} {f : Fin n → Module.Dual ℝ (Fin m → ℝ)}
    {tabla : Fin N → Fin n → Bool} {pt : Fin N → Fin m → ℝ} (h : EsCarta f tabla pt)
    [Fintype (Camara (arregloNucleos f))] (w : Fin N → ℚ[X]) (Q : ℚ[X]) (hQ : Q ≠ 0)
    (hw : ∀ s, ∑ t, X ^ hammingDist (tabla s) (tabla t) * w t = Q) :
    magnitud (arregloNucleos f) =
      algebraMap ℚ[X] (RatFunc ℚ) (∑ s, w s) / algebraMap ℚ[X] (RatFunc ℚ) Q := by
  rw [h.magnitud_eq]
  exact sum_inv_eq_div (fun s t => hammingDist (tabla s) (tabla t))
    (fun s t => hammingDist_eq_zero.trans h.inyectiva.eq_iff) w Q hQ hw

/-! ### Polinomios dados por listas de coeficientes enteros -/

/-- El polinomio cuyos coeficientes, en grado creciente, son los enteros de la lista. -/
def polLista : List ℤ → ℚ[X]
  | [] => 0
  | a :: l => (a : ℚ[X]) + X * polLista l

/-- Suma de dos listas de coeficientes. -/
def sumaLista : List ℤ → List ℤ → List ℤ
  | [], l' => l'
  | a :: l, [] => a :: l
  | a :: l, b :: l' => (a + b) :: sumaLista l l'

lemma polLista_sumaLista (l l' : List ℤ) :
    polLista (sumaLista l l') = polLista l + polLista l' := by
  induction l generalizing l' with
  | nil => simp [sumaLista, polLista]
  | cons a l ih =>
    cases l' with
    | nil => simp [sumaLista, polLista]
    | cons b l' =>
      simp only [sumaLista, polLista, ih, Int.cast_add]
      ring

lemma polLista_replicate_append (k : ℕ) (l : List ℤ) :
    polLista (List.replicate k 0 ++ l) = X ^ k * polLista l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, polLista, ih, Int.cast_zero, zero_add, pow_succ]
    ring

/-- Lista de coeficientes de `∑ t, X ^ d t * polLista (W t)`. -/
def filaLista {N : ℕ} (d : Fin N → ℕ) (W : Fin N → List ℤ) : List ℤ :=
  (List.finRange N).foldr (fun t acc => sumaLista (List.replicate (d t) 0 ++ W t) acc) []

lemma polLista_filaLista {N : ℕ} (d : Fin N → ℕ) (W : Fin N → List ℤ) :
    polLista (filaLista d W) = ∑ t, X ^ d t * polLista (W t) := by
  rw [Fin.sum_univ_def, filaLista]
  induction List.finRange N with
  | nil => simp [polLista]
  | cons t l ih => simp [polLista_sumaLista, polLista_replicate_append, ih]

/-- Versión de `EsCarta.magnitud_eq_div` con la ponderación `W` dada por listas de coeficientes:
las identidades `Z w = (Q, …, Q)` y `∑ w = P` se comprueban sobre las listas. -/
theorem EsCarta.magnitud_eq_div_of_listas {m n N : ℕ} {f : Fin n → Module.Dual ℝ (Fin m → ℝ)}
    {tabla : Fin N → Fin n → Bool} {pt : Fin N → Fin m → ℝ} (h : EsCarta f tabla pt)
    [Fintype (Camara (arregloNucleos f))] (W : Fin N → List ℤ) (Q P : List ℤ)
    (hQ : polLista Q ≠ 0)
    (hfila : ∀ s, filaLista (fun t => hammingDist (tabla s) (tabla t)) W = Q)
    (hsuma : filaLista (fun _ => 0) W = P) :
    magnitud (arregloNucleos f) =
      algebraMap ℚ[X] (RatFunc ℚ) (polLista P) / algebraMap ℚ[X] (RatFunc ℚ) (polLista Q) := by
  have hP : ∑ s, polLista (W s) = polLista P := by
    rw [← hsuma, polLista_filaLista]
    simp
  rw [h.magnitud_eq_div (fun t => polLista (W t)) (polLista Q) hQ
    (fun s => by rw [← hfila s, polLista_filaLista]), hP]

/-! ### Formas lineales con coeficientes enteros -/

section Enteros

variable {m n : ℕ}

/-- La forma lineal `x ↦ ∑ k, c k * x k` de `ℝ^m`, con coeficientes enteros `c`. -/
def formaDe (c : Fin m → ℤ) : Module.Dual ℝ (Fin m → ℝ) where
  toFun x := ∑ k, (c k : ℝ) * x k
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

lemma formaDe_apply (c : Fin m → ℤ) (x : Fin m → ℝ) : formaDe c x = ∑ k, (c k : ℝ) * x k :=
  rfl

lemma formaDe_intCast (c z : Fin m → ℤ) :
    formaDe c (fun k => (z k : ℝ)) = ((∑ k, c k * z k : ℤ) : ℝ) := by
  rw [formaDe_apply]
  push_cast
  rfl

lemma formaDe_single (c : Fin m → ℤ) (k : Fin m) : formaDe c (Pi.single k 1) = c k := by
  rw [formaDe_apply]
  simp [Pi.single_apply]

lemma formaDe_ne_zero {c : Fin m → ℤ} (hc : ∃ k, c k ≠ 0) : formaDe c ≠ 0 := by
  obtain ⟨k, hk⟩ := hc
  intro h0
  have h1 : formaDe c (Pi.single k 1) = 0 := by rw [h0]; rfl
  rw [formaDe_single] at h1
  exact hk (by exact_mod_cast h1)

/-- Si las filas de `c` tienen ceros en posiciones distintas, sus núcleos son distintos. -/
lemma ker_formaDe_injective {c : Fin n → Fin m → ℤ}
    (hc : ∀ i j, (∀ k, c i k = 0 ↔ c j k = 0) → i = j) :
    Function.Injective fun i => LinearMap.ker (formaDe (c i)) := by
  intro i j hij
  have hij' : LinearMap.ker (formaDe (c i)) = LinearMap.ker (formaDe (c j)) := hij
  have hmem : ∀ (l : Fin n) (k : Fin m),
      c l k = 0 ↔ (Pi.single k 1 : Fin m → ℝ) ∈ LinearMap.ker (formaDe (c l)) := by
    intro l k
    rw [LinearMap.mem_ker, formaDe_single]
    exact Int.cast_eq_zero.symm
  exact hc i j fun k => by rw [hmem i, hmem j, hij']

/-- Si entre las filas de `c` están todos los vectores coordenados, la intersección de los núcleos
es `0` y el rango del arreglo es `m`. -/
lemma finrank_quotient_iInf_ker_formaDe {c : Fin n → Fin m → ℤ}
    (hc : ∀ k : Fin m, ∃ i, ∀ k', c i k' = if k' = k then 1 else 0) :
    Module.finrank ℝ ((Fin m → ℝ) ⧸ (⨅ i, LinearMap.ker (formaDe (c i)))) = m := by
  have hbot : (⨅ i, LinearMap.ker (formaDe (c i))) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_iInf] at hx
    rw [Submodule.mem_bot]
    funext k
    obtain ⟨i, hi⟩ := hc k
    have hxi := hx i
    rw [LinearMap.mem_ker, formaDe_apply] at hxi
    simpa [hi] using hxi
  have hfin := (⊥ : Submodule ℝ (Fin m → ℝ)).finrank_quotient_add_finrank
  rw [finrank_bot, add_zero, Module.finrank_fin_fun] at hfin
  rw [hbot, hfin]

/-- Una carta dada por datos enteros: los signos de los puntos testigo `z t` se comprueban sobre
`ℤ`. -/
theorem esCarta_of_enteros {N : ℕ} {c : Fin n → Fin m → ℤ} {tabla : Fin N → Fin n → Bool}
    {z : Fin N → Fin m → ℤ} (hc : ∀ i j, (∀ k, c i k = 0 ↔ c j k = 0) → i = j)
    (hz : ∀ t i, ∑ k, c i k * z t k ≠ 0 ∧ (0 < ∑ k, c i k * z t k ↔ tabla t i = true))
    (htabla : ∀ s t, (∀ i, tabla s i = tabla t i) → s = t)
    (hcubre : ∀ x : Fin m → ℝ, (∀ i, formaDe (c i) x ≠ 0) →
      ∃ t, ∀ i, 0 < formaDe (c i) x ↔ tabla t i = true) :
    EsCarta (fun i => formaDe (c i)) tabla (fun t k => (z t k : ℝ)) where
  nucleos := ker_formaDe_injective hc
  no_nulo t i := by
    show formaDe (c i) (fun k => (z t k : ℝ)) ≠ 0
    rw [formaDe_intCast]
    exact_mod_cast (hz t i).1
  signo t i := by
    show 0 < formaDe (c i) (fun k => (z t k : ℝ)) ↔ tabla t i = true
    rw [formaDe_intCast, Int.cast_pos]
    exact (hz t i).2
  inyectiva s t hst := htabla s t fun i => congrFun hst i
  cubre := hcubre

/-- `1` o `-1`. -/
def signoZ (b : Bool) : ℤ := if b then 1 else -1

end Enteros

/-! ### El contraejemplo: cuatro planos genéricos de `ℝ³` por un hiperplano de `ℝ¹` -/

/-- Vectores normales de los cinco hiperplanos `x₁ = 0`, `x₂ = 0`, `x₃ = 0`, `x₁ + x₂ + x₃ = 0`,
`x₄ = 0` de `ℝ⁴`. -/
def normales : Fin 5 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 1]]

/-- El arreglo del contraejemplo. -/
abbrev arreglo : Finset (Submodule ℝ (Fin 4 → ℝ)) :=
  arregloNucleos fun i => formaDe (normales i)

/-- Los `28` vectores de signos realizables, codificados en binario (el bit `i` es el signo de la
forma `i`): todos los números de `0` a `31` salvo `7`, `8`, `23` y `24`, que son los vectores
`+++-·` y `---+·`. -/
def codigos : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29,
    30, 31]

/-- `tabla t i` es el signo (`true` = positivo) de la forma `i` en la cámara `t`. -/
def tabla (t : Fin 28) (i : Fin 5) : Bool :=
  (codigos.getD t 0 / 2 ^ (i : ℕ)) % 2 == 1

/-- Un punto entero de la cámara `t`: `xₖ = ±3` si el signo de `xₖ` es el de `x₁ + x₂ + x₃`, y
`xₖ = ±1` si no (`k = 1, 2, 3`); `x₄ = ±1`. -/
def testigo (t : Fin 28) : Fin 4 → ℤ :=
  ![signoZ (tabla t 0) * (if tabla t 0 = tabla t 3 then 3 else 1),
    signoZ (tabla t 1) * (if tabla t 1 = tabla t 3 then 3 else 1),
    signoZ (tabla t 2) * (if tabla t 2 = tabla t 3 then 3 else 1),
    signoZ (tabla t 4)]

/-- Los vectores normales tienen ceros en posiciones distintas. -/
lemma normales_patron : ∀ i j : Fin 5, (∀ k, normales i k = 0 ↔ normales j k = 0) → i = j := by
  decide

lemma normales_ne_zero : ∀ i : Fin 5, ∃ k, normales i k ≠ 0 := by
  decide

lemma normales_coordenados :
    ∀ k : Fin 4, ∃ i : Fin 5, ∀ k', normales i k' = if k' = k then 1 else 0 := by
  decide

/-- Cada punto testigo está fuera de los cinco hiperplanos y tiene los signos de su fila. -/
lemma testigo_signo : ∀ (t : Fin 28) (i : Fin 5), ∑ k, normales i k * testigo t k ≠ 0 ∧
    (0 < ∑ k, normales i k * testigo t k ↔ tabla t i = true) := by
  decide

lemma tabla_inyectiva : ∀ s t : Fin 28, (∀ i, tabla s i = tabla t i) → s = t := by
  decide

/-- Todo vector de signos distinto de `+++-·` y de `---+·` es una fila de la tabla. -/
lemma tabla_cubre : ∀ σ : Fin 5 → Bool, ((σ 0 && σ 1 && σ 2) = true → σ 3 = true) →
    ((!σ 0 && !σ 1 && !σ 2) = true → σ 3 = false) → ∃ t : Fin 28, tabla t = σ := by
  decide

/-- La tabla y los puntos testigo son una carta de las cámaras del arreglo. -/
theorem carta : EsCarta (fun i => formaDe (normales i)) tabla (fun t k => (testigo t k : ℝ)) := by
  refine esCarta_of_enteros normales_patron testigo_signo tabla_inyectiva fun x _ => ?_
  -- La cuarta forma es la suma de las tres primeras.
  have hsuma : formaDe (normales 3) x =
      formaDe (normales 0) x + formaDe (normales 1) x + formaDe (normales 2) x := by
    simp [formaDe_apply, Fin.sum_univ_four, normales]
  obtain ⟨t, ht⟩ := tabla_cubre (fun i => decide (0 < formaDe (normales i) x))
    (by simp only [Bool.and_eq_true, decide_eq_true_eq, and_imp]; intro ha hb hc; linarith)
    (by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, and_imp]
      intro ha hb hc
      linarith)
  exact ⟨t, fun i => by rw [ht, decide_eq_true_eq]⟩

/-- Las cámaras del arreglo, enumeradas por la carta. -/
instance : Fintype (Camara arreglo) := Fintype.ofEquiv _ carta.equivCamara

lemma card_camaras : Fintype.card (Camara arreglo) = 28 :=
  (Fintype.card_congr carta.equivCamara).symm.trans (Fintype.card_fin 28)

lemma arreglo_hiperplanos : ∀ H ∈ arreglo, Module.finrank ℝ H + 1 = 4 :=
  finrank_of_mem_arregloNucleos fun i => formaDe_ne_zero (normales_ne_zero i)

lemma card_arreglo : arreglo.card = 5 :=
  card_arregloNucleos carta.nucleos

lemma rango_arreglo : rango arreglo = 4 := by
  rw [rango_arregloNucleos, finrank_quotient_iInf_ker_formaDe normales_coordenados]

/-- Las filas `0` (`-----`) y `1` (`+----`) tienen `4` y `5` filas a distancia `1`, así que el
grafo de topes no es regular y, por tanto, no es transitivo en vértices. -/
theorem no_transitivo : ¬ EsVerticeTransitivo (grafoTopes arreglo) := by
  intro hvt
  have h := carta.card_vecinos_eq_of_transitivo hvt 0 1
  revert h
  decide

/-- Clase de la cámara `t`: `true` si, de `x₁, x₂, x₃`, exactamente dos tienen el signo de
`x₁ + x₂ + x₃` (es decir, si el número de positivos entre `x₁, x₂, x₃` es uno más que el de
positivos en `x₁ + x₂ + x₃`). -/
def clase (t : Fin 28) : Bool :=
  (tabla t 0).toNat + (tabla t 1).toNat + (tabla t 2).toNat == (tabla t 3).toNat + 1

/-- Las cámaras de clase `true` tienen `5` cámaras vecinas y las de clase `false` tienen `4`. -/
lemma card_vecinas : ∀ t : Fin 28,
    (Finset.univ.filter fun u => hammingDist (tabla t) (tabla u) = 1).card =
      if clase t then 5 else 4 := by
  decide

/-- Ponderación (coeficientes en grado creciente): `q² - q + 1` en las cámaras con `4` vecinas y
`(q - 1)²` en las que tienen `5`. -/
def pesos (t : Fin 28) : List ℤ :=
  if clase t then [1, -2, 1] else [1, -1, 1]

/-- `Z w = (q + 1)³(q⁴ + 1) · (1, …, 1)`, en coeficientes. -/
lemma fila_pesos : ∀ s : Fin 28,
    filaLista (fun t => hammingDist (tabla s) (tabla t)) pesos = [1, 3, 3, 1, 1, 3, 3, 1] := by
  decide

/-- `∑ w = 28q² - 40q + 28`, en coeficientes. -/
lemma suma_pesos : filaLista (fun _ : Fin 28 => 0) pesos = [28, -40, 28] := by
  decide

/-- `(q + 1)³(q⁴ + 1)`. -/
def denominador : ℚ[X] := (X + 1) ^ 3 * (X ^ 4 + 1)

lemma denominador_ne_zero : denominador ≠ 0 := by
  intro h0
  have h1 := congrArg (Polynomial.eval 0) h0
  simp [denominador] at h1

/-- `Mag = (28q² - 40q + 28) / ((q + 1)³(q⁴ + 1))`. -/
theorem magnitud_arreglo : magnitud arreglo =
    algebraMap ℚ[X] (RatFunc ℚ) (28 * X ^ 2 - 40 * X + 28) /
      algebraMap ℚ[X] (RatFunc ℚ) denominador := by
  have hP : polLista [28, -40, 28] = 28 * X ^ 2 - 40 * X + 28 := by
    simp only [polLista]
    push_cast
    ring
  have hQ : polLista [1, 3, 3, 1, 1, 3, 3, 1] = denominador := by
    simp only [polLista, denominador]
    push_cast
    ring
  rw [carta.magnitud_eq_div_of_listas pesos _ _ (by rw [hQ]; exact denominador_ne_zero)
    fila_pesos suma_pesos, hP, hQ]

/-- El denominador reducido de la magnitud divide a `(q + 1)³(q⁴ + 1)`. -/
theorem denom_magnitud_dvd : (magnitud arreglo).denom ∣ denominador := by
  rw [magnitud_arreglo]
  exact RatFunc.denom_div_dvd _ _

/-- `Φ₅` no divide a `(q + 1)³(q⁴ + 1)`: el resto de la división es `3q² + 5q + 3`. -/
theorem cyclotomic_cinco_not_dvd : ¬ cyclotomic 5 ℚ ∣ denominador := by
  intro hdvd
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hΦ : cyclotomic 5 ℚ = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    rw [cyclotomic_prime]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hresto : cyclotomic 5 ℚ ∣ (3 * X ^ 2 + 5 * X + 3 : ℚ[X]) := by
    have heq : (3 * X ^ 2 + 5 * X + 3 : ℚ[X]) =
        denominador - cyclotomic 5 ℚ * (X ^ 3 + 2 * X ^ 2 - 2) := by
      rw [hΦ, denominador]
      ring
    rw [heq]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have hne : (3 * X ^ 2 + 5 * X + 3 : ℚ[X]) ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval 0) h0
    simp at h1
  have hdeg := Polynomial.natDegree_le_of_dvd hresto hne
  rw [natDegree_cyclotomic, Nat.totient_prime (by norm_num)] at hdeg
  have h2 : (3 * X ^ 2 + 5 * X + 3 : ℚ[X]).natDegree ≤ 2 := by compute_degree
  omega

/-! ### Refutación -/

/-- **La conjetura, tal como está enunciada, es falsa**: el arreglo `x₁ = 0`, `x₂ = 0`, `x₃ = 0`,
`x₁ + x₂ + x₃ = 0`, `x₄ = 0` de `ℝ⁴` tiene rango `4` (par) y `n = 5`, su grafo de topes no es
transitivo en vértices y `Φ₅` no divide al denominador reducido de su magnitud, contra el
punto (2). -/
theorem refutacion : ¬ Conjetura := by
  intro hconj
  obtain ⟨-, h2, -⟩ := hconj 4 arreglo arreglo_hiperplanos
  have h2' := h2 (by rw [rango_arreglo]) (by rw [rango_arreglo]; exact ⟨2, rfl⟩)
  rw [card_arreglo] at h2'
  exact cyclotomic_cinco_not_dvd ((h2'.1 no_transitivo).trans denom_magnitud_dvd)

/-! ### Resultado adicional: el punto (2) falla también para un arreglo irreducible -/

open Classical in
/-- `A` es irreducible: no hay ninguna partición de `A` en dos subarreglos no vacíos `B` y
`A \ B` cuyos rangos sumen el rango de `A`. Es la noción habitual: el matroide de los vectores
normales es conexo o, lo que es lo mismo, `A` no es, salvo un cambio lineal de coordenadas, el
producto de dos arreglos no vacíos (estas equivalencias no se formalizan aquí). -/
def EsIrreducible {m : ℕ} (A : Finset (Submodule ℝ (Fin m → ℝ))) : Prop :=
  ∀ B ⊆ A, B.Nonempty → (A \ B).Nonempty → rango A < rango B + rango (A \ B)

/-- Si dos subespacios `W₁`, `W₂` están contenidos en un mismo hiperplano, entonces
`codim (W₁ ⊓ W₂) < codim W₁ + codim W₂`. -/
lemma finrank_quotient_inf_lt {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W₁ W₂ : Submodule ℝ V) (g : Module.Dual ℝ V) (hg : g ≠ 0) (h₁ : W₁ ≤ LinearMap.ker g)
    (h₂ : W₂ ≤ LinearMap.ker g) :
    Module.finrank ℝ (V ⧸ (W₁ ⊓ W₂)) < Module.finrank ℝ (V ⧸ W₁) + Module.finrank ℝ (V ⧸ W₂) := by
  have e₁ := W₁.finrank_quotient_add_finrank
  have e₂ := W₂.finrank_quotient_add_finrank
  have e₃ := (W₁ ⊓ W₂).finrank_quotient_add_finrank
  have e₄ := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have e₅ := Module.Dual.finrank_ker_add_one_of_ne_zero hg
  have e₆ : Module.finrank ℝ ↥(W₁ ⊔ W₂) ≤ Module.finrank ℝ ↥(LinearMap.ker g) :=
    Submodule.finrank_mono (sup_le h₁ h₂)
  omega

section Irreducible

variable {m n : ℕ}

lemma formaDe_sum (S : Finset (Fin n)) (lam : Fin n → ℤ) (c : Fin n → Fin m → ℤ)
    (x : Fin m → ℝ) :
    formaDe (fun k => ∑ i ∈ S, lam i * c i k) x = ∑ i ∈ S, (lam i : ℝ) * formaDe (c i) x := by
  simp only [formaDe_apply]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- Criterio de irreducibilidad. Supongamos que para cada partición de los índices en dos partes
no vacías `S` y `Sᶜ` hay una dependencia lineal `∑ i, lam i • c i = 0` entre los vectores normales
cuya parte en `S`, `∑ i ∈ S, lam i • c i`, no es nula. Esta forma se anula en la intersección de
los hiperplanos de `S` y, por la dependencia, también en la de los de `Sᶜ`, así que los rangos de
las dos partes suman más que el rango total. -/
theorem esIrreducible_of_dependencias {c : Fin n → Fin m → ℤ}
    (hc : ∀ S : Finset (Fin n), S.Nonempty → Sᶜ.Nonempty →
      ∃ lam : Fin n → ℤ, (∀ k, ∑ i, lam i * c i k = 0) ∧ ∃ k, ∑ i ∈ S, lam i * c i k ≠ 0) :
    EsIrreducible (arregloNucleos fun i => formaDe (c i)) := by
  classical
  intro B hBA hB hAB
  obtain ⟨lam, hdep, hk⟩ := hc (Finset.univ.filter fun i => LinearMap.ker (formaDe (c i)) ∈ B)
    (by
      obtain ⟨H, hH⟩ := hB
      obtain ⟨i, rfl⟩ := mem_arregloNucleos.1 (hBA hH)
      exact ⟨i, by simpa using hH⟩)
    (by
      obtain ⟨H, hH⟩ := hAB
      rw [Finset.mem_sdiff] at hH
      obtain ⟨i, rfl⟩ := mem_arregloNucleos.1 hH.1
      exact ⟨i, by simpa using hH.2⟩)
  set S := Finset.univ.filter fun i => LinearMap.ker (formaDe (c i)) ∈ B with hS
  have hinf : (⨅ H ∈ arregloNucleos fun i => formaDe (c i), H) =
      (⨅ H ∈ B, H) ⊓ ⨅ H ∈ (arregloNucleos fun i => formaDe (c i)) \ B, H := by
    rw [← Finset.iInf_union, Finset.union_sdiff_of_subset hBA]
  unfold rango
  rw [hinf]
  refine finrank_quotient_inf_lt _ _ (formaDe fun k => ∑ i ∈ S, lam i * c i k)
    (formaDe_ne_zero hk) ?_ ?_
  · intro x hx
    simp only [Submodule.mem_iInf] at hx
    rw [LinearMap.mem_ker, formaDe_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hxi : formaDe (c i) x = 0 := hx _ (Finset.mem_filter.1 hi).2
    rw [hxi, mul_zero]
  · intro x hx
    simp only [Submodule.mem_iInf] at hx
    have htot : ∑ i, (lam i : ℝ) * formaDe (c i) x = 0 := by
      rw [← formaDe_sum Finset.univ lam c x, formaDe_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [hdep k, Int.cast_zero, zero_mul]
    have hcompl : ∑ i ∈ Sᶜ, (lam i : ℝ) * formaDe (c i) x = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiB : LinearMap.ker (formaDe (c i)) ∉ B := by simpa [hS] using hi
      have hxi : formaDe (c i) x = 0 :=
        hx _ (Finset.mem_sdiff.2 ⟨mem_arregloNucleos.2 ⟨i, rfl⟩, hiB⟩)
      rw [hxi, mul_zero]
    rw [← Finset.sum_add_sum_compl S, hcompl, add_zero] at htot
    rw [LinearMap.mem_ker, formaDe_sum]
    exact htot

end Irreducible

/-- De los cinco hiperplanos del contraejemplo principal, solo `x₄ = 0` depende de `x₄`. -/
lemma normales_cuarta : ∀ i : Fin 5, i ≠ 4 → normales i 3 = 0 := by
  decide

/-- Comprobación de la definición: el arreglo del resultado principal no es irreducible. El
hiperplano `x₄ = 0` (rango `1`) y los otros cuatro (rango `≤ 3`, porque todos contienen al vector
`e₄`) lo parten en dos subarreglos cuyos rangos suman `4`. -/
theorem arreglo_no_irreducible : ¬ EsIrreducible arreglo := by
  classical
  intro h
  have hlt := h {LinearMap.ker (formaDe (normales 4))}
    (Finset.singleton_subset_iff.2 (mem_arregloNucleos.2 ⟨4, rfl⟩)) (Finset.singleton_nonempty _)
    ⟨LinearMap.ker (formaDe (normales 0)), Finset.mem_sdiff.2 ⟨mem_arregloNucleos.2 ⟨0, rfl⟩,
      fun h04 => absurd (carta.nucleos (Finset.mem_singleton.1 h04)) (by decide)⟩⟩
  have h1 : rango {LinearMap.ker (formaDe (normales 4))} = 1 := by
    unfold rango
    rw [Finset.iInf_singleton]
    have e₁ := (LinearMap.ker (formaDe (normales 4))).finrank_quotient_add_finrank
    have e₂ := Module.Dual.finrank_ker_add_one_of_ne_zero (formaDe_ne_zero (normales_ne_zero 4))
    omega
  have h3 : rango (arreglo \ {LinearMap.ker (formaDe (normales 4))}) ≤ 3 := by
    have he : (Pi.single 3 1 : Fin 4 → ℝ) ∈
        ⨅ H ∈ arreglo \ {LinearMap.ker (formaDe (normales 4))}, H := by
      simp only [Submodule.mem_iInf]
      intro H hH
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hH
      obtain ⟨i, rfl⟩ := mem_arregloNucleos.1 hH.1
      rw [LinearMap.mem_ker, formaDe_single, normales_cuarta i fun hi => hH.2 (by rw [hi]),
        Int.cast_zero]
    unfold rango
    have e₁ := Submodule.finrank_quotient_add_finrank
      (⨅ H ∈ arreglo \ {LinearMap.ker (formaDe (normales 4))}, H)
    have e₂ := Submodule.one_le_finrank_iff.2 ((Submodule.ne_bot_iff _).2 ⟨_, he, by simp⟩)
    rw [Module.finrank_fin_fun] at e₁
    omega
  rw [rango_arreglo, h1] at hlt
  omega

namespace Irr

/-- Vectores normales de los seis hiperplanos `x₁ = 0`, `x₂ = 0`, `x₃ = 0`, `x₄ = 0`,
`x₁ + x₂ + x₃ = 0`, `x₁ + x₂ + x₃ + x₄ = 0` de `ℝ⁴`. -/
def normales : Fin 6 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 0], ![1, 1, 1, 1]]

/-- El arreglo irreducible. -/
abbrev arreglo : Finset (Submodule ℝ (Fin 4 → ℝ)) :=
  arregloNucleos fun i => formaDe (normales i)

/-- Los `42` vectores de signos realizables `(s₁, …, s₆)`, codificados en binario (el bit `i` es el
signo de la forma `i`): todos salvo aquellos en los que `s₁ = s₂ = s₃ ≠ s₅` o `s₅ = s₄ ≠ s₆`. -/
def codigos : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 40, 41, 42, 43, 44,
    45, 46, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]

/-- `tabla t i` es el signo (`true` = positivo) de la forma `i` en la cámara `t`. -/
def tabla (t : Fin 42) (i : Fin 6) : Bool :=
  (codigos.getD t 0 / 2 ^ (i : ℕ)) % 2 == 1

/-- Un punto entero de la cámara `t`: `xₖ = ±6` si el signo de `xₖ` es el de `x₁ + x₂ + x₃`, y
`xₖ = ±2` si no (`k = 1, 2, 3`), de modo que `2 ≤ |x₁ + x₂ + x₃| ≤ 18`; `x₄ = ±19` si su signo es
el de `x₁ + x₂ + x₃ + x₄` y no el de `x₁ + x₂ + x₃`, y `x₄ = ±1` si no. -/
def testigo (t : Fin 42) : Fin 4 → ℤ :=
  ![signoZ (tabla t 0) * (if tabla t 0 = tabla t 4 then 6 else 2),
    signoZ (tabla t 1) * (if tabla t 1 = tabla t 4 then 6 else 2),
    signoZ (tabla t 2) * (if tabla t 2 = tabla t 4 then 6 else 2),
    signoZ (tabla t 3) * (if tabla t 3 = tabla t 5 ∧ tabla t 3 ≠ tabla t 4 then 19 else 1)]

lemma normales_patron : ∀ i j : Fin 6, (∀ k, normales i k = 0 ↔ normales j k = 0) → i = j := by
  decide

lemma normales_ne_zero : ∀ i : Fin 6, ∃ k, normales i k ≠ 0 := by
  decide

lemma normales_coordenados :
    ∀ k : Fin 4, ∃ i : Fin 6, ∀ k', normales i k' = if k' = k then 1 else 0 := by
  decide

/-- Cada punto testigo está fuera de los seis hiperplanos y tiene los signos de su fila. -/
lemma testigo_signo : ∀ (t : Fin 42) (i : Fin 6), ∑ k, normales i k * testigo t k ≠ 0 ∧
    (0 < ∑ k, normales i k * testigo t k ↔ tabla t i = true) := by
  decide

lemma tabla_inyectiva : ∀ s t : Fin 42, (∀ i, tabla s i = tabla t i) → s = t := by
  decide

/-- Todo vector de signos `σ` compatible con que la quinta forma es la suma de las tres primeras y
la sexta es la suma de la quinta y la cuarta es una fila de la tabla. -/
lemma tabla_cubre : ∀ σ : Fin 6 → Bool, ((σ 0 && σ 1 && σ 2) = true → σ 4 = true) →
    ((!σ 0 && !σ 1 && !σ 2) = true → σ 4 = false) → ((σ 4 && σ 3) = true → σ 5 = true) →
    ((!σ 4 && !σ 3) = true → σ 5 = false) → ∃ t : Fin 42, tabla t = σ := by
  decide

/-- La tabla y los puntos testigo son una carta de las cámaras del arreglo. -/
theorem carta : EsCarta (fun i => formaDe (normales i)) tabla (fun t k => (testigo t k : ℝ)) := by
  refine esCarta_of_enteros normales_patron testigo_signo tabla_inyectiva fun x _ => ?_
  have hp : formaDe (normales 4) x =
      formaDe (normales 0) x + formaDe (normales 1) x + formaDe (normales 2) x := by
    simp [formaDe_apply, Fin.sum_univ_four, normales]
  have hq : formaDe (normales 5) x = formaDe (normales 4) x + formaDe (normales 3) x := by
    simp [formaDe_apply, Fin.sum_univ_four, normales]
  obtain ⟨t, ht⟩ := tabla_cubre (fun i => decide (0 < formaDe (normales i) x))
    (by simp only [Bool.and_eq_true, decide_eq_true_eq, and_imp]; intro ha hb hc; linarith)
    (by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, and_imp]
      intro ha hb hc
      linarith)
    (by simp only [Bool.and_eq_true, decide_eq_true_eq, and_imp]; intro ha hb; linarith)
    (by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, and_imp]
      intro ha hb
      linarith)
  exact ⟨t, fun i => by rw [ht, decide_eq_true_eq]⟩

/-- Las cámaras del arreglo, enumeradas por la carta. -/
instance : Fintype (Camara arreglo) := Fintype.ofEquiv _ carta.equivCamara

lemma card_camaras : Fintype.card (Camara arreglo) = 42 :=
  (Fintype.card_congr carta.equivCamara).symm.trans (Fintype.card_fin 42)

lemma arreglo_hiperplanos : ∀ H ∈ arreglo, Module.finrank ℝ H + 1 = 4 :=
  finrank_of_mem_arregloNucleos fun i => formaDe_ne_zero (normales_ne_zero i)

lemma card_arreglo : arreglo.card = 6 :=
  card_arregloNucleos carta.nucleos

lemma rango_arreglo : rango arreglo = 4 := by
  rw [rango_arregloNucleos, finrank_quotient_iInf_ker_formaDe normales_coordenados]

/-- Las dependencias `n₁ + n₂ + n₃ - n₅ = 0` y `n₄ + n₅ - n₆ = 0` entre los vectores normales. -/
def dependencia : Bool → Fin 6 → ℤ
  | false => ![1, 1, 1, 0, -1, 0]
  | true => ![0, 0, 0, 1, 1, -1]

lemma dependencia_spec : ∀ (b : Bool) (k : Fin 4), ∑ i, dependencia b i * normales i k = 0 := by
  decide

/-- Toda partición de los seis hiperplanos en dos partes no vacías corta a alguna de las dos
dependencias (que tienen en común el hiperplano `x₁ + x₂ + x₃ = 0`). -/
lemma dependencia_corta : ∀ S : Finset (Fin 6), S.Nonempty → Sᶜ.Nonempty →
    ∃ b k, ∑ i ∈ S, dependencia b i * normales i k ≠ 0 := by
  decide

/-- El arreglo es irreducible. -/
theorem arreglo_irreducible : EsIrreducible arreglo :=
  esIrreducible_of_dependencias fun S hS hSc => by
    obtain ⟨b, k, hk⟩ := dependencia_corta S hS hSc
    exact ⟨dependencia b, dependencia_spec b, k, hk⟩

/-- Las filas `0` (`------`) y `1` (`+-----`) tienen `4` y `5` filas a distancia `1`, así que el
grafo de topes no es regular y, por tanto, no es transitivo en vértices. -/
theorem no_transitivo : ¬ EsVerticeTransitivo (grafoTopes arreglo) := by
  intro hvt
  have h := carta.card_vecinos_eq_of_transitivo hvt 0 1
  revert h
  decide

/-- Clase de la cámara `t`, de `0` a `5`. Es `0`, `2` o `4` según que `x₁, x₂, x₃` tengan el mismo
signo, que no lo tengan y el signo de `x₁ + x₂ + x₃` sea el mayoritario, o que sea el minoritario;
más `1` si el signo de `x₄` es distinto del de `x₁ + x₂ + x₃` y el de `x₁ + x₂ + x₃ + x₄` es
igual al de `x₁ + x₂ + x₃`. -/
def clase (t : Fin 42) : ℕ :=
  (if tabla t 0 = tabla t 1 ∧ tabla t 1 = tabla t 2 then 0
    else if (tabla t 0).toNat + (tabla t 1).toNat + (tabla t 2).toNat = (tabla t 4).toNat + 1
      then 2
    else 4) +
  if tabla t 3 ≠ tabla t 4 ∧ tabla t 5 = tabla t 4 then 1 else 0

/-- Ponderación (coeficientes en grado creciente) de cada clase, con denominador
`(q² - q + 1)(q + 1)⁴(q⁴ + 1)(q² + q + 1)²`. -/
def pesoClase : ℕ → List ℤ
  | 0 => [1, 1, 2, 2, 3, 2, 2, 1, 1]
  | 1 => [1, 0, 1, 0, 2, 0, 1, 0, 1]
  | 2 => [1, 0, -1, -1, 0, -1, -1, 0, 1]
  | 3 => [1, 0, 0, 0, 2, 0, 0, 0, 1]
  | 4 => [1, 1, 1, 2, 3, 2, 1, 1, 1]
  | _ => [1, 1, 1, 1, 2, 1, 1, 1, 1]

/-- Ponderación de la cámara `t`. -/
def pesos (t : Fin 42) : List ℤ := pesoClase (clase t)

/-- `Z w = (q² - q + 1)(q + 1)⁴(q⁴ + 1)(q² + q + 1)² · (1, …, 1)`, en coeficientes. -/
lemma fila_pesos : ∀ s : Fin 42,
    filaLista (fun t => hammingDist (tabla s) (tabla t)) pesos =
      [1, 5, 12, 19, 24, 29, 35, 38, 35, 29, 24, 19, 12, 5, 1] := by
  decide

/-- `∑ w = (q² - q + 1)(42q⁶ + 64q⁵ + 38q⁴ + 38q² + 64q + 42)`, en coeficientes. -/
lemma suma_pesos :
    filaLista (fun _ : Fin 42 => 0) pesos = [42, 22, 16, 26, 76, 26, 16, 22, 42] := by
  decide

/-- `(q + 1)⁴(q⁴ + 1)(q² + q + 1)²`. -/
def denominador : ℚ[X] := (X + 1) ^ 4 * (X ^ 4 + 1) * (X ^ 2 + X + 1) ^ 2

lemma denominador_ne_zero : denominador ≠ 0 := by
  intro h0
  have h1 := congrArg (Polynomial.eval 0) h0
  simp [denominador] at h1

/-- `Mag = (42q⁶ + 64q⁵ + 38q⁴ + 38q² + 64q + 42) / ((q + 1)⁴(q⁴ + 1)(q² + q + 1)²)`: el factor
`q² - q + 1 = Φ₆` del denominador de la ponderación se cancela en la suma. -/
theorem magnitud_arreglo : magnitud arreglo =
    algebraMap ℚ[X] (RatFunc ℚ) (42 * X ^ 6 + 64 * X ^ 5 + 38 * X ^ 4 + 38 * X ^ 2 + 64 * X + 42) /
      algebraMap ℚ[X] (RatFunc ℚ) denominador := by
  have hP : polLista [42, 22, 16, 26, 76, 26, 16, 22, 42] =
      (X ^ 2 - X + 1) * (42 * X ^ 6 + 64 * X ^ 5 + 38 * X ^ 4 + 38 * X ^ 2 + 64 * X + 42) := by
    simp only [polLista]
    push_cast
    ring
  have hQ : polLista [1, 5, 12, 19, 24, 29, 35, 38, 35, 29, 24, 19, 12, 5, 1] =
      (X ^ 2 - X + 1) * denominador := by
    simp only [polLista, denominador]
    push_cast
    ring
  have hΦ : (X ^ 2 - X + 1 : ℚ[X]) ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval 0) h0
    simp at h1
  rw [carta.magnitud_eq_div_of_listas pesos _ _
    (by rw [hQ]; exact mul_ne_zero hΦ denominador_ne_zero) fila_pesos suma_pesos, hP, hQ,
    map_mul, map_mul, mul_div_mul_left _ _
      ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 hΦ)]

/-- El denominador reducido de la magnitud divide a `(q + 1)⁴(q⁴ + 1)(q² + q + 1)²`. -/
theorem denom_magnitud_dvd : (magnitud arreglo).denom ∣ denominador := by
  rw [magnitud_arreglo]
  exact RatFunc.denom_div_dvd _ _

/-- `Φ₆ = q² - q + 1` no divide a `(q + 1)⁴(q⁴ + 1)(q² + q + 1)²`: el resto de la división
es `-36`. -/
theorem cyclotomic_seis_not_dvd : ¬ cyclotomic 6 ℚ ∣ denominador := by
  intro hdvd
  have hresto : cyclotomic 6 ℚ ∣ (36 : ℚ[X]) := by
    have heq : (36 : ℚ[X]) = cyclotomic 6 ℚ * (X ^ 10 + 7 * X ^ 9 + 23 * X ^ 8 + 46 * X ^ 7 +
        60 * X ^ 6 + 50 * X ^ 5 + 24 * X ^ 4 + 10 * X ^ 3 + 23 * X ^ 2 + 43 * X + 37) -
        denominador := by
      rw [cyclotomic_six, denominador]
      ring
    rw [heq]
    exact dvd_sub (dvd_mul_right _ _) hdvd
  have hdeg := Polynomial.natDegree_le_of_dvd hresto (by norm_num)
  rw [natDegree_cyclotomic, show (36 : ℚ[X]) = C 36 from (map_ofNat C 36).symm,
    natDegree_C] at hdeg
  have h6 : Nat.totient 6 = 2 := by decide
  omega

end Irr

/-- **Resultado adicional**: el punto (2) de la conjetura sigue siendo falso si se añaden las
hipótesis de que el arreglo es irreducible y esencial (`rango A = m`). El arreglo `x₁ = 0`,
`x₂ = 0`, `x₃ = 0`, `x₄ = 0`, `x₁ + x₂ + x₃ = 0`, `x₁ + x₂ + x₃ + x₄ = 0` de `ℝ⁴` es irreducible,
tiene rango `4` (par) y `n = 6`, su grafo de topes no es transitivo en vértices y `Φ₆` no divide
al denominador reducido de su magnitud. -/
theorem refutacion_irreducible :
    ¬ ∀ (m : ℕ) (A : Finset (Submodule ℝ (Fin m → ℝ))),
      (∀ H ∈ A, Module.finrank ℝ H + 1 = m) → EsIrreducible A → rango A = m →
      ∀ [Fintype (Camara A)], 4 ≤ rango A → Even (rango A) →
        (¬ EsVerticeTransitivo (grafoTopes A) ↔ cyclotomic A.card ℚ ∣ (magnitud A).denom) := by
  intro hconj
  have h2 := hconj 4 Irr.arreglo Irr.arreglo_hiperplanos Irr.arreglo_irreducible
    Irr.rango_arreglo (by rw [Irr.rango_arreglo]) (by rw [Irr.rango_arreglo]; exact ⟨2, rfl⟩)
  rw [Irr.card_arreglo] at h2
  exact Irr.cyclotomic_seis_not_dvd ((h2.1 Irr.no_transitivo).trans Irr.denom_magnitud_dvd)

end

end Conjeturas.Arxiv26040371801
