import Conjeturas.Arxiv26061664202.Enunciado

/-!
# Dimensión equilátera tropical de `ℝ^n` (arXiv 2606.16642)

Se prueba `Conjetura`: para todo `n ≥ 1`, el máximo cardinal de un conjunto equilátero de
`(ℝ^n, ‖·‖_tr)` es `C(n+1, ⌊(n+1)/2⌋)`. (La hipótesis `1 ≤ n` no se usa.) La prueba formaliza la
de `casos/arxiv-2606-16642-02/prueba.md`, con una simplificación: en lugar de la desigualdad de
Bollobás para sistemas de pares (§5) basta el teorema de Sperner de Mathlib
(`IsAntichain.sperner`). En efecto, el Lema 3 da `U_i ∩ D_j ≠ ∅` y `U_j ∩ D_j = ∅`, luego
`U_i ⊄ U_j` para `i ≠ j`: los `U_i` son distintos dos a dos y forman una anticadena. Por eso no
se define `D_j`: `clave` construye directamente un `c ∈ U_i` con `c ∉ U_j`.

Estructura (con `u p := levantar p`):

1. *Oscilación.* `sub_le_normaTropical` (toda diferencia de coordenadas de `u x` está acotada por
   `normaTropical x`) y `normaTropical_eq_of` (si `t` maximiza y `s` minimiza `u x`, la norma es
   `u x t - u x s`).
2. *Conjuntos `P p q`* (§2): coordenadas donde `u p - u q` alcanza su máximo. `P_nonempty` y
   `not_mem_P_of_mem_P` (Hecho 1).
3. *Lema de conflicto* (§3, `conflicto`): si `c ∈ P a b ∩ P b e`, `‖b - a‖ = d` y
   `‖e - a‖ ≤ d`, entonces `P b a ⊆ P b e`.
4. *Conjuntos `U F i`* (§4): unión de los miembros minimales de `{P i j : j ∈ F, j ≠ i}`.
   `existe_minimal` y `clave` (Lema 3: para `i ≠ j` hay `c ∈ U F i` con `c ∉ U F j`).
5. *Cota superior.* `card_le` (Sperner sobre la imagen de `U F`) y `encard_le` (reducción de
   conjuntos arbitrarios, quizá infinitos, a subconjuntos finitos).
6. *Cota inferior* (§1, `cota_inferior`): los puntos `pt T` con `T` de cardinal `⌊(n+1)/2⌋`
   están a distancia `2` dos a dos.

Todo se comprueba en el kernel; no se usa `native_decide`. Axiomas de `demostracion`:
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Conjeturas.Arxiv26061664202

namespace Prueba

variable {n : ℕ}

/-! ## Oscilación -/

lemma levantar_sub (p q : Fin n → ℝ) (t : Fin (n + 1)) :
    levantar (p - q) t = levantar p t - levantar q t := by
  induction t using Fin.cases with
  | zero => simp [levantar]
  | succ i => simp [levantar]

lemma levantar_zero_apply (t : Fin (n + 1)) : levantar (0 : Fin n → ℝ) t = 0 := by
  induction t using Fin.cases with
  | zero => simp [levantar]
  | succ i => simp [levantar]

/-- Toda diferencia de coordenadas de `levantar x` está acotada por `normaTropical x`. -/
lemma sub_le_normaTropical (x : Fin n → ℝ) (s t : Fin (n + 1)) :
    levantar x s - levantar x t ≤ normaTropical x := by
  unfold normaTropical
  have h1 : levantar x s ≤ Finset.univ.sup' Finset.univ_nonempty (levantar x) :=
    Finset.le_sup' _ (Finset.mem_univ s)
  have h2 : Finset.univ.inf' Finset.univ_nonempty (levantar x) ≤ levantar x t :=
    Finset.inf'_le _ (Finset.mem_univ t)
  linarith

/-- Si `t` maximiza y `s` minimiza `levantar x`, entonces `normaTropical x` es su diferencia. -/
lemma normaTropical_eq_of (x : Fin n → ℝ) {s t : Fin (n + 1)}
    (ht : ∀ r, levantar x r ≤ levantar x t) (hs : ∀ r, levantar x s ≤ levantar x r) :
    normaTropical x = levantar x t - levantar x s := by
  unfold normaTropical
  have h1 : Finset.univ.sup' Finset.univ_nonempty (levantar x) = levantar x t :=
    le_antisymm (Finset.sup'_le _ _ fun r _ => ht r) (Finset.le_sup' _ (Finset.mem_univ t))
  have h2 : Finset.univ.inf' Finset.univ_nonempty (levantar x) = levantar x s :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ s)) (Finset.le_inf' _ _ fun r _ => hs r)
  rw [h1, h2]

lemma normaTropical_zero : normaTropical (0 : Fin n → ℝ) = 0 := by
  rw [normaTropical_eq_of (0 : Fin n → ℝ) (s := 0) (t := 0)] <;>
    simp [levantar_zero_apply]

/-! ## Los conjuntos `P p q` -/

open Classical in
/-- `P p q`: coordenadas donde `levantar p - levantar q` alcanza su máximo. -/
noncomputable def P (p q : Fin n → ℝ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun t => ∀ s, levantar p s - levantar q s ≤ levantar p t - levantar q t

lemma mem_P {p q : Fin n → ℝ} {t : Fin (n + 1)} :
    t ∈ P p q ↔ ∀ s, levantar p s - levantar q s ≤ levantar p t - levantar q t := by
  simp [P]

lemma P_nonempty (p q : Fin n → ℝ) : (P p q).Nonempty := by
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ
    (fun t => levantar p t - levantar q t) Finset.univ_nonempty
  exact ⟨t, mem_P.2 fun s => ht s (Finset.mem_univ s)⟩

/-- Hecho 1: si `‖p - q‖ > 0`, ninguna coordenada está a la vez en `P p q` y en `P q p`. -/
lemma not_mem_P_of_mem_P {p q : Fin n → ℝ} (h : 0 < normaTropical (p - q)) {t : Fin (n + 1)}
    (h1 : t ∈ P p q) (h2 : t ∈ P q p) : False := by
  rw [mem_P] at h1 h2
  have := normaTropical_eq_of (p - q) (s := t) (t := t)
    (fun r => by rw [levantar_sub, levantar_sub]; exact h1 r)
    (fun r => by rw [levantar_sub, levantar_sub]; linarith [h2 r])
  rw [sub_self] at this
  linarith

/-! ## Lema de conflicto -/

/-- Lema 2: si `c ∈ P a b ∩ P b e`, `‖b - a‖ = d` y `‖e - a‖ ≤ d`, entonces `P b a ⊆ P b e`. -/
lemma conflicto {a b e : Fin n → ℝ} {d : ℝ} (hba : normaTropical (b - a) = d)
    (hea : normaTropical (e - a) ≤ d) {c : Fin (n + 1)} (hc1 : c ∈ P a b) (hc2 : c ∈ P b e) :
    P b a ⊆ P b e := by
  intro t ht
  rw [mem_P] at hc1 hc2 ht ⊢
  intro s
  have h1 := normaTropical_eq_of (b - a) (s := c) (t := t)
    (fun r => by rw [levantar_sub, levantar_sub]; exact ht r)
    (fun r => by rw [levantar_sub, levantar_sub]; linarith [hc1 r])
  rw [levantar_sub, levantar_sub] at h1
  have h2 := sub_le_normaTropical (e - a) t c
  rw [levantar_sub, levantar_sub] at h2
  linarith [hc2 s]

/-! ## Los conjuntos `U F i` -/

open Classical in
/-- `U F i`: unión de los miembros minimales (por inclusión) de la familia
`{P i j : j ∈ F, j ≠ i}`. -/
noncomputable def U (F : Finset (Fin n → ℝ)) (i : Fin n → ℝ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun c => ∃ j ∈ F, j ≠ i ∧ c ∈ P i j ∧
    ∀ k ∈ F, k ≠ i → P i k ⊆ P i j → P i k = P i j

lemma mem_U {F : Finset (Fin n → ℝ)} {i : Fin n → ℝ} {c : Fin (n + 1)} :
    c ∈ U F i ↔ ∃ j ∈ F, j ≠ i ∧ c ∈ P i j ∧
      ∀ k ∈ F, k ≠ i → P i k ⊆ P i j → P i k = P i j := by
  simp [U]

/-- Todo miembro `P i j` de la familia contiene un miembro minimal. -/
lemma existe_minimal (F : Finset (Fin n → ℝ)) {i j : Fin n → ℝ} (hj : j ∈ F) (hji : j ≠ i) :
    ∃ j' ∈ F, j' ≠ i ∧ P i j' ⊆ P i j ∧ ∀ k ∈ F, k ≠ i → P i k ⊆ P i j' → P i k = P i j' := by
  classical
  obtain ⟨j', hj', hmin⟩ := Finset.exists_min_image
    ((F.erase i).filter fun k => P i k ⊆ P i j) (fun k => (P i k).card)
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hji, hj⟩, subset_rfl⟩⟩
  rw [Finset.mem_filter, Finset.mem_erase] at hj'
  refine ⟨j', hj'.1.2, hj'.1.1, hj'.2, fun k hk hki hsub => ?_⟩
  exact Finset.eq_of_subset_of_card_le hsub
    (hmin k (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hki, hk⟩, hsub.trans hj'.2⟩))

/-- Lema 3: en un conjunto equilátero `F`, para `i ≠ j` hay `c ∈ U F i` con `c ∉ U F j`. -/
lemma clave {F : Finset (Fin n → ℝ)} {d : ℝ} (hd : 0 < d)
    (hF : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → normaTropical (p - q) = d)
    {i j : Fin n → ℝ} (hi : i ∈ F) (hj : j ∈ F) (hij : i ≠ j) :
    ∃ c ∈ U F i, c ∉ U F j := by
  obtain ⟨j', hj'F, hj'i, hsub, hmin⟩ := existe_minimal F hj (Ne.symm hij)
  obtain ⟨c, hc⟩ := P_nonempty i j'
  refine ⟨c, mem_U.2 ⟨j', hj'F, hj'i, hc, hmin⟩, fun hcU => ?_⟩
  obtain ⟨l, hlF, hlj, hcl, hminl⟩ := mem_U.1 hcU
  have hcij : c ∈ P i j := hsub hc
  have hpos : 0 < normaTropical (i - j) := by rw [hF i hi j hj hij]; exact hd
  by_cases hli : l = i
  · subst hli
    exact not_mem_P_of_mem_P hpos hcij hcl
  · have h1 : P j i ⊆ P j l :=
      conflicto (hF j hj i hi (Ne.symm hij)) (hF l hlF i hi hli).le hcij hcl
    have h2 : P j i = P j l := hminl i hi hij h1
    exact not_mem_P_of_mem_P hpos hcij (h2 ▸ hcl)

/-! ## Cota superior -/

/-- Todo conjunto equilátero finito tiene a lo sumo `C(n+1, ⌊(n+1)/2⌋)` puntos. -/
lemma card_le {F : Finset (Fin n → ℝ)} {d : ℝ} (hd : 0 < d)
    (hF : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → normaTropical (p - q) = d) :
    F.card ≤ (n + 1).choose ((n + 1) / 2) := by
  classical
  have hinj : Set.InjOn (U F) F := by
    intro i hi j hj hUij
    by_contra hij
    obtain ⟨c, hc1, hc2⟩ := clave hd hF hi hj hij
    rw [hUij] at hc1
    exact hc2 hc1
  have hanti : IsAntichain (· ⊆ ·) (SetLike.coe (F.image (U F))) := by
    intro A hA B hB hAB hsub
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hB
    have hij : i ≠ j := by
      rintro rfl
      exact hAB rfl
    obtain ⟨c, hc1, hc2⟩ := clave hd hF hi hj hij
    exact hc2 (hsub hc1)
  have h := hanti.sperner
  rwa [Finset.card_image_of_injOn hinj, Fintype.card_fin] at h

/-- Todo conjunto equilátero (quizá infinito) tiene a lo sumo `C(n+1, ⌊(n+1)/2⌋)` puntos. -/
lemma encard_le {S : Set (Fin n → ℝ)} (hS : EsEquilatero S) :
    S.encard ≤ (((n + 1).choose ((n + 1) / 2) : ℕ) : ℕ∞) := by
  obtain ⟨d, hd, hSd⟩ := hS
  have key : ∀ F : Finset (Fin n → ℝ), (F : Set (Fin n → ℝ)) ⊆ S →
      F.card ≤ (n + 1).choose ((n + 1) / 2) :=
    fun F hF => card_le hd fun p hp q hq hpq => hSd p (hF hp) q (hF hq) hpq
  by_cases hfin : S.Finite
  · rw [hfin.encard_eq_coe_toFinset_card]
    exact_mod_cast key _ (by simp)
  · obtain ⟨F, hFS, hFcard⟩ :=
      Set.Infinite.exists_subset_card_eq hfin ((n + 1).choose ((n + 1) / 2) + 1)
    have := key F hFS
    omega

/-! ## Cota inferior -/

/-- Indicador de `T ⊆ {0, …, n}`. -/
noncomputable def chi (T : Finset (Fin (n + 1))) (t : Fin (n + 1)) : ℝ :=
  if t ∈ T then 1 else 0

/-- El punto `p_T ∈ ℝ^n`, con `(p_T)_t = χ_T(t) - χ_T(0)`. -/
noncomputable def pt (T : Finset (Fin (n + 1))) : Fin n → ℝ :=
  fun i => chi T i.succ - chi T 0

lemma levantar_pt (T : Finset (Fin (n + 1))) (t : Fin (n + 1)) :
    levantar (pt T) t = chi T t - chi T 0 := by
  induction t using Fin.cases with
  | zero => simp [levantar]
  | succ i => simp [levantar, pt]

lemma chi_nonneg (T : Finset (Fin (n + 1))) (t : Fin (n + 1)) : 0 ≤ chi T t := by
  unfold chi; split_ifs <;> norm_num

lemma chi_le_one (T : Finset (Fin (n + 1))) (t : Fin (n + 1)) : chi T t ≤ 1 := by
  unfold chi; split_ifs <;> norm_num

/-- Dos conjuntos distintos del mismo cardinal dan puntos a distancia tropical `2`. -/
lemma dist_pt {T T' : Finset (Fin (n + 1))} (hcard : T.card = T'.card) (hne : T ≠ T') :
    normaTropical (pt T - pt T') = 2 := by
  obtain ⟨a, haT, haT'⟩ :=
    Finset.not_subset.1 fun h => hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  obtain ⟨b, hbT', hbT⟩ :=
    Finset.not_subset.1 fun h => hne (Finset.eq_of_subset_of_card_le h hcard.le).symm
  have hv : ∀ r, levantar (pt T - pt T') r = (chi T r - chi T' r) - (chi T 0 - chi T' 0) := by
    intro r
    rw [levantar_sub, levantar_pt, levantar_pt]
    ring
  have ha : chi T a - chi T' a = 1 := by simp [chi, haT, haT']
  have hb : chi T b - chi T' b = -1 := by simp [chi, hbT, hbT']
  rw [normaTropical_eq_of (pt T - pt T') (s := b) (t := a)]
  · rw [hv, hv]
    linarith
  · intro r
    rw [hv, hv]
    linarith [chi_le_one T r, chi_nonneg T' r]
  · intro r
    rw [hv, hv]
    linarith [chi_nonneg T r, chi_le_one T' r]

/-- Cota inferior: hay un conjunto equilátero con `C(n+1, ⌊(n+1)/2⌋)` puntos. -/
lemma cota_inferior (n : ℕ) : ∃ S : Set (Fin n → ℝ), EsEquilatero S ∧
    S.encard = (((n + 1).choose ((n + 1) / 2) : ℕ) : ℕ∞) := by
  classical
  have hinj : Set.InjOn pt
      (SetLike.coe (Finset.powersetCard ((n + 1) / 2) (Finset.univ : Finset (Fin (n + 1))))) := by
    intro T hT T' hT' h
    by_contra hne
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT hT'
    have := dist_pt (hT.2.trans hT'.2.symm) hne
    rw [h, sub_self, normaTropical_zero] at this
    norm_num at this
  refine ⟨SetLike.coe ((Finset.powersetCard ((n + 1) / 2) Finset.univ).image pt),
    ⟨2, two_pos, ?_⟩, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hq
    rw [Finset.mem_powersetCard] at hT hT'
    have hne : T ≠ T' := by
      rintro rfl
      exact hpq rfl
    exact dist_pt (hT.2.trans hT'.2.symm) hne
  · rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end Prueba

theorem demostracion : Conjetura := by
  intro n _
  refine ⟨Prueba.cota_inferior n, ?_⟩
  rintro k ⟨S, hS, rfl⟩
  exact Prueba.encard_le hS

end Conjeturas.Arxiv26061664202
