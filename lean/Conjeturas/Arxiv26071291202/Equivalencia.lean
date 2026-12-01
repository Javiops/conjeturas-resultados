import Conjeturas.Arxiv26071291202.Enunciado
import Conjeturas.Arxiv26071291202.EnunciadoB

/-!
# Equivalencia de las dos formalizaciones del teorema de tipo Hilton–Milner (arXiv 2607.12912)

`Enunciado.lean` codifica `[n]` como `Fin n` y `EnunciadoB.lean` como `Finset.Icc 1 n ⊆ ℕ`. La
biyección `i ↦ i + 1` (`desplaza`) conserva el orden y las diferencias, así que transporta, a
través de `Finset.map` (`transporta`):

* los `k`-subconjuntos `s`-estables (`establesB_eq_map`);
* las familias intersectantes (`intersecting_map_iff`);
* las estrellas, para familias no vacías (`esEstrella_map_iff`);
* los transversales: `2 ≤ τ` equivale a que todo transversal de `Fin n` tenga al menos dos
  elementos (`two_le_tau_map_iff`); en `B` los transversales viven en `ℕ`, pero basta
  restringirlos a `[n]`;
* las familias `𝓕_{s,k}(x, Y)` (`familiaHMB_map`), y con ello la conclusión: como `𝓕 ≠ ∅`, la cota
  `|𝓕| ≤ sup {|G| : G ∈ 𝒢_{s,k}}` de `B` equivale a la existencia de `x ∉ Y` con
  `|𝓕| ≤ |𝓕_{s,k}(x, Y)|` de `Enunciado.lean` (`cota_map_iff`).

Toda familia de `k`-subconjuntos estables de `[n] ⊆ ℕ` es la imagen de una familia de `Fin n`
(`exists_map_transporta`), así que las dos afirmaciones coinciden para cada `n`, `s` y `k ≥ 1`
(`cotaA_iff_cotaHM`) y, con el mismo `N`, las dos conjeturas son equivalentes.
-/

namespace Conjeturas.Arxiv26071291202

open Finset

/-- La biyección `Fin n → [n] = {1, …, n}`, `i ↦ i + 1`. -/
def desplaza (n : ℕ) : Fin n ↪ ℕ :=
  ⟨fun i => (i : ℕ) + 1, fun _ _ h => Fin.ext (Nat.add_right_cancel h)⟩

@[simp] lemma desplaza_apply (n : ℕ) (i : Fin n) : desplaza n i = (i : ℕ) + 1 := rfl

/-- Transporte de subconjuntos de `Fin n` a subconjuntos de `[n] ⊆ ℕ`. -/
def transporta (n : ℕ) : Finset (Fin n) ↪ Finset ℕ :=
  ⟨Finset.map (desplaza n), Finset.map_injective _⟩

@[simp] lemma transporta_apply (n : ℕ) (F : Finset (Fin n)) :
    transporta n F = F.map (desplaza n) := rfl

lemma desplaza_mem_Icc {n : ℕ} (i : Fin n) : desplaza n i ∈ Icc 1 n := by
  have := i.isLt
  simp only [desplaza_apply, mem_Icc]
  omega

lemma exists_desplaza_eq {n y : ℕ} (hy : y ∈ Icc 1 n) : ∃ i : Fin n, desplaza n i = y := by
  rw [mem_Icc] at hy
  exact ⟨⟨y - 1, by omega⟩, by simp only [desplaza_apply]; omega⟩

lemma map_desplaza_subset {n : ℕ} (F : Finset (Fin n)) : F.map (desplaza n) ⊆ Icc 1 n := by
  intro y hy
  obtain ⟨i, -, rfl⟩ := mem_map.mp hy
  exact desplaza_mem_Icc i

lemma exists_map_desplaza {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    ∃ F : Finset (Fin n), F.map (desplaza n) = S := by
  refine ⟨univ.filter fun i => desplaza n i ∈ S, ?_⟩
  ext y
  simp only [mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hy
    obtain ⟨i, rfl⟩ := exists_desplaza_eq (hS hy)
    exact ⟨i, hy, rfl⟩

/-- La estabilidad se conserva al desplazar. -/
lemma esEstable_map_iff (n s : ℕ) (F : Finset (Fin n)) :
    B.EsEstable n s (F.map (desplaza n)) ↔ EsEstable n s F := by
  constructor
  · intro h i hi j hj hij
    have h' := h _ (mem_map_of_mem _ hi) _ (mem_map_of_mem _ hj)
      (by simp only [desplaza_apply]; exact Nat.add_lt_add_right hij 1)
    simp only [desplaza_apply, le_min_iff] at h'
    omega
  · intro h x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    simp only [desplaza_apply] at hxy ⊢
    have h' := h i hi j hj (by rw [Fin.lt_def]; omega)
    rw [le_min_iff]
    omega

lemma map_mem_establesB_iff {n s k : ℕ} (F : Finset (Fin n)) :
    F.map (desplaza n) ∈ B.estables n s k ↔ F ∈ estables n k s := by
  simp only [B.estables, estables, mem_filter, mem_powersetCard, card_map, esEstable_map_iff,
    subset_univ, true_and]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨map_desplaza_subset F, h.1⟩, h.2⟩⟩

lemma exists_of_mem_establesB {n s k : ℕ} {S : Finset ℕ} (hS : S ∈ B.estables n s k) :
    ∃ F ∈ estables n k s, F.map (desplaza n) = S := by
  have hsub : S ⊆ Icc 1 n := (mem_powersetCard.mp (mem_filter.mp hS).1).1
  obtain ⟨F, rfl⟩ := exists_map_desplaza hsub
  exact ⟨F, (map_mem_establesB_iff F).mp hS, rfl⟩

/-- Los `k`-subconjuntos `s`-estables de `B` son los de `Enunciado.lean` desplazados. -/
lemma establesB_eq_map (n s k : ℕ) :
    B.estables n s k = (estables n k s).map (transporta n) := by
  ext S
  constructor
  · intro hS
    obtain ⟨F, hF, rfl⟩ := exists_of_mem_establesB hS
    exact mem_map_of_mem (transporta n) hF
  · intro hS
    obtain ⟨F, hF, rfl⟩ := mem_map.mp hS
    exact (map_mem_establesB_iff F).mpr hF

/-- Las familias `𝓕_{s,k}(x, Y)` se corresponden por el desplazamiento. -/
lemma familiaHMB_map (n s k : ℕ) (x : Fin n) (Y : Finset (Fin n)) :
    B.familiaHM n s k (desplaza n x) (Y.map (desplaza n)) =
      (familiaHM n k s x Y).map (transporta n) := by
  ext G
  simp only [B.familiaHM, familiaHM, mem_insert, mem_filter, mem_map, mem_union, mem_singleton,
    transporta_apply]
  constructor
  · rintro (rfl | ⟨hG, hx, hGY⟩)
    · exact ⟨Y, Or.inl rfl, rfl⟩
    · obtain ⟨F, hF, rfl⟩ := exists_of_mem_establesB hG
      rw [← map_inter, map_nonempty] at hGY
      exact ⟨F, Or.inr ⟨hF, (mem_map' _).mp hx, hGY⟩, rfl⟩
  · rintro ⟨F, (rfl | ⟨hF, hx, hFY⟩), rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨(map_mem_establesB_iff F).mpr hF, (mem_map' _).mpr hx, ?_⟩
      rw [← map_inter, map_nonempty]
      exact hFY

lemma card_familiaHMB (n s k : ℕ) (x : Fin n) (Y : Finset (Fin n)) :
    (B.familiaHM n s k (desplaza n x) (Y.map (desplaza n))).card =
      (familiaHM n k s x Y).card := by
  rw [familiaHMB_map, card_map]

/-- Toda familia de `k`-subconjuntos estables de `[n] ⊆ ℕ` proviene de una familia de `Fin n`. -/
lemma exists_map_transporta {n s k : ℕ} {𝓕' : Finset (Finset ℕ)} (h : 𝓕' ⊆ B.estables n s k) :
    ∃ 𝓕 : Finset (Finset (Fin n)), 𝓕.map (transporta n) = 𝓕' := by
  classical
  refine ⟨univ.filter fun F => transporta n F ∈ 𝓕', ?_⟩
  ext S
  simp only [mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact hF
  · intro hS
    obtain ⟨F, -, rfl⟩ := exists_of_mem_establesB (h hS)
    exact ⟨F, hS, rfl⟩

lemma map_subset_establesB_iff {n s k : ℕ} (𝓕 : Finset (Finset (Fin n))) :
    𝓕.map (transporta n) ⊆ B.estables n s k ↔ 𝓕 ⊆ estables n k s := by
  rw [establesB_eq_map, map_subset_map]

lemma intersecting_map_iff {n : ℕ} (𝓕 : Finset (Finset (Fin n))) :
    ((𝓕.map (transporta n) : Finset (Finset ℕ)) : Set (Finset ℕ)).Intersecting ↔
      (𝓕 : Set (Finset (Fin n))).Intersecting := by
  constructor
  · intro h F hF G hG hFG
    exact h (mem_map_of_mem (transporta n) hF) (mem_map_of_mem (transporta n) hG)
      ((disjoint_map (desplaza n)).mpr hFG)
  · intro h F' hF' G' hG' hFG
    obtain ⟨F, hF, rfl⟩ := mem_map.mp hF'
    obtain ⟨G, hG, rfl⟩ := mem_map.mp hG'
    exact h hF hG ((disjoint_map (desplaza n)).mp hFG)

lemma esEstrella_map_iff {n : ℕ} {𝓕 : Finset (Finset (Fin n))} (h : 𝓕.Nonempty) :
    B.EsEstrella (𝓕.map (transporta n)) ↔ ∃ x : Fin n, ∀ F ∈ 𝓕, x ∈ F := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨F₀, hF₀⟩ := h
    have hy₀ : y ∈ F₀.map (desplaza n) := hy _ (mem_map_of_mem (transporta n) hF₀)
    obtain ⟨x, -, rfl⟩ := mem_map.mp hy₀
    exact ⟨x, fun F hF => (mem_map' _).mp (hy _ (mem_map_of_mem (transporta n) hF))⟩
  · rintro ⟨x, hx⟩
    refine ⟨desplaza n x, fun F' hF' => ?_⟩
    obtain ⟨F, hF, rfl⟩ := mem_map.mp hF'
    exact mem_map_of_mem _ (hx F hF)

/-- Si existe algún transversal, `2 ≤ τ(𝓕)` equivale a que todo transversal tenga al menos dos
elementos. -/
lemma two_le_tau_iff {𝓕 : Finset (Finset ℕ)} (h : ∃ T : Finset ℕ, ∀ F ∈ 𝓕, (T ∩ F).Nonempty) :
    2 ≤ B.tau 𝓕 ↔ ∀ T : Finset ℕ, (∀ F ∈ 𝓕, (T ∩ F).Nonempty) → 2 ≤ T.card := by
  obtain ⟨T₀, hT₀⟩ := h
  have hne : {t | ∃ T : Finset ℕ, T.card = t ∧ ∀ F ∈ 𝓕, (T ∩ F).Nonempty}.Nonempty :=
    ⟨_, T₀, rfl, hT₀⟩
  unfold B.tau
  constructor
  · intro h2 T hT
    exact h2.trans (Nat.sInf_le ⟨T, rfl, hT⟩)
  · intro hall
    obtain ⟨T, hT, hTF⟩ := Nat.sInf_mem hne
    rw [← hT]
    exact hall T hTF

lemma two_le_tau_map_iff {n : ℕ} {𝓕 : Finset (Finset (Fin n))} (hne : ∀ F ∈ 𝓕, F.Nonempty) :
    2 ≤ B.tau (𝓕.map (transporta n)) ↔
      ∀ T : Finset (Fin n), (∀ F ∈ 𝓕, (F ∩ T).Nonempty) → 2 ≤ T.card := by
  have hT₀ : ∀ F' ∈ 𝓕.map (transporta n),
      ((univ : Finset (Fin n)).map (desplaza n) ∩ F').Nonempty := by
    intro F' hF'
    obtain ⟨F, hF, rfl⟩ := mem_map.mp hF'
    rw [transporta_apply, ← map_inter, map_nonempty, univ_inter]
    exact hne F hF
  rw [two_le_tau_iff ⟨_, hT₀⟩]
  constructor
  · intro h T hT
    have h' := h (T.map (desplaza n)) (by
      intro F' hF'
      obtain ⟨F, hF, rfl⟩ := mem_map.mp hF'
      rw [transporta_apply, ← map_inter, map_nonempty, inter_comm]
      exact hT F hF)
    rwa [card_map] at h'
  · intro h T' hT'
    have hT : ∀ F ∈ 𝓕, (F ∩ univ.filter fun i => desplaza n i ∈ T').Nonempty := by
      intro F hF
      obtain ⟨y, hy⟩ := hT' _ (mem_map_of_mem (transporta n) hF)
      rw [mem_inter, transporta_apply] at hy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hy.2
      exact ⟨i, mem_inter.mpr ⟨hi, mem_filter.mpr ⟨mem_univ _, hy.1⟩⟩⟩
    refine (h _ hT).trans ?_
    rw [← card_map (desplaza n)]
    apply card_le_card
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
    exact (mem_filter.mp hi).2

/-- Para una familia no vacía, la conclusión de `B` (cota por el supremo de `𝒢_{s,k}`) equivale a
la de `Enunciado.lean` (existencia de `x ∉ Y` con `|𝓕| ≤ |𝓕_{s,k}(x, Y)|`). -/
lemma cota_map_iff {n s k : ℕ} {𝓕 : Finset (Finset (Fin n))} (h : 𝓕.Nonempty) :
    (𝓕.map (transporta n)).card ≤ (B.familiasG n s k).sup Finset.card ↔
      ∃ x : Fin n, ∃ Y ∈ estables n k s, x ∉ Y ∧ 𝓕.card ≤ (familiaHM n k s x Y).card := by
  rw [card_map, Finset.le_sup_iff (by rw [bot_eq_zero]; exact card_pos.mpr h)]
  constructor
  · rintro ⟨G, hG, hle⟩
    simp only [B.familiasG, mem_image, mem_filter, mem_product] at hG
    obtain ⟨⟨x', Y'⟩, ⟨⟨hx', hY'⟩, hxY⟩, rfl⟩ := hG
    obtain ⟨Y, hY, rfl⟩ := exists_of_mem_establesB hY'
    obtain ⟨x, rfl⟩ := exists_desplaza_eq hx'
    refine ⟨x, Y, hY, fun hx => hxY (mem_map_of_mem _ hx), ?_⟩
    rwa [card_familiaHMB] at hle
  · rintro ⟨x, Y, hY, hxY, hle⟩
    refine ⟨B.familiaHM n s k (desplaza n x) (Y.map (desplaza n)), ?_, ?_⟩
    · simp only [B.familiasG, mem_image, mem_filter, mem_product]
      exact ⟨(desplaza n x, Y.map (desplaza n)),
        ⟨⟨desplaza_mem_Icc x, (map_mem_establesB_iff Y).mpr hY⟩, by rwa [mem_map']⟩, rfl⟩
    · rwa [card_familiaHMB]

/-- La afirmación de `Conjetura` para `n`, `s` y `k` fijos. -/
def CotaA (n s k : ℕ) : Prop :=
  ∀ 𝓕 : Finset (Finset (Fin n)),
    𝓕 ⊆ estables n k s →
    (𝓕 : Set (Finset (Fin n))).Intersecting →
    (¬ ∃ x : Fin n, ∀ F ∈ 𝓕, x ∈ F) →
    (∀ T : Finset (Fin n), (∀ F ∈ 𝓕, (F ∩ T).Nonempty) → 2 ≤ T.card) →
    ∃ x : Fin n, ∃ Y ∈ estables n k s, x ∉ Y ∧ 𝓕.card ≤ (familiaHM n k s x Y).card

/-- Para cada `n`, `s` y `k ≥ 1`, las dos afirmaciones coinciden. -/
theorem cotaA_iff_cotaHM {n s k : ℕ} (hk : 1 ≤ k) : CotaA n s k ↔ B.CotaHM n s k := by
  have miembros : ∀ 𝓕 : Finset (Finset (Fin n)), 𝓕 ⊆ estables n k s → ∀ F ∈ 𝓕, F.Nonempty := by
    intro 𝓕 h F hF
    rw [← card_pos, (mem_powersetCard.mp (mem_filter.mp (h hF)).1).2]
    omega
  have noVacia : ∀ 𝓕 : Finset (Finset (Fin n)),
      (∀ T : Finset (Fin n), (∀ F ∈ 𝓕, (F ∩ T).Nonempty) → 2 ≤ T.card) → 𝓕.Nonempty := by
    intro 𝓕 h
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    have := h ∅ (by simp)
    simp at this
  constructor
  · intro hA 𝓕' hsub hint hnstar htau
    obtain ⟨𝓕, rfl⟩ := exists_map_transporta hsub
    rw [map_subset_establesB_iff] at hsub
    rw [intersecting_map_iff] at hint
    rw [two_le_tau_map_iff (miembros 𝓕 hsub)] at htau
    have hne := noVacia 𝓕 htau
    rw [esEstrella_map_iff hne] at hnstar
    rw [cota_map_iff hne]
    exact hA 𝓕 hsub hint hnstar htau
  · intro hB 𝓕 hsub hint hnstar htau
    have hne := noVacia 𝓕 htau
    rw [← cota_map_iff hne]
    exact hB _ ((map_subset_establesB_iff 𝓕).mpr hsub) ((intersecting_map_iff 𝓕).mpr hint)
      (by rwa [esEstrella_map_iff hne]) ((two_le_tau_map_iff (miembros 𝓕 hsub)).mpr htau)

theorem equivalencia : Conjetura ↔ B.Conjetura := by
  constructor
  · intro h s k hs hk
    obtain ⟨N, hN⟩ := h s k hs hk
    exact ⟨N, fun n hn => (cotaA_iff_cotaHM (by omega)).mp (hN n hn)⟩
  · intro h s k hs hk
    obtain ⟨N, hN⟩ := h s k hs hk
    exact ⟨N, fun n hn => (cotaA_iff_cotaHM (by omega)).mpr (hN n hn)⟩

end Conjeturas.Arxiv26071291202
