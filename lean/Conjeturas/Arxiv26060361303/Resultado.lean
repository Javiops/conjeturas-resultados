import Conjeturas.Arxiv26060361303.Enunciado

/-!
# Refutación de la conjetura de Zou (arXiv 2606.03613): `m_{6,20}(3,3) = 5`

Con `k = 6`, `a = 3`, `n = 20` se cumplen todas las hipótesis (`2 ≤ 6`, `6 ≤ 20`, `3 < 6`,
`6 + 3 ≤ 20`), pero `m_{6,20}(3,3) = 5` es impar.

* **Cota inferior.** La familia `familia` (los conjuntos `B_j`, `j ∈ ℤ/5`, del archivo
  `contraejemplo.json`, con los puntos `1, …, 20` renombrados `0, …, 19`) tiene cinco
  `9`-conjuntos que se cortan dos a dos en exactamente `3` puntos.
* **Cota superior.** Sea `𝓕` una familia `(3,3)`-town mod `6` en `Fin 20`. Los tamaños posibles
  son `3`, `9` y `15` (`tam`). Dos `3`-conjuntos distintos se cortarían en menos de `3`
  puntos, y dos `15`-conjuntos distintos en `10, …, 14` puntos: hay a lo sumo uno de cada.
  Dos `9`-conjuntos distintos se cortan en exactamente `3` puntos, así que hay a lo sumo cinco
  (`no_seis`: para seis, el conteo de grados `∑ₓ (rₓ - 2)(rₓ - 3) ≥ 0` da `144 - 5·54 + 120 =
  -6 < 0`). Si hay un `15`-conjunto `L`, todo `9`-conjunto está contenido en `L`, y tres de ellos
  cubrirían al menos `9 + 9 + 9 - 3 - 3 - 3 = 18 > 15` puntos. Si hay un `3`-conjunto `A`, todo
  `9`-conjunto contiene a `A` y dos de ellos se cortan exactamente en `A`, así que tres de ellos
  cubrirían `9 + 9 + 9 - 3 - 3 - 3 + 3 = 21 > 20` puntos. En total `|𝓕| ≤ 5`.
-/

namespace Conjeturas.Arxiv26060361303

open Finset

/-! ## Cota inferior: una familia de cinco conjuntos

Los cinco `9`-conjuntos del contraejemplo (puntos `1, …, 20` renombrados `0, …, 19`). -/

def B0 : Finset (Fin 20) := {0, 2, 4, 5, 9, 10, 14, 15, 18}
def B1 : Finset (Fin 20) := {0, 1, 3, 5, 6, 10, 11, 16, 19}
def B2 : Finset (Fin 20) := {1, 2, 4, 6, 7, 11, 12, 15, 17}
def B3 : Finset (Fin 20) := {0, 2, 3, 7, 8, 12, 13, 16, 18}
def B4 : Finset (Fin 20) := {1, 3, 4, 8, 9, 13, 14, 17, 19}

def familia : Finset (Finset (Fin 20)) := {B0, B1, B2, B3, B4}

/-- Cada `B_j` tiene `9 ≡ 3` puntos y dos distintos se cortan en `3` puntos (cálculo explícito
con `decide`). -/
theorem familia_town : IsTownFamily 6 3 3 familia := by
  refine ⟨fun F hF => ?_, fun F hF F' hF' hne => ?_⟩
  · simp only [familia, mem_insert, mem_singleton] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [familia, mem_insert, mem_singleton] at hF hF'
    rcases hF with rfl | rfl | rfl | rfl | rfl <;> rcases hF' with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide

theorem familia_card : familia.card = 5 := by
  unfold familia
  decide

/-! ## Cota superior -/

/-- Los tamaños `≡ 3 (mod 6)` de subconjuntos de `Fin 20`. -/
theorem tam (F : Finset (Fin 20)) (h : F.card ≡ 3 [MOD 6]) :
    F.card = 3 ∨ F.card = 9 ∨ F.card = 15 := by
  have h20 : F.card ≤ 20 := by simpa using F.card_le_univ
  unfold Nat.ModEq at h
  omega

/-- `|F| + |G| ≤ |F ∩ G| + 20`. -/
theorem inter_ge (F G : Finset (Fin 20)) : F.card + G.card ≤ (F ∩ G).card + 20 := by
  have h1 := card_union_add_card_inter F G
  have h2 : (F ∪ G).card ≤ 20 := by simpa using (F ∪ G).card_le_univ
  omega

/-- Dos conjuntos distintos del mismo tamaño se cortan en menos puntos que ese tamaño. -/
theorem inter_lt {α : Type*} [DecidableEq α] (F G : Finset α) (hne : F ≠ G)
    (hc : F.card = G.card) : (F ∩ G).card < F.card := by
  by_contra hcon
  have heq : F ∩ G = F := eq_of_subset_of_card_le inter_subset_left (by omega)
  have hsub : F ⊆ G := by rw [← heq]; exact inter_subset_right
  exact hne (eq_of_subset_of_card_le hsub (by omega))

/-- Si `|F ∩ G| = |F|`, entonces `F ⊆ G`. -/
theorem subset_of_card_inter {α : Type*} [DecidableEq α] (F G : Finset α)
    (h : F.card ≤ (F ∩ G).card) : F ⊆ G := by
  have heq : F ∩ G = F := eq_of_subset_of_card_le inter_subset_left h
  rw [← heq]
  exact inter_subset_right

/-- Doble conteo: `∑ₓ rₓ = ∑_{G ∈ 𝓖} |G|`, con `rₓ` el número de miembros que contienen a `x`. -/
theorem suma_grados {α : Type*} [Fintype α] [DecidableEq α] (𝓖 : Finset (Finset α)) :
    ∑ x : α, ((𝓖.filter (fun G => x ∈ G)).card : ℤ) = ∑ G ∈ 𝓖, (G.card : ℤ) := by
  simp only [natCast_card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun G _ => ?_)
  simp

/-- Doble conteo: `∑ₓ rₓ² = ∑_{G, G' ∈ 𝓖} |G ∩ G'|`. -/
theorem suma_grados_cuad {α : Type*} [Fintype α] [DecidableEq α] (𝓖 : Finset (Finset α)) :
    ∑ x : α, ((𝓖.filter (fun G => x ∈ G)).card : ℤ) ^ 2 =
      ∑ G ∈ 𝓖, ∑ G' ∈ 𝓖, ((G ∩ G').card : ℤ) := by
  have key : ∀ x : α, ((𝓖.filter (fun G => x ∈ G)).card : ℤ) ^ 2 =
      ∑ G ∈ 𝓖, ∑ G' ∈ 𝓖, if x ∈ G ∩ G' then (1 : ℤ) else 0 := by
    intro x
    rw [sq, natCast_card_filter, sum_mul_sum]
    refine sum_congr rfl (fun G _ => sum_congr rfl (fun G' _ => ?_))
    by_cases h1 : x ∈ G <;> by_cases h2 : x ∈ G' <;> simp [h1, h2]
  rw [sum_congr rfl (fun x _ => key x), sum_comm]
  refine sum_congr rfl (fun G _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun G' _ => ?_)
  rw [sum_boole, filter_univ_mem]

/-- No hay seis `9`-conjuntos de `Fin 20` que se corten dos a dos en exactamente `3` puntos. -/
theorem no_seis (𝓖 : Finset (Finset (Fin 20))) (h6 : 𝓖.card = 6)
    (h9 : ∀ G ∈ 𝓖, G.card = 9)
    (h3 : ∀ G ∈ 𝓖, ∀ G' ∈ 𝓖, G ≠ G' → (G ∩ G').card = 3) : False := by
  have hs1 : ∑ G ∈ 𝓖, (G.card : ℤ) = 54 := by
    rw [sum_congr rfl (fun G hG => by rw [h9 G hG])]
    simp [h6]
  have hfila : ∀ G ∈ 𝓖, ∑ G' ∈ 𝓖, ((G ∩ G').card : ℤ) = 24 := by
    intro G hG
    rw [← add_sum_erase 𝓖 (fun G' => ((G ∩ G').card : ℤ)) hG]
    simp only [inter_self, h9 G hG]
    rw [sum_congr rfl (fun G' hG' => by
      rw [h3 G hG G' (mem_of_mem_erase hG') (ne_of_mem_erase hG').symm])]
    simp [card_erase_of_mem hG, h6]
  have hs2 : ∑ G ∈ 𝓖, ∑ G' ∈ 𝓖, ((G ∩ G').card : ℤ) = 144 := by
    rw [sum_congr rfl hfila]
    simp [h6]
  set r : Fin 20 → ℤ := fun x => ((𝓖.filter (fun G => x ∈ G)).card : ℤ) with hr
  have hr1 : ∑ x, r x = 54 := by rw [hr, suma_grados, hs1]
  have hr2 : ∑ x, r x ^ 2 = 144 := by rw [hr, suma_grados_cuad, hs2]
  have hnn : 0 ≤ ∑ x, (r x - 2) * (r x - 3) := by
    refine sum_nonneg (fun x _ => ?_)
    rcases le_or_gt (r x) 2 with h | h
    · nlinarith
    · have : 3 ≤ r x := by omega
      nlinarith
  have hexp : ∑ x, (r x - 2) * (r x - 3) = ∑ x, r x ^ 2 - 5 * ∑ x, r x + 120 := by
    rw [mul_sum, ← sum_sub_distrib]
    have h120 : (120 : ℤ) = ∑ _x : Fin 20, (6 : ℤ) := by simp
    rw [h120, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by ring)
  rw [hexp, hr1, hr2] at hnn
  norm_num at hnn

/-- **Cota superior:** toda familia `(3,3)`-town mod `6` en `Fin 20` tiene a lo sumo `5`
miembros. -/
theorem cota (𝓕 : Finset (Finset (Fin 20))) (h : IsTownFamily 6 3 3 𝓕) : 𝓕.card ≤ 5 := by
  obtain ⟨hs, hi⟩ := h
  have hi' : ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, F ≠ F' → (F ∩ F').card % 6 = 3 := by
    intro F hF F' hF' hne
    have := hi F hF F' hF' hne
    unfold Nat.ModEq at this
    omega
  set 𝓐 := 𝓕.filter (fun F => F.card = 3) with h𝓐
  set 𝓑 := 𝓕.filter (fun F => F.card = 9) with h𝓑
  set 𝓛 := 𝓕.filter (fun F => F.card = 15) with h𝓛
  -- `𝓕` se reparte según el tamaño.
  have hcub : 𝓕 ⊆ 𝓐 ∪ 𝓑 ∪ 𝓛 := by
    intro F hF
    simp only [h𝓐, h𝓑, h𝓛, mem_union, mem_filter]
    rcases tam F (hs F hF) with h | h | h <;> simp [hF, h]
  have hcard : 𝓕.card ≤ 𝓐.card + 𝓑.card + 𝓛.card := by
    have e1 := card_le_card hcub
    have e2 := card_union_le (𝓐 ∪ 𝓑) 𝓛
    have e3 := card_union_le 𝓐 𝓑
    omega
  -- A lo sumo un `3`-conjunto.
  have hA1 : 𝓐.card ≤ 1 := by
    rw [card_le_one]
    intro A hA A' hA'
    rw [mem_filter] at hA hA'
    by_contra hne
    have h1 := inter_lt A A' hne (by rw [hA.2, hA'.2])
    have h2 := hi' A hA.1 A' hA'.1 hne
    omega
  -- A lo sumo un `15`-conjunto.
  have hL1 : 𝓛.card ≤ 1 := by
    rw [card_le_one]
    intro L hL L' hL'
    rw [mem_filter] at hL hL'
    by_contra hne
    have h1 := inter_lt L L' hne (by rw [hL.2, hL'.2])
    have h2 := hi' L hL.1 L' hL'.1 hne
    have h3 := inter_ge L L'
    omega
  -- Dos `9`-conjuntos distintos se cortan en exactamente `3` puntos.
  have hB3 : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → (B ∩ B').card = 3 := by
    intro B hB B' hB' hne
    rw [mem_filter] at hB hB'
    have h1 := inter_lt B B' hne (by rw [hB.2, hB'.2])
    have h2 := hi' B hB.1 B' hB'.1 hne
    omega
  -- A lo sumo cinco `9`-conjuntos.
  have hB5 : 𝓑.card ≤ 5 := by
    by_contra hlt
    obtain ⟨𝓖, h𝓖, h6⟩ := exists_subset_card_eq (show 6 ≤ 𝓑.card by omega)
    exact no_seis 𝓖 h6 (fun G hG => (mem_filter.1 (h𝓖 hG)).2)
      (fun G hG G' hG' hne => hB3 G (h𝓖 hG) G' (h𝓖 hG') hne)
  -- Con un `15`-conjunto, a lo sumo dos `9`-conjuntos.
  have hBL : 0 < 𝓛.card → 𝓑.card ≤ 2 := by
    intro hpos
    obtain ⟨L, hL⟩ := card_pos.1 hpos
    rw [mem_filter] at hL
    have hsub : ∀ B ∈ 𝓑, B ⊆ L := by
      intro B hB
      rw [mem_filter] at hB
      have hne : B ≠ L := by
        intro heq
        rw [heq] at hB
        omega
      have h1 := hi' B hB.1 L hL.1 hne
      have h2 := inter_ge B L
      have h3 : (B ∩ L).card ≤ B.card := card_le_card inter_subset_left
      exact subset_of_card_inter B L (by omega)
    by_contra hgt
    obtain ⟨X, hX, Y, hY, Z, hZ, hXY, hXZ, hYZ⟩ := two_lt_card.1 (not_le.1 hgt)
    have cX := (mem_filter.1 hX).2
    have cY := (mem_filter.1 hY).2
    have cZ := (mem_filter.1 hZ).2
    have iXY := hB3 X hX Y hY hXY
    have iXZ := hB3 X hX Z hZ hXZ
    have iYZ := hB3 Y hY Z hZ hYZ
    have e1 := card_union_add_card_inter X Y
    have e2 := card_union_add_card_inter (X ∪ Y) Z
    have e3 : ((X ∪ Y) ∩ Z).card ≤ (X ∩ Z).card + (Y ∩ Z).card := by
      rw [union_inter_distrib_right]
      exact card_union_le _ _
    have e4 : (X ∪ Y ∪ Z).card ≤ L.card :=
      card_le_card (union_subset (union_subset (hsub X hX) (hsub Y hY)) (hsub Z hZ))
    omega
  -- Con un `3`-conjunto, a lo sumo dos `9`-conjuntos.
  have hBA : 0 < 𝓐.card → 𝓑.card ≤ 2 := by
    intro hpos
    obtain ⟨A, hA⟩ := card_pos.1 hpos
    rw [mem_filter] at hA
    have hsub : ∀ B ∈ 𝓑, A ⊆ B := by
      intro B hB
      rw [mem_filter] at hB
      have hne : A ≠ B := by
        intro heq
        rw [heq] at hA
        omega
      have h1 := hi' A hA.1 B hB.1 hne
      have h3 : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
      exact subset_of_card_inter A B (by omega)
    have hinter : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → B ∩ B' = A := by
      intro B hB B' hB' hne
      symm
      exact eq_of_subset_of_card_le (subset_inter (hsub B hB) (hsub B' hB'))
        (by rw [hB3 B hB B' hB' hne, hA.2])
    by_contra hgt
    obtain ⟨X, hX, Y, hY, Z, hZ, hXY, hXZ, hYZ⟩ := two_lt_card.1 (not_le.1 hgt)
    have cX := (mem_filter.1 hX).2
    have cY := (mem_filter.1 hY).2
    have cZ := (mem_filter.1 hZ).2
    have iXY := hB3 X hX Y hY hXY
    have e1 := card_union_add_card_inter X Y
    have e2 := card_union_add_card_inter (X ∪ Y) Z
    have e3 : (X ∪ Y) ∩ Z = A := by
      rw [union_inter_distrib_right, hinter X hX Z hZ hXZ, hinter Y hY Z hZ hYZ, union_self]
    have e4 : (X ∪ Y ∪ Z).card ≤ 20 := by simpa using (X ∪ Y ∪ Z).card_le_univ
    rw [e3] at e2
    omega
  rcases Nat.eq_zero_or_pos 𝓛.card with hL0 | hL0
  · rcases Nat.eq_zero_or_pos 𝓐.card with hA0 | hA0
    · omega
    · have := hBA hA0
      omega
  · have := hBL hL0
    omega

/-- `m_{6,20}(3,3) = 5`. -/
theorem maxTown_6_20 : maxTown 6 20 3 3 = 5 := by
  unfold maxTown
  apply IsGreatest.csSup_eq
  refine ⟨⟨familia, familia_town, familia_card⟩, ?_⟩
  rintro s ⟨𝓕, h𝓕, rfl⟩
  exact cota 𝓕 h𝓕

/-- **La conjetura es falsa:** con `k = 6`, `n = 20`, `a = 3` se cumplen las hipótesis y
`m_{6,20}(3,3) = 5` es impar. -/
theorem refutacion : ¬ Conjetura := by
  intro h
  have h5 := h 6 20 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [maxTown_6_20] at h5
  exact absurd h5 (by decide)

end Conjeturas.Arxiv26060361303
