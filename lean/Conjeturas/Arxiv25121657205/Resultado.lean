import Conjeturas.Arxiv25121657205.Enunciado

/-!
# Demostración de la conjetura de arXiv:2512.16572 (`cong: formula for difference`)

Estructura de la prueba (formalización de las ideas de `prueba.md`):

1. **Potenciales y la norma `N_H`** (`facetPots`, `NR`, `NZ`): `N_H(z)` es el máximo de `⟨f, z⟩`
   sobre los potenciales-faceta (enteros, 1-lipschitzianos, normalizados, con grafo de aristas
   tensas conexo). Lema de desplazamiento (`shift`): todo potencial lipschitziano real está
   dominado por uno de ellos. Dualidad (`mem_smul_P_iff`, vía Hahn–Banach): `z ∈ c·P_H ⟺
   N_H(z) ≤ c`. Lema 2 (`lemma2`, con operaciones de retículo `min`/`max` y un argumento de
   valor intermedio): existe un óptimo común en `y` y `y + (e_a - e_b)`. Propiedad de
   descomposición entera (`idp`) y fórmula `N_G(y) = min_l (|l| + N_H(y - l e_{ij}))`.
2. **Serie de Ehrhart y análisis por rectas**: `h^*_{P_H} = (1-t)^{n-1} ∑_y t^{N(y)}` y la
   identidad `#{N_G = m} - #{N_H = m} = 2 #{y : N(y) < m < N(y + e)}` (`global_identity`),
   probada recta a recta (`LineHyp.identity`).
3. **La triangulación `Γ`**: pureza, vértices = arcos, potencial `f_σ` de cada faceta,
   coordenadas enteras (unimodularidad), linealidad de `N` en los conos, unicidad del interior
   relativo, facetas visibles; una dirección genérica `u ≈ e_i - e_j` (raíces de polinomios) y
   los conos semiabiertos (`HO_exists`, `HO_unique`, `HO_slope`).
4. **Series generatrices**: `(1-t)^{n-1} GF{η = c} = ∑_{σ: φ(f_σ)=c} t^{r(σ)}` (= `A_c`),
   `GF{ζ = c} = t^c GF{η = c}` (palindromía), descomposición por interiores relativos de
   `h_{Γ_s}` (`relint_count`).
5. **Ensamblaje**: `h_{Γ_s} - h_{Γ_{s-1}} = A_{h_s+1}`, la parte (a) y la parte (b)
   (no negatividad y palindromía vía `Polynomial.reflect`).
-/

/-! ## Parte 1: potenciales, la norma `N_H`, dualidad -/

namespace Conjeturas.Arxiv25121657205

open Finset

noncomputable section

open scoped Classical Pointwise

variable {n : ℕ}

/-! ### Potenciales lipschitzianos y aristas tensas -/

/-- `g` es 1-lipschitziano sobre las aristas de `H`. -/
def Lip (H : SimpleGraph (Fin n)) (g : Fin n → ℝ) : Prop :=
  ∀ u v, H.Adj u v → g u - g v ≤ 1

lemma lip_abs_le {H : SimpleGraph (Fin n)} {g : Fin n → ℝ} (hg : Lip H g) {u v : Fin n}
    (h : H.Adj u v) : |g u - g v| ≤ 1 := by
  rw [_root_.abs_le]
  refine ⟨?_, hg u v h⟩
  have := hg v u h.symm
  linarith

/-- Grafo de las aristas tensas de `g`. -/
def tightG (H : SimpleGraph (Fin n)) (g : Fin n → ℝ) : SimpleGraph (Fin n) where
  Adj u v := H.Adj u v ∧ |g u - g v| = 1
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1.ne rfl⟩

/-- Pares ordenados de vértices adyacentes no tensos. -/
def nonTight (H : SimpleGraph (Fin n)) (g : Fin n → ℝ) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => H.Adj p.1 p.2 ∧ |g p.1 - g p.2| ≠ 1)

/-- Caja `[-m, m]ⁿ ∩ ℤⁿ`. -/
def boxZ (n m : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m

lemma mem_boxZ {m : ℕ} {y : Fin n → ℤ} : y ∈ boxZ n m ↔ ∀ k, |y k| ≤ m := by
  simp only [boxZ, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- Potenciales-faceta: enteros, lipschitzianos, normalizados en `r`, con grafo tenso conexo. -/
def facetPots (H : SimpleGraph (Fin n)) (r : Fin n) : Finset (Fin n → ℤ) :=
  (boxZ n n).filter (fun f => Lip H (aReal f) ∧ f r = 0 ∧ (tightG H (aReal f)).Connected)

/-- La norma `N_H(z) = max_{f} ⟨f, z⟩` (máximo sobre los potenciales-faceta). -/
def NR (H : SimpleGraph (Fin n)) (r : Fin n) (z : Fin n → ℝ) : ℝ :=
  if h : (facetPots H r).Nonempty then (facetPots H r).sup' h (fun f => aReal f ⬝ᵥ z) else 0

/-- Versión entera de la norma. -/
def NZ (H : SimpleGraph (Fin n)) (r : Fin n) (y : Fin n → ℤ) : ℤ :=
  if h : (facetPots H r).Nonempty then (facetPots H r).sup' h (fun f => f ⬝ᵥ y) else 0

lemma aReal_dot (f z : Fin n → ℤ) : aReal f ⬝ᵥ aReal z = ((f ⬝ᵥ z : ℤ) : ℝ) := by
  simp [aReal, dotProduct]

lemma aReal_add (a b : Fin n → ℤ) : aReal (a + b) = aReal a + aReal b := by
  funext k; simp [aReal]

lemma aReal_sub (a b : Fin n → ℤ) : aReal (a - b) = aReal a - aReal b := by
  funext k; simp [aReal]

lemma aReal_neg (a : Fin n → ℤ) : aReal (-a) = -aReal a := by
  funext k; simp [aReal]

lemma aReal_zsmul (c : ℤ) (a : Fin n → ℤ) : aReal (c • a) = (c : ℝ) • aReal a := by
  funext k; simp [aReal]

lemma aReal_zero : aReal (0 : Fin n → ℤ) = 0 := by
  funext k; simp [aReal]

lemma aReal_injective : Function.Injective (aReal (n := n)) := by
  intro a b h
  funext k
  have := congrFun h k
  simpa [aReal] using this

lemma sum_aReal (y : Fin n → ℤ) : ∑ k, aReal y k = ((∑ k, y k : ℤ) : ℝ) := by
  simp [aReal]

lemma le_NR {H : SimpleGraph (Fin n)} {r : Fin n} {f : Fin n → ℤ} (hf : f ∈ facetPots H r)
    (z : Fin n → ℝ) : aReal f ⬝ᵥ z ≤ NR H r z := by
  have hne : (facetPots H r).Nonempty := ⟨f, hf⟩
  rw [NR, dite_eq_left hne]
  exact Finset.le_sup' (fun f => aReal f ⬝ᵥ z) hf

lemma exists_NR {H : SimpleGraph (Fin n)} {r : Fin n} (hne : (facetPots H r).Nonempty)
    (z : Fin n → ℝ) : ∃ f ∈ facetPots H r, aReal f ⬝ᵥ z = NR H r z := by
  rw [NR, dite_eq_left hne]
  obtain ⟨f, hf, h⟩ := Finset.exists_mem_eq_sup' hne (fun f => aReal f ⬝ᵥ z)
  exact ⟨f, hf, h.symm⟩

lemma le_NZ {H : SimpleGraph (Fin n)} {r : Fin n} {f : Fin n → ℤ} (hf : f ∈ facetPots H r)
    (y : Fin n → ℤ) : f ⬝ᵥ y ≤ NZ H r y := by
  have hne : (facetPots H r).Nonempty := ⟨f, hf⟩
  rw [NZ, dite_eq_left hne]
  exact Finset.le_sup' (fun f => f ⬝ᵥ y) hf

lemma exists_NZ {H : SimpleGraph (Fin n)} {r : Fin n} (hne : (facetPots H r).Nonempty)
    (y : Fin n → ℤ) : ∃ f ∈ facetPots H r, f ⬝ᵥ y = NZ H r y := by
  rw [NZ, dite_eq_left hne]
  obtain ⟨f, hf, h⟩ := Finset.exists_mem_eq_sup' hne (fun f => f ⬝ᵥ y)
  exact ⟨f, hf, h.symm⟩

lemma NZ_cast {H : SimpleGraph (Fin n)} {r : Fin n} (hne : (facetPots H r).Nonempty)
    (y : Fin n → ℤ) : (NZ H r y : ℝ) = NR H r (aReal y) := by
  apply le_antisymm
  · obtain ⟨f, hf, h⟩ := exists_NZ hne y
    rw [← h, ← aReal_dot]
    exact le_NR hf _
  · obtain ⟨f, hf, h⟩ := exists_NR hne (aReal y)
    rw [← h, aReal_dot]
    exact_mod_cast le_NZ hf y

/-! ### Caso conexo: potenciales enteros -/

lemma tight_walk_int {H : SimpleGraph (Fin n)} {g : Fin n → ℝ} {u v : Fin n}
    (W : (tightG H g).Walk u v) : ∃ m : ℤ, g u - g v = m ∧ |(m : ℝ)| ≤ W.length := by
  induction W with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons h W ih =>
    rename_i a b c
    obtain ⟨m, hm, hle⟩ := ih
    have h2 : |g a - g b| = 1 := h.2
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    rcases (abs_eq (zero_le_one' ℝ)).1 h2 with h3 | h3
    · refine ⟨m + 1, by push_cast; linarith, ?_⟩
      push_cast
      calc |(m : ℝ) + 1| ≤ |(m : ℝ)| + |1| := abs_add_le _ _
        _ ≤ W.length + 1 := by rw [abs_one]; linarith
    · refine ⟨m - 1, by push_cast; linarith, ?_⟩
      push_cast
      calc |(m : ℝ) - 1| ≤ |(m : ℝ)| + |1| := abs_sub _ _
        _ ≤ W.length + 1 := by rw [abs_one]; linarith

lemma exists_facetPot_of_connected {H : SimpleGraph (Fin n)} {r : Fin n} {g : Fin n → ℝ}
    (hg : Lip H g) (hc : (tightG H g).Connected) :
    ∃ f ∈ facetPots H r, aReal f = fun k => g k - g r := by
  have key : ∀ k, ∃ m : ℤ, g k - g r = m ∧ |(m : ℝ)| ≤ n := by
    intro k
    obtain ⟨W⟩ := hc.preconnected k r
    obtain ⟨m, hm, hle⟩ := tight_walk_int W.bypass
    refine ⟨m, hm, hle.trans ?_⟩
    have := (W.bypass_isPath).length_lt
    simp only [Fintype.card_fin] at this
    exact_mod_cast this.le
  choose m hm hb using key
  have hcast : aReal m = fun k => g k - g r := by
    funext k; simp [aReal, hm k]
  refine ⟨m, ?_, hcast⟩
  simp only [facetPots, Finset.mem_filter]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_boxZ]
    intro k
    have := hb k
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  · intro u v huv
    rw [hcast]
    have := hg u v huv
    simp only
    linarith
  · have := hm r
    simp only [sub_self] at this
    exact_mod_cast this.symm
  · have : tightG H (aReal m) = tightG H g := by
      ext u v
      simp only [tightG, hcast]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [← h2]; congr 1; ring
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [← h2]; congr 1; ring
    rw [this]
    exact hc

/-! ### Paso de desplazamiento -/

lemma exists_cross {H : SimpleGraph (Fin n)} (hH : H.Connected) {S : Finset (Fin n)}
    {a b : Fin n} (ha : a ∈ S) (hb : b ∉ S) : ∃ u ∈ S, ∃ w ∉ S, H.Adj u w := by
  obtain ⟨W⟩ := hH.preconnected a b
  induction W with
  | nil => exact absurd ha hb
  | cons h W ih =>
    rename_i x y z
    by_cases hy : y ∈ S
    · exact ih hy hb
    · exact ⟨x, ha, y, hy, h⟩

lemma dot_shift (g z : Fin n → ℝ) (S : Finset (Fin n)) (t : ℝ) :
    (fun k => g k + if k ∈ S then t else 0) ⬝ᵥ z = g ⬝ᵥ z + t * ∑ k ∈ S, z k := by
  simp only [dotProduct, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

lemma shift_step {H : SimpleGraph (Fin n)} {g : Fin n → ℝ} (hg : Lip H g) (S : Finset (Fin n))
    (hcross : ∃ u ∈ S, ∃ w ∉ S, H.Adj u w)
    (hnt : ∀ u ∈ S, ∀ w ∉ S, H.Adj u w → |g u - g w| ≠ 1) :
    ∃ t : ℝ, 0 < t ∧ Lip H (fun k => g k + if k ∈ S then t else 0) ∧
      (nonTight H (fun k => g k + if k ∈ S then t else 0)).card < (nonTight H g).card := by
  set C : Finset (Fin n × Fin n) :=
    univ.filter (fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ H.Adj p.1 p.2) with hC
  have hCne : C.Nonempty := by
    obtain ⟨u, hu, w, hw, huw⟩ := hcross
    exact ⟨(u, w), by simp [hC, hu, hw, huw]⟩
  set slack : Fin n × Fin n → ℝ := fun p => 1 - (g p.1 - g p.2) with hslack
  have hslack_pos : ∀ p ∈ C, 0 < slack p := by
    intro p hp
    simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h1 := hg p.1 p.2 hp.2.2
    have h2 := hnt p.1 hp.1 p.2 hp.2.1 hp.2.2
    have h3 : g p.1 - g p.2 ≠ 1 := fun h => h2 (by rw [h, abs_one])
    simp only [hslack]
    have : g p.1 - g p.2 < 1 := lt_of_le_of_ne h1 h3
    linarith
  obtain ⟨p₀, hp₀, hp₀min⟩ := Finset.exists_min_image C slack hCne
  set t := slack p₀ with ht
  have ht0 : 0 < t := hslack_pos p₀ hp₀
  set g' : Fin n → ℝ := fun k => g k + if k ∈ S then t else 0 with hg'
  have hp₀' := hp₀
  simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at hp₀'
  refine ⟨t, ht0, ?_, ?_⟩
  · intro u v huv
    simp only
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [hu, hv, ite_true]; have := hg u v huv; linarith
    · simp only [hu, hv, ite_true, ite_false, add_zero]
      have hmin := hp₀min (u, v) (by simp [hC, hu, hv, huv])
      simp only [hslack, ht] at hmin ⊢
      linarith
    · simp only [hu, hv, ite_true, ite_false, add_zero]
      have := hg u v huv; linarith
    · simp only [hu, hv, ite_false, add_zero]; exact hg u v huv
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨p₀, ?_, ?_⟩
      · simp only [nonTight, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hp₀'.2.2, hnt p₀.1 hp₀'.1 p₀.2 hp₀'.2.1 hp₀'.2.2⟩
      · simp only [nonTight, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
        intro _
        simp only [hp₀'.1, hp₀'.2.1, ite_true, ite_false, add_zero, ht, hslack]
        rw [show g p₀.1 + (1 - (g p₀.1 - g p₀.2)) - g p₀.2 = 1 by ring, abs_one]
    · intro p hp
      simp only [nonTight, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨hp.1, fun htight => hp.2 ?_⟩
      by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S
      · simp only [h1, h2, ite_true]; rw [← htight]; congr 1; ring
      · exact absurd htight (hnt p.1 h1 p.2 h2 hp.1)
      · exact absurd (by rw [abs_sub_comm]; exact htight) (hnt p.2 h2 p.1 h1 hp.1.symm)
      · simp only [h1, h2, ite_false, add_zero]; exact htight

lemma not_connected_exists {G : SimpleGraph (Fin n)} (r : Fin n) (h : ¬ G.Connected) :
    ∃ v, ¬ G.Reachable r v := by
  by_contra hcon
  push Not at hcon
  apply h
  rw [SimpleGraph.connected_iff]
  exact ⟨fun a b => ((hcon a).symm).trans (hcon b), ⟨r⟩⟩

/-- **Lema de desplazamiento**: todo potencial lipschitziano está dominado, sobre `z` con
`∑ z = 0`, por un potencial-faceta. -/
theorem shift {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) {z : Fin n → ℝ}
    (hz : ∑ k, z k = 0) : ∀ {g : Fin n → ℝ}, Lip H g →
    ∃ f ∈ facetPots H r, g ⬝ᵥ z ≤ aReal f ⬝ᵥ z := by
  intro g hg
  induction hm : (nonTight H g).card using Nat.strong_induction_on generalizing g with
  | _ m ih =>
  by_cases hc : (tightG H g).Connected
  · obtain ⟨f, hf, hfg⟩ := exists_facetPot_of_connected (r := r) hg hc
    refine ⟨f, hf, le_of_eq ?_⟩
    rw [hfg]
    simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero,
      sub_zero]
  · obtain ⟨v, hv⟩ := not_connected_exists r hc
    set C : Finset (Fin n) := univ.filter (fun w => (tightG H g).Reachable v w) with hCdef
    have hvC : v ∈ C := by simp [hCdef]
    have hrC : r ∉ C := by
      simp only [hCdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => hv h.symm
    have hCnt : ∀ u ∈ C, ∀ w ∉ C, H.Adj u w → |g u - g w| ≠ 1 := by
      intro u hu w hw huw htight
      simp only [hCdef, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
      exact hw (hu.trans (SimpleGraph.Adj.reachable ⟨huw, htight⟩))
    by_cases hs : 0 ≤ ∑ k ∈ C, z k
    · obtain ⟨t, ht0, hlip, hlt⟩ := shift_step hg C (exists_cross hH hvC hrC) hCnt
      obtain ⟨f, hf, hle⟩ := ih _ (hm ▸ hlt) hlip rfl
      refine ⟨f, hf, le_trans ?_ hle⟩
      rw [dot_shift]
      exact le_add_of_nonneg_right (mul_nonneg ht0.le hs)
    · set S := univ \ C with hS
      have hrS : r ∈ S := by simp [hS, hrC]
      have hvS : v ∉ S := by simp [hS, hvC]
      have hSnt : ∀ u ∈ S, ∀ w ∉ S, H.Adj u w → |g u - g w| ≠ 1 := by
        intro u hu w hw huw
        simp only [hS, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hu hw
        rw [abs_sub_comm]
        exact hCnt w hw u hu huw.symm
      obtain ⟨t, ht0, hlip, hlt⟩ := shift_step hg S (exists_cross hH hrS hvS) hSnt
      obtain ⟨f, hf, hle⟩ := ih _ (hm ▸ hlt) hlip rfl
      refine ⟨f, hf, le_trans ?_ hle⟩
      rw [dot_shift]
      have hsum : ∑ k ∈ S, z k = - ∑ k ∈ C, z k := by
        have h1 := Finset.sum_sdiff (Finset.subset_univ C) (f := z)
        rw [← hS] at h1
        linarith
      rw [hsum]
      exact le_add_of_nonneg_right (mul_nonneg ht0.le (by linarith))

lemma Lip_zero (H : SimpleGraph (Fin n)) : Lip H 0 := by
  intro u v _; simp

lemma facetPots_nonempty {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) :
    (facetPots H r).Nonempty := by
  obtain ⟨f, hf, -⟩ := shift hH r (z := 0) (by simp) (Lip_zero H)
  exact ⟨f, hf⟩

theorem le_NR_of_Lip {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) {z : Fin n → ℝ}
    (hz : ∑ k, z k = 0) {g : Fin n → ℝ} (hg : Lip H g) : g ⬝ᵥ z ≤ NR H r z := by
  obtain ⟨f, hf, hle⟩ := shift hH r hz hg
  exact hle.trans (le_NR hf z)

/-! ### El polítopo y la dualidad -/

/-- El vector entero `e_u - e_v`. -/
def vZ (u v : Fin n) : Fin n → ℤ := Pi.single u 1 - Pi.single v 1

lemma aReal_vZ (u v : Fin n) : aReal (vZ u v) = vecArista u v := by
  funext k
  simp only [aReal, vZ, vecArista, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp

lemma dot_vZ (f : Fin n → ℤ) (u v : Fin n) : f ⬝ᵥ vZ u v = f u - f v := by
  simp [vZ, dotProduct_sub, dotProduct_single]

lemma dot_vecArista (g : Fin n → ℝ) (u v : Fin n) : g ⬝ᵥ vecArista u v = g u - g v := by
  simp [vecArista, dotProduct_sub, dotProduct_single]

lemma sum_vZ (u v : Fin n) : ∑ k, vZ u v k = 0 := by
  simp [vZ, Finset.sum_sub_distrib]

lemma vZ_add_vZ (u v : Fin n) : vZ u v + vZ v u = 0 := by
  funext k; simp [vZ]

lemma vZ_swap (u v : Fin n) : vZ v u = - vZ u v := by
  funext k; simp [vZ]

def adjPairs (H : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => H.Adj p.1 p.2)

def arcF (H : SimpleGraph (Fin n)) : Finset (Fin n → ℝ) :=
  (adjPairs H).image (fun p => vecArista p.1 p.2)

lemma politopo_eq_hull (H : SimpleGraph (Fin n)) :
    politopoSimetrico H = convexHull ℝ (arcF H : Set (Fin n → ℝ)) := by
  unfold politopoSimetrico arcF adjPairs
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨u, v, h, rfl⟩; exact ⟨u, v, h, rfl⟩
  · rintro ⟨u, v, h, rfl⟩; exact ⟨u, v, h, rfl⟩

lemma convex_dot_le (g : Fin n → ℝ) (c : ℝ) : Convex ℝ {x : Fin n → ℝ | g ⬝ᵥ x ≤ c} :=
  convex_halfSpace_le (f := fun x => g ⬝ᵥ x)
    ⟨fun x y => dotProduct_add g x y, fun a x => dotProduct_smul a g x⟩ c

lemma dot_le_one_of_mem_P {H : SimpleGraph (Fin n)} {g : Fin n → ℝ} (hg : Lip H g)
    {x : Fin n → ℝ} (hx : x ∈ politopoSimetrico H) : g ⬝ᵥ x ≤ 1 := by
  refine convexHull_min ?_ (convex_dot_le g 1) hx
  rintro _ ⟨u, v, h, rfl⟩
  simp only [Set.mem_ofPred_eq, dot_vecArista]
  exact hg u v h

lemma sum_eq_zero_of_mem_P {H : SimpleGraph (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ politopoSimetrico H) : ∑ k, x k = 0 := by
  have h1 : (fun _ => (1 : ℝ)) ⬝ᵥ x ≤ 0 := by
    refine convexHull_min ?_ (convex_dot_le _ 0) hx
    rintro _ ⟨u, v, h, rfl⟩
    simp [dot_vecArista]
  have h2 : (fun _ => (-1 : ℝ)) ⬝ᵥ x ≤ 0 := by
    refine convexHull_min ?_ (convex_dot_le _ 0) hx
    rintro _ ⟨u, v, h, rfl⟩
    simp [dot_vecArista]
  simp only [dotProduct, one_mul, neg_one_mul, Finset.sum_neg_distrib] at h1 h2
  linarith

lemma zero_mem_P {H : SimpleGraph (Fin n)} {u v : Fin n} (h : H.Adj u v) :
    (0 : Fin n → ℝ) ∈ politopoSimetrico H := by
  have h1 : vecArista u v ∈ politopoSimetrico H := subset_convexHull ℝ _ ⟨u, v, h, rfl⟩
  have h2 : vecArista v u ∈ politopoSimetrico H := subset_convexHull ℝ _ ⟨v, u, h.symm, rfl⟩
  have := (convex_convexHull ℝ _) h1 h2 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have heq : (1/2 : ℝ) • vecArista u v + (1/2 : ℝ) • vecArista v u = 0 := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, vecArista, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
    ring
  rw [heq] at this
  exact this

lemma const_of_adj_eq {H : SimpleGraph (Fin n)} (hH : H.Connected) {g : Fin n → ℝ}
    (h : ∀ u v, H.Adj u v → g u = g v) (a b : Fin n) : g a = g b := by
  obtain ⟨W⟩ := hH.preconnected a b
  induction W with
  | nil => rfl
  | cons hadj W ih => exact (h _ _ hadj).trans ih

lemma dot_eq_of_strongDual (ℓ : StrongDual ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    (fun k => ℓ (Pi.single k 1)) ⬝ᵥ x = ℓ x := by
  conv_rhs => rw [pi_eq_sum_univ' x]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Dualidad**: `z ∈ c·P_H ⟺ N_H(z) ≤ c` (para `∑ z = 0`, `c ≥ 0`). -/
theorem mem_smul_P_iff {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) {a b : Fin n}
    (hab : H.Adj a b) {z : Fin n → ℝ} (hz : ∑ k, z k = 0) {c : ℝ} (hc : 0 ≤ c) :
    (∃ x ∈ politopoSimetrico H, z = c • x) ↔ NR H r z ≤ c := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨f, hf, hfeq⟩ := exists_NR (facetPots_nonempty hH r) (c • x)
    rw [← hfeq, dotProduct_smul, smul_eq_mul]
    have hfl : Lip H (aReal f) := (Finset.mem_filter.1 hf).2.1
    have := dot_le_one_of_mem_P hfl hx
    calc c * (aReal f ⬝ᵥ x) ≤ c * 1 := mul_le_mul_of_nonneg_left this hc
      _ = c := mul_one c
  · intro hN
    by_contra hcon
    set T : Set (Fin n → ℝ) := c • politopoSimetrico H with hT
    have hPconv : Convex ℝ (politopoSimetrico H) := convex_convexHull ℝ _
    have hTconv : Convex ℝ T := hPconv.smul c
    have hPcomp : IsCompact (politopoSimetrico H) := by
      rw [politopo_eq_hull]
      exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (arcF H).finite_toSet
    have hTclosed : IsClosed T := (hPcomp.smul c).isClosed
    have hzT : z ∉ T := by
      rintro hzT
      rw [hT, Set.mem_smul_set] at hzT
      obtain ⟨x, hx, hxz⟩ := hzT
      exact hcon ⟨x, hx, hxz.symm⟩
    obtain ⟨ℓ, u, hℓz, hℓT⟩ := geometric_hahn_banach_point_closed hTconv hTclosed hzT
    set g : Fin n → ℝ := fun k => - ℓ (Pi.single k 1) with hg
    have hgdot : ∀ x, g ⬝ᵥ x = - ℓ x := by
      intro x
      rw [← dot_eq_of_strongDual ℓ x]
      simp only [hg, dotProduct, neg_mul, Finset.sum_neg_distrib]
    have h0T : (0 : Fin n → ℝ) ∈ T := by
      rw [hT, Set.mem_smul_set]
      exact ⟨0, zero_mem_P hab, smul_zero c⟩
    have hu0 : u < 0 := by have := hℓT 0 h0T; simpa using this
    have hgz : 0 < g ⬝ᵥ z := by rw [hgdot]; linarith
    by_cases hall : ∀ p ∈ adjPairs H, g p.1 - g p.2 ≤ 0
    · have hconst : ∀ u v, H.Adj u v → g u = g v := by
        intro u v huv
        have h1 := hall (u, v) (by simp [adjPairs, huv])
        have h2 := hall (v, u) (by simp [adjPairs, huv.symm])
        simp only at h1 h2
        linarith
      have hgz0 : g ⬝ᵥ z = 0 := by
        have : g = fun _ => g r := funext fun k => const_of_adj_eq hH hconst k r
        rw [this]
        simp only [dotProduct, ← Finset.mul_sum, hz, mul_zero]
      linarith
    · push Not at hall
      obtain ⟨p₁, hp₁, hp₁pos⟩ := hall
      obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image (adjPairs H) (fun p => g p.1 - g p.2)
        ⟨p₁, hp₁⟩
      set M := g p.1 - g p.2 with hM
      have hMpos : 0 < M := lt_of_lt_of_le hp₁pos (hpmax p₁ hp₁)
      have hpadj : H.Adj p.1 p.2 := (Finset.mem_filter.1 hp).2
      have hlip : Lip H (M⁻¹ • g) := by
        intro u v huv
        have := hpmax (u, v) (by simp [adjPairs, huv])
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
        rw [inv_mul_le_iff₀ hMpos, mul_one]
        exact this
      have hvT : c • vecArista p.1 p.2 ∈ T := by
        rw [hT, Set.mem_smul_set]
        exact ⟨_, subset_convexHull ℝ _ ⟨p.1, p.2, hpadj, rfl⟩, rfl⟩
      have h1 := hℓT _ hvT
      have h2 : ℓ (c • vecArista p.1 p.2) = - (c * M) := by
        have := hgdot (vecArista p.1 p.2)
        rw [dot_vecArista] at this
        rw [map_smul, smul_eq_mul, hM, this]
        ring
      have hgzM : c * M < g ⬝ᵥ z := by rw [hgdot]; linarith
      have hle := le_NR_of_Lip hH r hz hlip
      rw [smul_dotProduct, smul_eq_mul] at hle
      have : c < M⁻¹ * (g ⬝ᵥ z) := by
        rw [lt_inv_mul_iff₀ hMpos]
        linarith
      linarith

/-! ### Propiedades de `N` -/

section PropN

variable {H : SimpleGraph (Fin n)} {r : Fin n}

lemma lip_of_mem {f : Fin n → ℤ} (hf : f ∈ facetPots H r) : Lip H (aReal f) :=
  (Finset.mem_filter.1 hf).2.1

lemma lipZ_of_mem {f : Fin n → ℤ} (hf : f ∈ facetPots H r) {u v : Fin n} (h : H.Adj u v) :
    f u - f v ≤ 1 := by
  have := lip_of_mem hf u v h
  simp only [aReal] at this
  exact_mod_cast this

lemma box_of_mem {f : Fin n → ℤ} (hf : f ∈ facetPots H r) (k : Fin n) : |f k| ≤ n :=
  mem_boxZ.1 (Finset.mem_filter.1 hf).1 k

lemma lip_aReal_iff {g : Fin n → ℤ} : Lip H (aReal g) ↔ ∀ u v, H.Adj u v → g u - g v ≤ 1 := by
  constructor
  · intro h u v huv; have := h u v huv; simp only [aReal] at this; exact_mod_cast this
  · intro h u v huv; have := h u v huv; simp only [aReal]; exact_mod_cast this

lemma NZ_le_of_forall (hne : (facetPots H r).Nonempty) {y : Fin n → ℤ} {c : ℤ}
    (h : ∀ f ∈ facetPots H r, f ⬝ᵥ y ≤ c) : NZ H r y ≤ c := by
  obtain ⟨f, hf, he⟩ := exists_NZ hne y
  rw [← he]; exact h f hf

lemma neg_mem_facetPots {f : Fin n → ℤ} (hf : f ∈ facetPots H r) : -f ∈ facetPots H r := by
  simp only [facetPots, Finset.mem_filter] at hf ⊢
  obtain ⟨hb, hl, h0, hc⟩ := hf
  refine ⟨?_, ?_, by simp [h0], ?_⟩
  · rw [mem_boxZ] at hb ⊢; intro k; simpa using hb k
  · intro u v huv
    have := hl v u huv.symm
    simp only [aReal, Pi.neg_apply, Int.cast_neg] at this ⊢
    linarith
  · have : tightG H (aReal (-f)) = tightG H (aReal f) := by
      ext u v
      simp only [tightG, aReal, Pi.neg_apply, Int.cast_neg]
      rw [show -(f u : ℝ) - -(f v : ℝ) = -((f u : ℝ) - f v) by ring, abs_neg]
    rw [this]; exact hc

variable (hH : H.Connected)
include hH

lemma NZ_cast' (y : Fin n → ℤ) : (NZ H r y : ℝ) = NR H r (aReal y) :=
  NZ_cast (facetPots_nonempty hH r) y

lemma le_NZ_of_lip {y : Fin n → ℤ} (hy : ∑ k, y k = 0) {g : Fin n → ℤ}
    (hg : ∀ u v, H.Adj u v → g u - g v ≤ 1) : g ⬝ᵥ y ≤ NZ H r y := by
  have h1 := le_NR_of_Lip hH r (z := aReal y) (by rw [sum_aReal, hy]; simp)
    (lip_aReal_iff.2 hg)
  rw [aReal_dot, ← NZ_cast' hH] at h1
  exact_mod_cast h1

lemma NZ_add_le (a b : Fin n → ℤ) : NZ H r (a + b) ≤ NZ H r a + NZ H r b := by
  obtain ⟨f, hf, he⟩ := exists_NZ (facetPots_nonempty hH r) (a + b)
  rw [← he, dotProduct_add]
  exact add_le_add (le_NZ hf a) (le_NZ hf b)

lemma NZ_neg (y : Fin n → ℤ) : NZ H r (-y) = NZ H r y := by
  have hne := facetPots_nonempty hH r
  apply le_antisymm
  · obtain ⟨f, hf, he⟩ := exists_NZ hne (-y)
    rw [← he, dotProduct_neg, ← neg_dotProduct]
    exact le_NZ (neg_mem_facetPots hf) y
  · obtain ⟨f, hf, he⟩ := exists_NZ hne y
    rw [← he, ← neg_neg y, dotProduct_neg, ← neg_dotProduct, neg_neg]
    exact le_NZ (neg_mem_facetPots hf) _

lemma NZ_nsmul (k : ℕ) (y : Fin n → ℤ) : NZ H r (k • y) = k * NZ H r y := by
  have hne := facetPots_nonempty hH r
  apply le_antisymm
  · obtain ⟨f, hf, he⟩ := exists_NZ hne (k • y)
    rw [← he, dotProduct_smul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_NZ hf y) (by positivity)
  · obtain ⟨f, hf, he⟩ := exists_NZ hne y
    rw [← he]
    have := le_NZ hf (k • y)
    rw [dotProduct_smul, nsmul_eq_mul] at this
    exact this

lemma NZ_zero : NZ H r 0 = 0 := by
  have := NZ_nsmul hH (r := r) 0 0
  simpa using this

lemma NZ_nonneg {y : Fin n → ℤ} (hy : ∑ k, y k = 0) : 0 ≤ NZ H r y := by
  have := le_NZ_of_lip hH (r := r) hy (g := 0) (by intro u v _; simp)
  simpa using this

lemma abs_coord_le {y : Fin n → ℤ} (hy : ∑ k, y k = 0) (k : Fin n) : |y k| ≤ NZ H r y := by
  have hl : ∀ s : ℤ, |s| ≤ 1 → ∀ u v, H.Adj u v →
      (fun w => if w = k then s else 0 : Fin n → ℤ) u -
        (fun w => if w = k then s else 0 : Fin n → ℤ) v ≤ 1 := by
    intro s hs u v _
    rw [abs_le] at hs
    simp only
    split_ifs <;> omega
  have hd : ∀ s : ℤ, (fun w => if w = k then s else 0 : Fin n → ℤ) ⬝ᵥ y = s * y k := by
    intro s
    simp [dotProduct, ite_mul, zero_mul, Finset.sum_ite_eq']
  have h1 := le_NZ_of_lip hH (r := r) hy (hl 1 (by simp))
  have h2 := le_NZ_of_lip hH (r := r) hy (hl (-1) (by simp))
  rw [hd] at h1 h2
  rw [abs_le]; constructor <;> linarith

lemma mem_box_of_NZ_le {y : Fin n → ℤ} (hy : ∑ k, y k = 0) {m : ℕ} (hm : NZ H r y ≤ m) :
    y ∈ boxZ n m := by
  rw [mem_boxZ]
  intro k
  exact (abs_coord_le hH hy k).trans hm

lemma NZ_eq_zero_iff {y : Fin n → ℤ} (hy : ∑ k, y k = 0) : NZ H r y = 0 ↔ y = 0 := by
  constructor
  · intro h
    funext k
    have := abs_coord_le hH (r := r) hy k
    rw [h] at this
    simpa using this
  · rintro rfl; exact NZ_zero hH

lemma NZ_vZ_le_one {u v : Fin n} (huv : H.Adj u v) : NZ H r (vZ u v) ≤ 1 := by
  apply NZ_le_of_forall (facetPots_nonempty hH r)
  intro f hf
  rw [dot_vZ]
  exact lipZ_of_mem hf huv

lemma NZ_vZ {u v : Fin n} (huv : H.Adj u v) : NZ H r (vZ u v) = 1 := by
  refine le_antisymm (NZ_vZ_le_one hH huv) ?_
  have := abs_coord_le hH (r := r) (sum_vZ u v) u
  have h1 : vZ u v u = 1 := by simp [vZ, huv.ne]
  rw [h1, abs_one] at this
  exact this

lemma NZ_vZ_ge_two {a b : Fin n} (hab : a ≠ b) (hnadj : ¬ H.Adj b a) :
    2 ≤ NZ H r (vZ a b) := by
  set g : Fin n → ℤ := fun w => if w = b then 0 else if H.Adj b w then 1 else 2 with hg
  have hlip : ∀ u v, H.Adj u v → g u - g v ≤ 1 := by
    intro u v huv
    simp only [hg]
    by_cases hu : u = b
    · have hv : v ≠ b := fun h => huv.ne (hu.trans h.symm)
      have hbv : H.Adj b v := hu ▸ huv
      simp [hu, hv, hbv]
    · by_cases hv : v = b
      · have hbu : H.Adj b u := hv ▸ huv.symm
        simp [hu, hv, hbu]
      · by_cases h1 : H.Adj b u <;> by_cases h2 : H.Adj b v <;> simp [hu, hv, h1, h2]
  have := le_NZ_of_lip hH (r := r) (sum_vZ a b) hlip
  rw [dot_vZ] at this
  simpa [hg, hab, hnadj] using this

end PropN

/-! ### Lema 2: óptimo común en `y` y `y + (e_a - e_b)` -/

lemma int_ivt (ψ : ℤ → ℤ) (hψ : ∀ c, ψ c - 1 ≤ ψ (c + 1)) {lo hi T : ℤ} (hle : lo ≤ hi)
    (hlo : T ≤ ψ lo) (hhi : ψ hi ≤ T) : ∃ c, ψ c = T := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, hi - lo = k := ⟨(hi - lo).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  induction k generalizing lo with
  | zero =>
    have : hi = lo := by omega
    subst this
    exact ⟨hi, le_antisymm hhi hlo⟩
  | succ k ih =>
    by_cases h : ψ lo = T
    · exact ⟨lo, h⟩
    · have hlt : T < ψ lo := lt_of_le_of_ne hlo (Ne.symm h)
      exact ih (lo := lo + 1) (by omega) (by have := hψ lo; omega) (by push_cast at hk; omega)

theorem lemma2 {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) {y : Fin n → ℤ}
    (hy : ∑ k, y k = 0) {a b : Fin n} :
    ∃ f ∈ facetPots H r, f ⬝ᵥ y = NZ H r y ∧ f ⬝ᵥ (y + vZ a b) = NZ H r (y + vZ a b) := by
  have hne := facetPots_nonempty hH r
  set F := facetPots H r with hF
  set φ : (Fin n → ℤ) → ℤ := fun f => f a - f b with hφ
  have hdot : ∀ f : Fin n → ℤ, f ⬝ᵥ (y + vZ a b) = f ⬝ᵥ y + φ f := by
    intro f; rw [dotProduct_add, dot_vZ]
  set A := F.filter (fun f => f ⬝ᵥ y = NZ H r y) with hA
  have hAne : A.Nonempty := by
    obtain ⟨f, hf, h⟩ := exists_NZ hne y
    exact ⟨f, Finset.mem_filter.2 ⟨hf, h⟩⟩
  obtain ⟨fp, hfpA, hfpmax⟩ := Finset.exists_max_image A φ hAne
  have hfpF : fp ∈ F := (Finset.mem_filter.1 hfpA).1
  have hfpy : fp ⬝ᵥ y = NZ H r y := (Finset.mem_filter.1 hfpA).2
  refine ⟨fp, hfpF, hfpy, ?_⟩
  by_contra hne'
  have hlt : fp ⬝ᵥ (y + vZ a b) < NZ H r (y + vZ a b) := lt_of_le_of_ne (le_NZ hfpF _) hne'
  obtain ⟨g₀, hg₀F, hg₀⟩ := exists_NZ hne (y + vZ a b)
  have hg₀y : g₀ ⬝ᵥ y ≤ NZ H r y := le_NZ hg₀F y
  rw [hdot, hfpy] at hlt
  rw [hdot] at hg₀
  set B := F.filter (fun g => φ fp < φ g) with hB
  have hg₀B : g₀ ∈ B := Finset.mem_filter.2 ⟨hg₀F, by linarith⟩
  set t : (Fin n → ℤ) → ℝ :=
    fun g => ((NZ H r y - g ⬝ᵥ y : ℤ) : ℝ) / ((φ g - φ fp : ℤ) : ℝ) with ht
  obtain ⟨gs, hgsB, hgsmin⟩ := Finset.exists_min_image B t ⟨g₀, hg₀B⟩
  have hgsF : gs ∈ F := (Finset.mem_filter.1 hgsB).1
  have hgsφ : φ fp < φ gs := (Finset.mem_filter.1 hgsB).2
  have hden : (0:ℝ) < ((φ gs - φ fp : ℤ) : ℝ) := by exact_mod_cast sub_pos.2 hgsφ
  set ts := t gs with hts
  have hnum : 0 < NZ H r y - gs ⬝ᵥ y := by
    have h1 : gs ⬝ᵥ y ≤ NZ H r y := le_NZ hgsF y
    rcases lt_or_eq_of_le h1 with h2 | h2
    · linarith
    · exfalso
      have := hfpmax gs (Finset.mem_filter.2 ⟨hgsF, h2⟩)
      linarith
  have hts0 : 0 < ts := div_pos (by exact_mod_cast hnum) hden
  have hts1 : ts < 1 := by
    have h1 : ts ≤ t g₀ := hgsmin g₀ hg₀B
    have hden0 : (0:ℝ) < ((φ g₀ - φ fp : ℤ) : ℝ) := by
      exact_mod_cast sub_pos.2 (Finset.mem_filter.1 hg₀B).2
    have h2 : t g₀ < 1 := by
      simp only [ht]
      rw [div_lt_one hden0]
      exact_mod_cast (by linarith : NZ H r y - g₀ ⬝ᵥ y < φ g₀ - φ fp)
    linarith
  have hgs_eq : ((gs ⬝ᵥ y : ℤ) : ℝ) + ts * φ gs = NZ H r y + ts * φ fp := by
    have : ts * ((φ gs - φ fp : ℤ) : ℝ) = ((NZ H r y - gs ⬝ᵥ y : ℤ) : ℝ) := by
      simp only [hts, ht]
      field_simp
    push_cast at this
    linarith
  have hbound : ∀ h ∈ F, ((h ⬝ᵥ y : ℤ) : ℝ) + ts * φ h ≤ NZ H r y + ts * φ fp := by
    intro h hh
    by_cases hφh : φ h ≤ φ fp
    · have h1' : ((h ⬝ᵥ y : ℤ) : ℝ) ≤ NZ H r y := by exact_mod_cast le_NZ hh y
      have h2 : (φ h : ℝ) ≤ φ fp := by exact_mod_cast hφh
      have h3 : ts * (φ h : ℝ) ≤ ts * φ fp := mul_le_mul_of_nonneg_left h2 hts0.le
      linarith
    · push Not at hφh
      have hhB : h ∈ B := Finset.mem_filter.2 ⟨hh, hφh⟩
      have h1 : ts ≤ t h := hgsmin h hhB
      have hdenh : (0:ℝ) < ((φ h - φ fp : ℤ) : ℝ) := by exact_mod_cast sub_pos.2 hφh
      simp only [ht] at h1
      rw [le_div_iff₀ hdenh] at h1
      push_cast at h1
      linarith
  set z : Fin n → ℝ := aReal y + ts • aReal (vZ a b) with hz
  have hzsum : ∑ k, z k = 0 := by
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_aReal, hy, sum_vZ]
    simp
  have hdotz : ∀ h : Fin n → ℤ, aReal h ⬝ᵥ z = ((h ⬝ᵥ y : ℤ) : ℝ) + ts * φ h := by
    intro h
    rw [hz, dotProduct_add, dotProduct_smul, aReal_dot, aReal_dot, dot_vZ, smul_eq_mul]
  have hNz : NR H r z = NZ H r y + ts * φ fp := by
    apply le_antisymm
    · obtain ⟨h, hh, heq⟩ := exists_NR hne z
      rw [← heq, hdotz]; exact hbound h hh
    · have := le_NR hfpF z
      rw [hdotz, hfpy] at this
      exact this
  -- operaciones de retículo
  have hlipF : ∀ f ∈ F, ∀ u v, H.Adj u v → f u - f v ≤ 1 := fun f hf u v huv =>
    lipZ_of_mem hf huv
  set kc : ℤ → Fin n → ℤ := fun c x => min (fp x) (gs x + c) with hkc
  set lc : ℤ → Fin n → ℤ := fun c x => max (fp x) (gs x + c) with hlc
  have hkc_lip : ∀ c, ∀ u v, H.Adj u v → kc c u - kc c v ≤ 1 := by
    intro c u v huv
    have h1 := hlipF fp hfpF u v huv
    have h2 := hlipF gs hgsF u v huv
    simp only [hkc]
    omega
  have hlc_lip : ∀ c, ∀ u v, H.Adj u v → lc c u - lc c v ≤ 1 := by
    intro c u v huv
    have h1 := hlipF fp hfpF u v huv
    have h2 := hlipF gs hgsF u v huv
    simp only [hlc]
    omega
  have hsum_kl : ∀ c, aReal (kc c) ⬝ᵥ z + aReal (lc c) ⬝ᵥ z =
      aReal fp ⬝ᵥ z + aReal gs ⬝ᵥ z := by
    intro c
    rw [← add_dotProduct, ← add_dotProduct]
    have : aReal (kc c) + aReal (lc c) = aReal fp + aReal gs + fun _ => (c : ℝ) := by
      funext x
      simp only [Pi.add_apply, aReal, hkc, hlc]
      have := min_add_max (fp x) (gs x + c)
      have h' : ((min (fp x) (gs x + c) : ℤ) : ℝ) + ((max (fp x) (gs x + c) : ℤ) : ℝ) =
          (fp x : ℝ) + gs x + c := by exact_mod_cast (by linarith)
      exact h'
    rw [this, add_dotProduct]
    simp only [dotProduct, ← Finset.mul_sum, hzsum, mul_zero, add_zero]
  have hkc_opt : ∀ c, aReal (kc c) ⬝ᵥ z = NR H r z := by
    intro c
    have h1 := le_NR_of_Lip hH r hzsum (lip_aReal_iff.2 (hkc_lip c))
    have h2 := le_NR_of_Lip hH r hzsum (lip_aReal_iff.2 (hlc_lip c))
    have h3 := hsum_kl c
    have h4 : aReal fp ⬝ᵥ z = NR H r z := by rw [hdotz, hfpy, hNz]
    have h5 : aReal gs ⬝ᵥ z = NR H r z := by rw [hdotz, hNz]; exact hgs_eq
    linarith
  -- valor intermedio
  set ψ : ℤ → ℤ := fun c => kc c a - kc c b with hψ
  have hψstep : ∀ c, ψ c - 1 ≤ ψ (c + 1) := by
    intro c
    simp only [hψ, hkc]
    omega
  have hbfp := box_of_mem hfpF
  have hbgs := box_of_mem hgsF
  have hψlo : ψ (-(3 * n)) = φ gs := by
    simp only [hψ, hkc, hφ]
    have ha1 := hbfp a; have ha2 := hbgs a; have hb1 := hbfp b; have hb2 := hbgs b
    rw [abs_le] at ha1 ha2 hb1 hb2
    rw [min_eq_right (by omega), min_eq_right (by omega)]
    ring
  have hψhi : ψ (3 * n) = φ fp := by
    simp only [hψ, hkc, hφ]
    have ha1 := hbfp a; have ha2 := hbgs a; have hb1 := hbfp b; have hb2 := hbgs b
    rw [abs_le] at ha1 ha2 hb1 hb2
    rw [min_eq_left (by omega), min_eq_left (by omega)]
  obtain ⟨c, hc⟩ := int_ivt ψ hψstep (lo := -(3 * n)) (hi := 3 * n) (T := φ fp + 1)
    (by omega) (by rw [hψlo]; omega) (by rw [hψhi]; omega)
  have hkey := hkc_opt c
  rw [hdotz, hNz] at hkey
  have hφk : φ (kc c) = φ fp + 1 := hc
  rw [hφk] at hkey
  push_cast at hkey
  have hts_eq : ts = ((NZ H r y - kc c ⬝ᵥ y : ℤ) : ℝ) := by push_cast; linarith
  have h0 : (0 : ℤ) < NZ H r y - kc c ⬝ᵥ y := by
    have : (0:ℝ) < ((NZ H r y - kc c ⬝ᵥ y : ℤ) : ℝ) := hts_eq ▸ hts0
    exact_mod_cast this
  have h1 : NZ H r y - kc c ⬝ᵥ y < 1 := by
    have : ((NZ H r y - kc c ⬝ᵥ y : ℤ) : ℝ) < 1 := hts_eq ▸ hts1
    exact_mod_cast this
  omega

/-- Pendiente en la dirección `e_a - e_b`: existe un potencial-faceta óptimo en `y` que la
realiza; todos los óptimos en `y` la acotan. -/
theorem slope_eq {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) {y : Fin n → ℤ}
    (hy : ∑ k, y k = 0) (a b : Fin n) :
    ∃ f ∈ facetPots H r, f ⬝ᵥ y = NZ H r y ∧ f a - f b = NZ H r (y + vZ a b) - NZ H r y := by
  obtain ⟨f, hf, h1, h2⟩ := lemma2 hH r hy (a := a) (b := b)
  refine ⟨f, hf, h1, ?_⟩
  rw [← h2, ← h1, dotProduct_add, dot_vZ]
  ring

/-! ### Propiedad de descomposición entera (IDP) -/

theorem idp {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) {a₀ b₀ : Fin n}
    (hab₀ : H.Adj a₀ b₀) : ∀ (m : ℕ) (y : Fin n → ℤ), ∑ k, y k = 0 → NZ H r y = m →
    ∃ l : List (Fin n × Fin n), (∀ p ∈ l, H.Adj p.1 p.2) ∧ l.length = m ∧
      (l.map (fun p => vZ p.1 p.2)).sum = y := by
  intro m
  induction m with
  | zero =>
    intro y hy h0
    have : y = 0 := (NZ_eq_zero_iff hH hy).1 (by exact_mod_cast h0)
    exact ⟨[], by simp, rfl, by simp [this]⟩
  | succ m ih =>
    intro y hy hm
    have hyR : ∑ k, aReal y k = 0 := by rw [sum_aReal, hy]; simp
    have hdual := (mem_smul_P_iff hH r hab₀ hyR (c := ((m + 1 : ℕ) : ℝ)) (by positivity)).2
      (by rw [← NZ_cast' hH, hm]; norm_cast)
    obtain ⟨x, hx, hyx⟩ := hdual
    rw [politopo_eq_hull, Finset.mem_convexHull'] at hx
    obtain ⟨w, hw0, hw1, hwx⟩ := hx
    obtain ⟨v, hv, hvpos⟩ : ∃ v ∈ arcF H, 0 < w v := by
      by_contra hcon
      push Not at hcon
      have : ∑ v ∈ arcF H, w v ≤ 0 := Finset.sum_nonpos hcon
      linarith
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
    have hpadj : H.Adj p.1 p.2 := (Finset.mem_filter.1 hp).2
    obtain ⟨f, hf, hfy, hfy'⟩ := lemma2 hH r hy (a := p.2) (b := p.1)
    have hflip := lip_of_mem hf
    have hkey : f p.1 - f p.2 = 1 := by
      have h1 : aReal f ⬝ᵥ aReal y = ((m + 1 : ℕ) : ℝ) := by
        rw [aReal_dot, hfy, hm]; norm_cast
      rw [hyx, dotProduct_smul, ← hwx, dotProduct_sum, smul_eq_mul] at h1
      have hm1 : (0:ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h2 : ∑ v ∈ arcF H, w v * (aReal f ⬝ᵥ v) = 1 := by
        have : ((m + 1 : ℕ) : ℝ) * ∑ v ∈ arcF H, w v * (aReal f ⬝ᵥ v) =
            ((m + 1 : ℕ) : ℝ) * 1 := by
          rw [mul_one, ← h1]
          congr 1
          exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, smul_eq_mul]
        exact mul_left_cancel₀ hm1.ne' this
      have h3 : ∀ v ∈ arcF H, aReal f ⬝ᵥ v ≤ 1 := by
        intro v hv'
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv'
        rw [dot_vecArista]
        exact hflip q.1 q.2 (Finset.mem_filter.1 hq).2
      have h4 : ∑ v ∈ arcF H, w v * (1 - aReal f ⬝ᵥ v) = 0 := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1, h2, sub_self]
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun v hv' =>
        mul_nonneg (hw0 v hv') (by linarith [h3 v hv']))).1 h4 _ hv
      rw [dot_vecArista] at h5
      have h6 := (mul_eq_zero.1 h5).resolve_left hvpos.ne'
      have h7 : (f p.1 : ℝ) - f p.2 = 1 := by simp only [aReal] at h6; linarith
      exact_mod_cast h7
    have hNy' : NZ H r (y + vZ p.2 p.1) = m := by
      rw [← hfy', dotProduct_add, dot_vZ, hfy, hm]
      push_cast
      omega
    have hy' : ∑ k, (y + vZ p.2 p.1) k = 0 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hy, sum_vZ, add_zero]
    obtain ⟨l, hl1, hl2, hl3⟩ := ih (y + vZ p.2 p.1) hy' hNy'
    refine ⟨p :: l, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hpadj
      · exact hl1 q hq
    · simp [hl2]
    · simp only [List.map_cons, List.sum_cons, hl3]
      funext k
      simp only [Pi.add_apply, vZ, Pi.sub_apply]
      ring

/-- `N` de una suma de arcos está acotada por el número de arcos. -/
lemma NZ_list_le {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n)
    (l : List (Fin n × Fin n)) (hl : ∀ p ∈ l, H.Adj p.1 p.2) :
    NZ H r (l.map (fun p => vZ p.1 p.2)).sum ≤ l.length := by
  induction l with
  | nil => simp [NZ_zero hH]
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := NZ_add_le hH (r := r) (vZ p.1 p.2) (l.map (fun p => vZ p.1 p.2)).sum
    have h2 := NZ_vZ_le_one hH (r := r) (hl p (List.mem_cons_self))
    have h3 := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    push_cast
    linarith

lemma NZ_zsmul_le {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) (l : ℤ)
    (x : Fin n → ℤ) : NZ H r (l • x) ≤ |l| * NZ H r x := by
  rcases Int.eq_nat_or_neg l with ⟨k, rfl | rfl⟩
  · rw [natCast_zsmul, NZ_nsmul hH, Nat.abs_cast]
  · rw [neg_smul, NZ_neg hH, natCast_zsmul, NZ_nsmul hH, abs_neg, Nat.abs_cast]

/-! ### `N_G` en términos de `N_{G ∖ ij}` -/

section GH

variable {G : SimpleGraph (Fin n)} {i j : Fin n}

lemma adj_of_del {u v : Fin n} (h : (G.deleteEdges {s(i, j)}).Adj u v) : G.Adj u v :=
  ((SimpleGraph.deleteEdges_adj).1 h).1

lemma del_or {u v : Fin n} (h : G.Adj u v) :
    (G.deleteEdges {s(i, j)}).Adj u v ∨ (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  by_cases hs : s(u, v) = s(i, j)
  · right
    rcases Sym2.eq_iff.1 hs with h1 | h1
    · left; exact h1
    · right; exact h1
  · left
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨h, by simpa using hs⟩

theorem NG_le (r : Fin n) (hG : G.Connected) (hH : (G.deleteEdges {s(i, j)}).Connected)
    (hij : G.Adj i j) {a₀ b₀ : Fin n} (hab₀ : (G.deleteEdges {s(i, j)}).Adj a₀ b₀)
    {y : Fin n → ℤ} (hy : ∑ k, y k = 0) (l : ℤ) :
    NZ G r y ≤ |l| + NZ (G.deleteEdges {s(i, j)}) r (y - l • vZ i j) := by
  set H := G.deleteEdges {s(i, j)} with hHdef
  have hy' : ∑ k, (y - l • vZ i j) k = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hy, sum_vZ, mul_zero, sub_zero]
  have hnn := NZ_nonneg hH (r := r) hy'
  obtain ⟨L, hL1, hL2, hL3⟩ := idp hH r hab₀ (NZ H r (y - l • vZ i j)).toNat _ hy'
    (Int.toNat_of_nonneg hnn).symm
  have h1 : NZ G r (y - l • vZ i j) ≤ NZ H r (y - l • vZ i j) := by
    have := NZ_list_le hG r L (fun p hp => adj_of_del (hL1 p hp))
    rw [hL3, hL2] at this
    rw [Int.toNat_of_nonneg hnn] at this
    exact this
  have h2 : NZ G r (l • vZ i j) ≤ |l| := by
    have := NZ_zsmul_le hG r l (vZ i j)
    rw [NZ_vZ hG hij, mul_one] at this
    exact this
  have h3 := NZ_add_le hG (r := r) (l • vZ i j) (y - l • vZ i j)
  rw [add_sub_cancel] at h3
  linarith

theorem NG_ge (r : Fin n) (hG : G.Connected) (hH : (G.deleteEdges {s(i, j)}).Connected)
    (hij : G.Adj i j) {y : Fin n → ℤ} (hy : ∑ k, y k = 0) :
    ∃ l : ℤ, |l| + NZ (G.deleteEdges {s(i, j)}) r (y - l • vZ i j) ≤ NZ G r y := by
  set H := G.deleteEdges {s(i, j)} with hHdef
  have key : ∀ L : List (Fin n × Fin n), (∀ p ∈ L, G.Adj p.1 p.2) →
      ∃ l : ℤ, |l| + NZ H r ((L.map (fun p => vZ p.1 p.2)).sum - l • vZ i j) ≤ L.length := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, by simp [NZ_zero hH]⟩
    | cons p L ih =>
      intro hL
      obtain ⟨l, hl⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      set S := (L.map (fun p => vZ p.1 p.2)).sum with hS
      rcases del_or (hL p List.mem_cons_self) with hp | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨l, ?_⟩
        have h3 := NZ_add_le hH (r := r) (vZ p.1 p.2) (S - l • vZ i j)
        have h4 := NZ_vZ_le_one hH (r := r) hp
        rw [show vZ p.1 p.2 + S - l • vZ i j = vZ p.1 p.2 + (S - l • vZ i j) by abel]
        push_cast
        linarith
      · refine ⟨l + 1, ?_⟩
        rw [h1, h2, show vZ i j + S - (l + 1) • vZ i j = S - l • vZ i j by
          rw [add_smul, one_smul]; abel]
        have := abs_add_le l 1
        rw [abs_one] at this
        push_cast
        linarith
      · refine ⟨l - 1, ?_⟩
        rw [h1, h2, vZ_swap, show -vZ i j + S - (l - 1) • vZ i j = S - l • vZ i j by
          rw [sub_smul, one_smul]; abel]
        have := abs_sub l 1
        rw [abs_one] at this
        push_cast
        linarith
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a b, G.Adj a b := ⟨i, j, hij⟩
  have hnn := NZ_nonneg hG (r := r) hy
  obtain ⟨L, hL1, hL2, hL3⟩ := idp hG r hab₀ (NZ G r y).toNat y hy
    (Int.toNat_of_nonneg hnn).symm
  obtain ⟨l, hl⟩ := key L hL1
  refine ⟨l, ?_⟩
  rw [hL3, hL2, Int.toNat_of_nonneg hnn] at hl
  exact hl

end GH

end

end Conjeturas.Arxiv25121657205

/-! ## Parte 2: serie de Ehrhart y análisis por rectas -/

namespace Conjeturas.Arxiv25121657205

open Finset

noncomputable section

variable {n : ℕ}

/-! ### Conteos y la serie de Ehrhart -/

def cntLe (H : SimpleGraph (Fin n)) (r : Fin n) (m : ℕ) : ℕ :=
  ((boxZ n m).filter (fun y => ∑ k, y k = 0 ∧ NZ H r y ≤ m)).card

def cntEq (H : SimpleGraph (Fin n)) (r : Fin n) (m : ℕ) : ℕ :=
  ((boxZ n m).filter (fun y => ∑ k, y k = 0 ∧ NZ H r y = m)).card

lemma boxZ_mono {m M : ℕ} (h : m ≤ M) : boxZ n m ⊆ boxZ n M := by
  intro y hy
  rw [mem_boxZ] at hy ⊢
  intro k
  exact (hy k).trans (by exact_mod_cast h)

lemma filter_box_eq {m M : ℕ} (h : m ≤ M) (P : (Fin n → ℤ) → Prop) [DecidablePred P]
    (hP : ∀ y, P y → y ∈ boxZ n m) : (boxZ n M).filter P = (boxZ n m).filter P := by
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, hy⟩; exact ⟨hP y hy, hy⟩
  · rintro ⟨hy1, hy⟩; exact ⟨boxZ_mono h hy1, hy⟩

theorem ehrhart_eq {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) {a b : Fin n}
    (hab : H.Adj a b) (m : ℕ) : ehrhart (politopoSimetrico H) m = cntLe H r m := by
  unfold ehrhart cntLe
  rw [← Set.ncard_coe_finset]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  constructor
  · rintro ⟨x, hx, hzx⟩
    have hsum : ∑ k, z k = 0 := by
      have h1 := sum_eq_zero_of_mem_P hx
      have h2 : ∑ k, aReal z k = (m : ℝ) * ∑ k, x k := by
        rw [hzx]; simp [Finset.mul_sum]
      rw [h1, mul_zero, sum_aReal] at h2
      exact_mod_cast h2
    have hN : NZ H r z ≤ m := by
      have := (mem_smul_P_iff hH r hab (z := aReal z) (by rw [sum_aReal, hsum]; simp)
        (c := (m : ℝ)) (by positivity)).1 ⟨x, hx, hzx⟩
      rw [← NZ_cast' hH] at this
      exact_mod_cast this
    exact ⟨mem_box_of_NZ_le hH hsum hN, hsum, hN⟩
  · rintro ⟨-, hsum, hN⟩
    exact (mem_smul_P_iff hH r hab (z := aReal z) (by rw [sum_aReal, hsum]; simp)
      (c := (m : ℝ)) (by positivity)).2 (by rw [← NZ_cast' hH]; exact_mod_cast hN)

lemma cntLe_zero {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) :
    cntLe H r 0 = cntEq H r 0 := by
  unfold cntLe cntEq
  congr 1
  apply Finset.filter_congr
  intro y _
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, le_antisymm (by exact_mod_cast h2) (NZ_nonneg hH h1)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.le⟩

lemma cntLe_succ {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) (m : ℕ) :
    cntLe H r (m + 1) = cntLe H r m + cntEq H r (m + 1) := by
  unfold cntLe cntEq
  have h1 : (boxZ n (m + 1)).filter (fun y => ∑ k, y k = 0 ∧ NZ H r y ≤ ((m + 1 : ℕ) : ℤ)) =
      (boxZ n (m + 1)).filter (fun y => ∑ k, y k = 0 ∧ NZ H r y ≤ (m : ℤ)) ∪
      (boxZ n (m + 1)).filter (fun y => ∑ k, y k = 0 ∧ NZ H r y = ((m + 1 : ℕ) : ℤ)) := by
    rw [← Finset.filter_or]
    apply Finset.filter_congr
    intro y _
    push_cast
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h2 with h3 | h3
      · left; exact ⟨h1, by omega⟩
      · right; exact ⟨h1, h3⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, h2.le⟩
  rw [h1, Finset.card_union_of_disjoint]
  · congr 1
    rw [filter_box_eq (m := m) (M := m + 1) (by omega)]
    rintro y ⟨h1, h2⟩
    exact mem_box_of_NZ_le hH h1 h2
  · rw [Finset.disjoint_filter]
    rintro y _ ⟨_, h2⟩ ⟨_, h3⟩
    push_cast at h3
    omega

theorem one_sub_mul_cntLe {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) :
    (1 - PowerSeries.X) * PowerSeries.mk (fun m => (cntLe H r m : ℤ)) =
      PowerSeries.mk (fun m => (cntEq H r m : ℤ)) := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
  rcases m with _ | m
  · rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk, cntLe_zero hH, sub_zero]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      cntLe_succ hH]
    push_cast
    ring

theorem hEstrella_eq {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) {a b : Fin n}
    (hab : H.Adj a b) :
    hEstrella H = (1 - PowerSeries.X) ^ (n - 1) * PowerSeries.mk (fun m => (cntEq H r m : ℤ)) := by
  have hn : 1 ≤ n := by
    have : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.2 ⟨a⟩
    simp only [Fintype.card_fin] at this
    omega
  unfold hEstrella
  have : (fun m => (ehrhart (politopoSimetrico H) m : ℤ)) = fun m => (cntLe H r m : ℤ) := by
    funext m; rw [ehrhart_eq hH r hab]
  rw [this, ← one_sub_mul_cntLe hH r, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]

/-! ### Análisis sobre una recta -/

section Linea

variable (a b : ℤ → ℤ)

/-- Hipótesis sobre una recta: `a = N_H` y `b = N_G` restringidas a `y₀ + kℤ e`. -/
structure LineHyp : Prop where
  conv : ∀ k, a k - a (k - 1) ≤ a (k + 1) - a k
  fwd : ∃ K, 2 ≤ a (K + 1) - a K
  bwd : ∃ K, a K - a (K - 1) ≤ -2
  b_le : ∀ k l, b k ≤ |l| + a (k - l)
  b_ge : ∀ k, ∃ l, |l| + a (k - l) ≤ b k
  b_abs : ∀ k, |k| ≤ b k

variable {a b}

lemma LineHyp.d_mono (h : LineHyp a b) {k k' : ℤ} (hk : k ≤ k') :
    a (k + 1) - a k ≤ a (k' + 1) - a k' := by
  induction k', hk using Int.leInduction with
  | base => exact le_rfl
  | succ k' _ ih =>
    have := h.conv (k' + 1)
    rw [show k' + 1 - 1 = k' by ring] at this
    linarith

lemma LineHyp.a_ge_lin (_h : LineHyp a b) {s t c : ℤ}
    (hd : ∀ p, s ≤ p → p < t → c ≤ a (p + 1) - a p) (hst : s ≤ t) :
    a s + c * (t - s) ≤ a t := by
  induction t, hst using Int.leInduction with
  | base => simp
  | succ t hst ih =>
    have h1 := ih (fun p hp1 hp2 => hd p hp1 (by omega))
    have h2 := hd t hst (by omega)
    have h3 : c * (t + 1 - s) = c * (t - s) + c := by ring
    linarith

lemma LineHyp.a_le_lin (_h : LineHyp a b) {s t c : ℤ}
    (hd : ∀ p, s ≤ p → p < t → a (p + 1) - a p ≤ c) (hst : s ≤ t) :
    a t ≤ a s + c * (t - s) := by
  induction t, hst using Int.leInduction with
  | base => simp
  | succ t hst ih =>
    have h1 := ih (fun p hp1 hp2 => hd p hp1 (by omega))
    have h2 := hd t hst (by omega)
    have h3 : c * (t + 1 - s) = c * (t - s) + c := by ring
    linarith

lemma LineHyp.b_le_a (h : LineHyp a b) (k : ℤ) : b k ≤ a k := by
  have := h.b_le k 0
  simpa using this

lemma LineHyp.abs_le_a (h : LineHyp a b) (k : ℤ) : |k| ≤ a k :=
  (h.b_abs k).trans (h.b_le_a k)

/-- El primer índice con pendiente `≥ 2`. -/
lemma LineHyp.exists_k0 (h : LineHyp a b) :
    ∃ k0, 2 ≤ a (k0 + 1) - a k0 ∧ ∀ k, 2 ≤ a (k + 1) - a k → k0 ≤ k := by
  obtain ⟨K, hK⟩ := h.bwd
  have hbdd : ∃ lb, ∀ z, 2 ≤ a (z + 1) - a z → lb ≤ z := by
    refine ⟨K, fun z hz => ?_⟩
    by_contra hlt
    push Not at hlt
    have := h.d_mono (show z ≤ K - 1 by omega)
    rw [show K - 1 + 1 = K by ring] at this
    linarith
  obtain ⟨lb, hlb⟩ := hbdd
  obtain ⟨k0, hk0, hmin⟩ := Int.exists_least_of_bdd ⟨lb, hlb⟩ h.fwd
  exact ⟨k0, hk0, hmin⟩

/-- Simetría `k ↦ -k`. -/
lemma LineHyp.refl (h : LineHyp a b) : LineHyp (fun k => a (-k)) (fun k => b (-k)) where
  conv k := by
    have := h.conv (-k)
    simp only [show -(k - 1) = -k + 1 by ring, show -(k + 1) = -k - 1 by ring]
    linarith
  fwd := by
    obtain ⟨K, hK⟩ := h.bwd
    exact ⟨-K, by simp only [show -(-K + 1) = K - 1 by ring, neg_neg]; linarith⟩
  bwd := by
    obtain ⟨K, hK⟩ := h.fwd
    exact ⟨-K, by simp only [show -(-K - 1) = K + 1 by ring, neg_neg]; linarith⟩
  b_le k l := by
    have := h.b_le (-k) (-l)
    simp only [abs_neg, show -k - -l = -(k - l) by ring] at this
    exact this
  b_ge k := by
    obtain ⟨l, hl⟩ := h.b_ge (-k)
    refine ⟨-l, ?_⟩
    simp only [abs_neg, show -(k - -l) = -k - l by ring]
    exact hl
  b_abs k := by
    have := h.b_abs (-k)
    rwa [abs_neg] at this

/-- Recuento a la derecha de `k0`. -/
lemma LineHyp.right_count (h : LineHyp a b) {m : ℤ} {M : ℕ} (hmM : m ≤ M) {k0 : ℤ}
    (hk0 : 2 ≤ a (k0 + 1) - a k0) (hk0min : ∀ k, 2 ≤ a (k + 1) - a k → k0 ≤ k) :
    ((Icc (-(M : ℤ)) M).filter (fun k => k0 < k ∧ b k = m)).card =
      ((Icc (-(M : ℤ)) M).filter (fun k => k0 < k ∧ a k = m)).card +
      ((Icc (-(M : ℤ)) M).filter (fun k => a k < m ∧ m < a (k + 1))).card := by
  -- pendientes
  have hd_ge : ∀ p, k0 ≤ p → 2 ≤ a (p + 1) - a p := fun p hp =>
    hk0.trans (h.d_mono hp)
  have hd_le : ∀ p, p < k0 → a (p + 1) - a p ≤ 1 := by
    intro p hp
    by_contra hc
    push Not at hc
    have := hk0min p (by omega)
    omega
  -- crecimiento a partir de `k0`
  have hgrow : ∀ q, k0 ≤ q → a k0 + 2 * (q - k0) ≤ a q := fun q hq =>
    h.a_ge_lin (fun p hp1 _ => hd_ge p hp1) hq
  have hgrow2 : ∀ q q', k0 ≤ q → q ≤ q' → a q + 2 * (q' - q) ≤ a q' := fun q q' hq hqq' =>
    h.a_ge_lin (fun p hp1 _ => hd_ge p (hq.trans hp1)) hqq'
  have hleft : ∀ q, q ≤ k0 → a k0 - (k0 - q) ≤ a q := by
    intro q hq
    have := h.a_le_lin (s := q) (t := k0) (c := 1) (fun p _ hp2 => hd_le p hp2) hq
    linarith
  -- fórmula de `b` a la derecha
  have hb : ∀ k, k0 ≤ k → b k = a k0 + (k - k0) := by
    intro k hk
    apply le_antisymm
    · have := h.b_le k (k - k0)
      rw [abs_of_nonneg (by omega), show k - (k - k0) = k0 by ring] at this
      linarith
    · obtain ⟨l, hl⟩ := h.b_ge k
      set q := k - l with hq
      have hl' : l = k - q := by omega
      rw [hl'] at hl
      by_cases hqk : k0 ≤ q
      · have := hgrow q hqk
        have habs : k - q ≤ |k - q| := le_abs_self _
        linarith
      · push Not at hqk
        have := hleft q hqk.le
        rw [abs_of_nonneg (by omega)] at hl
        linarith
  have hk0abs := h.abs_le_a k0
  have habs := h.abs_le_a
  by_cases hcase : m ≤ a k0
  · -- los tres conjuntos son vacíos
    have e1 : (Icc (-(M : ℤ)) M).filter (fun k => k0 < k ∧ b k = m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro k _ ⟨hk, hbk⟩
      rw [hb k hk.le] at hbk
      omega
    have e2 : (Icc (-(M : ℤ)) M).filter (fun k => k0 < k ∧ a k = m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro k _ ⟨hk, hak⟩
      have := hgrow k hk.le
      omega
    have e3 : (Icc (-(M : ℤ)) M).filter (fun k => a k < m ∧ m < a (k + 1)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro k _ ⟨h1, h2⟩
      have hk : k0 ≤ k := hk0min k (by omega)
      have := hgrow k hk
      omega
    rw [e1, e2, e3]; simp
  · push Not at hcase
    -- el primer conjunto es un único punto
    have e1 : (Icc (-(M : ℤ)) M).filter (fun k => k0 < k ∧ b k = m) = {k0 + (m - a k0)} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hk, hbk⟩
        rw [hb k hk.le] at hbk
        omega
      · rintro rfl
        have hk0' := abs_le.1 hk0abs
        refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
        rw [hb _ (by omega)]
        ring
    -- máximo índice `≥ k0` con `a < m`
    have hbdd : ∃ ub, ∀ z, (k0 ≤ z ∧ a z < m) → z ≤ ub := by
      refine ⟨k0 + m, fun z hz => ?_⟩
      have := hgrow z hz.1
      have := abs_le.1 hk0abs
      omega
    obtain ⟨kk, ⟨hkk0, hkkm⟩, hkkmax⟩ :=
      Int.exists_greatest_of_bdd hbdd ⟨k0, le_rfl, hcase⟩
    have hkk1 : m ≤ a (kk + 1) := by
      by_contra hc
      push Not at hc
      have := hkkmax (kk + 1) ⟨by omega, hc⟩
      omega
    -- monotonía estricta desde `k0`
    have hmono : ∀ q q', k0 ≤ q → q < q' → a q < a q' := by
      intro q q' hq hqq'
      have := hgrow2 q q' hq hqq'.le
      omega
    have hkkabs := habs kk
    have hkk1abs := habs (kk + 1)
    rcases eq_or_lt_of_le hkk1 with heq | hlt
    · -- `a (kk+1) = m`
      have e2 : (Icc (-(M : ℤ)) M).filter (fun k => k0 < k ∧ a k = m) = {kk + 1} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hk, hak⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with h1 | h1
          · have := hmono k (kk + 1) hk.le h1
            omega
          · have := hmono (kk + 1) k (by omega) h1
            omega
        · rintro rfl
          have := abs_le.1 hkk1abs
          refine ⟨⟨by omega, by omega⟩, by omega, heq.symm⟩
      have e3 : (Icc (-(M : ℤ)) M).filter (fun k => a k < m ∧ m < a (k + 1)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro k _ ⟨h1, h2⟩
        have hk : k0 ≤ k := hk0min k (by omega)
        have hkle : k ≤ kk := hkkmax k ⟨hk, h1⟩
        rcases eq_or_lt_of_le hkle with h3 | h3
        · rw [h3] at h2; omega
        · have := hmono (k + 1) (kk + 1) (by omega) (by omega)
          omega
      rw [e1, e2, e3]; simp
    · -- `m < a (kk+1)`
      have e2 : (Icc (-(M : ℤ)) M).filter (fun k => k0 < k ∧ a k = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro k _ ⟨hk, hak⟩
        by_cases hkle : k ≤ kk
        · rcases eq_or_lt_of_le hkle with h3 | h3
          · rw [h3] at hak; omega
          · have := hmono k kk hk.le h3; omega
        · push Not at hkle
          rcases eq_or_lt_of_le (show kk + 1 ≤ k by omega) with h3 | h3
          · rw [← h3] at hak; omega
          · have := hmono (kk + 1) k (by omega) h3; omega
      have e3 : (Icc (-(M : ℤ)) M).filter (fun k => a k < m ∧ m < a (k + 1)) = {kk} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h1, h2⟩
          have hk : k0 ≤ k := hk0min k (by omega)
          have hkle : k ≤ kk := hkkmax k ⟨hk, h1⟩
          by_contra hne
          have h3 : k < kk := lt_of_le_of_ne hkle hne
          rcases eq_or_lt_of_le (show k + 1 ≤ kk by omega) with h4 | h4
          · rw [h4] at h2; omega
          · have := hmono (k + 1) kk (by omega) h4; omega
        · rintro rfl
          have := abs_le.1 hkkabs
          exact ⟨⟨by omega, by omega⟩, hkkm, hlt⟩
      rw [e1, e2, e3]; simp

lemma card_filter_neg_Icc (M : ℕ) (P : ℤ → Prop) [DecidablePred P] :
    ((Icc (-(M : ℤ)) M).filter (fun k => P (-k))).card = ((Icc (-(M : ℤ)) M).filter P).card := by
  apply Finset.card_nbij' (fun k => -k) (fun k => -k)
  · intro k hk
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨by omega, by omega⟩, hk.2⟩
  · intro k hk
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨by omega, by omega⟩, by rw [neg_neg]; exact hk.2⟩
  · intro k _; simp
  · intro k _; simp

lemma card_filter_split (s : Finset ℤ) (P : ℤ → Prop) [DecidablePred P] {k0 k1 : ℤ}
    (hk : k1 ≤ k0) :
    (s.filter P).card = (s.filter (fun k => k0 < k ∧ P k)).card +
      (s.filter (fun k => k < k1 ∧ P k)).card +
      (s.filter (fun k => k1 ≤ k ∧ k ≤ k0 ∧ P k)).card := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hP : P k
  · by_cases h1 : k0 < k
    · have h2 : ¬ k < k1 := by omega
      simp [hP, h1, h2]
    · by_cases h2 : k < k1
      · simp [hP, h1, h2]
      · have h3 : k1 ≤ k ∧ k ≤ k0 ∧ P k := ⟨by omega, by omega, hP⟩
        simp [hP, h1, h2, h3]
  · simp [hP]

/-- **Identidad sobre una recta.** -/
theorem LineHyp.identity (h : LineHyp a b) {m : ℤ} {M : ℕ} (hmM : m ≤ M) :
    (((Icc (-(M : ℤ)) M).filter (fun k => b k = m)).card : ℤ) -
      ((Icc (-(M : ℤ)) M).filter (fun k => a k = m)).card =
    ((Icc (-(M : ℤ)) M).filter (fun k => a k < m ∧ m < a (k + 1))).card +
      ((Icc (-(M : ℤ)) M).filter (fun k => a k < m ∧ m < a (k - 1))).card := by
  obtain ⟨k0, hk0, hk0min⟩ := h.exists_k0
  obtain ⟨k0', hk0', hk0min'⟩ := h.refl.exists_k0
  set k1 := -k0' with hk1
  -- propiedades de `k1`
  have hk1d : a k1 - a (k1 - 1) ≤ -2 := by
    simp only [show -(k0' + 1) = k1 - 1 by omega] at hk0'
    linarith
  have hk1max : ∀ k, a k - a (k - 1) ≤ -2 → k ≤ k1 := by
    intro k hk
    have := hk0min' (-k) (by
      simp only [show -(-k + 1) = k - 1 by ring, neg_neg]
      linarith)
    omega
  have hk10 : k1 ≤ k0 := by
    by_contra hc
    push Not at hc
    have := h.d_mono (show k0 ≤ k1 - 1 by omega)
    rw [show k1 - 1 + 1 = k1 by ring] at this
    linarith
  -- en el tramo central `b = a`
  have hmid : ∀ k, k1 ≤ k → k ≤ k0 → b k = a k := by
    intro k hk1k hkk0
    apply le_antisymm (h.b_le_a k)
    obtain ⟨l, hl⟩ := h.b_ge k
    by_cases hl0 : 0 ≤ l
    · -- `q = k - l ≤ k`, pendientes `≤ 1` por debajo de `k0`
      have := h.a_le_lin (s := k - l) (t := k) (c := 1) (fun p _ hp2 => by
        by_contra hc; push Not at hc; have := hk0min p (by omega); omega) (by omega)
      rw [abs_of_nonneg hl0] at hl
      linarith
    · push Not at hl0
      -- `q = k - l > k`, pendientes `≥ -1` por encima de `k1`
      have := h.a_ge_lin (s := k) (t := k - l) (c := -1) (fun p hp1 _ => by
        by_contra hc; push Not at hc
        have := hk1max (p + 1) (by rw [show p + 1 - 1 = p by ring]; omega)
        omega) (by omega)
      rw [abs_of_neg hl0] at hl
      linarith
  -- recuentos a derecha e izquierda
  have hR := h.right_count hmM hk0 hk0min
  have hL := h.refl.right_count hmM hk0' hk0min'
  have hL' : ((Icc (-(M : ℤ)) M).filter (fun k => k < k1 ∧ b k = m)).card =
      ((Icc (-(M : ℤ)) M).filter (fun k => k < k1 ∧ a k = m)).card +
      ((Icc (-(M : ℤ)) M).filter (fun k => a k < m ∧ m < a (k - 1))).card := by
    rw [← card_filter_neg_Icc M (fun k => k < k1 ∧ b k = m),
      ← card_filter_neg_Icc M (fun k => k < k1 ∧ a k = m),
      ← card_filter_neg_Icc M (fun k => a k < m ∧ m < a (k - 1))]
    have f1 : (Icc (-(M : ℤ)) M).filter (fun k => -k < k1 ∧ b (-k) = m) =
        (Icc (-(M : ℤ)) M).filter (fun k => k0' < k ∧ b (-k) = m) :=
      Finset.filter_congr (fun k _ => by
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩)
    have f2 : (Icc (-(M : ℤ)) M).filter (fun k => -k < k1 ∧ a (-k) = m) =
        (Icc (-(M : ℤ)) M).filter (fun k => k0' < k ∧ a (-k) = m) :=
      Finset.filter_congr (fun k _ => by
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩)
    have f3 : (Icc (-(M : ℤ)) M).filter (fun k => a (-k) < m ∧ m < a (-k - 1)) =
        (Icc (-(M : ℤ)) M).filter (fun k => a (-k) < m ∧ m < a (-(k + 1))) :=
      Finset.filter_congr (fun k _ => by rw [show -k - 1 = -(k + 1) by ring])
    rw [f1, f2, f3]
    exact hL
  have hsb := card_filter_split (Icc (-(M : ℤ)) M) (fun k => b k = m) hk10
  have hsa := card_filter_split (Icc (-(M : ℤ)) M) (fun k => a k = m) hk10
  have hmid' : (Icc (-(M : ℤ)) M).filter (fun k => k1 ≤ k ∧ k ≤ k0 ∧ b k = m) =
      (Icc (-(M : ℤ)) M).filter (fun k => k1 ≤ k ∧ k ≤ k0 ∧ a k = m) :=
    Finset.filter_congr (fun k _ => by
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [← hmid k h1 h2]; exact h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [hmid k h1 h2]; exact h3⟩)
  rw [hmid'] at hsb
  rw [hsb, hsa, hR, hL']
  push_cast
  ring

end Linea

/-! ### Descomposición en rectas y la identidad global -/

/-- Proyección `y ↦ y - y_i • (e_i - e_j)` sobre el representante de su recta. -/
def lineProj (i j : Fin n) (y : Fin n → ℤ) : Fin n → ℤ := y - (y i) • vZ i j

lemma vZ_apply_left {i j : Fin n} (hij : i ≠ j) : vZ i j i = 1 := by
  simp [vZ, hij]

lemma lineProj_apply {i j : Fin n} (hij : i ≠ j) (y : Fin n → ℤ) : lineProj i j y i = 0 := by
  simp [lineProj, vZ_apply_left hij]

lemma lineProj_add {i j : Fin n} (hij : i ≠ j) {y0 : Fin n → ℤ} (hy0 : y0 i = 0) (k : ℤ) :
    lineProj i j (y0 + k • vZ i j) = y0 := by
  funext x
  simp [lineProj, hy0, vZ_apply_left hij]

lemma add_lineProj {i j : Fin n} (y : Fin n → ℤ) : lineProj i j y + (y i) • vZ i j = y := by
  simp [lineProj]

lemma sum_lineProj {i j : Fin n} {y : Fin n → ℤ} (hy : ∑ k, y k = 0) :
    ∑ k, lineProj i j y k = 0 := by
  simp only [lineProj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hy, sum_vZ, mul_zero, sub_zero]

lemma card_lines {i j : Fin n} (hij : i ≠ j) (m : ℕ) (P : (Fin n → ℤ) → Prop) [DecidablePred P]
    (hP : ∀ y, P y → y ∈ boxZ n m ∧ ∑ k, y k = 0) :
    ((boxZ n m).filter P).card =
      ∑ y0 ∈ ((boxZ n m).filter (fun y => ∑ k, y k = 0)).image (lineProj i j),
        ((Icc (-(m : ℤ)) m).filter (fun k => P (y0 + k • vZ i j))).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := lineProj i j)]
  · apply Finset.sum_congr rfl
    intro y0 hy0
    obtain ⟨y1, _, rfl⟩ := Finset.mem_image.1 hy0
    have hy0i := lineProj_apply hij y1
    apply Finset.card_nbij' (fun y => y i) (fun k => lineProj i j y1 + k • vZ i j)
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      obtain ⟨⟨hyb, hPy⟩, hpy⟩ := hy
      have := (mem_boxZ.1 hyb) i
      rw [abs_le] at this
      refine ⟨this, ?_⟩
      rw [← hpy, add_lineProj]
      exact hPy
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨(hP _ hk.2).1, hk.2⟩, lineProj_add hij hy0i k⟩
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter] at hy
      show lineProj i j y1 + y i • vZ i j = y
      rw [← hy.2, add_lineProj]
    · intro k _
      simp [hy0i, vZ_apply_left hij]
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.coe_image] at hy ⊢
    exact ⟨y, by simp [hy.1, (hP y hy.2).2], rfl⟩

lemma lin_le {a : ℤ → ℤ} {s t c : ℤ} (hd : ∀ p, s ≤ p → p < t → a (p + 1) - a p ≤ c)
    (hst : s ≤ t) : a t ≤ a s + c * (t - s) := by
  induction t, hst using Int.leInduction with
  | base => simp
  | succ t hst ih =>
    have h1 := ih (fun p hp1 hp2 => hd p hp1 (by omega))
    have h2 := hd t hst (by omega)
    have h3 : c * (t + 1 - s) = c * (t - s) + c := by ring
    linarith

/-- Pendiente `≥ 2` hacia la derecha sobre cualquier recta. -/
lemma exists_fwd {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) {i j : Fin n}
    (hij : i ≠ j) (hnadj : ¬ H.Adj j i) {y0 : Fin n → ℤ} (hy0 : ∑ k, y0 k = 0) :
    ∃ K : ℤ, 2 ≤ NZ H r (y0 + (K + 1) • vZ i j) - NZ H r (y0 + K • vZ i j) := by
  by_contra hcon
  push Not at hcon
  set a : ℤ → ℤ := fun k => NZ H r (y0 + k • vZ i j) with ha
  have ha0 : 0 ≤ a 0 := by simp only [ha, zero_smul, add_zero]; exact NZ_nonneg hH hy0
  set K : ℤ := 2 * a 0 + 1 with hK
  have h1 : a K ≤ a 0 + 1 * (K - 0) :=
    lin_le (fun p _ _ => by have := hcon p; simp only [ha]; omega) (by omega)
  have hD := NZ_vZ_ge_two hH (r := r) hij hnadj
  have h2 : NZ H r (K.toNat • vZ i j) ≤ a K + NZ H r (-y0) := by
    have := NZ_add_le hH (r := r) (y0 + K • vZ i j) (-y0)
    have heq : y0 + K • vZ i j + -y0 = K.toNat • vZ i j := by
      rw [show y0 + K • vZ i j + -y0 = K • vZ i j by abel, ← natCast_zsmul,
        Int.toNat_of_nonneg (by omega)]
    rw [heq] at this
    exact this
  rw [NZ_nsmul hH, NZ_neg hH] at h2
  have h3 : a 0 = NZ H r y0 := by simp [ha]
  rw [← h3, Int.toNat_of_nonneg (by omega)] at h2
  have h4 : K * 2 ≤ K * NZ H r (vZ i j) := mul_le_mul_of_nonneg_left hD (by omega)
  linarith

theorem lineHyp_of {G : SimpleGraph (Fin n)} {i j : Fin n} (r : Fin n) (hG : G.Connected)
    (hH : (G.deleteEdges {s(i, j)}).Connected) (hij : G.Adj i j) {a₀ b₀ : Fin n}
    (hab₀ : (G.deleteEdges {s(i, j)}).Adj a₀ b₀) {y0 : Fin n → ℤ} (hy0 : ∑ k, y0 k = 0)
    (hy0i : y0 i = 0) :
    LineHyp (fun k => NZ (G.deleteEdges {s(i, j)}) r (y0 + k • vZ i j))
      (fun k => NZ G r (y0 + k • vZ i j)) := by
  set H := G.deleteEdges {s(i, j)} with hHdef
  have hne : i ≠ j := hij.ne
  have hnadj : ¬ H.Adj j i := by
    rw [hHdef, SimpleGraph.deleteEdges_adj]
    simp [Sym2.eq_swap]
  have hsum : ∀ k : ℤ, ∑ x, (y0 + k • vZ i j) x = 0 := by
    intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hy0, sum_vZ, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have h1 := NZ_nsmul hH (r := r) 2 (y0 + k • vZ i j)
    have h2 := NZ_add_le hH (r := r) (y0 + (k - 1) • vZ i j) (y0 + (k + 1) • vZ i j)
    have heq : y0 + (k - 1) • vZ i j + (y0 + (k + 1) • vZ i j) = 2 • (y0 + k • vZ i j) := by
      rw [two_nsmul, sub_smul, add_smul, one_smul]; abel
    rw [heq, h1] at h2
    push_cast at h2
    linarith
  · obtain ⟨K, hK⟩ := exists_fwd hH r hne hnadj hy0
    exact ⟨K, hK⟩
  · have hy0' : ∑ k, (-y0) k = 0 := by simp [hy0]
    obtain ⟨K, hK⟩ := exists_fwd hH r hne hnadj hy0'
    refine ⟨-K, ?_⟩
    have e1 : -y0 + (K + 1) • vZ i j = -(y0 + (-K - 1) • vZ i j) := by
      rw [neg_add, ← neg_smul]; congr 1; congr 1; ring
    have e2 : -y0 + K • vZ i j = -(y0 + (-K) • vZ i j) := by
      rw [neg_add, ← neg_smul, neg_neg]
    rw [e1, e2, NZ_neg hH, NZ_neg hH] at hK
    linarith
  · intro k l
    have := NG_le r hG hH hij hab₀ (hsum k) l
    rw [show y0 + k • vZ i j - l • vZ i j = y0 + (k - l) • vZ i j by rw [sub_smul]; abel] at this
    exact this
  · intro k
    obtain ⟨l, hl⟩ := NG_ge r hG hH hij (hsum k)
    refine ⟨l, ?_⟩
    rw [show y0 + k • vZ i j - l • vZ i j = y0 + (k - l) • vZ i j by rw [sub_smul]; abel] at hl
    exact hl
  · intro k
    have := abs_coord_le hG (r := r) (hsum k) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy0i, vZ_apply_left hne, mul_one,
      zero_add] at this
    exact this

/-- Losa: `#{y : N(y) < m < N(y + d)}`. -/
def slab (H : SimpleGraph (Fin n)) (r : Fin n) (d : Fin n → ℤ) (m : ℕ) : ℕ :=
  ((boxZ n m).filter (fun y => ∑ k, y k = 0 ∧ NZ H r y < m ∧ (m : ℤ) < NZ H r (y + d))).card

lemma slab_neg {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) (d : Fin n → ℤ)
    (m : ℕ) : slab H r (-d) m = slab H r d m := by
  unfold slab
  apply Finset.card_nbij' (fun y => -y) (fun y => -y)
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_boxZ] at hy ⊢
    obtain ⟨hb, hs, h1, h2⟩ := hy
    refine ⟨fun k => by simpa using hb k, by simp [hs], by rwa [NZ_neg hH], ?_⟩
    rw [show -y + d = -(y + -d) by abel, NZ_neg hH]
    exact h2
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_boxZ] at hy ⊢
    obtain ⟨hb, hs, h1, h2⟩ := hy
    refine ⟨fun k => by simpa using hb k, by simp [hs], by rwa [NZ_neg hH], ?_⟩
    rw [show -y + -d = -(y + d) by abel, NZ_neg hH]
    exact h2
  · intro y _; simp
  · intro y _; simp

/-- **Identidad global** (parte (a) a nivel de coeficientes). -/
theorem global_identity {G : SimpleGraph (Fin n)} {i j : Fin n} (r : Fin n) (hG : G.Connected)
    (hH : (G.deleteEdges {s(i, j)}).Connected) (hij : G.Adj i j) {a₀ b₀ : Fin n}
    (hab₀ : (G.deleteEdges {s(i, j)}).Adj a₀ b₀) (m : ℕ) :
    (cntEq G r m : ℤ) - cntEq (G.deleteEdges {s(i, j)}) r m =
      2 * slab (G.deleteEdges {s(i, j)}) r (vZ i j) m := by
  set H := G.deleteEdges {s(i, j)} with hHdef
  have hne : i ≠ j := hij.ne
  set Y0 := ((boxZ n m).filter (fun y => ∑ k, y k = 0)).image (lineProj i j) with hY0
  have hY0 : ∀ y0 ∈ Y0, ∑ k, y0 k = 0 ∧ y0 i = 0 := by
    intro y0 hy0
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy0
    exact ⟨sum_lineProj (Finset.mem_filter.1 hy).2, lineProj_apply hne y⟩
  have hsum : ∀ y0 ∈ Y0, ∀ k : ℤ, ∑ x, (y0 + k • vZ i j) x = 0 := by
    intro y0 hy0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, (hY0 y0 hy0).1, sum_vZ, mul_zero, add_zero]
  have cG : (cntEq G r m : ℤ) = ∑ y0 ∈ Y0,
      (((Icc (-(m : ℤ)) m).filter (fun k => NZ G r (y0 + k • vZ i j) = m)).card : ℤ) := by
    unfold cntEq
    rw [card_lines hne m _ (fun y hy => ⟨mem_box_of_NZ_le hG hy.1 hy.2.le, hy.1⟩)]
    push_cast
    apply Finset.sum_congr rfl
    intro y0 hy0
    congr 2
    exact Finset.filter_congr (fun k _ => ⟨fun h => h.2, fun h => ⟨hsum y0 hy0 k, h⟩⟩)
  have cH : (cntEq H r m : ℤ) = ∑ y0 ∈ Y0,
      (((Icc (-(m : ℤ)) m).filter (fun k => NZ H r (y0 + k • vZ i j) = m)).card : ℤ) := by
    unfold cntEq
    rw [card_lines hne m _ (fun y hy => ⟨mem_box_of_NZ_le hH hy.1 hy.2.le, hy.1⟩)]
    push_cast
    apply Finset.sum_congr rfl
    intro y0 hy0
    congr 2
    exact Finset.filter_congr (fun k _ => ⟨fun h => h.2, fun h => ⟨hsum y0 hy0 k, h⟩⟩)
  have cP : (slab H r (vZ i j) m : ℤ) = ∑ y0 ∈ Y0,
      (((Icc (-(m : ℤ)) m).filter (fun k => NZ H r (y0 + k • vZ i j) < m ∧
        (m : ℤ) < NZ H r (y0 + (k + 1) • vZ i j))).card : ℤ) := by
    unfold slab
    rw [card_lines hne m _ (fun y hy => ⟨mem_box_of_NZ_le hH hy.1 hy.2.1.le, hy.1⟩)]
    push_cast
    apply Finset.sum_congr rfl
    intro y0 hy0
    congr 2
    apply Finset.filter_congr
    intro k _
    rw [show y0 + (k + 1) • vZ i j = y0 + k • vZ i j + vZ i j by rw [add_smul, one_smul]; abel]
    exact ⟨fun h => h.2, fun h => ⟨hsum y0 hy0 k, h⟩⟩
  have cM : (slab H r (-vZ i j) m : ℤ) = ∑ y0 ∈ Y0,
      (((Icc (-(m : ℤ)) m).filter (fun k => NZ H r (y0 + k • vZ i j) < m ∧
        (m : ℤ) < NZ H r (y0 + (k - 1) • vZ i j))).card : ℤ) := by
    unfold slab
    rw [card_lines hne m _ (fun y hy => ⟨mem_box_of_NZ_le hH hy.1 hy.2.1.le, hy.1⟩)]
    push_cast
    apply Finset.sum_congr rfl
    intro y0 hy0
    congr 2
    apply Finset.filter_congr
    intro k _
    rw [show y0 + (k - 1) • vZ i j = y0 + k • vZ i j + -vZ i j by rw [sub_smul, one_smul]; abel]
    exact ⟨fun h => h.2, fun h => ⟨hsum y0 hy0 k, h⟩⟩
  have hline : ∀ y0 ∈ Y0,
      (((Icc (-(m : ℤ)) m).filter (fun k => NZ G r (y0 + k • vZ i j) = m)).card : ℤ) -
        (((Icc (-(m : ℤ)) m).filter (fun k => NZ H r (y0 + k • vZ i j) = m)).card : ℤ) =
      (((Icc (-(m : ℤ)) m).filter (fun k => NZ H r (y0 + k • vZ i j) < m ∧
        (m : ℤ) < NZ H r (y0 + (k + 1) • vZ i j))).card : ℤ) +
      (((Icc (-(m : ℤ)) m).filter (fun k => NZ H r (y0 + k • vZ i j) < m ∧
        (m : ℤ) < NZ H r (y0 + (k - 1) • vZ i j))).card : ℤ) := by
    intro y0 hy0
    have hL := lineHyp_of r hG hH hij hab₀ (hY0 y0 hy0).1 (hY0 y0 hy0).2
    exact hL.identity (m := (m : ℤ)) (M := m) le_rfl
  rw [cG, cH, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hline, Finset.sum_add_distrib,
    ← cP, ← cM, slab_neg hH]
  ring

end

end Conjeturas.Arxiv25121657205

/-! ## Parte 3: la triangulación `Γ` -/

namespace Conjeturas.Arxiv25121657205

open Finset

noncomputable section

open scoped Classical

variable {n : ℕ}

/-! ### Álgebra lineal auxiliar -/

/-- La forma lineal `x ↦ ∑ₖ xₖ`. -/
def sumL : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ k, x k
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

lemma mem_ker_sumL {x : Fin n → ℝ} : x ∈ LinearMap.ker (sumL (n := n)) ↔ ∑ k, x k = 0 :=
  LinearMap.mem_ker

lemma finrank_ker_sumL (hn : 0 < n) :
    Module.finrank ℝ (LinearMap.ker (sumL (n := n))) = n - 1 := by
  have hsurj : LinearMap.range (sumL (n := n)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t
    refine ⟨Pi.single ⟨0, hn⟩ t, ?_⟩
    simp [sumL]
  have := LinearMap.finrank_range_add_finrank_ker (sumL (n := n))
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at this
  omega

/-- Forma lineal `x ↦ ⟨g, x⟩`. -/
def linR (g : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := g ⬝ᵥ x
  map_add' x y := dotProduct_add g x y
  map_smul' c x := by simp [dotProduct_smul]

lemma finrank_le_of_not_mem {W : Submodule ℝ (Fin n → ℝ)} (hn : 0 < n)
    (hW : W ≤ LinearMap.ker (sumL (n := n))) {x : Fin n → ℝ} (hx : ∑ k, x k = 0)
    (hxW : x ∉ W) : Module.finrank ℝ W + 1 ≤ n - 1 := by
  have hlt : W < LinearMap.ker (sumL (n := n)) :=
    lt_of_le_of_ne hW (fun h => hxW (h ▸ mem_ker_sumL.2 hx))
  have := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_ker_sumL hn] at this
  omega

/-- Independencia lineal "a la Finset". -/
def LinIndF (σ : Finset (Fin n → ℝ)) : Prop :=
  ∀ c : (Fin n → ℝ) → ℝ, ∑ v ∈ σ, c v • v = 0 → ∀ v ∈ σ, c v = 0

lemma LinIndF.eq {σ : Finset (Fin n → ℝ)} (h : LinIndF σ) {c c' : (Fin n → ℝ) → ℝ}
    (hcc : ∑ v ∈ σ, c v • v = ∑ v ∈ σ, c' v • v) : ∀ v ∈ σ, c v = c' v := by
  intro v hv
  have := h (c - c') (by simp [sub_smul, Finset.sum_sub_distrib, hcc]) v hv
  simpa [sub_eq_zero] using this

lemma linIndF_of_affine {σ : Finset (Fin n → ℝ)}
    (hind : AffineIndependent ℝ ((↑) : σ → (Fin n → ℝ))) {g : Fin n → ℝ}
    (hg : ∀ v ∈ σ, g ⬝ᵥ v = 1) : LinIndF σ := by
  intro c hc
  have h0 : ∑ v ∈ σ, c v = 0 := by
    have := congrArg (fun x => g ⬝ᵥ x) hc
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun v hv => by rw [hg v hv, mul_one]
  exact hind.eq_zero_of_sum_eq_zero_subtype h0 hc

lemma finrank_span_of_linIndF {σ : Finset (Fin n → ℝ)} (h : LinIndF σ) :
    Module.finrank ℝ (Submodule.span ℝ (σ : Set (Fin n → ℝ))) = σ.card := by
  apply finrank_span_finset_eq_card
  rw [linearIndepOn_finset_iff]
  intro f hf v hv
  exact h f (by simpa using hf) v hv

/-- Un conjunto linealmente independiente de `n - 1` vectores de `ker sumL` lo genera. -/
lemma span_eq_ker {σ : Finset (Fin n → ℝ)} (hn : 0 < n) (h : LinIndF σ) (hcard : σ.card = n - 1)
    (hsum : ∀ v ∈ σ, ∑ k, v k = 0) :
    Submodule.span ℝ (σ : Set (Fin n → ℝ)) = LinearMap.ker (sumL (n := n)) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    intro v hv
    exact mem_ker_sumL.2 (hsum v hv)
  · rw [finrank_span_of_linIndF h, hcard, finrank_ker_sumL hn]

lemma exists_coords {σ : Finset (Fin n → ℝ)} (hn : 0 < n) (h : LinIndF σ)
    (hcard : σ.card = n - 1) (hsum : ∀ v ∈ σ, ∑ k, v k = 0) {z : Fin n → ℝ}
    (hz : ∑ k, z k = 0) : ∃ c : (Fin n → ℝ) → ℝ, ∑ v ∈ σ, c v • v = z := by
  have hz' : z ∈ Submodule.span ℝ (σ : Set (Fin n → ℝ)) := by
    rw [span_eq_ker hn h hcard hsum]; exact mem_ker_sumL.2 hz
  rw [Submodule.mem_span_finset] at hz'
  obtain ⟨c, -, hc⟩ := hz'
  exact ⟨c, hc⟩

/-! ### Facetas formales -/

section Facetas

variable {H : SimpleGraph (Fin n)}

lemma arc_mem {u v : Fin n} (h : H.Adj u v) : vecArista u v ∈ politopoSimetrico H :=
  subset_convexHull ℝ _ ⟨u, v, h, rfl⟩

lemma face_eq_P_of_b_zero {a : Fin n → ℝ}
    (ha : ∀ y ∈ politopoSimetrico H, ∑ k, a k * y k ≤ 0) :
    {y ∈ politopoSimetrico H | ∑ k, a k * y k = 0} = politopoSimetrico H := by
  ext y
  rw [Set.mem_sep_iff]
  constructor
  · exact fun h => h.1
  · intro hy
    refine ⟨hy, le_antisymm (ha y hy) ?_⟩
    have : (-a) ⬝ᵥ y ≤ 0 := by
      refine convexHull_min ?_ (convex_dot_le (-a) 0) hy
      rintro _ ⟨u, v, h, rfl⟩
      simp only [Set.mem_ofPred_eq]
      have h1 := ha _ (arc_mem h.symm)
      have h2 : ∑ k, a k * vecArista v u k = a ⬝ᵥ vecArista v u := rfl
      rw [h2, dot_vecArista] at h1
      rw [dot_vecArista]
      simp only [Pi.neg_apply]
      linarith
    have h3 : (-a) ⬝ᵥ y = - ∑ k, a k * y k := by
      simp [dotProduct, Finset.sum_neg_distrib]
    linarith

lemma facet_b_pos {a₀ b₀ : Fin n} (hab₀ : H.Adj a₀ b₀) {a : Fin n → ℝ} {b : ℝ}
    (hsup : ∀ y ∈ politopoSimetrico H, ∑ k, a k * y k ≤ b)
    (hdim : Module.finrank ℝ (vectorSpan ℝ {y ∈ politopoSimetrico H | ∑ k, a k * y k = b}) + 1 =
      Module.finrank ℝ (vectorSpan ℝ (politopoSimetrico H))) : 0 < b := by
  have hb0 : 0 ≤ b := by have := hsup 0 (zero_mem_P hab₀); simpa using this
  rcases lt_or_eq_of_le hb0 with h | h
  · exact h
  · exfalso
    subst h
    rw [face_eq_P_of_b_zero hsup] at hdim
    omega

lemma mem_P_of_mem_V {p x : Fin n → ℝ} (hx : x ∈ unionVisibles (politopoSimetrico H) p) :
    x ∈ politopoSimetrico H := by
  obtain ⟨a, b, -, -, -, hxP, -⟩ := hx
  exact hxP

lemma zero_not_mem_V {a₀ b₀ : Fin n} (hab₀ : H.Adj a₀ b₀) (p : Fin n → ℝ) :
    (0 : Fin n → ℝ) ∉ unionVisibles (politopoSimetrico H) p := by
  rintro ⟨a, b, hsup, hdim, -, -, h0⟩
  have := facet_b_pos hab₀ hsup hdim
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h0
  linarith

/-- Los vértices enteros de la región visible son arcos. -/
lemma vertex_arc_V (hH : H.Connected) (r : Fin n) {a₀ b₀ : Fin n} (hab₀ : H.Adj a₀ b₀)
    {p v : Fin n → ℝ} (hv : v ∈ unionVisibles (politopoSimetrico H) p) (hint : EsEntero v) :
    ∃ u w, H.Adj u w ∧ v = vecArista u w := by
  choose z hz using hint
  have hvz : v = aReal z := funext fun k => hz k
  have hvP := mem_P_of_mem_V hv
  have hsumR : ∑ k, aReal z k = 0 := by rw [← hvz]; exact sum_eq_zero_of_mem_P hvP
  have hsum : ∑ k, z k = 0 := by rw [sum_aReal] at hsumR; exact_mod_cast hsumR
  have hN1 : NZ H r z ≤ 1 := by
    have := (mem_smul_P_iff hH r hab₀ hsumR (c := 1) (by norm_num)).1
      ⟨v, hvP, by rw [hvz, one_smul]⟩
    rw [← NZ_cast' hH] at this
    exact_mod_cast this
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply zero_not_mem_V hab₀ p
    rw [hvz, aReal_zero] at hv
    exact hv
  have hN : NZ H r z = 1 := by
    have := NZ_nonneg hH (r := r) hsum
    have h0 : NZ H r z ≠ 0 := fun h => hz0 ((NZ_eq_zero_iff hH hsum).1 h)
    omega
  obtain ⟨l, hl1, hl2, hl3⟩ := idp hH r hab₀ 1 z hsum (by rw [hN]; norm_num)
  match l, hl2 with
  | [q], _ =>
    refine ⟨q.1, q.2, hl1 q (by simp), ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hl3
    rw [hvz, ← hl3, aReal_vZ]

end Facetas

/-! ### Pureza (adaptado de `Equivalencia.lean`) -/

section Pureza

lemma centro_sub {σ T : Finset (Fin n → ℝ)}
    (hind : AffineIndependent ℝ ((↑) : σ → (Fin n → ℝ))) (hT : T ⊆ σ)
    {w : (Fin n → ℝ) → ℝ} (hwpos : ∀ v ∈ σ, 0 < w v) (hw1 : ∑ v ∈ σ, w v = 1)
    (hx : ∑ v ∈ σ, w v • v ∈ convexHull ℝ (T : Set (Fin n → ℝ))) : σ ⊆ T := by
  rw [Finset.mem_convexHull'] at hx
  obtain ⟨w', -, hw'1, hw'x⟩ := hx
  intro v hv
  by_contra hvT
  have key := hind.eq_of_sum_eq_sum_subtype (w₁ := w)
    (w₂ := fun y => if y ∈ T then w' y else 0) ?_ ?_ v hv
  · simp only [hvT, ite_false] at key
    exact (hwpos v hv).ne' key
  · rw [hw1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT, hw'1]
  · rw [← hw'x]
    simp only [ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT]

/-- Toda faceta de una triangulación de la región visible de un polítopo convexo `P` de
dimensión `n - 1` tiene `n - 1` vértices y está en una faceta formal visible. -/
lemma facet_props {P : Set (Fin n → ℝ)} (hPconv : Convex ℝ P)
    (hP : Module.finrank ℝ (vectorSpan ℝ P) = n - 1) {p : Fin n → ℝ}
    (Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hfin : Γ.faces.Finite)
    (hspace : Γ.space = unionVisibles P p)
    {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets) :
    σ.card = n - 1 ∧ ∃ (a : Fin n → ℝ) (b : ℝ), (∀ y ∈ P, ∑ k, a k * y k ≤ b) ∧
      Module.finrank ℝ (vectorSpan ℝ {y ∈ P | ∑ k, a k * y k = b}) + 1 =
        Module.finrank ℝ (vectorSpan ℝ P) ∧
      b < ∑ k, a k * p k ∧ ∀ v ∈ σ, v ∈ P ∧ ∑ k, a k * v k = b := by
  have hσf : σ ∈ Γ.faces := hσ.1
  have hne : σ.Nonempty := Geometry.SimplicialComplex.nonempty_of_mem_faces hσf
  have hind := Γ.indep hσf
  set x := σ.centerMass (fun _ => (1:ℝ)) id with hxdef
  have hxσ : x ∈ convexHull ℝ (σ : Set (Fin n → ℝ)) :=
    Finset.centerMass_mem_convexHull _ (fun _ _ => zero_le_one) (by simp [hne.card_pos])
      (fun i hi => hi)
  have hxR : x ∈ unionVisibles P p :=
    hspace ▸ Geometry.SimplicialComplex.convexHull_subset_space hσf hxσ
  obtain ⟨a, b, hab, hFdim, hbp, hxP, hxb⟩ := hxR
  set F := {y ∈ P | ∑ k, a k * y k = b} with hF
  have hxF : x ∈ F := ⟨hxP, hxb⟩
  have hσdim : Module.finrank ℝ (vectorSpan ℝ (σ : Set (Fin n → ℝ))) + 1 = σ.card := by
    have hc := hne.card_pos
    have h := hind.finrank_vectorSpan (n := σ.card - 1) (by simp; omega)
    have hr : vectorSpan ℝ (Set.range (Subtype.val : σ → (Fin n → ℝ))) =
        vectorSpan ℝ (σ : Set (Fin n → ℝ)) := congrArg (vectorSpan ℝ) (by ext; simp)
    have h2 := (LinearEquiv.ofEq _ _ hr).finrank_eq
    omega
  have hσP : ∀ v ∈ σ, v ∈ P := fun v hv => by
    have := hspace ▸ Geometry.SimplicialComplex.subset_space hσf hv
    obtain ⟨_, _, _, _, _, hvP, _⟩ := this
    exact hvP
  have hσF : (σ : Set (Fin n → ℝ)) ⊆ F := by
    have hax : a ⬝ᵥ x = b := hxb
    have hav : ∀ v ∈ σ, a ⬝ᵥ v ≤ b := fun v hv => hab v (hσP v hv)
    have hcard : (σ.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    have hxsum : x = (σ.card : ℝ)⁻¹ • ∑ v ∈ σ, v := by
      simp [hxdef, Finset.centerMass]
    have hzero : ∑ v ∈ σ, (b - a ⬝ᵥ v) = 0 := by
      rw [hxsum, dotProduct_smul, dotProduct_sum, smul_eq_mul] at hax
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp at hax
      linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun v hv => sub_nonneg.2 (hav v hv))).1 hzero
    intro v hv
    exact ⟨hσP v hv, by have := hz v hv; change a ⬝ᵥ v = b; linarith⟩
  refine ⟨?_, a, b, hab, hFdim, hbp, fun v hv => hσF hv⟩
  have hle : Module.finrank ℝ (vectorSpan ℝ (σ : Set (Fin n → ℝ))) ≤
      Module.finrank ℝ (vectorSpan ℝ F) :=
    Submodule.finrank_mono (vectorSpan_mono ℝ hσF)
  have hge : Module.finrank ℝ (vectorSpan ℝ F) ≤
      Module.finrank ℝ (vectorSpan ℝ (σ : Set (Fin n → ℝ))) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hyF, hy⟩ : ∃ y ∈ F, y - x ∉ vectorSpan ℝ (σ : Set (Fin n → ℝ)) := by
      by_contra hcon
      push Not at hcon
      have : vectorSpan ℝ F ≤ vectorSpan ℝ (σ : Set (Fin n → ℝ)) := by
        rw [vectorSpan_eq_span_vsub_set_right ℝ hxF, Submodule.span_le]
        rintro _ ⟨y, hy, rfl⟩
        exact hcon y hy
      exact absurd (Submodule.finrank_mono this) (not_le.2 hlt)
    have hFconv : Convex ℝ F := by
      have : Convex ℝ (P ∩ {y | a ⬝ᵥ y = b}) := by
        refine hPconv.inter ?_
        intro y₁ hy₁ y₂ hy₂ s t hs ht hst
        simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hy₁ hy₂ ⊢
        rw [hy₁, hy₂, ← add_mul, hst, one_mul]
      exact this
    set bad := {τ ∈ Γ.faces | x ∉ convexHull ℝ (τ : Set (Fin n → ℝ))} with hbad
    set C := ⋃ τ ∈ bad, convexHull ℝ (τ : Set (Fin n → ℝ)) with hC
    have hCclosed : IsClosed C := by
      refine Set.Finite.isClosed_biUnion (hfin.subset (Set.sep_subset _ _)) fun τ _ => ?_
      exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) τ.finite_toSet).isClosed
    have hxC : x ∉ C := by
      simp only [hC, Set.mem_iUnion, not_exists]
      intro τ hτ hxτ
      exact hτ.2 hxτ
    set γ : ℝ → (Fin n → ℝ) := fun t => x + t • (y - x) with hγ
    have hγc : Continuous γ := by fun_prop
    have hU : IsOpen (γ ⁻¹' Cᶜ) := hCclosed.isOpen_compl.preimage hγc
    have h0 : (0:ℝ) ∈ γ ⁻¹' Cᶜ := by simpa [hγ] using hxC
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
    set t := min (ε / 2) 1 with ht
    have ht0 : 0 < t := lt_min (half_pos hε) one_pos
    have ht1 : t ≤ 1 := min_le_right _ _
    have htε : t ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hγt : γ t ∉ C := hball htε
    have hγtF : γ t ∈ F := hFconv.add_smul_sub_mem hxF hyF ⟨ht0.le, ht1⟩
    have hγtR : γ t ∈ Γ.space := hspace ▸ ⟨a, b, hab, hFdim, hbp, hγtF.1, hγtF.2⟩
    obtain ⟨τ, hτ, hγτ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hγtR
    have hxτ : x ∈ convexHull ℝ (τ : Set (Fin n → ℝ)) := by
      by_contra hxτ
      exact hγt (Set.mem_biUnion (show τ ∈ bad from ⟨hτ, hxτ⟩) hγτ)
    have hστ : σ ⊆ τ := by
      have hinter := Γ.inter_subset_convexHull hσf hτ ⟨hxσ, hxτ⟩
      rw [← Finset.coe_inter] at hinter
      have hwpos : ∀ v ∈ σ, (0:ℝ) < (σ.card : ℝ)⁻¹ := fun _ _ => by
        have := hne.card_pos; positivity
      have hw1 : ∑ v ∈ σ, (fun _ => (σ.card : ℝ)⁻¹) v = 1 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
      have hxeq : ∑ v ∈ σ, (fun _ => (σ.card : ℝ)⁻¹) v • v = x := by
        simp [hxdef, Finset.centerMass, Finset.smul_sum]
      rw [← hxeq] at hinter
      exact (centro_sub hind Finset.inter_subset_left hwpos hw1 hinter).trans
        Finset.inter_subset_right
    have hτσ : σ = τ := hσ.2 hτ hστ
    rw [← hτσ] at hγτ
    have hmem : γ t -ᵥ x ∈ vectorSpan ℝ (σ : Set (Fin n → ℝ)) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hγτ)
        (convexHull_subset_affineSpan _ hxσ)
    have heq : γ t -ᵥ x = t • (y - x) := by simp [hγ]
    rw [heq] at hmem
    have := Submodule.smul_mem _ t⁻¹ hmem
    rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul] at this
    exact hy this
  have hFn : Module.finrank ℝ (vectorSpan ℝ F) + 1 = n - 1 := by rw [hFdim, hP]
  omega

end Pureza

/-! ### Dimensión de `P_H` -/

section DimP

variable {H : SimpleGraph (Fin n)}

lemma vectorSpan_P_le : vectorSpan ℝ (politopoSimetrico H) ≤ LinearMap.ker (sumL (n := n)) := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  simp [sumL, Finset.sum_sub_distrib, sum_eq_zero_of_mem_P hx, sum_eq_zero_of_mem_P hy]

lemma vecArista_comp (a b c : Fin n) :
    vecArista a c = vecArista a b + vecArista b c := by
  funext k; simp only [vecArista, Pi.add_apply, Pi.sub_apply]; ring

lemma vecArista_self (a : Fin n) : vecArista a a = 0 := by
  funext k; simp [vecArista]

lemma vecArista_swap (a b : Fin n) : vecArista b a = - vecArista a b := by
  funext k; simp only [vecArista, Pi.neg_apply, Pi.sub_apply]; ring

/-- Si todas las aristas de un grafo conexo `T` dan vectores en `W`, entonces `ker sumL ≤ W`. -/
lemma ker_le_of_edges {T : SimpleGraph (Fin n)} (hT : T.Connected) (W : Submodule ℝ (Fin n → ℝ))
    (hW : ∀ u v, T.Adj u v → vecArista u v ∈ W) : LinearMap.ker (sumL (n := n)) ≤ W := by
  have hall : ∀ u v, vecArista u v ∈ W := by
    intro u v
    obtain ⟨Wk⟩ := hT.preconnected u v
    induction Wk with
    | nil => rw [vecArista_self]; exact W.zero_mem
    | cons hadj Wk' ih =>
      rename_i a b c
      rw [vecArista_comp a b c]
      exact W.add_mem (hW _ _ hadj) ih
  intro x hx
  have hx0 : ∑ k, x k = 0 := mem_ker_sumL.1 hx
  obtain ⟨r⟩ := hT.nonempty
  have hxeq : x = ∑ k, x k • vecArista k r := by
    funext m
    simp only [vecArista, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · subst h; simp [hx0]
    · simp [Finset.sum_ite_eq]
  rw [hxeq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hall k r)

lemma finrank_vectorSpan_P (hH : H.Connected) :
    Module.finrank ℝ (vectorSpan ℝ (politopoSimetrico H)) = n - 1 := by
  have hn : 0 < n := by obtain ⟨v⟩ := hH.nonempty; exact Fin.pos v
  have hle : LinearMap.ker (sumL (n := n)) ≤ vectorSpan ℝ (politopoSimetrico H) := by
    apply ker_le_of_edges hH
    intro u v huv
    have h1 := vsub_mem_vectorSpan ℝ (arc_mem huv) (arc_mem huv.symm)
    rw [vecArista_swap u v, vsub_eq_sub, sub_neg_eq_add, ← two_smul ℝ] at h1
    have := Submodule.smul_mem _ (1/2 : ℝ) h1
    rwa [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
  rw [le_antisymm vectorSpan_P_le hle, finrank_ker_sumL hn]

end DimP

/-! ### Hipótesis del problema y la triangulación -/

/-- Hipótesis de la conjetura (con `H = G ∖ ij`). -/
structure Hyp (G : SimpleGraph (Fin n)) (i j : Fin n)
    (Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) : Prop where
  hn : 3 ≤ n
  hG : G.Connected
  hH : (G.deleteEdges {s(i, j)}).Connected
  hij : G.Adj i j
  hΓ : EsTriangulacionUnimodular Γ
    (unionVisibles (politopoSimetrico (G.deleteEdges {s(i, j)})) (vecArista i j))

section Triang

variable {G : SimpleGraph (Fin n)} {i j : Fin n} {Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ)}

lemma Hyp.ne (h : Hyp G i j Γ) : i ≠ j := h.hij.ne

lemma Hyp.n_pos (h : Hyp G i j Γ) : 0 < n := by have := h.hn; omega

lemma Hyp.exists_edge (h : Hyp G i j Γ) :
    ∃ a b, (G.deleteEdges {s(i, j)}).Adj a b := by
  obtain ⟨u, hu, w, -, huw⟩ := exists_cross h.hH (S := {i}) (a := i) (b := j)
    (Finset.mem_singleton_self i) (by simp [h.ne.symm])
  exact ⟨u, w, huw⟩

lemma Hyp.mem_space (h : Hyp G i j Γ) {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ Γ.faces) {v}
    (hv : v ∈ τ) :
    v ∈ unionVisibles (politopoSimetrico (G.deleteEdges {s(i, j)})) (vecArista i j) :=
  h.hΓ.2.2 ▸ Geometry.SimplicialComplex.subset_space hτ hv

lemma Hyp.vertex_arc (h : Hyp G i j Γ) {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ Γ.faces) {v}
    (hv : v ∈ τ) : ∃ u w, (G.deleteEdges {s(i, j)}).Adj u w ∧ v = vecArista u w := by
  obtain ⟨a₀, b₀, hab₀⟩ := h.exists_edge
  exact vertex_arc_V h.hH i hab₀ (h.mem_space hτ hv) ((h.hΓ.2.1 τ hτ).1 v hv)

lemma Hyp.sum_vertex (h : Hyp G i j Γ) {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ Γ.faces) {v}
    (hv : v ∈ τ) : ∑ k, v k = 0 :=
  sum_eq_zero_of_mem_P (mem_P_of_mem_V (h.mem_space hτ hv))

/-- Datos de una faceta de `Γ`: `n - 1` vértices y un potencial-faceta `f` tenso en ella. -/
theorem Hyp.facet (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets) :
    σ.card = n - 1 ∧ ∃ f ∈ facetPots (G.deleteEdges {s(i, j)}) i,
      (∀ v ∈ σ, aReal f ⬝ᵥ v = 1) ∧ 2 ≤ f i - f j := by
  set H := G.deleteEdges {s(i, j)} with hHdef
  obtain ⟨hfin, huni, hspace⟩ := h.hΓ
  obtain ⟨a₀, b₀, hab₀⟩ := h.exists_edge
  have hPconv : Convex ℝ (politopoSimetrico H) := convex_convexHull ℝ _
  obtain ⟨hcard, a, b, hsup, hdim, hvis, hσF⟩ :=
    facet_props hPconv (finrank_vectorSpan_P h.hH) Γ hfin hspace hσ
  have hb := facet_b_pos hab₀ hsup hdim
  set g : Fin n → ℝ := b⁻¹ • a with hg
  have hgdot : ∀ x, g ⬝ᵥ x = b⁻¹ * (∑ k, a k * x k) := by
    intro x; rw [hg, smul_dotProduct, smul_eq_mul]; rfl
  have hlip : Lip H g := by
    intro u w huw
    have h1 := hsup _ (arc_mem huw)
    rw [← dot_vecArista, hgdot]
    calc b⁻¹ * ∑ k, a k * vecArista u w k ≤ b⁻¹ * b :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hb.le)
      _ = 1 := inv_mul_cancel₀ hb.ne'
  have hgσ : ∀ v ∈ σ, g ⬝ᵥ v = 1 := fun v hv => by
    rw [hgdot, (hσF v hv).2, inv_mul_cancel₀ hb.ne']
  have hli : LinIndF σ := linIndF_of_affine (Γ.indep hσ.1) hgσ
  have hconn : (tightG H g).Connected := by
    by_contra hc
    obtain ⟨v0, hv0⟩ := not_connected_exists i hc
    set C := univ.filter (fun w => (tightG H g).Reachable v0 w) with hC
    set ι : Fin n → ℝ := fun k => if k ∈ C then 1 else 0 with hι
    set W := LinearMap.ker (sumL (n := n)) ⊓ LinearMap.ker (linR ι) with hW
    have hσW : ∀ v ∈ σ, v ∈ W := by
      intro v hv
      obtain ⟨u, w, huw, rfl⟩ := h.vertex_arc hσ.1 hv
      have htight : (tightG H g).Adj u w := ⟨huw, by rw [← dot_vecArista, hgσ _ hv, abs_one]⟩
      refine Submodule.mem_inf.2 ⟨mem_ker_sumL.2 (h.sum_vertex hσ.1 hv), ?_⟩
      rw [LinearMap.mem_ker]
      show ι ⬝ᵥ vecArista u w = 0
      rw [dot_vecArista]
      have hiff : u ∈ C ↔ w ∈ C := by
        simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h' => h'.trans htight.reachable, fun h' => h'.trans htight.symm.reachable⟩
      by_cases hu : u ∈ C
      · simp [hι, hu, hiff.1 hu]
      · simp [hι, hu, (not_congr hiff).1 hu]
    have hspan : Submodule.span ℝ (σ : Set (Fin n → ℝ)) ≤ W := Submodule.span_le.2 hσW
    have hx : vecArista v0 i ∉ W := by
      intro hx
      have h1 := (Submodule.mem_inf.1 hx).2
      rw [LinearMap.mem_ker] at h1
      change ι ⬝ᵥ vecArista v0 i = 0 at h1
      rw [dot_vecArista] at h1
      have hv0C : v0 ∈ C := by simp [hC]
      have hiC : i ∉ C := by
        simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h' => hv0 h'.symm
      simp [hι, hv0C, hiC] at h1
    have h1 := finrank_le_of_not_mem (W := W) h.n_pos inf_le_left
      (by simp [vecArista, Finset.sum_sub_distrib]) hx
    have h2 := Submodule.finrank_mono hspan
    rw [finrank_span_of_linIndF hli, hcard] at h2
    omega
  obtain ⟨f, hf, hfg⟩ := exists_facetPot_of_connected (r := i) hlip hconn
  refine ⟨hcard, f, hf, ?_, ?_⟩
  · intro v hv
    rw [hfg]
    have hsum : ∑ k, v k = 0 := h.sum_vertex hσ.1 hv
    simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero,
      sub_zero]
    exact hgσ v hv
  · have h1 : (f i : ℝ) - f j = g i - g j := by
      have hi := congrFun hfg i
      have hj := congrFun hfg j
      simp only [aReal] at hi hj
      rw [hi, hj]; ring
    have h2 : 1 < g i - g j := by
      rw [← dot_vecArista, hgdot, lt_inv_mul_iff₀ hb, mul_one]
      exact hvis
    have h4 : (1 : ℤ) < f i - f j := by
      have : (1 : ℝ) < f i - f j := by rw [h1]; exact h2
      exact_mod_cast this
    omega

/-- El potencial-faceta de una faceta de `Γ`. -/
def Hyp.fσ (h : Hyp G i j Γ) (σ : Finset (Fin n → ℝ)) : Fin n → ℤ :=
  if hσ : σ ∈ Γ.facets then (h.facet hσ).2.choose else 0

lemma Hyp.fσ_spec (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets) :
    h.fσ σ ∈ facetPots (G.deleteEdges {s(i, j)}) i ∧ (∀ v ∈ σ, aReal (h.fσ σ) ⬝ᵥ v = 1) ∧
      2 ≤ h.fσ σ i - h.fσ σ j := by
  rw [Hyp.fσ, dite_eq_left hσ]
  exact (h.facet hσ).2.choose_spec

lemma Hyp.card (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets) :
    σ.card = n - 1 := (h.facet hσ).1

lemma Hyp.linInd (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets) :
    LinIndF σ :=
  linIndF_of_affine (Γ.indep hσ.1) (g := aReal (h.fσ σ)) (h.fσ_spec hσ).2.1

lemma Hyp.coords (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets)
    {z : Fin n → ℝ} (hz : ∑ k, z k = 0) : ∃ c : (Fin n → ℝ) → ℝ, ∑ v ∈ σ, c v • v = z :=
  exists_coords h.n_pos (h.linInd hσ) (h.card hσ) (fun _ hv => h.sum_vertex hσ.1 hv) hz

/-- Coordenadas enteras de los puntos de `ℤⁿ ∩ {∑ = 0}` en la base `σ`. -/
theorem Hyp.int_coords (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets)
    {y : Fin n → ℤ} (hy : ∑ k, y k = 0) :
    ∃ l : (Fin n → ℝ) → ℤ, ∑ v ∈ σ, ((l v : ℤ) : ℝ) • v = aReal y := by
  have hyR : ∑ k, aReal y k = 0 := by rw [sum_aReal, hy]; simp
  obtain ⟨c, hc⟩ := h.coords hσ hyR
  obtain ⟨-, hfσ1, -⟩ := h.fσ_spec hσ
  have hne : σ.Nonempty := Geometry.SimplicialComplex.nonempty_of_mem_faces hσ.1
  obtain ⟨v₀, hv₀⟩ := hne
  have huni := (h.hΓ.2.1 σ hσ.1)
  set m : ℤ := h.fσ σ ⬝ᵥ y with hm
  have hcm : ∑ v ∈ σ, c v = m := by
    have h1 := congrArg (fun x => aReal (h.fσ σ) ⬝ᵥ x) hc
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at h1
    rw [aReal_dot] at h1
    rw [hm, ← h1]
    exact Finset.sum_congr rfl fun v hv => by rw [hfσ1 v hv, mul_one]
  set x := aReal y - (m : ℝ) • v₀ with hx
  have hxspan : x ∈ Submodule.span ℝ ((· - v₀) '' (σ : Set (Fin n → ℝ))) := by
    have hxeq : x = ∑ v ∈ σ, c v • (v - v₀) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcm, hc, hx]
    rw [hxeq]
    exact Submodule.sum_mem _ (fun v hv =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩))
  have hxint : EsEntero x := by
    intro k
    obtain ⟨z0, hz0⟩ := huni.1 v₀ hv₀ k
    exact ⟨y k - m * z0, by simp [hx, aReal, hz0]⟩
  have hxZ := huni.2 v₀ hv₀ x hxint hxspan
  rw [← Finset.coe_image, Submodule.mem_span_finset] at hxZ
  obtain ⟨d, -, hd⟩ := hxZ
  rw [Finset.sum_image (fun a _ b _ hab => sub_left_injective hab)] at hd
  simp only [← Int.cast_smul_eq_zsmul ℝ] at hd
  refine ⟨fun v => d (v - v₀) + if v = v₀ then m - ∑ w ∈ σ, d (w - v₀) else 0, ?_⟩
  push_cast
  simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    hv₀, ite_true]
  have e1 : ∑ v ∈ σ, ((d (v - v₀) : ℤ) : ℝ) • v =
      x + (∑ w ∈ σ, ((d (w - v₀) : ℤ) : ℝ)) • v₀ := by
    rw [← hd, Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [smul_sub]; abel
  rw [e1, hx, sub_smul]
  abel

/-- `N` es lineal en el cono de una faceta. -/
theorem Hyp.NR_cone (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets)
    {κ : (Fin n → ℝ) → ℝ} (hκ : ∀ v ∈ σ, 0 ≤ κ v) :
    NR (G.deleteEdges {s(i, j)}) i (∑ v ∈ σ, κ v • v) = ∑ v ∈ σ, κ v := by
  obtain ⟨hfF, hf1, -⟩ := h.fσ_spec hσ
  apply le_antisymm
  · obtain ⟨g, hg, hgeq⟩ := exists_NR (facetPots_nonempty h.hH i) (∑ v ∈ σ, κ v • v)
    rw [← hgeq, dotProduct_sum]
    apply Finset.sum_le_sum
    intro v hv
    rw [dotProduct_smul, smul_eq_mul]
    obtain ⟨u, w, huw, rfl⟩ := h.vertex_arc hσ.1 hv
    have := lip_of_mem hg u w huw
    rw [dot_vecArista]
    calc κ (vecArista u w) * (aReal g u - aReal g w) ≤ κ (vecArista u w) * 1 :=
          mul_le_mul_of_nonneg_left this (hκ _ hv)
      _ = _ := mul_one _
  · have := le_NR hfF (∑ v ∈ σ, κ v • v)
    rw [dotProduct_sum] at this
    calc ∑ v ∈ σ, κ v = ∑ v ∈ σ, aReal (h.fσ σ) ⬝ᵥ (κ v • v) :=
          Finset.sum_congr rfl fun v hv => by rw [dotProduct_smul, smul_eq_mul, hf1 v hv,
            mul_one]
      _ ≤ _ := this

/-- Unicidad del interior relativo. -/
lemma Hyp.relint_sub (_h : Hyp G i j Γ) {τ τ' : Finset (Fin n → ℝ)} (hτ : τ ∈ Γ.faces)
    (hτ' : τ' ∈ Γ.faces) {w : (Fin n → ℝ) → ℝ} (hw : ∀ v ∈ τ, 0 < w v)
    (hw1 : ∑ v ∈ τ, w v = 1) (hx : ∑ v ∈ τ, w v • v ∈ convexHull ℝ (τ' : Set (Fin n → ℝ))) :
    τ ⊆ τ' := by
  have hxτ : ∑ v ∈ τ, w v • v ∈ convexHull ℝ (τ : Set (Fin n → ℝ)) := by
    rw [Finset.mem_convexHull']
    exact ⟨w, fun v hv => (hw v hv).le, hw1, rfl⟩
  have hinter := Γ.inter_subset_convexHull hτ hτ' ⟨hxτ, hx⟩
  rw [← Finset.coe_inter] at hinter
  exact (centro_sub (Γ.indep hτ) Finset.inter_subset_left hw hw1 hinter).trans
    Finset.inter_subset_right

/-- Las facetas `F_f` (con `f` potencial-faceta, `φ(f) ≥ 2`) están en la región visible. -/
theorem Hyp.face_in_V (h : Hyp G i j Γ) {f : Fin n → ℤ}
    (hf : f ∈ facetPots (G.deleteEdges {s(i, j)}) i) (hφ : 2 ≤ f i - f j)
    {x : Fin n → ℝ} (hxP : x ∈ politopoSimetrico (G.deleteEdges {s(i, j)}))
    (hx1 : aReal f ⬝ᵥ x = 1) :
    x ∈ unionVisibles (politopoSimetrico (G.deleteEdges {s(i, j)})) (vecArista i j) := by
  set H := G.deleteEdges {s(i, j)} with hHdef
  set P := politopoSimetrico H with hP
  have hlip := lip_of_mem hf
  have hconn : (tightG H (aReal f)).Connected := (Finset.mem_filter.1 hf).2.2.2
  set F := {y ∈ P | ∑ k, aReal f k * y k = 1} with hF
  refine ⟨aReal f, 1, fun y hy => dot_le_one_of_mem_P hlip hy, ?_, ?_, hxP, hx1⟩
  · change Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ P)
    rw [finrank_vectorSpan_P h.hH]
    apply le_antisymm
    · -- cota superior
      have hle : vectorSpan ℝ F ≤
          LinearMap.ker (sumL (n := n)) ⊓ LinearMap.ker (linR (aReal f)) := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨y, hy, y', hy', rfl⟩
        refine Submodule.mem_inf.2 ⟨mem_ker_sumL.2 ?_, ?_⟩
        · simp [Finset.sum_sub_distrib, sum_eq_zero_of_mem_P hy.1, sum_eq_zero_of_mem_P hy'.1]
        · rw [LinearMap.mem_ker]
          show aReal f ⬝ᵥ (y -ᵥ y') = 0
          rw [vsub_eq_sub, dotProduct_sub]
          have e1 : aReal f ⬝ᵥ y = 1 := hy.2
          have e2 : aReal f ⬝ᵥ y' = 1 := hy'.2
          rw [e1, e2, sub_self]
      have hx : vecArista i j ∉
          LinearMap.ker (sumL (n := n)) ⊓ LinearMap.ker (linR (aReal f)) := by
        intro hx
        have h1 := (Submodule.mem_inf.1 hx).2
        rw [LinearMap.mem_ker] at h1
        change aReal f ⬝ᵥ vecArista i j = 0 at h1
        rw [dot_vecArista] at h1
        simp only [aReal] at h1
        have : (f i : ℝ) - f j ≥ 2 := by exact_mod_cast hφ
        linarith
      have h1 := finrank_le_of_not_mem
        (W := LinearMap.ker (sumL (n := n)) ⊓ LinearMap.ker (linR (aReal f))) h.n_pos inf_le_left
        (by simp [vecArista, Finset.sum_sub_distrib]) hx
      have h2 := Submodule.finrank_mono hle
      omega
    · -- cota inferior: las aristas tensas
      obtain ⟨t₀, ht₀F⟩ : ∃ t₀, t₀ ∈ F := ⟨x, hxP, hx1⟩
      have hsub : LinearMap.ker (sumL (n := n)) ≤ vectorSpan ℝ F ⊔ Submodule.span ℝ {t₀} := by
        apply ker_le_of_edges hconn
        intro u v huv
        have hmemF : ∀ a b, H.Adj a b → aReal f a - aReal f b = 1 → vecArista a b ∈ F := by
          intro a b hab hfab
          exact ⟨arc_mem hab, by
            change aReal f ⬝ᵥ vecArista a b = 1; rw [dot_vecArista]; exact hfab⟩
        have hgen : ∀ a b, H.Adj a b → aReal f a - aReal f b = 1 →
            vecArista a b ∈ vectorSpan ℝ F ⊔ Submodule.span ℝ {t₀} := by
          intro a b hab hfab
          have h1 : vecArista a b -ᵥ t₀ ∈ vectorSpan ℝ F :=
            vsub_mem_vectorSpan ℝ (hmemF a b hab hfab) ht₀F
          have h2 : t₀ ∈ Submodule.span ℝ {t₀} := Submodule.mem_span_singleton_self t₀
          have := Submodule.add_mem_sup h1 h2
          rwa [vsub_eq_sub, sub_add_cancel] at this
        rcases (abs_eq (zero_le_one' ℝ)).1 huv.2 with h1 | h1
        · exact hgen u v huv.1 h1
        · have := hgen v u huv.1.symm (by linarith)
          rw [vecArista_swap] at this
          have := Submodule.neg_mem _ this
          rwa [neg_neg] at this
      have h1 := Submodule.finrank_mono hsub
      rw [finrank_ker_sumL h.n_pos] at h1
      have h2 := Submodule.finrank_add_le_finrank_add_finrank (vectorSpan ℝ F)
        (Submodule.span ℝ {t₀})
      have h3 := finrank_span_le_card (R := ℝ) ({t₀} : Set (Fin n → ℝ))
      simp only [Set.toFinset_singleton, Finset.card_singleton] at h3
      omega
  · rw [show ∑ k, aReal f k * vecArista i j k = aReal f ⬝ᵥ vecArista i j from rfl,
      dot_vecArista]
    simp only [aReal]
    have : (f i : ℝ) - f j ≥ 2 := by exact_mod_cast hφ
    linarith

lemma exists_facet_of_face (hfin : Γ.faces.Finite) {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ Γ.faces) :
    ∃ σ ∈ Γ.facets, τ ⊆ σ := by
  obtain ⟨σ, ⟨hσ, hτσ⟩, hmax⟩ := Set.exists_max_image {σ | σ ∈ Γ.faces ∧ τ ⊆ σ} Finset.card
    (hfin.subset fun σ h => h.1) ⟨τ, hτ, subset_refl _⟩
  exact ⟨σ, ⟨hσ, fun t ht hσt =>
    Finset.eq_of_subset_of_card_le hσt (hmax t ⟨ht, hτσ.trans hσt⟩)⟩, hτσ⟩

lemma eq_sum_vecArista {x : Fin n → ℝ} (hx : ∑ k, x k = 0) (r : Fin n) :
    x = ∑ k, x k • vecArista k r := by
  funext m
  simp only [vecArista, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · subst h; simp [hx]
  · simp [Finset.sum_ite_eq]

lemma exists_eps (S : Finset ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ε * |x| < 1/4 := by
  refine ⟨1 / (4 * (∑ x ∈ S, |x| + 1)), by positivity, fun x hx => ?_⟩
  have h1 : |x| ≤ ∑ x ∈ S, |x| := Finset.single_le_sum (fun y _ => abs_nonneg y) hx
  have h2 : 0 < ∑ x ∈ S, |x| + 1 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
  linarith

/-- **Dirección genérica** `u` próxima a `e_i - e_j`. -/
theorem Hyp.exists_generic (h : Hyp G i j Γ) :
    ∃ u : Fin n → ℝ, ∑ k, u k = 0 ∧
      (∀ g ∈ facetPots (G.deleteEdges {s(i, j)}) i,
        |aReal g ⬝ᵥ u - ((g i - g j : ℤ) : ℝ)| < 1/2) ∧
      (∀ σ ∈ Γ.facets, ∀ c : (Fin n → ℝ) → ℝ, ∑ v ∈ σ, c v • v = u → ∀ v ∈ σ, c v ≠ 0) := by
  obtain ⟨hfin, -, -⟩ := h.hΓ
  have hFfin : Γ.facets.Finite := hfin.subset Geometry.SimplicialComplex.facets_subset
  set FF := hFfin.toFinset with hFF
  have hsumE : ∑ k, vecArista i j k = 0 := by simp [vecArista, Finset.sum_sub_distrib]
  have hsumB : ∀ k, ∑ x, vecArista k i x = 0 := fun k => by
    simp [vecArista, Finset.sum_sub_distrib]
  choose! γ hγ using fun σ (hσ : σ ∈ Γ.facets) => h.coords hσ hsumE
  choose! β hβ using fun σ (hσ : σ ∈ Γ.facets) (k : Fin n) => h.coords hσ (hsumB k)
  set p : Finset (Fin n → ℝ) → (Fin n → ℝ) → Polynomial ℝ := fun σ v =>
    Polynomial.C (γ σ v) + ∑ k : Fin n, Polynomial.C (β σ k v) * Polynomial.X ^ ((k : ℕ) + 1)
    with hp
  have heval : ∀ σ v s, (p σ v).eval s = γ σ v + ∑ k : Fin n, β σ k v * s ^ ((k : ℕ) + 1) := by
    intro σ v s
    simp [hp, Polynomial.eval_finsetSum]
  have hp0 : ∀ σ ∈ Γ.facets, ∀ v ∈ σ, p σ v ≠ 0 := by
    intro σ hσ v hv hpz
    have hβ0 : ∀ k : Fin n, β σ k v = 0 := by
      intro k
      have := congrArg (fun q : Polynomial ℝ => q.coeff ((k : ℕ) + 1)) hpz
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single k] at this
      · simpa using this
      · intro k' _ hk'
        rw [ite_eq_right]
        intro hkk
        exact hk' (Fin.ext (by omega))
      · simp
    -- `v` como combinación de los `β`
    have hvsum : ∑ x, v x = 0 := h.sum_vertex hσ.1 hv
    have e1 : v = ∑ w ∈ σ, (∑ k : Fin n, v k * β σ k w) • w := by
      conv_lhs => rw [eq_sum_vecArista hvsum i]
      simp only [Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.smul_sum, hβ σ hσ k]
    have e2 : v = ∑ w ∈ σ, (if w = v then (1:ℝ) else 0) • w := by
      simp [Finset.sum_ite_eq', hv]
    have := (h.linInd hσ).eq (e1.symm.trans e2) v hv
    simp only [hβ0, mul_zero, Finset.sum_const_zero, ite_true] at this
    exact zero_ne_one this
  set S : Finset ℝ := FF.biUnion (fun σ => σ.biUnion (fun v => (p σ v).roots.toFinset)) with hS
  set s0 : ℝ := 1 / (4 * (n : ℝ) ^ 2 + 1) with hs0def
  have hs0pos : 0 < s0 := by positivity
  obtain ⟨s, ⟨hs0, hs1⟩, hsS⟩ := (Set.Ioo_infinite hs0pos).exists_notMem_finset S
  have hs1' : s ≤ 1 := by
    have : s0 ≤ 1 := by
      rw [hs0def, div_le_one (by positivity)]
      have : (0:ℝ) ≤ 4 * (n:ℝ)^2 := by positivity
      linarith
    linarith
  set u : Fin n → ℝ := vecArista i j + ∑ k : Fin n, s ^ ((k : ℕ) + 1) • vecArista k i with hu
  refine ⟨u, ?_, ?_, ?_⟩
  · simp only [hu, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, hsumE]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hsumB]
  · intro g hg
    have hb := box_of_mem hg
    have e1 : aReal g ⬝ᵥ u - ((g i - g j : ℤ) : ℝ) =
        ∑ k : Fin n, s ^ ((k : ℕ) + 1) * ((g k : ℝ) - g i) := by
      simp only [hu, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul,
        dot_vecArista, aReal]
      push_cast
      ring
    rw [e1]
    have hbound : ∀ k : Fin n, |s ^ ((k : ℕ) + 1) * ((g k : ℝ) - g i)| ≤ s * (2 * n) := by
      intro k
      rw [abs_mul, abs_of_pos (by positivity)]
      have h1 : s ^ ((k : ℕ) + 1) ≤ s := by
        calc s ^ ((k : ℕ) + 1) = s * s ^ (k : ℕ) := by ring
          _ ≤ s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hs0.le hs1') hs0.le
          _ = s := mul_one s
      have h2 : |(g k : ℝ) - g i| ≤ 2 * n := by
        have hk := hb k
        have hi := hb i
        rw [abs_le] at hk hi
        rw [abs_le]
        constructor
        · have : ((-(n:ℤ)) : ℝ) ≤ g k := by exact_mod_cast hk.1
          have : (g i : ℝ) ≤ (n:ℤ) := by exact_mod_cast hi.2
          push_cast at *
          linarith
        · have : (g k : ℝ) ≤ (n:ℤ) := by exact_mod_cast hk.2
          have : ((-(n:ℤ)) : ℝ) ≤ g i := by exact_mod_cast hi.1
          push_cast at *
          linarith
      calc s ^ ((k : ℕ) + 1) * |(g k : ℝ) - g i| ≤ s * (2 * n) :=
            mul_le_mul h1 h2 (abs_nonneg _) hs0.le
        _ = s * (2 * n) := rfl
    calc |∑ k : Fin n, s ^ ((k : ℕ) + 1) * ((g k : ℝ) - g i)|
        ≤ ∑ k : Fin n, |s ^ ((k : ℕ) + 1) * ((g k : ℝ) - g i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, s * (2 * n) := Finset.sum_le_sum fun k _ => hbound k
      _ = n * (s * (2 * n)) := by simp
      _ < 1 / 2 := by
        have hsn : s < 1 / (4 * (n : ℝ) ^ 2 + 1) := hs1
        rw [lt_div_iff₀ (by positivity)] at hsn
        nlinarith [hsn, hs0]
  · intro σ hσ c hc v hv hcv
    have hexp : u = ∑ w ∈ σ, (γ σ w + ∑ k : Fin n, β σ k w * s ^ ((k : ℕ) + 1)) • w := by
      simp only [add_smul, Finset.sum_add_distrib, Finset.sum_smul]
      rw [hγ σ hσ, Finset.sum_comm, hu]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hβ σ hσ k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [smul_smul, mul_comm]
    have := (h.linInd hσ).eq (hc.trans hexp) v hv
    rw [hcv, ← heval] at this
    have hroot : s ∈ (p σ v).roots := by
      rw [Polynomial.mem_roots (hp0 σ hσ v hv)]
      exact this.symm
    apply hsS
    rw [hS, Finset.mem_biUnion]
    refine ⟨σ, hFfin.mem_toFinset.2 hσ, Finset.mem_biUnion.2 ⟨v, hv, ?_⟩⟩
    exact Multiset.mem_toFinset.2 hroot

/-! ### Conos semiabiertos -/

/-- `y` es un punto reticular del cono semiabierto de `σ` (respecto de las coordenadas `μ` de
la dirección de perturbación): `y = ∑ lᵥ v` con `lᵥ ∈ ℕ` y `lᵥ ≥ 1` si `μᵥ < 0`. -/
def InHO (σ : Finset (Fin n → ℝ)) (μ : (Fin n → ℝ) → ℝ) (y : Fin n → ℤ) : Prop :=
  ∃ l : (Fin n → ℝ) → ℤ, ∑ v ∈ σ, ((l v : ℤ) : ℝ) • v = aReal y ∧
    ∀ v ∈ σ, 0 ≤ l v ∧ (μ v < 0 → 1 ≤ l v)

/-- Datos de una dirección de perturbación `ud ≈ e_a - e_b`. -/
structure DirData (h : Hyp G i j Γ) (ud : Fin n → ℝ) (a b : Fin n)
    (μ : Finset (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop where
  ab : a ≠ b
  sum0 : ∑ k, ud k = 0
  close : ∀ g ∈ facetPots (G.deleteEdges {s(i, j)}) i,
    |aReal g ⬝ᵥ ud - ((g a - g b : ℤ) : ℝ)| < 1/2
  coords : ∀ σ ∈ Γ.facets, ∑ v ∈ σ, μ σ v • v = ud
  gen : ∀ σ ∈ Γ.facets, ∀ v ∈ σ, μ σ v ≠ 0

lemma Hyp.sum_of_coords (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets)
    {y : Fin n → ℤ} {c : (Fin n → ℝ) → ℝ} (hy : ∑ v ∈ σ, c v • v = aReal y) :
    ∑ k, y k = 0 := by
  have : ∑ k, aReal y k = 0 := by
    rw [← hy]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun v hv => by rw [← Finset.mul_sum, h.sum_vertex hσ.1 hv, mul_zero]
  rw [sum_aReal] at this
  exact_mod_cast this

lemma Hyp.NZ_cone (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets)
    {y : Fin n → ℤ} {l : (Fin n → ℝ) → ℤ} (hl : ∀ v ∈ σ, 0 ≤ l v)
    (hy : ∑ v ∈ σ, ((l v : ℤ) : ℝ) • v = aReal y) :
    NZ (G.deleteEdges {s(i, j)}) i y = ∑ v ∈ σ, l v ∧ h.fσ σ ⬝ᵥ y = ∑ v ∈ σ, l v := by
  obtain ⟨-, hf1, -⟩ := h.fσ_spec hσ
  constructor
  · have h1 := h.NR_cone hσ (κ := fun v => ((l v : ℤ) : ℝ)) (fun v hv => by
      exact_mod_cast hl v hv)
    rw [hy, ← NZ_cast' h.hH] at h1
    exact_mod_cast h1
  · have h1 : aReal (h.fσ σ) ⬝ᵥ aReal y = ∑ v ∈ σ, ((l v : ℤ) : ℝ) := by
      rw [← hy, dotProduct_sum]
      exact Finset.sum_congr rfl fun v hv => by rw [dotProduct_smul, smul_eq_mul, hf1 v hv,
        mul_one]
    rw [aReal_dot] at h1
    exact_mod_cast h1

lemma eps_bound {ε x : ℝ} (hε : 0 < ε) (h : ε * |x| < 1/4) : -(1/4) < ε * x ∧ ε * x < 1/4 := by
  have : |ε * x| < 1/4 := by rw [abs_mul, abs_of_pos hε]; exact h
  exact abs_lt.1 this

lemma coef_pos {ε μ : ℝ} {l : ℤ} (hε : 0 < ε) (hb : ε * |μ| < 1/4) (hl : 0 ≤ l)
    (hl1 : μ < 0 → 1 ≤ l) (hμ : μ ≠ 0) : 0 < (l : ℝ) + ε * μ := by
  obtain ⟨h1, -⟩ := eps_bound hε hb
  by_cases hneg : μ < 0
  · have : (1 : ℝ) ≤ l := by exact_mod_cast hl1 hneg
    linarith
  · push Not at hneg
    have hpos : 0 < μ := lt_of_le_of_ne hneg (Ne.symm hμ)
    have : (0 : ℝ) ≤ l := by exact_mod_cast hl
    have := mul_pos hε hpos
    linarith

/-- **Pendiente** en un cono semiabierto. -/
theorem Hyp.HO_slope (h : Hyp G i j Γ) {ud : Fin n → ℝ} {a b : Fin n}
    {μ : Finset (Fin n → ℝ) → (Fin n → ℝ) → ℝ} (D : DirData h ud a b μ)
    {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets) {y : Fin n → ℤ} (hy : InHO σ (μ σ) y) :
    NZ (G.deleteEdges {s(i, j)}) i (y + vZ a b) - NZ (G.deleteEdges {s(i, j)}) i y =
      h.fσ σ a - h.fσ σ b := by
  obtain ⟨l, hl, hlpos⟩ := hy
  obtain ⟨hfF, hf1, -⟩ := h.fσ_spec hσ
  have hysum : ∑ k, y k = 0 := h.sum_of_coords hσ hl
  obtain ⟨hNy, hfy⟩ := h.NZ_cone hσ (fun v hv => (hlpos v hv).1) hl
  apply le_antisymm
  · obtain ⟨g0, hg0, hg0y, hg0d⟩ := slope_eq h.hH i hysum a b
    rw [← hg0d]
    obtain ⟨ε, hε, hεb⟩ := exists_eps (σ.image (μ σ))
    set z := aReal y + ε • ud with hzdef
    have hz : z = ∑ v ∈ σ, (((l v : ℤ) : ℝ) + ε * μ σ v) • v := by
      rw [hzdef, ← hl, ← D.coords σ hσ, Finset.smul_sum]
      simp only [add_smul, Finset.sum_add_distrib, smul_smul]
    have hcoef : ∀ v ∈ σ, 0 ≤ ((l v : ℤ) : ℝ) + ε * μ σ v := fun v hv =>
      (coef_pos hε (hεb _ (Finset.mem_image_of_mem _ hv)) (hlpos v hv).1 (hlpos v hv).2
        (D.gen σ hσ v hv)).le
    have hNz : NR (G.deleteEdges {s(i, j)}) i z = ∑ v ∈ σ, (((l v : ℤ) : ℝ) + ε * μ σ v) := by
      rw [hz]; exact h.NR_cone hσ hcoef
    have hfud : aReal (h.fσ σ) ⬝ᵥ ud = ∑ v ∈ σ, μ σ v := by
      rw [← D.coords σ hσ, dotProduct_sum]
      exact Finset.sum_congr rfl fun v hv => by rw [dotProduct_smul, smul_eq_mul, hf1 v hv,
        mul_one]
    have hg0z := le_NR hg0 z
    have e1 : aReal g0 ⬝ᵥ z = ((g0 ⬝ᵥ y : ℤ) : ℝ) + ε * (aReal g0 ⬝ᵥ ud) := by
      rw [hzdef, dotProduct_add, dotProduct_smul, aReal_dot, smul_eq_mul]
    rw [e1, hNz, Finset.sum_add_distrib, ← Finset.mul_sum, ← hfud] at hg0z
    have e2 : (∑ v ∈ σ, ((l v : ℤ) : ℝ)) = ((g0 ⬝ᵥ y : ℤ) : ℝ) := by
      rw [hg0y, hNy]; push_cast; rfl
    rw [e2] at hg0z
    have hud : aReal g0 ⬝ᵥ ud ≤ aReal (h.fσ σ) ⬝ᵥ ud := by
      have := le_of_add_le_add_left hg0z
      exact le_of_mul_le_mul_left this hε
    have hc1 := D.close g0 hg0
    have hc2 := D.close (h.fσ σ) hfF
    rw [abs_lt] at hc1 hc2
    have h3 : ((g0 a - g0 b : ℤ) : ℝ) < ((h.fσ σ a - h.fσ σ b : ℤ) : ℝ) + 1 := by linarith
    have h4 : (g0 a - g0 b : ℤ) < h.fσ σ a - h.fσ σ b + 1 := by exact_mod_cast h3
    omega
  · have := le_NZ hfF (y + vZ a b)
    rw [dotProduct_add, dot_vZ, hfy, ← hNy] at this
    linarith

/-- Dos representaciones con la misma suma: la de pesos positivos está contenida en la otra. -/
lemma Hyp.sub_of_reps (h : Hyp G i j Γ) {τ τ' : Finset (Fin n → ℝ)} (hτ : τ ∈ Γ.faces)
    (hτ' : τ' ∈ Γ.faces) {z : Fin n → ℝ} {T : ℝ} (hT : 0 < T) {w w' : (Fin n → ℝ) → ℝ}
    (hw : ∀ v ∈ τ, 0 < w v) (hwT : ∑ v ∈ τ, w v = T) (hwz : ∑ v ∈ τ, w v • v = z)
    (hw' : ∀ v ∈ τ', 0 ≤ w' v) (hw'T : ∑ v ∈ τ', w' v = T) (hw'z : ∑ v ∈ τ', w' v • v = z) :
    τ ⊆ τ' := by
  apply h.relint_sub hτ hτ' (w := fun v => T⁻¹ * w v)
  · intro v hv; exact mul_pos (inv_pos.2 hT) (hw v hv)
  · rw [← Finset.mul_sum, hwT, inv_mul_cancel₀ hT.ne']
  · rw [Finset.mem_convexHull']
    refine ⟨fun v => T⁻¹ * w' v, fun v hv => mul_nonneg (inv_pos.2 hT).le (hw' v hv), ?_, ?_⟩
    · rw [← Finset.mul_sum, hw'T, inv_mul_cancel₀ hT.ne']
    · simp only [mul_smul, ← Finset.smul_sum, hwz, hw'z]

/-- **Unicidad** del cono semiabierto. -/
theorem Hyp.HO_unique (h : Hyp G i j Γ) {ud : Fin n → ℝ} {a b : Fin n}
    {μ : Finset (Fin n → ℝ) → (Fin n → ℝ) → ℝ} (D : DirData h ud a b μ)
    {σ σ' : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets) (hσ' : σ' ∈ Γ.facets) {y : Fin n → ℤ}
    (h1 : InHO σ (μ σ) y) (h2 : InHO σ' (μ σ') y) : σ = σ' := by
  obtain ⟨ε, hε, hεb⟩ := exists_eps (σ.image (μ σ) ∪ σ'.image (μ σ'))
  set z := aReal y + ε • ud with hzdef
  have key : ∀ τ ∈ Γ.facets, InHO τ (μ τ) y → (∀ v ∈ τ, ε * |μ τ v| < 1/4) →
      ∃ w : (Fin n → ℝ) → ℝ, (∀ v ∈ τ, 0 < w v) ∧
        ∑ v ∈ τ, w v = NR (G.deleteEdges {s(i, j)}) i z ∧ ∑ v ∈ τ, w v • v = z := by
    intro τ hτ hy hb
    obtain ⟨l, hl, hlpos⟩ := hy
    have hpos : ∀ v ∈ τ, 0 < ((l v : ℤ) : ℝ) + ε * μ τ v := fun v hv =>
      coef_pos hε (hb v hv) (hlpos v hv).1 (hlpos v hv).2 (D.gen τ hτ v hv)
    have hz : z = ∑ v ∈ τ, (((l v : ℤ) : ℝ) + ε * μ τ v) • v := by
      rw [hzdef, ← hl, ← D.coords τ hτ, Finset.smul_sum]
      simp only [add_smul, Finset.sum_add_distrib, smul_smul]
    refine ⟨fun v => ((l v : ℤ) : ℝ) + ε * μ τ v, hpos, ?_, hz.symm⟩
    rw [hz]
    exact (h.NR_cone hτ (fun v hv => (hpos v hv).le)).symm
  obtain ⟨w, hw, hwN, hwz⟩ := key σ hσ h1 (fun v hv =>
    hεb _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)))
  obtain ⟨w', hw', hw'N, hw'z⟩ := key σ' hσ' h2 (fun v hv =>
    hεb _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)))
  have hne : σ.Nonempty := Geometry.SimplicialComplex.nonempty_of_mem_faces hσ.1
  have hT : 0 < NR (G.deleteEdges {s(i, j)}) i z := by
    rw [← hwN]; exact Finset.sum_pos hw hne
  apply Finset.Subset.antisymm
  · exact h.sub_of_reps hσ.1 hσ'.1 hT hw hwN hwz (fun v hv => (hw' v hv).le) hw'N hw'z
  · exact h.sub_of_reps hσ'.1 hσ.1 hT hw' hw'N hw'z (fun v hv => (hw v hv).le) hwN hwz

/-- **Existencia** del cono semiabierto. -/
theorem Hyp.HO_exists (h : Hyp G i j Γ) {ud : Fin n → ℝ} {a b : Fin n}
    {μ : Finset (Fin n → ℝ) → (Fin n → ℝ) → ℝ} (D : DirData h ud a b μ)
    {y : Fin n → ℤ} (hy : ∑ k, y k = 0)
    (hvis : ∀ g ∈ facetPots (G.deleteEdges {s(i, j)}) i,
      g ⬝ᵥ y = NZ (G.deleteEdges {s(i, j)}) i y →
      g a - g b = NZ (G.deleteEdges {s(i, j)}) i (y + vZ a b) -
        NZ (G.deleteEdges {s(i, j)}) i y → 2 ≤ g i - g j) :
    ∃ σ ∈ Γ.facets, InHO σ (μ σ) y := by
  set H := G.deleteEdges {s(i, j)} with hHdef
  obtain ⟨hfin, -, hspace⟩ := h.hΓ
  have hFfin : Γ.facets.Finite := hfin.subset Geometry.SimplicialComplex.facets_subset
  set FF := hFfin.toFinset with hFF
  have hne := facetPots_nonempty h.hH i
  set A := (facetPots H i).filter (fun g => g ⬝ᵥ y = NZ H i y) with hA
  have hAne : A.Nonempty := by
    obtain ⟨f, hf, hfe⟩ := exists_NZ hne y
    exact ⟨f, Finset.mem_filter.2 ⟨hf, hfe⟩⟩
  obtain ⟨fs, hfsA, hfsmax⟩ := Finset.exists_max_image A (fun g => aReal g ⬝ᵥ ud) hAne
  have hfsF : fs ∈ facetPots H i := (Finset.mem_filter.1 hfsA).1
  have hfsy : fs ⬝ᵥ y = NZ H i y := (Finset.mem_filter.1 hfsA).2
  obtain ⟨g0, hg0, hg0y, hg0d⟩ := slope_eq h.hH i hy a b
  rw [← hHdef] at hg0 hg0y hg0d
  have hg0A : g0 ∈ A := Finset.mem_filter.2 ⟨hg0, hg0y⟩
  -- `fs` realiza la pendiente
  have hfsd : fs a - fs b = NZ H i (y + vZ a b) - NZ H i y := by
    apply le_antisymm
    · have := le_NZ hfsF (y + vZ a b)
      rw [dotProduct_add, dot_vZ, hfsy] at this
      linarith
    · have h1 := hfsmax g0 hg0A
      have hc1 := D.close g0 hg0
      have hc2 := D.close fs hfsF
      rw [abs_lt] at hc1 hc2
      have h3 : ((g0 a - g0 b : ℤ) : ℝ) < ((fs a - fs b : ℤ) : ℝ) + 1 := by
        linarith
      have h4 : (g0 a - g0 b : ℤ) < fs a - fs b + 1 := by exact_mod_cast h3
      rw [← hg0d]; omega
  have hφ : 2 ≤ fs i - fs j := hvis fs hfsF hfsy hfsd
  -- elección de `ε`
  obtain ⟨ε, hε, hεb⟩ := exists_eps ((facetPots H i).image (fun g => aReal g ⬝ᵥ ud) ∪
    FF.biUnion (fun σ => σ.image (μ σ)))
  have hεg : ∀ g ∈ facetPots H i, ε * |aReal g ⬝ᵥ ud| < 1/4 := fun g hg =>
    hεb _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))
  have hεμ : ∀ σ ∈ Γ.facets, ∀ v ∈ σ, ε * |μ σ v| < 1/4 := fun σ hσ v hv =>
    hεb _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨σ, hFfin.mem_toFinset.2 hσ, Finset.mem_image_of_mem _ hv⟩))
  set z := aReal y + ε • ud with hzdef
  have hzsum : ∑ k, z k = 0 := by
    simp only [hzdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, D.sum0, sum_aReal, hy]
    simp
  have hdotz : ∀ g : Fin n → ℤ, aReal g ⬝ᵥ z = ((g ⬝ᵥ y : ℤ) : ℝ) + ε * (aReal g ⬝ᵥ ud) := by
    intro g; rw [hzdef, dotProduct_add, dotProduct_smul, aReal_dot, smul_eq_mul]
  have hNz : NR H i z = aReal fs ⬝ᵥ z := by
    apply le_antisymm _ (le_NR hfsF z)
    obtain ⟨g, hg, hge⟩ := exists_NR hne z
    rw [← hge, hdotz, hdotz]
    by_cases hgA : g ∈ A
    · have hgy : g ⬝ᵥ y = NZ H i y := (Finset.mem_filter.1 hgA).2
      rw [hgy, hfsy]
      have := hfsmax g hgA
      have := mul_le_mul_of_nonneg_left this hε.le
      linarith
    · have hgy : g ⬝ᵥ y < NZ H i y := by
        have h1 := le_NZ hg y
        rcases lt_or_eq_of_le h1 with h2 | h2
        · exact h2
        · exact absurd (Finset.mem_filter.2 ⟨hg, h2⟩) hgA
      have hgy' : ((g ⬝ᵥ y : ℤ) : ℝ) ≤ (NZ H i y : ℝ) - 1 := by
        have : g ⬝ᵥ y ≤ NZ H i y - 1 := by omega
        exact_mod_cast this
      obtain ⟨h1, h2⟩ := eps_bound hε (hεg g hg)
      obtain ⟨h3, h4⟩ := eps_bound hε (hεg fs hfsF)
      rw [hfsy]
      linarith
  -- `N(z) > 0`
  have hNzpos : 0 < NR H i z := by
    rw [hNz, hdotz, hfsy]
    obtain ⟨h3, h4⟩ := eps_bound hε (hεg fs hfsF)
    by_cases hy0 : y = 0
    · subst hy0
      have hN0 : NZ H i 0 = 0 := NZ_zero h.hH
      rw [hN0]
      have hc := D.close fs hfsF
      rw [abs_lt] at hc
      have hd1 : 1 ≤ NZ H i (0 + vZ a b) - NZ H i 0 := by
        rw [zero_add, hN0, sub_zero]
        have := abs_coord_le h.hH (r := i) (sum_vZ a b) a
        have h1 : vZ a b a = 1 := by simp [vZ, D.ab]
        rw [h1, abs_one] at this
        exact this
      rw [← hfsd] at hd1
      have : (1 : ℝ) ≤ ((fs a - fs b : ℤ) : ℝ) := by exact_mod_cast hd1
      have : (1/2 : ℝ) < aReal fs ⬝ᵥ ud := by linarith
      have := mul_pos hε (by linarith : (0:ℝ) < aReal fs ⬝ᵥ ud)
      push_cast
      linarith
    · have h1 : 1 ≤ NZ H i y := by
        have h00 : 0 ≤ NZ H i y := NZ_nonneg h.hH hy
        have h0 : NZ H i y ≠ 0 := fun h' => hy0 ((NZ_eq_zero_iff h.hH hy).1 h')
        omega
      have : (1 : ℝ) ≤ (NZ H i y : ℝ) := by exact_mod_cast h1
      linarith
  -- el punto `x = z / N(z)` está en una faceta visible, luego en `|Γ|`
  obtain ⟨a₀, b₀, hab₀⟩ := h.exists_edge
  obtain ⟨x, hxP, hzx⟩ := (mem_smul_P_iff h.hH i hab₀ hzsum hNzpos.le).2 le_rfl
  have hx1 : aReal fs ⬝ᵥ x = 1 := by
    have := congrArg (fun t => aReal fs ⬝ᵥ t) hzx
    simp only [dotProduct_smul, smul_eq_mul] at this
    rw [← hNz] at this
    field_simp at this
    linarith
  have hxV := h.face_in_V hfsF hφ hxP hx1
  rw [← hspace] at hxV
  obtain ⟨τ, hτ, hxτ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hxV
  obtain ⟨σ, hσ, hτσ⟩ := exists_facet_of_face hfin hτ
  have hxσ : x ∈ convexHull ℝ (σ : Set (Fin n → ℝ)) := convexHull_mono (by simpa using hτσ) hxτ
  rw [Finset.mem_convexHull'] at hxσ
  obtain ⟨w, hw0, hw1, hwx⟩ := hxσ
  obtain ⟨l, hl⟩ := h.int_coords hσ hy
  refine ⟨σ, hσ, l, hl, ?_⟩
  -- comparación de coordenadas
  have hz1 : z = ∑ v ∈ σ, (NR H i z * w v) • v := by
    calc z = NR H i z • x := hzx
      _ = ∑ v ∈ σ, (NR H i z * w v) • v := by
        rw [← hwx, Finset.smul_sum]
        simp only [smul_smul]
  have hz2 : z = ∑ v ∈ σ, (((l v : ℤ) : ℝ) + ε * μ σ v) • v := by
    rw [hzdef, ← hl, ← D.coords σ hσ, Finset.smul_sum]
    simp only [add_smul, Finset.sum_add_distrib, smul_smul]
  have hcoef := (h.linInd hσ).eq (hz1.symm.trans hz2)
  intro v hv
  have hge : 0 ≤ ((l v : ℤ) : ℝ) + ε * μ σ v := by
    rw [← hcoef v hv]; exact mul_nonneg hNzpos.le (hw0 v hv)
  obtain ⟨h1, h2⟩ := eps_bound hε (hεμ σ hσ v hv)
  have hl0 : 0 ≤ l v := by
    by_contra hneg
    push Not at hneg
    have : ((l v : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show l v ≤ -1 by omega)
    linarith
  refine ⟨hl0, fun hμ => ?_⟩
  by_contra hlt
  push Not at hlt
  have hl00 : l v = 0 := by omega
  rw [hl00] at hge
  simp only [Int.cast_zero, zero_add] at hge
  have := mul_neg_of_pos_of_neg hε hμ
  linarith

end Triang

end

end Conjeturas.Arxiv25121657205

/-!
## Parte 4: series generatrices y descomposiciones
-/

namespace Conjeturas.Arxiv25121657205

open Finset

noncomputable section

open scoped Classical

variable {n : ℕ}

/-! ### Series generatrices -/

/-- `∑_{y ∈ ℤⁿ, P y} X^{N(y)}` (los `y` con `N(y) = m` están en la caja `[-m, m]ⁿ`). -/
def GF (H : SimpleGraph (Fin n)) (r : Fin n) (P : (Fin n → ℤ) → Prop) : PowerSeries ℤ :=
  PowerSeries.mk (fun m => (((boxZ n m).filter (fun y => P y ∧ NZ H r y = m)).card : ℤ))

lemma coeff_GF (H : SimpleGraph (Fin n)) (r : Fin n) (P : (Fin n → ℤ) → Prop) (m : ℕ) :
    PowerSeries.coeff m (GF H r P) =
      (((boxZ n m).filter (fun y => P y ∧ NZ H r y = m)).card : ℤ) := by
  simp [GF]

/-- Serie del modelo `∏_{v ∈ σ} X^{[v ∈ R]} / (1 - X)`. -/
lemma model_gf {α : Type*} [DecidableEq α] (σ R : Finset α) (hR : R ⊆ σ) :
    (1 - PowerSeries.X) ^ σ.card * PowerSeries.mk (fun m =>
      (((finsuppAntidiag σ m).filter (fun l => ∀ v ∈ R, 1 ≤ l v)).card : ℤ)) =
      (PowerSeries.X : PowerSeries ℤ) ^ R.card := by
  set f : α → PowerSeries ℤ := fun v => (if v ∈ R then PowerSeries.X else 1) * PowerSeries.mk 1
    with hf
  have hcoeff : ∀ v k, PowerSeries.coeff k (f v) = if (v ∈ R → 1 ≤ k) then 1 else 0 := by
    intro v k
    by_cases hv : v ∈ R
    · simp only [hf, hv, ite_true, true_implies]
      rcases k with _ | k
      · simp
      · rw [PowerSeries.coeff_succ_X_mul]; simp
    · simp [hf, hv]
  have hprod : PowerSeries.mk (fun m =>
      (((finsuppAntidiag σ m).filter (fun l => ∀ v ∈ R, 1 ≤ l v)).card : ℤ)) = ∏ v ∈ σ, f v := by
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_prod]
    simp only [hcoeff]
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro hh v hv
      exact fun hvR => hh v hvR
    · intro hh v hv
      exact hh v (hR hv) hv
  have hpf : ∏ v ∈ σ, f v = PowerSeries.X ^ R.card * (PowerSeries.mk 1) ^ σ.card := by
    rw [hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem σ R, Finset.prod_const,
      Finset.inter_eq_right.2 hR]
  rw [hprod, hpf, mul_left_comm, ← mul_pow, mul_comm (1 - PowerSeries.X),
    PowerSeries.mk_one_mul_one_sub_eq_one, one_pow, mul_one]

/-- Puntos del modelo: `l ∈ ℕ^τ` con `∑ l = m` y `l ≥ 1` en `τ`. -/
def modelSet {α : Type*} [DecidableEq α] (τ : Finset α) (m : ℕ) : Finset (α →₀ ℕ) :=
  (finsuppAntidiag τ m).filter (fun l => ∀ v ∈ τ, 1 ≤ l v)

lemma model_gf' {α : Type*} [DecidableEq α] (τ : Finset α) :
    PowerSeries.mk (fun m => ((modelSet τ m).card : ℤ)) =
      (PowerSeries.X : PowerSeries ℤ) ^ τ.card * (PowerSeries.mk 1) ^ τ.card := by
  have h := model_gf τ τ subset_rfl
  have key : (1 - PowerSeries.X) ^ τ.card *
      PowerSeries.mk (fun m => ((modelSet τ m).card : ℤ)) = PowerSeries.X ^ τ.card := by
    convert h
    unfold modelSet
    congr
  calc _ = (PowerSeries.mk 1) ^ τ.card * ((1 - PowerSeries.X) ^ τ.card *
      PowerSeries.mk (fun m => ((modelSet τ m).card : ℤ))) := by
        rw [← mul_assoc, ← mul_pow, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow, one_mul]
    _ = _ := by rw [key, mul_comm]

/-! ### Conteo en conos -/

section Conos

variable {G : SimpleGraph (Fin n)} {i j : Fin n} {Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ)}

/-- Redondeo de un vector real a `ℤⁿ` (exacto en los vértices). -/
def toZ (v : Fin n → ℝ) : Fin n → ℤ := fun k => ⌊v k⌋

lemma Hyp.aReal_toZ (h : Hyp G i j Γ) {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ Γ.faces) {v}
    (hv : v ∈ τ) : aReal (toZ v) = v := by
  funext k
  obtain ⟨z, hz⟩ := (h.hΓ.2.1 τ hτ).1 v hv k
  simp [aReal, toZ, hz]

/-- El punto `∑_{v ∈ τ} lᵥ v`. -/
def yOf (τ : Finset (Fin n → ℝ)) (l : (Fin n → ℝ) →₀ ℕ) : Fin n → ℤ :=
  ∑ v ∈ τ, ((l v : ℕ) : ℤ) • toZ v

lemma Hyp.aReal_yOf (h : Hyp G i j Γ) {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ Γ.faces)
    (l : (Fin n → ℝ) →₀ ℕ) : aReal (yOf τ l) = ∑ v ∈ τ, ((l v : ℕ) : ℝ) • v := by
  unfold yOf
  have : aReal (∑ v ∈ τ, ((l v : ℕ) : ℤ) • toZ v) =
      ∑ v ∈ τ, aReal (((l v : ℕ) : ℤ) • toZ v) := by
    funext k; simp [aReal, Finset.sum_apply]
  rw [this]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [aReal_zsmul, h.aReal_toZ hτ hv]
  push_cast
  rfl

lemma Hyp.aReal_yOf' (h : Hyp G i j Γ) {σ τ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets)
    (hτσ : τ ⊆ σ) (l : (Fin n → ℝ) →₀ ℕ) :
    aReal (yOf τ l) = ∑ v ∈ τ, (((l v : ℕ) : ℤ) : ℝ) • v := by
  unfold yOf
  have : aReal (∑ v ∈ τ, ((l v : ℕ) : ℤ) • toZ v) =
      ∑ v ∈ τ, aReal (((l v : ℕ) : ℤ) • toZ v) := by
    funext k; simp [aReal, Finset.sum_apply]
  rw [this]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [aReal_zsmul, h.aReal_toZ hσ.1 (hτσ hv)]

lemma sum_extend {E M : Type*} [AddCommMonoid M] {τ σ : Finset E} (hτσ : τ ⊆ σ) (l : E →₀ ℕ)
    (hl : l.support ⊆ τ) (g : E → ℕ → M) (hg0 : ∀ v, g v 0 = 0) :
    ∑ v ∈ τ, g v (l v) = ∑ v ∈ σ, g v (l v) := by
  apply Finset.sum_subset hτσ
  intro v _ hvτ
  have : l v = 0 := by
    by_contra hne
    exact hvτ (hl (Finsupp.mem_support_iff.2 hne))
  rw [this, hg0]

lemma sum_extend_smul {τ σ : Finset (Fin n → ℝ)} (hτσ : τ ⊆ σ) (l : (Fin n → ℝ) →₀ ℕ)
    (hl : l.support ⊆ τ) :
    ∑ v ∈ τ, (((l v : ℕ) : ℤ) : ℝ) • v = ∑ v ∈ σ, (((l v : ℕ) : ℤ) : ℝ) • v :=
  sum_extend hτσ l hl (fun v k => (((k : ℕ) : ℤ) : ℝ) • v) (fun v => by simp)

lemma sum_extend_int {τ σ : Finset (Fin n → ℝ)} (hτσ : τ ⊆ σ) (l : (Fin n → ℝ) →₀ ℕ)
    (hl : l.support ⊆ τ) :
    ∑ v ∈ τ, ((l v : ℕ) : ℤ) = ∑ v ∈ σ, ((l v : ℕ) : ℤ) :=
  sum_extend hτσ l hl (fun _ k => ((k : ℕ) : ℤ)) (fun v => by simp)

lemma Hyp.face_of_sub (_h : Hyp G i j Γ) {σ τ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets)
    (hτσ : τ ⊆ σ) (hτ : τ.Nonempty) : τ ∈ Γ.faces :=
  Γ.down_closed hσ.1 hτσ hτ

/-- Recuento de un cono semiabierto. -/
theorem Hyp.HO_count (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets)
    (μ' : (Fin n → ℝ) → ℝ) (m : ℕ) :
    ((boxZ n m).filter (fun y => InHO σ μ' y ∧
      NZ (G.deleteEdges {s(i, j)}) i y = m)).card =
    ((finsuppAntidiag σ m).filter (fun l => ∀ v ∈ σ.filter (fun v => μ' v < 0), 1 ≤ l v)).card := by
  symm
  apply Finset.card_bij (fun l _ => yOf σ l)
  · intro l hl
    simp only [Finset.mem_filter, mem_finsuppAntidiag] at hl
    obtain ⟨⟨hsum, hsupp⟩, hR⟩ := hl
    have hy : ∑ v ∈ σ, (((l v : ℕ) : ℤ) : ℝ) • v = aReal (yOf σ l) := by
      rw [h.aReal_yOf hσ.1]; push_cast; rfl
    obtain ⟨hN, -⟩ := h.NZ_cone hσ (l := fun v => ((l v : ℕ) : ℤ)) (fun v _ => by positivity) hy
    have hNm : NZ (G.deleteEdges {s(i, j)}) i (yOf σ l) = m := by
      rw [hN]; exact_mod_cast hsum
    have hys : ∑ k, yOf σ l k = 0 := h.sum_of_coords hσ hy
    simp only [Finset.mem_filter]
    refine ⟨mem_box_of_NZ_le h.hH hys hNm.le, ⟨fun v => ((l v : ℕ) : ℤ), hy, fun v hv => ?_⟩, hNm⟩
    refine ⟨by positivity, fun hμ => ?_⟩
    have := hR v ⟨hv, hμ⟩
    show (1 : ℤ) ≤ ((l v : ℕ) : ℤ)
    exact_mod_cast this
  · intro l₁ hl₁ l₂ hl₂ heq
    simp only [Finset.mem_filter, mem_finsuppAntidiag] at hl₁ hl₂
    have h1 := congrArg aReal heq
    rw [h.aReal_yOf hσ.1, h.aReal_yOf hσ.1] at h1
    have h2 := (h.linInd hσ).eq h1
    ext v
    by_cases hv : v ∈ σ
    · exact_mod_cast h2 v hv
    · have e1 : l₁ v = 0 := by
        by_contra hne; exact hv (hl₁.1.2 (Finsupp.mem_support_iff.2 hne))
      have e2 : l₂ v = 0 := by
        by_contra hne; exact hv (hl₂.1.2 (Finsupp.mem_support_iff.2 hne))
      rw [e1, e2]
  · intro y hy
    simp only [Finset.mem_filter] at hy
    obtain ⟨-, ⟨lam, hlam, hlampos⟩, hNm⟩ := hy
    set L : (Fin n → ℝ) →₀ ℕ := Finsupp.onFinset σ (fun v => if v ∈ σ then (lam v).toNat else 0)
      (fun v hv => by by_contra hvσ; simp [hvσ] at hv) with hL
    have hLv : ∀ v ∈ σ, ((L v : ℕ) : ℤ) = lam v := by
      intro v hv
      simp only [hL, Finsupp.onFinset_apply, hv, ite_true]
      exact Int.toNat_of_nonneg (hlampos v hv).1
    obtain ⟨hN, -⟩ := h.NZ_cone hσ (fun v hv => (hlampos v hv).1) hlam
    refine ⟨L, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_finsuppAntidiag]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have : ((∑ v ∈ σ, L v : ℕ) : ℤ) = m := by
          push_cast
          rw [Finset.sum_congr rfl hLv, ← hN, hNm]
        exact_mod_cast this
      · intro v hv
        rw [Finsupp.mem_support_iff] at hv
        by_contra hvσ
        simp [hL, hvσ] at hv
      · intro v hv
        obtain ⟨hvσ, hμ⟩ := hv
        have := (hlampos v hvσ).2 hμ
        have h3 := hLv v hvσ
        omega
    · apply aReal_injective
      rw [h.aReal_yOf hσ.1, ← hlam]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← hLv v hv]
      push_cast
      rfl

/-- `(1 - X)^{n-1} · GF(cono semiabierto) = X^{r}`. -/
theorem Hyp.GF_HO (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets)
    (μ' : (Fin n → ℝ) → ℝ) :
    (1 - PowerSeries.X) ^ (n - 1) * GF (G.deleteEdges {s(i, j)}) i (InHO σ μ') =
      PowerSeries.X ^ (σ.filter (fun v => μ' v < 0)).card := by
  have hGF : GF (G.deleteEdges {s(i, j)}) i (InHO σ μ') = PowerSeries.mk (fun m =>
      (((finsuppAntidiag σ m).filter
        (fun l => ∀ v ∈ σ.filter (fun v => μ' v < 0), 1 ≤ l v)).card : ℤ)) := by
    ext m
    rw [coeff_GF, PowerSeries.coeff_mk, h.HO_count hσ μ' m]
  rw [hGF, ← h.card hσ]
  exact model_gf σ _ (Finset.filter_subset _ _)

end Conos

/-! ### La dirección genérica fijada -/

section Fijada

variable {G : SimpleGraph (Fin n)} {i j : Fin n} {Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ)}

/-- La dirección genérica. -/
def Hyp.u (h : Hyp G i j Γ) : Fin n → ℝ := h.exists_generic.choose

lemma Hyp.u_spec (h : Hyp G i j Γ) : ∑ k, h.u k = 0 ∧
      (∀ g ∈ facetPots (G.deleteEdges {s(i, j)}) i,
        |aReal g ⬝ᵥ h.u - ((g i - g j : ℤ) : ℝ)| < 1/2) ∧
      (∀ σ ∈ Γ.facets, ∀ c : (Fin n → ℝ) → ℝ, ∑ v ∈ σ, c v • v = h.u → ∀ v ∈ σ, c v ≠ 0) :=
  h.exists_generic.choose_spec

/-- Coordenadas de la dirección genérica en la base `σ`. -/
def Hyp.μ (h : Hyp G i j Γ) (σ : Finset (Fin n → ℝ)) : (Fin n → ℝ) → ℝ :=
  if hσ : σ ∈ Γ.facets then (h.coords hσ h.u_spec.1).choose else 0

lemma Hyp.μ_spec (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets) :
    ∑ v ∈ σ, h.μ σ v • v = h.u := by
  rw [Hyp.μ, dite_eq_left hσ]
  exact (h.coords hσ h.u_spec.1).choose_spec

lemma Hyp.Dplus (h : Hyp G i j Γ) : DirData h h.u i j h.μ where
  ab := h.ne
  sum0 := h.u_spec.1
  close := h.u_spec.2.1
  coords _ hσ := h.μ_spec hσ
  gen σ hσ := h.u_spec.2.2 σ hσ _ (h.μ_spec hσ)

lemma Hyp.Dminus (h : Hyp G i j Γ) : DirData h (-h.u) j i (fun σ v => -h.μ σ v) where
  ab := h.ne.symm
  sum0 := by simp [h.u_spec.1]
  close g hg := by
    have := h.u_spec.2.1 g hg
    rw [dotProduct_neg, show -(aReal g ⬝ᵥ h.u) - ((g j - g i : ℤ) : ℝ) =
      -(aReal g ⬝ᵥ h.u - ((g i - g j : ℤ) : ℝ)) by push_cast; ring, abs_neg]
    exact this
  coords σ hσ := by
    simp only [neg_smul, Finset.sum_neg_distrib, h.μ_spec hσ]
  gen σ hσ v hv := by
    simp only [ne_eq, neg_eq_zero]
    exact h.u_spec.2.2 σ hσ _ (h.μ_spec hσ) v hv

/-- Número de coordenadas negativas. -/
def Hyp.rr (h : Hyp G i j Γ) (σ : Finset (Fin n → ℝ)) : ℕ :=
  (σ.filter (fun v => h.μ σ v < 0)).card

lemma Hyp.rr_neg (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets) :
    (σ.filter (fun v => -h.μ σ v < 0)).card = n - 1 - h.rr σ := by
  rw [Hyp.rr, ← h.card hσ]
  have hsplit := Finset.card_filter_add_card_filter_not (s := σ) (fun v => h.μ σ v < 0)
  have hne : σ.filter (fun v => -h.μ σ v < 0) = σ.filter (fun v => ¬ h.μ σ v < 0) := by
    apply Finset.filter_congr
    intro v hv
    have := (h.Dplus).gen σ hσ v hv
    constructor
    · intro h1; linarith
    · intro h1; push Not at h1; exact neg_neg_of_pos (lt_of_le_of_ne h1 (Ne.symm this))
  rw [hne]
  omega

/-! ### Descomposición de `{η = c}` y `{ζ = c}` -/

/-- Descomposición general de `{y : N(y + (e_a - e_b)) - N(y) = c}`. -/
theorem Hyp.GF_slope (h : Hyp G i j Γ) {ud : Fin n → ℝ} {a b : Fin n}
    {μ : Finset (Fin n → ℝ) → (Fin n → ℝ) → ℝ} (D : DirData h ud a b μ) (c : ℤ)
    (hcvis : ∀ g : Fin n → ℤ, g a - g b = c → 2 ≤ g i - g j) :
    GF (G.deleteEdges {s(i, j)}) i (fun y => ∑ k, y k = 0 ∧
      NZ (G.deleteEdges {s(i, j)}) i (y + vZ a b) - NZ (G.deleteEdges {s(i, j)}) i y = c) =
    ∑ σ ∈ (h.hΓ.1.subset Geometry.SimplicialComplex.facets_subset).toFinset.filter
        (fun σ => h.fσ σ a - h.fσ σ b = c), GF (G.deleteEdges {s(i, j)}) i (InHO σ (μ σ)) := by
  set H := G.deleteEdges {s(i, j)} with hHdef
  set FF := (h.hΓ.1.subset Geometry.SimplicialComplex.facets_subset).toFinset with hFF
  ext m
  rw [coeff_GF, map_sum]
  simp only [coeff_GF]
  rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.card_biUnion]
  · congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hb, ⟨hys, hsl⟩, hNm⟩
      obtain ⟨σ, hσ, hHO⟩ := h.HO_exists D hys (fun g hg hgy hgd => hcvis g (by rw [hgd, hsl]))
      have hsl' := h.HO_slope D hσ hHO
      refine ⟨σ, ⟨(Set.Finite.mem_toFinset _).2 hσ, by rw [← hsl', hsl]⟩, hb, hHO, hNm⟩
    · rintro ⟨σ, ⟨hσ, hφ⟩, hb, hHO, hNm⟩
      rw [Set.Finite.mem_toFinset] at hσ
      refine ⟨hb, ⟨?_, ?_⟩, hNm⟩
      · obtain ⟨l, hl, -⟩ := hHO
        exact h.sum_of_coords hσ hl
      · rw [h.HO_slope D hσ hHO, hφ]
  · intro σ hσ σ' hσ' hne
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hσ hσ'
    have hσ1 : σ ∈ Γ.facets := (Set.Finite.mem_toFinset _).1 hσ.1
    have hσ1' : σ' ∈ Γ.facets := (Set.Finite.mem_toFinset _).1 hσ'.1
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_filter] at hy hy'
    exact hne (h.HO_unique D hσ1 hσ1' hy.2.1 hy'.2.1)

/-- Las facetas de `Γ` como `Finset`. -/
def Hyp.FF (h : Hyp G i j Γ) : Finset (Finset (Fin n → ℝ)) :=
  (h.hΓ.1.subset Geometry.SimplicialComplex.facets_subset).toFinset

lemma Hyp.mem_FF (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} : σ ∈ h.FF ↔ σ ∈ Γ.facets :=
  Set.Finite.mem_toFinset _

lemma GF_congr (H : SimpleGraph (Fin n)) (r : Fin n) {P Q : (Fin n → ℤ) → Prop}
    (hPQ : ∀ y, P y ↔ Q y) : GF H r P = GF H r Q := by
  have : P = Q := funext fun y => propext (hPQ y)
  rw [this]

/-- `A_c = ∑_{σ : φ(f_σ) = c} X^{r(σ)}`. -/
def Hyp.Ac (h : Hyp G i j Γ) (c : ℤ) : Polynomial ℤ :=
  ∑ σ ∈ h.FF.filter (fun σ => h.fσ σ i - h.fσ σ j = c), Polynomial.X ^ h.rr σ

/-- Polinomio "reflejado" `∑_{σ : φ(f_σ) = c} X^{n - 1 - r(σ)}`. -/
def Hyp.Ac' (h : Hyp G i j Γ) (c : ℤ) : Polynomial ℤ :=
  ∑ σ ∈ h.FF.filter (fun σ => h.fσ σ i - h.fσ σ j = c), Polynomial.X ^ (n - 1 - h.rr σ)

lemma coe_sum_X_pow {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    ((∑ x ∈ s, Polynomial.X ^ k x : Polynomial ℤ) : PowerSeries ℤ) =
      ∑ x ∈ s, (PowerSeries.X : PowerSeries ℤ) ^ k x := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp

theorem Hyp.GF_eta (h : Hyp G i j Γ) {c : ℤ} (hc : 2 ≤ c) :
    (1 - PowerSeries.X) ^ (n - 1) * GF (G.deleteEdges {s(i, j)}) i (fun y => ∑ k, y k = 0 ∧
      NZ (G.deleteEdges {s(i, j)}) i (y + vZ i j) - NZ (G.deleteEdges {s(i, j)}) i y = c) =
      ((h.Ac c : Polynomial ℤ) : PowerSeries ℤ) := by
  rw [h.GF_slope h.Dplus c (fun g hg => by rw [hg]; exact hc), Finset.mul_sum]
  rw [Hyp.Ac, coe_sum_X_pow]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσ' : σ ∈ Γ.facets := h.mem_FF.1 (Finset.mem_filter.1 hσ).1
  rw [h.GF_HO hσ', Hyp.rr]

theorem Hyp.GF_zeta (h : Hyp G i j Γ) {c : ℤ} (hc : 2 ≤ c) :
    (1 - PowerSeries.X) ^ (n - 1) * GF (G.deleteEdges {s(i, j)}) i (fun y => ∑ k, y k = 0 ∧
      NZ (G.deleteEdges {s(i, j)}) i y - NZ (G.deleteEdges {s(i, j)}) i (y + vZ j i) = c) =
      ((h.Ac' c : Polynomial ℤ) : PowerSeries ℤ) := by
  have hcongr := GF_congr (G.deleteEdges {s(i, j)}) i (P := fun y => ∑ k, y k = 0 ∧
      NZ (G.deleteEdges {s(i, j)}) i y - NZ (G.deleteEdges {s(i, j)}) i (y + vZ j i) = c)
    (Q := fun y => ∑ k, y k = 0 ∧
      NZ (G.deleteEdges {s(i, j)}) i (y + vZ j i) - NZ (G.deleteEdges {s(i, j)}) i y = -c)
    (fun y => by constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
  rw [hcongr, h.GF_slope h.Dminus (-c) (fun g hg => by linarith), Finset.mul_sum]
  rw [Hyp.Ac', coe_sum_X_pow]
  have hfilt : h.FF.filter (fun σ => h.fσ σ j - h.fσ σ i = -c) =
      h.FF.filter (fun σ => h.fσ σ i - h.fσ σ j = c) :=
    Finset.filter_congr (fun σ _ => by constructor <;> intro h1 <;> linarith)
  rw [show (h.hΓ.1.subset Geometry.SimplicialComplex.facets_subset).toFinset = h.FF from rfl,
    hfilt]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσ' : σ ∈ Γ.facets := h.mem_FF.1 (Finset.mem_filter.1 hσ).1
  rw [h.GF_HO hσ', h.rr_neg hσ']

/-- Desplazamiento `y ↦ y - e`: `GF(ζ = c) = X^c · GF(η = c)`. -/
theorem Hyp.GF_shift (h : Hyp G i j Γ) (c : ℕ) :
    GF (G.deleteEdges {s(i, j)}) i (fun y => ∑ k, y k = 0 ∧
      NZ (G.deleteEdges {s(i, j)}) i y - NZ (G.deleteEdges {s(i, j)}) i (y + vZ j i) = c) =
    PowerSeries.X ^ c * GF (G.deleteEdges {s(i, j)}) i (fun y => ∑ k, y k = 0 ∧
      NZ (G.deleteEdges {s(i, j)}) i (y + vZ i j) - NZ (G.deleteEdges {s(i, j)}) i y = c) := by
  set H := G.deleteEdges {s(i, j)} with hHdef
  have hsum : ∀ y : Fin n → ℤ, ∀ u w : Fin n, ∑ k, y k = 0 → ∑ k, (y + vZ u w) k = 0 := by
    intro y u w hy
    simp only [Pi.add_apply, Finset.sum_add_distrib, hy, sum_vZ, add_zero]
  ext m
  rw [coeff_GF, PowerSeries.coeff_X_pow_mul', coeff_GF]
  split_ifs with hcm
  · rw [Nat.cast_inj]
    apply Finset.card_nbij' (fun y => y + vZ j i) (fun y => y + vZ i j)
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      obtain ⟨-, ⟨hys, hζ⟩, hNm⟩ := hy
      have hy' := hsum y j i hys
      have e1 : y + vZ j i + vZ i j = y := by rw [add_assoc, vZ_add_vZ, add_zero]
      have hN' : NZ H i (y + vZ j i) = ((m - c : ℕ) : ℤ) := by push_cast [hcm]; linarith
      refine ⟨mem_box_of_NZ_le h.hH hy' hN'.le, ⟨hy', ?_⟩, hN'⟩
      rw [e1]; linarith
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      obtain ⟨-, ⟨hys, hη⟩, hNm⟩ := hy
      have hy' := hsum y i j hys
      have e1 : y + vZ i j + vZ j i = y := by rw [add_assoc, vZ_add_vZ, add_zero]
      have hN' : NZ H i (y + vZ i j) = m := by push_cast [hcm] at hNm; linarith
      refine ⟨mem_box_of_NZ_le h.hH hy' hN'.le, ⟨hy', ?_⟩, hN'⟩
      rw [e1]; linarith
    · intro y _; simp only; rw [add_assoc, vZ_add_vZ, add_zero]
    · intro y _; simp only; rw [add_assoc, vZ_add_vZ, add_zero]
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    simp only [Finset.mem_filter] at hy
    obtain ⟨-, ⟨hys, hζ⟩, hNm⟩ := hy
    have := NZ_nonneg h.hH (r := i) (hsum y j i hys)
    push Not at hcm
    have : (m : ℤ) < c := by exact_mod_cast hcm
    linarith

/-- Identidad palindrómica: `X^c · A_c = A'_c`. -/
theorem Hyp.Ac_palin (h : Hyp G i j Γ) {c : ℕ} (hc : 2 ≤ c) :
    Polynomial.X ^ c * h.Ac c = h.Ac' c := by
  apply Polynomial.coe_injective (R := ℤ)
  have h1 := h.GF_zeta (c := (c : ℤ)) (by exact_mod_cast hc)
  have h2 := h.GF_eta (c := (c : ℤ)) (by exact_mod_cast hc)
  rw [h.GF_shift c] at h1
  rw [← h1, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, ← h2]
  ring

/-! ### Alturas -/

theorem Hyp.esAltura_iff (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets)
    (h' : ℕ) : EsAltura i j σ h' ↔ (h' : ℤ) = h.fσ σ i - h.fσ σ j - 1 := by
  obtain ⟨hfF, hf1, hφ⟩ := h.fσ_spec hσ
  have hne : σ.Nonempty := Geometry.SimplicialComplex.nonempty_of_mem_faces hσ.1
  constructor
  · rintro ⟨f, c, hfc, ⟨z, hz0, hfz⟩, rfl⟩
    -- `f = c · f_σ` sobre `{∑ = 0}`
    have key : ∀ x : Fin n → ℝ, ∑ k, x k = 0 → aReal f ⬝ᵥ x = c * (aReal (h.fσ σ) ⬝ᵥ x) := by
      intro x hx
      obtain ⟨κ, hκ⟩ := h.coords hσ hx
      rw [← hκ, dotProduct_sum, dotProduct_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hf1 v hv]
      have : aReal f ⬝ᵥ v = c := hfc v hv
      rw [this]; ring
    have hz' : ∑ k, aReal z k = 0 := by rw [sum_aReal, hz0]; simp
    have h1 := key (aReal z) hz'
    rw [aReal_dot, aReal_dot] at h1
    have hfz' : f ⬝ᵥ z = 1 := hfz
    rw [hfz'] at h1
    have h1' : c * (h.fσ σ ⬝ᵥ z) = 1 := by exact_mod_cast h1.symm
    have hc := Int.eq_one_or_neg_one_of_mul_eq_one h1'
    have he : ∑ k, vecArista i j k = 0 := by simp [vecArista, Finset.sum_sub_distrib]
    have h2 := key (vecArista i j) he
    rw [dot_vecArista, dot_vecArista] at h2
    simp only [aReal] at h2
    have h2' : f i - f j = c * (h.fσ σ i - h.fσ σ j) := by exact_mod_cast h2
    rw [h2']
    rcases hc with rfl | rfl
    · rw [one_mul, Int.natAbs_of_nonneg (by omega)]
    · rw [show -1 * (h.fσ σ i - h.fσ σ j) - -1 = -(h.fσ σ i - h.fσ σ j - 1) by ring,
        Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
  · intro hh'
    obtain ⟨v₀, hv₀⟩ := hne
    refine ⟨h.fσ σ, 1, fun v hv => ?_, ⟨toZ v₀, ?_, ?_⟩, ?_⟩
    · have := hf1 v hv
      simp only [Int.cast_one]
      exact this
    · have := h.sum_vertex hσ.1 hv₀
      rw [← h.aReal_toZ hσ.1 hv₀, sum_aReal] at this
      exact_mod_cast this
    · have := hf1 v₀ hv₀
      rw [← h.aReal_toZ hσ.1 hv₀, aReal_dot] at this
      exact_mod_cast this
    · omega

/-! ### Descomposición por interiores relativos -/

/-- Caras (incluida `∅`) de las facetas de `Γ` con `φ(f_σ) ≥ t`. -/
def Hyp.U (h : Hyp G i j Γ) (t : ℤ) : Finset (Finset (Fin n → ℝ)) :=
  (h.FF.filter (fun σ => t ≤ h.fσ σ i - h.fσ σ j)).biUnion Finset.powerset

lemma Hyp.mem_U (h : Hyp G i j Γ) {t : ℤ} {τ : Finset (Fin n → ℝ)} :
    τ ∈ h.U t ↔ ∃ σ ∈ Γ.facets, t ≤ h.fσ σ i - h.fσ σ j ∧ τ ⊆ σ := by
  simp only [Hyp.U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, h.mem_FF,
    and_assoc]

theorem Hyp.relint_count (h : Hyp G i j Γ) {t : ℤ} (ht : 2 ≤ t) (m : ℕ) :
    ((boxZ n m).filter (fun y => (∑ k, y k = 0 ∧
      t ≤ NZ (G.deleteEdges {s(i, j)}) i (y + vZ i j) - NZ (G.deleteEdges {s(i, j)}) i y) ∧
      NZ (G.deleteEdges {s(i, j)}) i y = m)).card =
    ∑ τ ∈ h.U t, (modelSet τ m).card := by
  set H := G.deleteEdges {s(i, j)} with hHdef
  -- representación real de `yOf`
  have hrep : ∀ τ ∈ h.U t, ∀ L ∈ modelSet τ m, ∃ σ ∈ Γ.facets, t ≤ h.fσ σ i - h.fσ σ j ∧
      τ ⊆ σ ∧ ∑ v ∈ σ, (((L v : ℕ) : ℤ) : ℝ) • v = aReal (yOf τ L) ∧ ∑ v ∈ τ, L v = m := by
    intro τ hτ L hL
    obtain ⟨σ, hσ, hφ, hτσ⟩ := h.mem_U.1 hτ
    simp only [modelSet, Finset.mem_filter, mem_finsuppAntidiag] at hL
    refine ⟨σ, hσ, hφ, hτσ, ?_, hL.1.1⟩
    rw [h.aReal_yOf' hσ hτσ, sum_extend_smul hτσ L hL.1.2]
  have hinj : ∀ τ ∈ h.U t, Set.InjOn (yOf τ) (modelSet τ m) := by
    intro τ hτ L hL L' hL' heq
    obtain ⟨σ, hσ, -, hτσ, hrL, -⟩ := hrep τ hτ L hL
    obtain ⟨σ', hσ', -, hτσ', hrL', -⟩ := hrep τ hτ L' hL'
    simp only [Finset.mem_coe, modelSet, Finset.mem_filter, mem_finsuppAntidiag] at hL hL'
    have e1 : ∑ v ∈ σ, (((L v : ℕ) : ℤ) : ℝ) • v = ∑ v ∈ σ, (((L' v : ℕ) : ℤ) : ℝ) • v := by
      rw [hrL, heq, h.aReal_yOf' hσ hτσ, sum_extend_smul hτσ L' hL'.1.2]
    have e2 := (h.linInd hσ).eq e1
    ext v
    by_cases hv : v ∈ σ
    · have := e2 v hv; exact_mod_cast this
    · have hvτ : v ∉ τ := fun hvτ => hv (hτσ hvτ)
      have a1 : L v = 0 := by
        by_contra hne; exact hvτ (hL.1.2 (Finsupp.mem_support_iff.2 hne))
      have a2 : L' v = 0 := by
        by_contra hne; exact hvτ (hL'.1.2 (Finsupp.mem_support_iff.2 hne))
      rw [a1, a2]
  -- tamaño de cada imagen
  have hcard_img : ∀ τ ∈ h.U t, ((modelSet τ m).image (yOf τ)).card = (modelSet τ m).card :=
    fun τ hτ => Finset.card_image_of_injOn (hinj τ hτ)
  rw [← Finset.sum_congr rfl hcard_img, ← Finset.card_biUnion]
  · congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hb, ⟨hys, hη⟩, hNm⟩
      obtain ⟨σ, hσ, hHO⟩ := h.HO_exists h.Dplus hys (fun g _ _ hgd => by
        rw [hgd]; linarith)
      have hsl := h.HO_slope h.Dplus hσ hHO
      obtain ⟨lam, hlam, hlampos⟩ := hHO
      set τ := σ.filter (fun v => 1 ≤ lam v) with hτ
      set L : (Fin n → ℝ) →₀ ℕ := Finsupp.onFinset τ
        (fun v => if v ∈ τ then (lam v).toNat else 0)
        (fun v hv => by by_contra hvτ; simp [hvτ] at hv) with hL
      have hLv : ∀ v ∈ σ, ((L v : ℕ) : ℤ) = lam v := by
        intro v hv
        by_cases hvτ : v ∈ τ
        · simp only [hL, Finsupp.onFinset_apply, hvτ, ite_true]
          exact Int.toNat_of_nonneg (hlampos v hv).1
        · simp only [hL, Finsupp.onFinset_apply, hvτ, ite_false, Nat.cast_zero]
          have : ¬ (1 ≤ lam v) := fun h1 => hvτ (Finset.mem_filter.2 ⟨hv, h1⟩)
          have := (hlampos v hv).1
          omega
      have hLsupp : L.support ⊆ τ := by
        intro v hv
        rw [Finsupp.mem_support_iff] at hv
        by_contra hvτ
        simp [hL, hvτ] at hv
      have hτσ : τ ⊆ σ := Finset.filter_subset _ _
      obtain ⟨hN, -⟩ := h.NZ_cone hσ (fun v hv => (hlampos v hv).1) hlam
      refine ⟨τ, h.mem_U.2 ⟨σ, hσ, by rw [← hsl]; exact hη, hτσ⟩, L, ?_, ?_⟩
      · simp only [modelSet, Finset.mem_filter, mem_finsuppAntidiag]
        refine ⟨⟨?_, hLsupp⟩, fun v hv => ?_⟩
        · have : ((∑ v ∈ τ, L v : ℕ) : ℤ) = m := by
            push_cast
            rw [sum_extend_int hτσ L hLsupp, Finset.sum_congr rfl hLv, ← hN, hNm]
          exact_mod_cast this
        · have h1 := hLv v (hτσ hv)
          have h2 := (Finset.mem_filter.1 hv).2
          omega
      · apply aReal_injective
        rw [h.aReal_yOf' hσ hτσ, sum_extend_smul hτσ L hLsupp, ← hlam]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [hLv v hv]
    · rintro ⟨τ, hτ, L, hL, rfl⟩
      obtain ⟨σ, hσ, hφ, hτσ, hrL, hsum⟩ := hrep τ hτ L hL
      obtain ⟨hN, hfy⟩ := h.NZ_cone hσ (l := fun v => ((L v : ℕ) : ℤ)) (fun v _ => by positivity)
        hrL
      simp only [modelSet, Finset.mem_filter, mem_finsuppAntidiag] at hL
      have hNm : NZ H i (yOf τ L) = m := by
        rw [hN, ← sum_extend_int hτσ L hL.1.2]
        exact_mod_cast hsum
      have hys : ∑ k, yOf τ L k = 0 := h.sum_of_coords hσ hrL
      refine ⟨mem_box_of_NZ_le h.hH hys hNm.le, ⟨hys, ?_⟩, hNm⟩
      obtain ⟨hfF, -, -⟩ := h.fσ_spec hσ
      have := le_NZ hfF (yOf τ L + vZ i j)
      rw [dotProduct_add, dot_vZ, hfy, ← hN] at this
      linarith
  · -- disjunción
    intro τ hτ τ' hτ' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_image] at hy hy'
    obtain ⟨L, hL, rfl⟩ := hy
    obtain ⟨L', hL', heq⟩ := hy'
    obtain ⟨σ, hσ, -, hτσ, hrL, hsum⟩ := hrep τ hτ L hL
    obtain ⟨σ', hσ', -, hτσ', hrL', hsum'⟩ := hrep τ' hτ' L' hL'
    have hL1 : ∀ v ∈ τ, 1 ≤ L v := by
      simp only [modelSet, Finset.mem_filter] at hL; exact hL.2
    have hL1' : ∀ v ∈ τ', 1 ≤ L' v := by
      simp only [modelSet, Finset.mem_filter] at hL'; exact hL'.2
    apply hne
    rcases Nat.eq_zero_or_pos m with hm | hm
    · -- `m = 0`: ambas caras vacías
      have e1 : τ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have := hL1 v hv
        have : L v ≤ ∑ w ∈ τ, L w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
        omega
      have e2 : τ' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have := hL1' v hv
        have : L' v ≤ ∑ w ∈ τ', L' w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
        omega
      rw [e1, e2]
    · -- `m ≥ 1`: unicidad del interior relativo
      have hτne : τ.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hsum
        omega
      have hτ'ne : τ'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hsum'
        omega
      have hτf : τ ∈ Γ.faces := h.face_of_sub hσ hτσ hτne
      have hτf' : τ' ∈ Γ.faces := h.face_of_sub hσ' hτσ' hτ'ne
      have hr1 : ∑ v ∈ τ, (((L v : ℕ) : ℤ) : ℝ) • v = aReal (yOf τ L) := by
        rw [h.aReal_yOf' hσ hτσ]
      have hr2 : ∑ v ∈ τ', (((L' v : ℕ) : ℤ) : ℝ) • v = aReal (yOf τ L) := by
        rw [← heq, h.aReal_yOf' hσ' hτσ']
      have hT : (0 : ℝ) < m := by exact_mod_cast hm
      have hs1 : ∑ v ∈ τ, (((L v : ℕ) : ℤ) : ℝ) = m := by exact_mod_cast hsum
      have hs2 : ∑ v ∈ τ', (((L' v : ℕ) : ℤ) : ℝ) = m := by exact_mod_cast hsum'
      have hp1 : ∀ v ∈ τ, (0 : ℝ) < (((L v : ℕ) : ℤ) : ℝ) := fun v hv => by
        have := hL1 v hv; positivity
      have hp2 : ∀ v ∈ τ', (0 : ℝ) < (((L' v : ℕ) : ℤ) : ℝ) := fun v hv => by
        have := hL1' v hv; positivity
      exact Finset.Subset.antisymm
        (h.sub_of_reps hτf hτf' hT hp1 hs1 hr1 (fun v hv => (hp2 v hv).le) hs2 hr2)
        (h.sub_of_reps hτf' hτf hT hp2 hs2 hr2 (fun v hv => (hp1 v hv).le) hs1 hr1)

end Fijada

end

end Conjeturas.Arxiv25121657205

/-!
## Parte 5: ensamblaje final
-/

namespace Conjeturas.Arxiv25121657205

open Finset

noncomputable section

open scoped Classical

variable {n : ℕ}

/-! ### `G ∖ ij` es conexo -/

section Grafo

/-- `G - v ⟶ G ∖ ij` para `v ∈ {i, j}`. -/
def homInduce (G : SimpleGraph (Fin n)) (i j v : Fin n) (hv : v = i ∨ v = j) :
    (G.induce {w | w ≠ v}) →g (G.deleteEdges {s(i, j)}) where
  toFun w := w.1
  map_rel' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply] at hab
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hab, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    simp only [Set.mem_ofPred_eq] at ha hb
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hv with rfl | rfl <;> simp_all

@[simp] lemma homInduce_apply (G : SimpleGraph (Fin n)) (i j v : Fin n) (hv : v = i ∨ v = j)
    (w : {w | w ≠ v}) : homInduce G i j v hv w = w.1 := rfl

lemma reachable_ij {G : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (h2 : ∀ v, (G.induce {w | w ≠ v}).Connected) {i j : Fin n} (hij : G.Adj i j) :
    (G.deleteEdges {s(i, j)}).Reachable i j := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := fun k _ => by
      by_cases hk : k = i
      · simp [hk]
      · simp [hcon k hk]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_le_two (a := i) (b := j)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have h1 : (G.deleteEdges {s(i, j)}).Reachable i k := by
    simpa using ((h2 j).preconnected ⟨i, hij.ne⟩ ⟨k, hkj⟩).map (homInduce G i j j (Or.inr rfl))
  have h2' : (G.deleteEdges {s(i, j)}).Reachable k j := by
    simpa using ((h2 i).preconnected ⟨k, hki⟩ ⟨j, hij.ne'⟩).map (homInduce G i j i (Or.inl rfl))
  exact h1.trans h2'

lemma connected_deleteEdges {G : SimpleGraph (Fin n)} (hn : 3 ≤ n) (hc : G.Connected)
    (h2 : ∀ v, (G.induce {w | w ≠ v}).Connected) {i j : Fin n} (hij : G.Adj i j) :
    (G.deleteEdges {s(i, j)}).Connected := by
  have hR := reachable_ij hn h2 hij
  have key : ∀ u v (W : G.Walk u v), (G.deleteEdges {s(i, j)}).Reachable u v := by
    intro u v W
    induction W with
    | nil => rfl
    | cons hadj W ih =>
      rename_i a b c
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases he : s(a, b) = s(i, j)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hR
        · exact hR.symm
      · exact SimpleGraph.Adj.reachable (by
          rw [SimpleGraph.deleteEdges_adj]; exact ⟨hadj, by simpa using he⟩)
  exact (SimpleGraph.connected_iff _).2
    ⟨fun u v => key u v (hc.preconnected u v).some, hc.nonempty⟩

end Grafo

/-- Coeficientes de `GF` con la instancia de decidibilidad canónica. -/
lemma coeff_GF' (H : SimpleGraph (Fin n)) (r : Fin n) (P : (Fin n → ℤ) → Prop)
    [DecidablePred P] (m : ℕ) :
    PowerSeries.coeff m (GF H r P) =
      (((boxZ n m).filter (fun y => P y ∧ NZ H r y = m)).card : ℤ) := by
  rw [coeff_GF, Finset.filter_congr_decidable]

/-! ### Polinomios `h` -/

lemma hPolinomio_finset {E : Type*} (d : ℕ) (U : Finset (Finset E))
    (hU : ∀ τ ∈ U, τ.card ≤ d) :
    hPolinomio d (U : Set (Finset E)) =
      ∑ τ ∈ U, Polynomial.X ^ τ.card * (1 - Polynomial.X) ^ (d - τ.card) := by
  unfold hPolinomio
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (d + 1))
    (fun τ hτ => Finset.mem_range.2 (Nat.lt_succ_of_le (hU τ hτ)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : {τ ∈ (U : Set (Finset E)) | τ.card = k} = ↑(U.filter (fun τ => τ.card = k)) := by
    ext τ; simp
  rw [h1, Set.ncard_coe_finset]
  rw [Finset.sum_congr rfl (fun τ hτ => by rw [(Finset.mem_filter.1 hτ).2]), Finset.sum_const,
    nsmul_eq_mul]
  ring

section Final

variable {G : SimpleGraph (Fin n)} {i j : Fin n} {Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ)}

lemma Hyp.card_le_of_U (h : Hyp G i j Γ) {t : ℤ} {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ h.U t) :
    τ.card ≤ n - 1 := by
  obtain ⟨σ, hσ, -, hτσ⟩ := h.mem_U.1 hτ
  rw [← h.card hσ]
  exact Finset.card_le_card hτσ

theorem Hyp.GF_S (h : Hyp G i j Γ) {t : ℤ} (ht : 2 ≤ t) :
    GF (G.deleteEdges {s(i, j)}) i (fun y => ∑ k, y k = 0 ∧
      t ≤ NZ (G.deleteEdges {s(i, j)}) i (y + vZ i j) - NZ (G.deleteEdges {s(i, j)}) i y) =
      ∑ τ ∈ h.U t, PowerSeries.X ^ τ.card * (PowerSeries.mk 1) ^ τ.card := by
  ext m
  rw [coeff_GF', h.relint_count ht m, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← model_gf', PowerSeries.coeff_mk]

theorem Hyp.hPol_eq (h : Hyp G i j Γ) {t : ℤ} (ht : 2 ≤ t) :
    ((hPolinomio (n - 1) (h.U t : Set (Finset (Fin n → ℝ))) : Polynomial ℤ) : PowerSeries ℤ) =
      (1 - PowerSeries.X) ^ (n - 1) * GF (G.deleteEdges {s(i, j)}) i (fun y => ∑ k, y k = 0 ∧
        t ≤ NZ (G.deleteEdges {s(i, j)}) i (y + vZ i j) - NZ (G.deleteEdges {s(i, j)}) i y) := by
  rw [hPolinomio_finset (n - 1) (h.U t) (fun τ hτ => h.card_le_of_U hτ), h.GF_S ht,
    Finset.mul_sum, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hk := h.card_le_of_U hτ
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X, Polynomial.coe_sub, Polynomial.coe_one]
  have e1 : (1 - PowerSeries.X : PowerSeries ℤ) ^ (n - 1) =
      (1 - PowerSeries.X) ^ (n - 1 - τ.card) * (1 - PowerSeries.X) ^ τ.card := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [e1]
  calc (PowerSeries.X : PowerSeries ℤ) ^ τ.card * (1 - PowerSeries.X) ^ (n - 1 - τ.card)
      = PowerSeries.X ^ τ.card * (1 - PowerSeries.X) ^ (n - 1 - τ.card) *
          (PowerSeries.mk 1 * (1 - PowerSeries.X)) ^ τ.card := by
        rw [PowerSeries.mk_one_mul_one_sub_eq_one, one_pow, mul_one]
    _ = _ := by rw [mul_pow]; ring

theorem Hyp.GF_split (_h : Hyp G i j Γ) (t : ℤ) :
    GF (G.deleteEdges {s(i, j)}) i (fun y => ∑ k, y k = 0 ∧
      t ≤ NZ (G.deleteEdges {s(i, j)}) i (y + vZ i j) - NZ (G.deleteEdges {s(i, j)}) i y) =
    GF (G.deleteEdges {s(i, j)}) i (fun y => ∑ k, y k = 0 ∧
      t + 1 ≤ NZ (G.deleteEdges {s(i, j)}) i (y + vZ i j) - NZ (G.deleteEdges {s(i, j)}) i y) +
    GF (G.deleteEdges {s(i, j)}) i (fun y => ∑ k, y k = 0 ∧
      NZ (G.deleteEdges {s(i, j)}) i (y + vZ i j) - NZ (G.deleteEdges {s(i, j)}) i y = t) := by
  ext m
  rw [map_add, coeff_GF', coeff_GF', coeff_GF', ← Nat.cast_add, ← Finset.card_union_of_disjoint]
  · congr 2
    ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hb, ⟨hs, ht⟩, hN⟩
      rcases lt_or_eq_of_le ht with h1 | h1
      · left; exact ⟨hb, ⟨hs, by omega⟩, hN⟩
      · right; exact ⟨hb, ⟨hs, h1.symm⟩, hN⟩
    · rintro (⟨hb, ⟨hs, ht⟩, hN⟩ | ⟨hb, ⟨hs, ht⟩, hN⟩)
      · exact ⟨hb, ⟨hs, by omega⟩, hN⟩
      · exact ⟨hb, ⟨hs, by omega⟩, hN⟩
  · rw [Finset.disjoint_filter]
    rintro y - ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
    omega

lemma Hyp.set_eq_U (h : Hyp G i j Γ) (hh : ℕ) (k : ℕ) :
    {τ | ∃ σ ∈ Γ.facets, (∃ h', hh + k ≤ h' ∧ EsAltura i j σ h') ∧ τ ⊆ σ} =
      (h.U ((hh : ℤ) + k + 1) : Set (Finset (Fin n → ℝ))) := by
  ext τ
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, h.mem_U]
  constructor
  · rintro ⟨σ, hσ, ⟨h', hle, hes⟩, hτσ⟩
    refine ⟨σ, hσ, ?_, hτσ⟩
    have := (h.esAltura_iff hσ h').1 hes
    have : ((hh + k : ℕ) : ℤ) ≤ h' := by exact_mod_cast hle
    push_cast at this
    omega
  · rintro ⟨σ, hσ, hφ, hτσ⟩
    have hφ2 := (h.fσ_spec hσ).2.2
    refine ⟨σ, hσ, ⟨(h.fσ σ i - h.fσ σ j - 1).toNat, ?_, ?_⟩, hτσ⟩
    · have : ((hh + k : ℕ) : ℤ) ≤ ((h.fσ σ i - h.fσ σ j - 1).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; omega
      exact_mod_cast this
    · rw [h.esAltura_iff hσ]
      rw [Int.toNat_of_nonneg (by omega)]

/-- `h_{Γ_s} - h_{Γ_{s-1}} = A_{h_s + 1}`. -/
theorem Hyp.hΓ_diff (h : Hyp G i j Γ) (hh : ℕ) (hh1 : 1 ≤ hh) :
    hPolinomio (n - 1) {τ | ∃ σ ∈ Γ.facets, (∃ h', hh ≤ h' ∧ EsAltura i j σ h') ∧ τ ⊆ σ} -
    hPolinomio (n - 1) {τ | ∃ σ ∈ Γ.facets, (∃ h', hh < h' ∧ EsAltura i j σ h') ∧ τ ⊆ σ} =
      h.Ac ((hh : ℤ) + 1) := by
  have e1 := h.set_eq_U hh 0
  have e2 := h.set_eq_U hh 1
  simp only [add_zero, Nat.cast_zero, Nat.cast_one] at e1 e2
  have e2' : {τ | ∃ σ ∈ Γ.facets, (∃ h', hh < h' ∧ EsAltura i j σ h') ∧ τ ⊆ σ} =
      {τ | ∃ σ ∈ Γ.facets, (∃ h', hh + 1 ≤ h' ∧ EsAltura i j σ h') ∧ τ ⊆ σ} := by
    rfl
  rw [e1, e2', e2]
  apply Polynomial.coe_injective
  rw [Polynomial.coe_sub, h.hPol_eq (t := (hh : ℤ) + 1) (by omega),
    h.hPol_eq (t := (hh : ℤ) + 1 + 1) (by omega), ← mul_sub,
    h.GF_split ((hh : ℤ) + 1), add_sub_cancel_left, h.GF_eta (c := (hh : ℤ) + 1) (by omega)]

/-! ### La serie de la "losa" -/

/-- Conjunto finito de alturas. -/
def Hyp.altF (h : Hyp G i j Γ) : Finset ℕ :=
  h.FF.image (fun σ => (h.fσ σ i - h.fσ σ j - 1).toNat)

lemma Hyp.mem_altF (h : Hyp G i j Γ) {hh : ℕ} :
    hh ∈ h.altF ↔ ∃ σ ∈ Γ.facets, h.fσ σ i - h.fσ σ j = (hh : ℤ) + 1 := by
  simp only [Hyp.altF, Finset.mem_image, h.mem_FF]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have := (h.fσ_spec hσ).2.2
    exact ⟨σ, hσ, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  · rintro ⟨σ, hσ, hφ⟩
    exact ⟨σ, hσ, by rw [hφ]; simp⟩

lemma Hyp.one_le_of_altF (h : Hyp G i j Γ) {hh : ℕ} (hmem : hh ∈ h.altF) : 1 ≤ hh := by
  obtain ⟨σ, hσ, hφ⟩ := h.mem_altF.1 hmem
  have := (h.fσ_spec hσ).2.2
  omega

theorem Hyp.slab_gf (h : Hyp G i j Γ) :
    PowerSeries.mk (fun m => (slab (G.deleteEdges {s(i, j)}) i (vZ i j) m : ℤ)) =
      PowerSeries.X * ∑ hh ∈ h.altF, GF (G.deleteEdges {s(i, j)}) i (fun y => ∑ k, y k = 0 ∧
        NZ (G.deleteEdges {s(i, j)}) i (y + vZ i j) - NZ (G.deleteEdges {s(i, j)}) i y =
          (hh : ℤ) + 1) * ∑ r ∈ Finset.range hh, PowerSeries.X ^ r := by
  ext m
  rcases m with _ | m
  · rw [PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul, Nat.cast_eq_zero, slab,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    simp only [Finset.mem_filter] at hy
    obtain ⟨-, hs, h1, -⟩ := hy
    have := NZ_nonneg h.hH (r := i) hs
    push_cast at h1
    omega
  · rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, map_sum]
    simp only [Finset.mul_sum, map_sum, PowerSeries.coeff_mul_X_pow', coeff_GF']
    -- descomposición del conjunto de la losa
    set piece : ℕ → ℕ → Finset (Fin n → ℤ) := fun hh r =>
      (boxZ n (m + 1)).filter (fun y => (∑ k, y k = 0 ∧
        NZ (G.deleteEdges {s(i, j)}) i (y + vZ i j) - NZ (G.deleteEdges {s(i, j)}) i y =
          (hh : ℤ) + 1) ∧ NZ (G.deleteEdges {s(i, j)}) i y = ((m - r : ℕ) : ℤ))
      with hpiece
    have hpiece_eq : ∀ hh r, r ≤ m → (piece hh r).card =
        ((boxZ n (m - r)).filter (fun y => (∑ k, y k = 0 ∧
          NZ (G.deleteEdges {s(i, j)}) i (y + vZ i j) - NZ (G.deleteEdges {s(i, j)}) i y =
            (hh : ℤ) + 1) ∧
            NZ (G.deleteEdges {s(i, j)}) i y = ((m - r : ℕ) : ℤ))).card := by
      intro hh r hr
      simp only [hpiece]
      rw [filter_box_eq (m := m - r) (M := m + 1) (by omega)]
      rintro y ⟨⟨hs, -⟩, hN⟩
      exact mem_box_of_NZ_le h.hH hs hN.le
    have hslab : (boxZ n (m + 1)).filter (fun y => ∑ k, y k = 0 ∧
        NZ (G.deleteEdges {s(i, j)}) i y < ((m + 1 : ℕ) : ℤ) ∧
          ((m + 1 : ℕ) : ℤ) < NZ (G.deleteEdges {s(i, j)}) i (y + vZ i j)) =
        h.altF.biUnion (fun hh => ((Finset.range hh).filter (fun r => r ≤ m)).biUnion
          (fun r => piece hh r)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, hpiece]
      constructor
      · rintro ⟨hb, hs, h1, h2⟩
        push_cast at h1 h2
        have hN0 := NZ_nonneg h.hH (r := i) hs
        obtain ⟨σ, hσ, hHO⟩ := h.HO_exists h.Dplus hs (fun g _ _ hgd => by rw [hgd]; omega)
        have hsl := h.HO_slope h.Dplus hσ hHO
        refine ⟨(h.fσ σ i - h.fσ σ j - 1).toNat, h.mem_altF.2 ⟨σ, hσ, ?_⟩,
          (m - NZ (G.deleteEdges {s(i, j)}) i y).toNat, ⟨?_, ?_⟩, hb, ⟨hs, ?_⟩, ?_⟩
        · omega
        · omega
        · omega
        · omega
        · omega
      · rintro ⟨hh, hhF, r, ⟨hr, hrm⟩, hb, ⟨hs, hη⟩, hN⟩
        refine ⟨hb, hs, ?_, ?_⟩
        · push_cast [hrm] at hN ⊢
          omega
        · push_cast [hrm] at hN ⊢
          omega
    have hdisj1 : ∀ hh ∈ h.altF, Set.PairwiseDisjoint
        (((Finset.range hh).filter (fun r => r ≤ m)) : Set ℕ) (fun r => piece hh r) := by
      intro hh _ r hr r' hr' hne
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hr hr'
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy hy'
      simp only [hpiece, Finset.mem_filter] at hy hy'
      have e := hy.2.2.symm.trans hy'.2.2
      have : m - r = m - r' := by exact_mod_cast e
      omega
    have hdisj2 : Set.PairwiseDisjoint (h.altF : Set ℕ) (fun hh => ((Finset.range hh).filter
        (fun r => r ≤ m)).biUnion (fun r => piece hh r)) := by
      intro hh _ hh' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy hy'
      simp only [Finset.mem_biUnion, hpiece, Finset.mem_filter] at hy hy'
      obtain ⟨r, -, -, ⟨-, h1⟩, -⟩ := hy
      obtain ⟨r', -, -, ⟨-, h2⟩, -⟩ := hy'
      have : (hh : ℤ) = hh' := by linarith
      exact hne (by exact_mod_cast this)
    unfold slab
    rw [hslab, Finset.card_biUnion hdisj2]
    push_cast
    refine Finset.sum_congr rfl fun hh hhF => ?_
    rw [Finset.card_biUnion (hdisj1 hh hhF)]
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hrm
    · rw [hpiece_eq hh r hrm]
    · rfl

/-! ### Palindromía de `A_c · [h]` -/

lemma coeff_Ac (h : Hyp G i j Γ) (c : ℤ) (k : ℕ) :
    (h.Ac c).coeff k = ((h.FF.filter (fun σ => h.fσ σ i - h.fσ σ j = c)).filter
      (fun σ => h.rr σ = k)).card := by
  rw [Hyp.Ac, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

lemma coeff_Ac' (h : Hyp G i j Γ) (c : ℤ) (k : ℕ) :
    (h.Ac' c).coeff k = ((h.FF.filter (fun σ => h.fσ σ i - h.fσ σ j = c)).filter
      (fun σ => n - 1 - h.rr σ = k)).card := by
  rw [Hyp.Ac', Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

lemma Hyp.rr_le (h : Hyp G i j Γ) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets) :
    h.rr σ ≤ n - 1 := by
  rw [Hyp.rr, ← h.card hσ]
  exact Finset.card_filter_le _ _

/-- Simetría de los coeficientes de `A_c`. -/
theorem Hyp.Ac_symm (h : Hyp G i j Γ) {c : ℕ} (hc : 2 ≤ c) (t : ℕ) :
    (h.Ac c).coeff t = if t + c ≤ n - 1 then (h.Ac c).coeff (n - 1 - c - t) else 0 := by
  have hpal := h.Ac_palin hc
  have h1 : (h.Ac c).coeff t = (h.Ac' c).coeff (t + c) := by
    rw [← hpal, Polynomial.coeff_X_pow_mul]
  rw [h1, coeff_Ac']
  set S := h.FF.filter (fun σ => h.fσ σ i - h.fσ σ j = (c : ℤ)) with hS
  have hrr : ∀ σ ∈ S, h.rr σ ≤ n - 1 := fun σ hσ =>
    h.rr_le (h.mem_FF.1 (Finset.mem_filter.1 hσ).1)
  split_ifs with htc
  · rw [coeff_Ac]
    congr 2
    apply Finset.filter_congr
    intro σ hσ
    have := hrr σ hσ
    omega
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro σ hσ'
    rw [Finset.mem_filter] at hσ'
    have := hrr σ hσ'.1
    omega

lemma coeff_nonneg_mul {p q : Polynomial ℤ} (hp : ∀ k, 0 ≤ p.coeff k)
    (hq : ∀ k, 0 ≤ q.coeff k) (k : ℕ) : 0 ≤ (p * q).coeff k := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

lemma coeff_geom (hh k : ℕ) :
    (∑ r ∈ Finset.range hh, (Polynomial.X : Polynomial ℤ) ^ r).coeff k =
      if k < hh then 1 else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma reflect_geom (hh : ℕ) :
    Polynomial.reflect (hh - 1) (∑ r ∈ Finset.range hh, (Polynomial.X : Polynomial ℤ) ^ r) =
      ∑ r ∈ Finset.range hh, (Polynomial.X : Polynomial ℤ) ^ r := by
  ext t
  rw [Polynomial.coeff_reflect, coeff_geom, coeff_geom]
  by_cases ht : t ≤ hh - 1
  · rw [Polynomial.revAt_le ht]
    split_ifs <;> omega
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

lemma natDegree_geom (hh : ℕ) :
    (∑ r ∈ Finset.range hh, (Polynomial.X : Polynomial ℤ) ^ r).natDegree ≤ hh - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro t ht
  rw [coeff_geom]
  split_ifs <;> omega

/-- **Palindromía** de `q_h = A_{h+1} · [h]`. -/
theorem Hyp.q_palin (h : Hyp G i j Γ) {hh : ℕ} (hhF : hh ∈ h.altF) (k : ℕ) :
    (h.Ac ((hh : ℤ) + 1) * ∑ r ∈ Finset.range hh, Polynomial.X ^ r).coeff k =
      if k ≤ n - 3 then
        (h.Ac ((hh : ℤ) + 1) * ∑ r ∈ Finset.range hh, Polynomial.X ^ r).coeff (n - 3 - k)
      else 0 := by
  have hh1 := h.one_le_of_altF hhF
  set c := hh + 1 with hc
  have hc2 : 2 ≤ c := by omega
  have hcast : ((hh : ℤ) + 1) = ((c : ℕ) : ℤ) := by simp [hc]
  rw [hcast]
  set A := h.Ac (c : ℤ) with hA
  set B := ∑ r ∈ Finset.range hh, (Polynomial.X : Polynomial ℤ) ^ r with hB
  have hsym := h.Ac_symm hc2
  -- `c ≤ n - 1`
  obtain ⟨σ, hσ, hφ⟩ := h.mem_altF.1 hhF
  have hcn : c ≤ n - 1 := by
    have hpos : 0 < A.coeff (h.rr σ) := by
      rw [hA, coeff_Ac]
      have : σ ∈ (h.FF.filter (fun σ => h.fσ σ i - h.fσ σ j = (c : ℤ))).filter
          (fun σ' => h.rr σ' = h.rr σ) := by
        simp only [Finset.mem_filter, h.mem_FF]
        exact ⟨⟨hσ, by rw [hφ]; simp [hc]⟩, trivial⟩
      exact_mod_cast Finset.card_pos.2 ⟨σ, this⟩
    have := hsym (h.rr σ)
    split_ifs at this with h1
    · omega
    · rw [← hA] at this; omega
  set N := n - 1 - c with hN
  have hAdeg : A.natDegree ≤ N := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro t ht
    rw [hA, hsym t, ite_eq_right (by omega)]
  have hArefl : Polynomial.reflect N A = A := by
    ext t
    rw [Polynomial.coeff_reflect]
    by_cases ht : t ≤ N
    · rw [Polynomial.revAt_le ht]
      have h1 := hsym t
      rw [ite_eq_left (by omega)] at h1
      rw [← hA] at h1
      rw [h1]
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
  have hBdeg := natDegree_geom hh
  have hBrefl := reflect_geom hh
  have hNN : N + (hh - 1) = n - 3 := by omega
  have hrefl : Polynomial.reflect (n - 3) (A * B) = A * B := by
    rw [← hNN, Polynomial.reflect_mul A B hAdeg hBdeg, hArefl, hBrefl]
  have hdeg : (A * B).natDegree ≤ n - 3 := by
    calc (A * B).natDegree ≤ A.natDegree + B.natDegree := Polynomial.natDegree_mul_le
      _ ≤ N + (hh - 1) := add_le_add hAdeg hBdeg
      _ = n - 3 := hNN
  split_ifs with hk
  · conv_lhs => rw [← hrefl]
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le hk]
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem Hyp.q_nonneg (h : Hyp G i j Γ) (hh : ℕ) (k : ℕ) :
    0 ≤ (h.Ac ((hh : ℤ) + 1) * ∑ r ∈ Finset.range hh, Polynomial.X ^ r).coeff k := by
  apply coeff_nonneg_mul
  · intro t; rw [coeff_Ac]; positivity
  · intro t; rw [coeff_geom]; split_ifs <;> norm_num

end Final

/-! ### Teorema principal -/

theorem demostracion_aux {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 3 ≤ n) (hGc : G.Connected)
    (h2 : ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected) (i j : Fin n) (hij : G.Adj i j)
    (Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ))
    (hΓ : EsTriangulacionUnimodular Γ
      (unionVisibles (politopoSimetrico (G.deleteEdges {s(i, j)})) (vecArista i j))) :
    let alturas : Set ℕ := {h | ∃ σ ∈ Γ.facets, EsAltura i j σ h}
    let hΓ : (ℕ → Prop) → Polynomial ℤ := fun c =>
      hPolinomio (n - 1) {τ | ∃ σ ∈ Γ.facets, (∃ h, c h ∧ EsAltura i j σ h) ∧ τ ⊆ σ}
    let q : ℕ → Polynomial ℤ := fun h =>
      (hΓ (fun h' => h ≤ h') - hΓ (fun h' => h < h')) *
        ∑ r ∈ Finset.range h, Polynomial.X ^ r
    (hEstrella G - hEstrella (G.deleteEdges {s(i, j)}) =
        ((2 * Polynomial.X * ∑ᶠ h ∈ alturas, q h : Polynomial ℤ) : PowerSeries ℤ)) ∧
    ∀ h ∈ alturas, (∀ k, 0 ≤ (q h).coeff k) ∧
      ∀ k, (q h).coeff k = if k ≤ n - 3 then (q h).coeff (n - 3 - k) else 0 := by
  have hH := connected_deleteEdges hn hGc h2 hij
  have h : Hyp G i j Γ := ⟨hn, hGc, hH, hij, hΓ⟩
  intro alturas hΓf q
  have halt : alturas = (h.altF : Set ℕ) := by
    ext hh
    simp only [alturas, Set.mem_ofPred_eq, Finset.mem_coe, h.mem_altF]
    constructor
    · rintro ⟨σ, hσ, hes⟩
      exact ⟨σ, hσ, by have := (h.esAltura_iff hσ hh).1 hes; omega⟩
    · rintro ⟨σ, hσ, hφ⟩
      exact ⟨σ, hσ, (h.esAltura_iff hσ hh).2 (by omega)⟩
  have hq : ∀ hh ∈ h.altF,
      q hh = h.Ac ((hh : ℤ) + 1) * ∑ r ∈ Finset.range hh, Polynomial.X ^ r := by
    intro hh hhF
    show (hPolinomio (n - 1) {τ | ∃ σ ∈ Γ.facets, (∃ h', hh ≤ h' ∧ EsAltura i j σ h') ∧ τ ⊆ σ} -
      hPolinomio (n - 1) {τ | ∃ σ ∈ Γ.facets, (∃ h', hh < h' ∧ EsAltura i j σ h') ∧ τ ⊆ σ}) *
      ∑ r ∈ Finset.range hh, Polynomial.X ^ r = _
    rw [h.hΓ_diff hh (h.one_le_of_altF hhF)]
  refine ⟨?_, ?_⟩
  · rw [halt, finsum_mem_coe_finset, Finset.sum_congr rfl hq]
    obtain ⟨a₀, b₀, hab₀⟩ := h.exists_edge
    rw [hEstrella_eq hGc i hij, hEstrella_eq hH i hab₀, ← mul_sub]
    have hdiff : PowerSeries.mk (fun m => (cntEq G i m : ℤ)) -
        PowerSeries.mk (fun m => (cntEq (G.deleteEdges {s(i, j)}) i m : ℤ)) =
        2 * PowerSeries.mk (fun m => (slab (G.deleteEdges {s(i, j)}) i (vZ i j) m : ℤ)) := by
      ext m
      rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        global_identity i hGc hH hij hab₀ m]
      rw [show (2 : PowerSeries ℤ) = 1 + 1 by norm_num, add_mul, one_mul, map_add,
        PowerSeries.coeff_mk]
      ring
    rw [hdiff, h.slab_gf]
    have hterm : ∀ hh ∈ h.altF,
        ((h.Ac ((hh : ℤ) + 1) * ∑ r ∈ Finset.range hh, Polynomial.X ^ r : Polynomial ℤ) :
          PowerSeries ℤ) =
        (1 - PowerSeries.X) ^ (n - 1) * (GF (G.deleteEdges {s(i, j)}) i (fun y => ∑ k, y k = 0 ∧
          NZ (G.deleteEdges {s(i, j)}) i (y + vZ i j) - NZ (G.deleteEdges {s(i, j)}) i y =
            (hh : ℤ) + 1) * ∑ r ∈ Finset.range hh, PowerSeries.X ^ r) := by
      intro hh hhF
      have hh1 := h.one_le_of_altF hhF
      rw [Polynomial.coe_mul, ← h.GF_eta (c := (hh : ℤ) + 1) (by omega), coe_sum_X_pow,
        mul_assoc]
    have h2 : ((2 : Polynomial ℤ) : PowerSeries ℤ) = 2 :=
      map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) 2
    rw [Polynomial.coe_mul, Polynomial.coe_mul, h2, Polynomial.coe_X,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  · intro hh hhalt
    rw [halt] at hhalt
    rw [hq hh hhalt]
    exact ⟨fun k => h.q_nonneg hh k, fun k => h.q_palin hhalt k⟩

end

/-- **Teorema principal.** -/
theorem demostracion : Conjetura := by
  intro n G hn hGc h2 i j hij Γ hΓ
  exact demostracion_aux G hn hGc h2 i j hij Γ hΓ

end Conjeturas.Arxiv25121657205
