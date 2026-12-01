import Conjeturas.Arxiv26060221002.Enunciado

namespace Conjeturas.Arxiv26060221002

open Finset

/-- The counterexample: the `4`-graph on `Fin 7` whose edges are all `4`-sets except the
complements of the seven lines of the Fano plane
`{012, 034, 056, 135, 146, 236, 245}`. -/
def Hfano : Finset (Finset (Fin 7)) :=
  {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 3, 4}, {0, 1, 3, 5},
   {0, 1, 4, 6}, {0, 1, 5, 6}, {0, 2, 3, 4}, {0, 2, 3, 6}, {0, 2, 4, 5}, {0, 2, 5, 6},
   {0, 3, 4, 5}, {0, 3, 4, 6}, {0, 3, 5, 6}, {0, 4, 5, 6}, {1, 2, 3, 5}, {1, 2, 3, 6},
   {1, 2, 4, 5}, {1, 2, 4, 6}, {1, 3, 4, 5}, {1, 3, 4, 6}, {1, 3, 5, 6}, {1, 4, 5, 6},
   {2, 3, 4, 5}, {2, 3, 4, 6}, {2, 3, 5, 6}, {2, 4, 5, 6}}

lemma Hfano_rgrafo : EsRGrafo 7 4 Hfano := by
  unfold EsRGrafo Hfano
  decide +kernel

lemma Hfano_card : Hfano.card = 28 := by
  unfold Hfano
  decide +kernel

/-- A decidable reformulation of `EsClique`. -/
lemma esClique_iff {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    EsClique r H S ↔ ∀ T ∈ S.powersetCard r, T ∈ H := by
  simp only [EsClique, mem_powersetCard, and_imp]

lemma Hfano_sinClique : SinCliqueDeTam 4 4 Hfano := by
  have key : ∀ S ∈ (univ : Finset (Fin 7)).powersetCard 5,
      ¬ ∀ T ∈ S.powersetCard 4, T ∈ Hfano := by
    unfold Hfano
    decide +kernel
  intro S hS
  rw [esClique_iff]
  exact key S (mem_powersetCard.2 ⟨subset_univ _, hS⟩)

/-- The sets of size `≤ 3` (which are cliques vacuously). -/
def pequenos : Finset (Finset (Fin 7)) :=
  (univ : Finset (Fin 7)).powerset.filter (fun S => S.card ≤ 3)

lemma pequenos_card : pequenos.card = 64 := by
  unfold pequenos
  decide

lemma numCliques_ge : 92 ≤ numCliques 4 Hfano := by
  classical
  have hdisj : Disjoint pequenos Hfano := by
    rw [Finset.disjoint_left]
    intro S hA hH
    have h4 := Hfano_rgrafo S hH
    simp only [pequenos, mem_filter] at hA
    omega
  have hsub : pequenos ∪ Hfano ⊆
      (univ : Finset (Fin 7)).powerset.filter (fun S => EsClique 4 Hfano S) := by
    intro S hS
    rw [mem_filter]
    refine ⟨mem_powerset.2 (subset_univ _), ?_⟩
    intro T hT hTc
    rcases mem_union.1 hS with hA | hH
    · simp only [pequenos, mem_filter] at hA
      have := card_le_card hT
      omega
    · have hS4 := Hfano_rgrafo S hH
      have : T = S := eq_of_subset_of_card_le hT (by omega)
      rw [this]
      exact hH
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, pequenos_card, Hfano_card] at hcard
  unfold numCliques
  convert hcard

lemma Vol_valor : Vol ((((4 : ℕ) : ℝ) - 1) * ((7 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) (4 - 1) = 3775 / 128 := by
  simp [Vol, Finset.sum_range_succ, descPochhammer_succ_right, Nat.factorial]
  norm_num

lemma Cota_lt : Cota 7 4 4 < 92 := by
  unfold Cota
  rw [Vol_valor]
  have hexp : ((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) - 1) = 4 / 3 := by norm_num
  rw [hexp]
  set c : ℝ := ((3775 : ℝ) / 128) ^ ((4 : ℝ) / 3) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc3 : c ^ (3 : ℕ) = ((3775 : ℝ) / 128) ^ (4 : ℕ) := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← not_le]
  intro hle
  have := pow_le_pow_left₀ (by norm_num) hle 3
  rw [hc3] at this
  norm_num at this

theorem refutacion : ¬ Conjetura := by
  intro h
  have h1 := (h 4 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 Hfano
    Hfano_rgrafo Hfano_sinClique
  have h2 : (92 : ℝ) ≤ (numCliques 4 Hfano : ℝ) := by exact_mod_cast numCliques_ge
  linarith [Cota_lt]

end Conjeturas.Arxiv26060221002
