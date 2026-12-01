import Conjeturas.Arxiv26060221002.Enunciado
import Conjeturas.Arxiv26060221002.EnunciadoB

namespace Conjeturas.Arxiv26060221002

open Finset

lemma vol_eq (x : ℝ) (t : ℕ) : Vol x t = B.Vol x t := by
  unfold Vol B.Vol B.binomR
  simp [descPochhammer_eval_eq_prod_range]

lemma numCliques_eq {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) :
    numCliques r H = B.numCliques r H := rfl

lemma constr_eq {n m : ℕ} (r : ℕ) (f : Fin n → Fin m) :
    Construccion r f = B.partiteGraph r f := by
  unfold Construccion B.partiteGraph
  ext e
  simp only [mem_filter]

lemma rgrafo_constr {n m : ℕ} (r : ℕ) (f : Fin n → Fin m) :
    EsRGrafo n r (Construccion r f) := by
  intro e he
  unfold Construccion at he
  exact (mem_filter.1 he).2.1

lemma esClique_constr {n m r : ℕ} (hr : 1 ≤ r) (f : Fin n → Fin m) (S : Finset (Fin n)) :
    EsClique r (Construccion r f) S ↔ ∀ i, (S.filter (fun v => f v = i)).card ≤ r - 1 := by
  unfold EsClique Construccion
  constructor
  · intro h i
    by_contra hc
    push Not at hc
    obtain ⟨T, hT, hTc⟩ :=
      Finset.exists_subset_card_eq (show r ≤ (S.filter (fun v => f v = i)).card by omega)
    have hmem := h T (hT.trans (filter_subset _ _)) hTc
    have h2 := (mem_filter.1 hmem).2.2 i
    have h3 : T.filter (fun v => f v = i) = T :=
      filter_true_of_mem (fun v hv => (mem_filter.1 (hT hv)).2)
    rw [h3, hTc] at h2
    omega
  · intro h T hT hTc
    refine mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hTc, fun i => ?_⟩
    exact le_trans (card_le_card (filter_subset_filter _ hT)) (h i)

lemma free_constr {n m r ℓ : ℕ} (hr : 1 ≤ r) (hℓ : ℓ = m * (r - 1)) (f : Fin n → Fin m) :
    SinCliqueDeTam r ℓ (Construccion r f) := by
  intro S hS hcl
  rw [esClique_constr hr] at hcl
  have h1 : S.card = ∑ i : Fin m, (S.filter (fun v => f v = i)).card :=
    card_eq_sum_card_fiberwise (fun v _ => mem_coe.2 (mem_univ _))
  have h2 : ∑ i : Fin m, (S.filter (fun v => f v = i)).card ≤ ∑ _i : Fin m, (r - 1) :=
    sum_le_sum (fun i _ => hcl i)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

lemma card_small_subsets {n : ℕ} (A : Finset (Fin n)) (r : ℕ) (hr : 1 ≤ r) :
    (A.powerset.filter (fun T => T.card ≤ r - 1)).card = ∑ j ∈ range r, A.card.choose j := by
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range r)]
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [filter_filter, ← card_powersetCard]
    congr 1
    ext T
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · rintro ⟨h1, _, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, by omega, h3⟩
  · intro T hT
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset] at hT
    simp only [coe_range, Set.mem_Iio]
    omega

lemma numCliques_constr {n m r s : ℕ} (hr : 1 ≤ r) (f : Fin n → Fin m)
    (hf : ∀ i, (univ.filter (fun v => f v = i)).card = s) :
    numCliques r (Construccion r f) = (∑ j ∈ range r, s.choose j) ^ m := by
  classical
  have hk : numCliques r (Construccion r f) =
      ((univ : Finset (Fin n)).powerset.filter
        (fun S => ∀ i, (S.filter (fun v => f v = i)).card ≤ r - 1)).card := by
    unfold numCliques
    congr 1
    ext S
    simp only [mem_filter, esClique_constr hr]
  rw [hk]
  let t : Fin m → Finset (Finset (Fin n)) := fun i =>
    ((univ.filter (fun v => f v = i)).powerset.filter (fun T => T.card ≤ r - 1))
  have hcard : (Fintype.piFinset t).card = (∑ j ∈ range r, s.choose j) ^ m := by
    rw [Fintype.card_piFinset]
    simp only [t, card_small_subsets _ _ hr, hf, prod_const, card_univ, Fintype.card_fin]
  rw [← hcard]
  apply card_nbij' (fun S i => S.filter (fun v => f v = i)) (fun g => univ.biUnion g)
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset] at hS
    simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, mem_coe, t, mem_filter,
      mem_powerset, forall_const]
    intro i
    exact ⟨filter_subset_filter _ (subset_univ _), hS.2 i⟩
  · intro g hg
    simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, mem_coe, t, mem_filter,
      mem_powerset, forall_const] at hg
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset, subset_univ, true_and]
    intro i
    have : (univ.biUnion g).filter (fun v => f v = i) = g i := by
      ext v
      simp only [mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, hj⟩, hv⟩
        have hfj := (mem_filter.1 ((hg j).1 hj)).2
        have hji : j = i := hfj.symm.trans hv
        subst hji
        exact hj
      · intro hv
        exact ⟨⟨i, hv⟩, (mem_filter.1 ((hg i).1 hv)).2⟩
    rw [this]
    exact (hg i).2
  · intro S _
    ext v
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨_, hv, _⟩
      exact hv
    · intro hv
      exact ⟨f v, hv, rfl⟩
  · intro g hg
    simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, mem_coe, t, mem_filter,
      mem_powerset, forall_const] at hg
    funext i
    ext v
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, hv⟩
      have hfj := (mem_filter.1 ((hg j).1 hj)).2
      have hji : j = i := hfj.symm.trans hv
      subst hji
      exact hj
    · intro hv
      exact ⟨⟨i, hv⟩, (mem_filter.1 ((hg i).1 hv)).2⟩

lemma exists_balanced {n m s : ℕ} (h : m * s = n) :
    ∃ f : Fin n → Fin m, ∀ i, (univ.filter (fun v => f v = i)).card = s := by
  subst h
  refine ⟨fun v => (finProdFinEquiv.symm v).1, fun i => ?_⟩
  refine Eq.trans (card_nbij' (t := (univ : Finset (Fin s)))
    (fun v : Fin (m * s) => (finProdFinEquiv.symm v).2)
    (fun j : Fin s => (finProdFinEquiv (i, j) : Fin (m * s))) ?_ ?_ ?_ ?_) (card_fin s)
  · intro _ _
    exact mem_coe.2 (mem_univ _)
  · intro j _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
    subst hv
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  · intro j _
    simp only [Equiv.symm_apply_apply]

lemma cota_eq {n r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) (h1 : (r - 1) ∣ ℓ) (h2 : ℓ ∣ (r - 1) * n) :
    Cota n r ℓ = (((∑ j ∈ range r, ((r - 1) * n / ℓ).choose j) ^ (ℓ / (r - 1)) : ℕ) : ℝ) := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨s, hs⟩ := h2
  have hr1 : 0 < r - 1 := by omega
  have hmv : ℓ / (r - 1) = m := by rw [hm]; exact Nat.mul_div_cancel_left m hr1
  have hsv : (r - 1) * n / ℓ = s := by rw [hs]; exact Nat.mul_div_cancel_left s (by omega)
  rw [hmv, hsv]
  have hrR : ((r : ℝ) - 1) = ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; simp
  have hℓR : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
  have hr1R : ((r - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show r - 1 ≠ 0 by omega)
  have hx : ((r : ℝ) - 1) * n / ℓ = s := by
    rw [hrR, ← Nat.cast_mul, hs]; push_cast; field_simp
  have he : (ℓ : ℝ) / ((r : ℝ) - 1) = m := by
    rw [hrR, hm]; push_cast; field_simp
  unfold Cota
  rw [hx, he, Real.rpow_natCast]
  push_cast
  congr 1
  unfold Vol
  rw [show r - 1 + 1 = r by omega]
  apply sum_congr rfl
  intro j _
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp

theorem equivalencia : Conjetura ↔ B.Conjetura := by
  constructor
  · intro hA r ℓ n hr hℓ hn hln H hH hfree
    obtain ⟨hA1, hA2⟩ := hA r ℓ n hr hℓ hn hln
    have hb : (numCliques r H : ℝ) ≤ Cota n r ℓ := hA1 H hH hfree
    rw [← vol_eq, ← numCliques_eq]
    refine ⟨hb, fun h1 h2 => ?_⟩
    change (numCliques r H : ℝ) = Cota n r ℓ ↔ _
    constructor
    · intro heq
      have hmax : ∀ H' : Finset (Finset (Fin n)), EsRGrafo n r H' → SinCliqueDeTam r ℓ H' →
          numCliques r H' ≤ numCliques r H := by
        intro H' hH' hfree'
        have := hA1 H' hH' hfree'
        rw [← heq] at this
        exact_mod_cast this
      obtain ⟨f, hf, rfl⟩ := (hA2 h1 h2 H hH).1 ⟨hfree, hmax⟩
      exact ⟨f, hf, constr_eq r f⟩
    · rintro ⟨f, hf, rfl⟩
      rw [← constr_eq, numCliques_constr (by omega) f hf, cota_eq hr hℓ h1 h2]
  · intro hB r ℓ n hr hℓ hn hln
    refine ⟨fun H hH hfree => ?_, fun h1 h2 H hH => ?_⟩
    · have := (hB r ℓ n hr hℓ hn hln H hH hfree).1
      rw [← vol_eq, ← numCliques_eq] at this
      exact this
    · have hℓm : ℓ = ℓ / (r - 1) * (r - 1) := (Nat.div_mul_cancel h1).symm
      have hbound : ∀ f : Fin n → Fin (ℓ / (r - 1)),
          (∀ i, (univ.filter (fun v => f v = i)).card = (r - 1) * n / ℓ) →
          (numCliques r (Construccion r f) : ℝ) = Cota n r ℓ := by
        intro f hf
        rw [numCliques_constr (by omega) f hf, cota_eq hr hℓ h1 h2]
      constructor
      · rintro ⟨hfree, hmax⟩
        have hms : ℓ / (r - 1) * ((r - 1) * n / ℓ) = n := by
          obtain ⟨m, hm⟩ := h1
          obtain ⟨s, hs⟩ := h2
          have hr1 : 0 < r - 1 := by omega
          have hmv : ℓ / (r - 1) = m := by rw [hm]; exact Nat.mul_div_cancel_left m hr1
          have hsv : (r - 1) * n / ℓ = s := by rw [hs]; exact Nat.mul_div_cancel_left s (by omega)
          rw [hmv, hsv]
          apply Nat.eq_of_mul_eq_mul_left hr1
          rw [hs, hm, Nat.mul_assoc]
        obtain ⟨f0, hf0⟩ := exists_balanced hms
        have hle := hmax _ (rgrafo_constr r f0) (free_constr (by omega) hℓm f0)
        have hB' := hB r ℓ n hr hℓ hn hln H hH hfree
        rw [← vol_eq, ← numCliques_eq] at hB'
        have heq : (numCliques r H : ℝ) = Cota n r ℓ := by
          apply le_antisymm hB'.1
          change Cota n r ℓ ≤ _
          rw [← hbound f0 hf0]
          exact_mod_cast hle
        obtain ⟨f, hf, hHf⟩ := (hB'.2 h1 h2).1 heq
        exact ⟨f, hf, hHf.trans (constr_eq r f).symm⟩
      · rintro ⟨f, hf, rfl⟩
        refine ⟨free_constr (by omega) hℓm f, fun H' hH' hfree' => ?_⟩
        have := (hB r ℓ n hr hℓ hn hln H' hH' hfree').1
        rw [← vol_eq, ← numCliques_eq] at this
        change (numCliques r H' : ℝ) ≤ Cota n r ℓ at this
        rw [← hbound f hf] at this
        exact_mod_cast this

end Conjeturas.Arxiv26060221002
