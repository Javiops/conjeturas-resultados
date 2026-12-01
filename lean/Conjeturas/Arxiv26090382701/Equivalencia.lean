import Conjeturas.Arxiv26090382701.Enunciado
import Conjeturas.Arxiv26090382701.EnunciadoB

namespace Conjeturas.Arxiv26090382701

open MvPolynomial

/-! ### The two defining ideals coincide -/

section Ideal

variable {α : Type} {k : Type} [Field k] (M : Matroid α)

lemma aGMA_monomial (s : α →₀ ℕ) (c : k) :
    B.aGMA k M (monomial s c) = c • B.imagenMonomio k M s := by
  have : monomial s c = c • (basisMonomials α k) s := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, B.aGMA, Module.Basis.constr_basis]

open scoped Classical in
lemma aGMA_apply (p : MvPolynomial α k) (F : Set α) :
    B.aGMA k M p F = ∑ s ∈ p.support with
      ((∀ e, s e ≤ 1) ∧ M.Indep (↑s.support : Set α) ∧ M.closure (↑s.support : Set α) = F),
      p.coeff s := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [aGMA_monomial, Finsupp.smul_apply, B.imagenMonomio]
  by_cases h1 : (∀ e, s e ≤ 1) ∧ M.Indep (↑s.support : Set α)
  · rw [if_pos h1]
    by_cases h2 : M.closure (↑s.support : Set α) = F
    · rw [if_pos ⟨h1.1, h1.2, h2⟩, h2]; simp
    · rw [if_neg (fun h => h2 h.2.2), Finsupp.single_apply, if_neg h2, smul_zero]
  · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]; simp

/-- Multiplication by `x_e` on the graded Möbius algebra side. -/
noncomputable def psi (e : α) : (Set α →₀ k) →ₗ[k] (Set α →₀ k) :=
  open scoped Classical in
  Finsupp.linearCombination k (fun G : Set α =>
    if e ∈ G then (0 : Set α →₀ k) else Finsupp.single (M.closure (insert e G)) 1)

lemma supp_add_single (s : α →₀ ℕ) (e : α) :
    ((s + Finsupp.single e 1).support : Set α) = insert e (s.support : Set α) := by
  classical
  ext x
  by_cases hx : x = e
  · subst hx; simp
  · simp [Finsupp.single_apply, Ne.symm hx, hx]

lemma imagen_add_single (hE : M.E = Set.univ) (e : α) (s : α →₀ ℕ) :
    B.imagenMonomio k M (s + Finsupp.single e 1) = psi M e (B.imagenMonomio k M s) := by
  classical
  unfold B.imagenMonomio
  by_cases hs : (∀ x, s x ≤ 1) ∧ M.Indep (s.support : Set α)
  · rw [if_pos hs]
    simp only [psi, Finsupp.linearCombination_single, one_smul]
    by_cases he : e ∈ M.closure (s.support : Set α)
    · rw [if_pos he, if_neg]
      rintro ⟨h1, h2⟩
      by_cases hes : e ∈ s.support
      · have := h1 e
        rw [Finsupp.mem_support_iff] at hes
        simp at this
        omega
      · rw [supp_add_single, hs.2.insert_indep_iff_of_notMem hes] at h2
        exact h2.2 he
    · rw [if_neg he]
      have hes : e ∉ s.support := fun h => he (M.subset_closure _ (by simp [hE]) h)
      rw [if_pos, supp_add_single, Matroid.closure_insert_closure_eq_closure_insert]
      refine ⟨fun x => ?_, ?_⟩
      · by_cases hx : x = e
        · subst hx
          rw [Finsupp.mem_support_iff, not_not] at hes
          simp [hes]
        · simp [Finsupp.single_apply, Ne.symm hx, hs.1 x]
      · rw [supp_add_single, hs.2.insert_indep_iff_of_notMem hes]
        exact ⟨by simp [hE], he⟩
  · rw [if_neg hs, map_zero, if_neg]
    rintro ⟨h1, h2⟩
    apply hs
    refine ⟨fun x => le_trans (by simp) (h1 x), h2.subset ?_⟩
    rw [supp_add_single]
    exact Set.subset_insert _ _

lemma aGMA_X_mul (hE : M.E = Set.univ) (e : α) (p : MvPolynomial α k) :
    B.aGMA k M (X e * p) = psi M e (B.aGMA k M p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [X, monomial_mul, one_mul, add_comm, aGMA_monomial, aGMA_monomial, map_smul,
      imagen_add_single M hE]
  | add p q hp hq => rw [mul_add, map_add, map_add, map_add, hp, hq]

lemma mem_idealGMA_B_iff (hE : M.E = Set.univ) (p : MvPolynomial α k) :
    p ∈ B.idealGMA k M ↔ B.aGMA k M p = 0 := by
  constructor
  · intro h
    simpa using (h : ∀ q, B.aGMA k M (q * p) = 0) 1
  · intro h
    show ∀ q, B.aGMA k M (q * p) = 0
    intro q
    induction q using MvPolynomial.induction_on generalizing p with
    | C a => rw [← smul_eq_C_mul, map_smul, h, smul_zero]
    | add q r hq hr => rw [add_mul, map_add, hq p h, hr p h, add_zero]
    | mul_X q e hq =>
      rw [mul_assoc]
      exact hq _ (by rw [aGMA_X_mul M hE, h, map_zero])

lemma idealGMA_eq (hE : M.E = Set.univ) :
    idealGMA k M = (B.idealGMA k M : Set (MvPolynomial α k)) := by
  ext p
  rw [SetLike.mem_coe, mem_idealGMA_B_iff M hE, Finsupp.ext_iff]
  simp only [idealGMA, Set.mem_setOf_eq, aGMA_apply, Finsupp.coe_zero, Pi.zero_apply]

end Ideal

/-! ### Syzygies: a finite basis of `I₂` versus all quadrics of `I` -/

section Syz

variable {α : Type} {k : Type} [Field k]

lemma homog_sub_const {p : MvPolynomial α k} (hp : p.totalDegree ≤ 1) :
    (p - C (p.coeff 0)).IsHomogeneous 1 := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_sub, coeff_C] at hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  rw [if_neg (Ne.symm hd0), sub_zero] at hd
  have h1 := le_trans (le_totalDegree (mem_support_iff.mpr hd)) hp
  change Finsupp.degree d ≤ 1 at h1
  have h2 : Finsupp.degree d ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
  have h3 : (Finsupp.weight 1) d = Finsupp.degree d := by
    rw [Finsupp.degree_eq_weight_one]; rfl
  rw [h3]
  omega

lemma syz_homog (m : ℕ) (q : Fin m → MvPolynomial α k) (hq2 : ∀ i, (q i).IsHomogeneous 2)
    (hli : LinearIndependent k q) (b : Fin m → MvPolynomial α k)
    (hb : ∀ i, (b i).totalDegree ≤ 1) (hs : ∑ i, b i * q i = 0) :
    ∀ i, (b i).IsHomogeneous 1 := by
  set c : Fin m → k := fun i => (b i).coeff 0 with hc
  have hl : ∀ i, (b i - C (c i)).IsHomogeneous 1 := fun i => homog_sub_const (hb i)
  have hsplit : ∑ i, b i * q i = ∑ i, c i • q i + ∑ i, (b i - C (c i)) * q i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_C_mul]
    ring
  have hA : ∑ i, c i • q i ∈ homogeneousSubmodule α k 2 :=
    Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (hq2 i))
  have hB : ∑ i, (b i - C (c i)) * q i ∈ homogeneousSubmodule α k 3 :=
    Submodule.sum_mem _ fun i _ => (mem_homogeneousSubmodule _ _).mpr ((hl i).mul (hq2 i))
  have h0 : ∑ i, c i • q i = 0 := by
    have := congrArg (homogeneousComponent 2) (hsplit.symm.trans hs)
    rwa [map_add, homogeneousComponent_of_mem hA, homogeneousComponent_of_mem hB, if_pos rfl,
      if_neg (by norm_num), add_zero, map_zero] at this
  have hc0 := Fintype.linearIndependent_iff.mp hli c h0
  intro i
  have := hl i
  rwa [hc0 i, map_zero, sub_zero] at this

variable [Fintype α] (I : Ideal (MvPolynomial α k))

theorem syz_iff (m : ℕ) (q : Fin m → MvPolynomial α k)
    (hq : ∀ i, q i ∈ I ∧ (q i).IsHomogeneous 2) (hli : LinearIndependent k q)
    (hsp : ∀ p ∈ I, p.IsHomogeneous 2 → p ∈ Submodule.span k (Set.range q)) :
    (∀ a : Fin m → MvPolynomial α k, ∑ i, a i * q i = 0 →
      a ∈ Submodule.span (MvPolynomial α k)
        {b : Fin m → MvPolynomial α k | ∑ i, b i * q i = 0 ∧ ∀ i, (b i).IsHomogeneous 1}) ↔
    B.EsLinealmentePresentada I := by
  classical
  unfold B.EsLinealmentePresentada
  have hcex : ∀ x : B.cuadricas I, ∃ c : Fin m → k, ∑ i, c i • q i = (x : MvPolynomial α k) :=
    fun x => (Submodule.mem_span_range_iff_exists_fun k).mp (hsp x.1 x.2.1 x.2.2)
  choose c hc using hcex
  let qq : Fin m → B.cuadricas I := fun j => ⟨q j, hq j⟩
  have hcq : ∀ j i, c (qq j) i = if i = j then 1 else 0 := by
    intro j
    have h := Fintype.linearIndependent_iff.mp hli
      (fun i => c (qq j) i - if i = j then 1 else 0) (by
        simp only [sub_smul, Finset.sum_sub_distrib, hc, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact sub_self _)
    intro i
    exact sub_eq_zero.mp (h i)
  let ι : (Fin m → MvPolynomial α k) →ₗ[MvPolynomial α k] (B.cuadricas I →₀ MvPolynomial α k) :=
    Fintype.linearCombination (MvPolynomial α k) (fun j => Finsupp.single (qq j) 1)
  let π : (B.cuadricas I →₀ MvPolynomial α k) →ₗ[MvPolynomial α k] (Fin m → MvPolynomial α k) :=
    Finsupp.linearCombination (MvPolynomial α k) (fun x i => C (c x i))
  have hι : ∀ a y, ι a y = ∑ j, a j * (Finsupp.single (qq j) (1 : MvPolynomial α k) y) := by
    intro a y
    simp [ι, Fintype.linearCombination_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_apply]
  have F1 : ∀ a, B.presentacion I (ι a) = ∑ j, a j * q j := by
    intro a
    simp [ι, B.presentacion, Fintype.linearCombination_apply, map_sum, qq]
  have F2 : ∀ z, ∑ i, π z i * q i = B.presentacion I z := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, hf, hg]
    | single x r =>
      simp only [π, B.presentacion, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul]
      conv_rhs => rw [← hc x]
      simp [Finset.mul_sum, smul_eq_C_mul, mul_assoc]
  have F3 : ∀ b ∈ {b : Fin m → MvPolynomial α k | ∑ i, b i * q i = 0 ∧
      ∀ i, (b i).IsHomogeneous 1}, ι b ∈ {z | z ∈ LinearMap.ker (B.presentacion I) ∧
        ∀ q, (z q).totalDegree ≤ 1} := by
    rintro b ⟨hb0, hb1⟩
    refine ⟨by rw [LinearMap.mem_ker, F1, hb0], fun y => ?_⟩
    rw [hι, ← mem_restrictTotalDegree]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · simpa [mem_restrictTotalDegree] using (hb1 j).totalDegree_le
    · simp
  have F5 : ∀ z, z - ι (π z) ∈ Submodule.span (MvPolynomial α k)
      {z | z ∈ LinearMap.ker (B.presentacion I) ∧ ∀ q, (z q).totalDegree ≤ 1} := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      have := add_mem hf hg
      convert this using 1
      simp only [map_add]
      abel
    | single x r =>
      have ht : Finsupp.single x 1 - ι (π (Finsupp.single x 1)) ∈
          {z | z ∈ LinearMap.ker (B.presentacion I) ∧ ∀ q, (z q).totalDegree ≤ 1} := by
        refine ⟨?_, fun y => ?_⟩
        · rw [LinearMap.mem_ker, map_sub, F1]
          simp only [π, B.presentacion, Finsupp.linearCombination_single, one_smul]
          conv_lhs => rw [← hc x]
          simp [smul_eq_C_mul]
        · rw [Finsupp.sub_apply, hι, ← mem_restrictTotalDegree]
          refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
          · rw [Finsupp.single_apply]
            split_ifs <;> simp [mem_restrictTotalDegree]
          · simp only [π, Finsupp.linearCombination_single, one_smul]
            rw [Finsupp.single_apply]
            split_ifs <;> simp [mem_restrictTotalDegree, totalDegree_C]
      have : Finsupp.single x r - ι (π (Finsupp.single x r)) =
          r • (Finsupp.single x 1 - ι (π (Finsupp.single x 1))) := by
        rw [smul_sub, ← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ht)
  have F6 : ∀ z ∈ {z | z ∈ LinearMap.ker (B.presentacion I) ∧ ∀ q, (z q).totalDegree ≤ 1},
      π z ∈ {b : Fin m → MvPolynomial α k | ∑ i, b i * q i = 0 ∧
        ∀ i, (b i).IsHomogeneous 1} := by
    rintro z ⟨hz0, hz1⟩
    have hsyz : ∑ i, π z i * q i = 0 := by rw [F2]; exact LinearMap.mem_ker.mp hz0
    have hdeg : ∀ i, (π z i).totalDegree ≤ 1 := by
      intro i
      rw [← mem_restrictTotalDegree]
      simp only [π, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Submodule.sum_mem _ fun x _ => ?_
      rw [mul_comm, C_mul']
      exact Submodule.smul_mem _ _ ((mem_restrictTotalDegree _ _ _).mpr (hz1 x))
    exact ⟨hsyz, syz_homog m q (fun i => (hq i).2) hli _ hdeg hsyz⟩
  have F7 : ∀ a, π (ι a) = a := by
    intro a
    funext i
    simp [π, ι, Fintype.linearCombination_apply, map_sum, Finsupp.linearCombination_single,
      hcq, Finset.sum_apply]
  constructor
  · intro hA
    apply le_antisymm
    · intro z hz
      have hπ := hA (π z) (by rw [F2]; exact hz)
      have h1 : ι (π z) ∈ Submodule.span (MvPolynomial α k)
          {z | z ∈ LinearMap.ker (B.presentacion I) ∧ ∀ q, (z q).totalDegree ≤ 1} := by
        have := Submodule.mem_map_of_mem (f := ι) hπ
        rw [Submodule.map_span] at this
        exact Submodule.span_mono (by rintro _ ⟨b, hb, rfl⟩; exact F3 b hb) this
      have := add_mem h1 (F5 z)
      rwa [add_sub_cancel] at this
    · exact Submodule.span_le.mpr fun z hz => hz.1
  · intro hB a ha
    have h1 : ι a ∈ Submodule.span (MvPolynomial α k)
        {z | z ∈ LinearMap.ker (B.presentacion I) ∧ ∀ q, (z q).totalDegree ≤ 1} := by
      rw [← hB, LinearMap.mem_ker, F1]
      exact ha
    have := Submodule.mem_map_of_mem (f := π) h1
    rw [Submodule.map_span, F7] at this
    exact Submodule.span_mono (by rintro _ ⟨z, hz, rfl⟩; exact F6 z hz) this

end Syz

/-! ### Assembling the equivalence -/

section Main

variable {α : Type} [Fintype α] {k : Type} [Field k]

lemma cuad_iff (M : Matroid α) (hE : M.E = Set.univ) :
    EsCuadratica k M ↔ B.EsCuadratica (B.idealGMA k M) := by
  unfold EsCuadratica B.EsCuadratica B.cuadricas
  rw [idealGMA_eq M hE]
  constructor
  · intro h
    exact (SetLike.coe_injective h).symm
  · intro h
    exact congrArg SetLike.coe h.symm

lemma linpres_iff (M : Matroid α) (hE : M.E = Set.univ) (hQ : EsCuadratica k M) :
    EsLinealmentePresentada k M ↔ B.EsLinealmentePresentada (B.idealGMA k M) := by
  unfold EsLinealmentePresentada
  rw [idealGMA_eq M hE]
  constructor
  · rintro ⟨-, m, q, hq, hli, hsp, hsyz⟩
    exact (syz_iff _ m q hq hli hsp).mp hsyz
  · intro h
    refine ⟨hQ, ?_⟩
    set I := B.idealGMA k M
    let V : Submodule k (MvPolynomial α k) := I.restrictScalars k ⊓ homogeneousSubmodule α k 2
    have hV : V ≤ restrictTotalDegree α k 2 := fun p hp =>
      (mem_restrictTotalDegree _ _ _).mpr ((mem_homogeneousSubmodule _ _).mp hp.2).totalDegree_le
    have : FiniteDimensional k V := Submodule.finiteDimensional_of_le hV
    let b := Module.finBasis k V
    have hq : ∀ i, (b i : MvPolynomial α k) ∈ I ∧ (b i : MvPolynomial α k).IsHomogeneous 2 :=
      fun i => ⟨(b i).2.1, (b i).2.2⟩
    have hli : LinearIndependent k (fun i => (b i : MvPolynomial α k)) :=
      b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    have hsp : ∀ p ∈ I, p.IsHomogeneous 2 →
        p ∈ Submodule.span k (Set.range fun i => (b i : MvPolynomial α k)) := by
      intro p hp hh
      have hpV : p ∈ V := ⟨hp, hh⟩
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i => b.repr ⟨p, hpV⟩ i, ?_⟩
      have := congrArg Subtype.val (b.sum_repr ⟨p, hpV⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
    exact ⟨_, _, hq, hli, hsp, (syz_iff _ _ _ hq hli hsp).mpr h⟩

lemma sylv_iff (M : Matroid α) (hE : M.E = Set.univ) : EsSylvester M ↔ B.EsSylvester M := by
  constructor
  · intro h e _ f _ hef
    obtain ⟨C, hC, h3, he, hf⟩ := h e f hef
    have hsub : ({e, f} : Set α) ⊆ C := by simp [Set.insert_subset_iff, he, hf]
    have h1 : (C \ {e, f}).ncard = 1 := by
      rw [Set.ncard_diff hsub (Set.toFinite _), h3, Set.ncard_pair hef]
    obtain ⟨g, hg⟩ := Set.ncard_eq_one.mp h1
    have hgC : g ∈ C \ {e, f} := by rw [hg]; rfl
    simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hgC
    refine ⟨g, hgC.2.1, hgC.2.2, ?_⟩
    convert hC using 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact he
      · exact hf
      · exact hgC.1
    · intro hx
      by_contra hne
      push_neg at hne
      have : x ∈ C \ {e, f} := ⟨hx, by simp [hne.1, hne.2.1]⟩
      rw [hg] at this
      exact hne.2.2 this
  · intro h e f hef
    obtain ⟨g, hge, hgf, hC⟩ := h e (by simp [hE]) f (by simp [hE]) hef
    refine ⟨_, hC, ?_, by simp, by simp⟩
    rw [Set.ncard_eq_three]
    exact ⟨e, f, g, hef, Ne.symm hge, Ne.symm hgf, rfl⟩

end Main

theorem equivalencia : Conjetura ↔ B.Conjetura := by
  constructor
  · intro h k _ _ α _ M hE hS h3 hQ
    have hQA : EsCuadratica k M := (cuad_iff M hE).mpr hQ
    rw [← sylv_iff M hE, ← linpres_iff M hE hQA]
    exact h α M hE (fun e f => hS e (by simp [hE]) f (by simp [hE])) h3 k hQA
  · intro h α _ M hE hS h3 k _ _ hQA
    rw [linpres_iff M hE hQA, sylv_iff M hE]
    exact h k α M hE (fun e _ f _ => hS e f) h3 ((cuad_iff M hE).mp hQA)

end Conjeturas.Arxiv26090382701
