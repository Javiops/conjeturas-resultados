import Conjeturas.Arxiv26100411001.Enunciado

/-!
# Resultados parciales sobre `Conjetura` (arXiv 2610.04110, conjetura principal)

**`Conjetura` NO queda demostrada en este archivo** (no hay `theorem demostracion`). Lo que sí
queda demostrado, sin huecos ni postulados añadidos:

* `conjetura_J_total`: la conclusión de `Conjetura` para `J = Δ` (`J = b.support`), para todo
  sistema de raíces, todo `Φ_H^-` de Hessenberg y todo `j`. Incluye que `W` está generado por las
  reflexiones simples (`weylSub_support`) y que `^Δ W = {1}`.
* `conjetura_J_vacio_iff_betti`: para cada `P`, `b`, `Φ_H^-` y `j`, la conclusión de `Conjetura`
  con `J = ∅` **equivale** a la fórmula de los números de Betti del modelo GKM,
  `dim H^{2j}(Hess(s,H)) = #{v ∈ W : ℓ_H(v) = j}`.
* `conjetura_J_vacio_borel`: el caso `J = ∅`, `Φ_H^- = ∅` (`H = 𝔟`).
* `conjetura_borel`: el caso `Φ_H^- = ∅` (`H = 𝔟`) para **todo** `J ⊆ Δ` y todo `j`.
* `conjetura_dimensiones_de_betti` (**condicional**): si la fórmula de Betti vale para `W` y para
  los Levi `(W_J, Φ_{H_v}^-)`, los dos lados de `Conjetura` tienen la misma dimensión en cada
  grado (isomorfismo lineal, **sin** la equivariancia por `W_J`). Las hipótesis no se demuestran.

Para `conjetura_borel` se formaliza la combinatoria de Coxeter que Mathlib no tiene para
`RootPairing`: `ℓ(w) = #{α > 0 : w(α) < 0}` (`len_eq_ninv`, vía las propiedades de intercambio y
de borrado), la caracterización `v ∈ ^J W ↔ v⁻¹(α) > 0 ∀ α ∈ J` (`mem_minReps_iff`),
`v⁻¹(Φ_J^+) ⊆ Φ^+` (`pos_of_minReps`) y la factorización única `W = W_J · ^J W`
(`exists_minReps_factor`, `minReps_unique`). Para `conjetura_dimensiones_de_betti` se formaliza
además el Lema 3.3 de la prueba escrita: `ℓ_H(uv) = ℓ_H(v) + ℓ_{H_v}(u)` (`ellH_mul`) y el
recuento por coclases (`card_ellH_eq`).

Lo que falta para `Conjetura` completa: la fórmula de Betti anterior (y la libertad del módulo
GKM) es el «Hecho A» de la prueba escrita, que allí se cita de la geometría (Białynicki-Birula,
Goresky–Kottwitz–MacPherson, formalidad equivariante). En el modelo GKM del enunciado esos hechos
son teoremas algebraicos que habría que demostrar; por `conjetura_J_vacio_iff_betti`, cualquier
prueba de `Conjetura` los contiene (ya para `H = 𝔤` dan el polinomio de Poincaré `∑_w t^{ℓ(w)}` de
`G/B` a partir del anillo GKM). Además faltaría formalizar el argumento de filtración de las
secciones 4–5 de la prueba escrita, que es lo que da la equivariancia: la función de orden de las
coclases (Lema 3.4), la divisibilidad en `Sym(𝔱^*)` (Lemas 2.3, 2.4, 4.2), la inyectividad y
equivariancia de `ψ_k` (Lemas 4.3, 4.4), la sobreyectividad por recuento (Proposición 4.5, que usa
el Hecho A3) y el paso de `H_T^*` a `H^*` (Lema 2.2, que usa la libertad del Hecho A2).
-/

namespace Conjeturas.Arxiv26100411001

noncomputable section

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-! ### Transporte de `Coh` a lo largo de igualdades -/

section Transporte

variable (P : RootPairing ι ℂ M N)

/-- `Coh` es el mismo espacio si coinciden el grupo, las aristas y el grado. -/
def cohCongr {G₁ G₂ : Subgroup (M ≃ₗ[ℂ] M)} (hG : G₁ = G₂) {E₁ E₂ : Set ι} (hE : E₁ = E₂)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) : Coh P G₁ E₁ k₁ ≃ₗ[ℂ] Coh P G₂ E₂ k₂ := by
  subst hG hE hk
  exact LinearEquiv.refl ℂ _

lemma cohCongr_cohAct {G₁ G₂ : Subgroup (M ≃ₗ[ℂ] M)} (hG : G₁ = G₂) {E₁ E₂ : Set ι}
    (hE : E₁ = E₂) {k₁ k₂ : ℕ} (hk : k₁ = k₂) (x : M ≃ₗ[ℂ] M) (hx₁ : x ∈ G₁) (hx₂ : x ∈ G₂)
    (c : Coh P G₁ E₁ k₁) :
    cohCongr P hG hE hk (cohAct P G₁ E₁ k₁ ⟨x, hx₁⟩ c) =
      cohAct P G₂ E₂ k₂ ⟨x, hx₂⟩ (cohCongr P hG hE hk c) := by
  subst hG hE hk
  rfl

end Transporte

/-! ### Palabras en reflexiones -/

section Palabras

variable (P : RootPairing ι ℂ M N)

lemma reflection_mul_self' (i : ι) : P.reflection i * P.reflection i = 1 := by
  ext x
  simp [reflection_same]

lemma reflection_inv' (i : ι) : (P.reflection i)⁻¹ = P.reflection i :=
  inv_eq_of_mul_eq_one_right (reflection_mul_self' P i)

lemma prod_reverse_eq_inv (l : List ι) :
    ((l.reverse).map P.reflection).prod = ((l.map P.reflection).prod)⁻¹ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, reflection_inv']

/-- Todo elemento de `weylSub P S` es producto de reflexiones `s_i` con `i ∈ S`. -/
lemma exists_word {S : Set ι} {v : M ≃ₗ[ℂ] M} (hv : v ∈ weylSub P S) :
    ∃ l : List ι, (∀ i ∈ l, i ∈ S) ∧ (l.map P.reflection).prod = v := by
  induction hv using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], by simpa using hi, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l₁, h₁, rfl⟩ := hx
    obtain ⟨l₂, h₂, rfl⟩ := hy
    refine ⟨l₁ ++ l₂, ?_, by simp⟩
    intro i hi
    rcases List.mem_append.1 hi with h | h
    · exact h₁ i h
    · exact h₂ i h
  | inv x _ hx =>
    obtain ⟨l, h, rfl⟩ := hx
    exact ⟨l.reverse, fun i hi => h i (List.mem_reverse.1 hi), prod_reverse_eq_inv P l⟩

end Palabras

/-! ### `W` está generado por las reflexiones simples -/

section Generacion

variable [Finite ι] (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

lemma reflection_mem_weylSub_support (i : ι) :
    P.reflection i ∈ weylSub P (b.support : Set ι) := by
  refine b.induction_reflect i (p := fun i => P.reflection i ∈ weylSub P (b.support : Set ι))
    ?_ ?_ ?_
  · intro i hi
    rw [reflection_reflectionPerm]
    exact mul_mem (mul_mem hi hi) hi
  · intro i hi
    exact Subgroup.subset_closure ⟨i, hi, rfl⟩
  · intro i j hi hj
    have hj' : P.reflection j ∈ weylSub P (b.support : Set ι) :=
      Subgroup.subset_closure ⟨j, hj, rfl⟩
    rw [reflection_reflectionPerm]
    exact mul_mem (mul_mem hj' hi) hj'

/-- `W = W_Δ`: el grupo generado por todas las reflexiones coincide con el generado por las
reflexiones simples. -/
theorem weylSub_support : weylSub P (b.support : Set ι) = weylSub P Set.univ := by
  apply le_antisymm
  · exact Subgroup.closure_mono (Set.image_mono (Set.subset_univ _))
  · rw [weylSub, Subgroup.closure_le]
    rintro _ ⟨i, -, rfl⟩
    exact reflection_mem_weylSub_support P b i

end Generacion

/-! ### Longitud -/

section Longitud

variable (P : RootPairing ι ℂ M N) (b : P.Base)

lemma len_le (l : List ι) (hl : ∀ i ∈ l, i ∈ b.support) :
    len P b (l.map P.reflection).prod ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, hl, rfl⟩

lemma len_spec {v : M ≃ₗ[ℂ] M} (hv : v ∈ weylSub P (b.support : Set ι)) :
    ∃ l : List ι, l.length = len P b v ∧ (∀ i ∈ l, i ∈ b.support) ∧
      (l.map P.reflection).prod = v := by
  obtain ⟨l, hl, hlv⟩ := exists_word P hv
  exact Nat.sInf_mem (s := {n | ∃ l : List ι, l.length = n ∧ (∀ i ∈ l, i ∈ b.support) ∧
    (l.map P.reflection).prod = v}) ⟨l.length, l, rfl, hl, hlv⟩

lemma len_one : len P b 1 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using len_le P b [] (by simp))

lemma reflection_ne_one (i : ι) : P.reflection i ≠ 1 := by
  intro h
  have h1 : P.reflection i (P.root i) = P.root i := by rw [h]; rfl
  rw [reflection_apply_self] at h1
  have h2 : (2 : ℂ) • P.root i = 0 := by rw [two_smul]; nth_rewrite 1 [← h1]; simp
  exact P.ne_zero i ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

lemma len_reflection {i : ι} (hi : i ∈ b.support) : len P b (P.reflection i) = 1 := by
  apply le_antisymm
  · simpa using len_le P b [i] (by simpa using hi)
  · rw [Nat.one_le_iff_ne_zero]
    intro h0
    obtain ⟨l, hl, -, hlv⟩ := len_spec P b (v := P.reflection i)
      (Subgroup.subset_closure ⟨i, hi, rfl⟩)
    rw [h0, List.length_eq_zero_iff] at hl
    subst hl
    exact reflection_ne_one P i hlv.symm

end Longitud

/-! ### El caso `J = Δ` -/

section CasoTotal

variable [Finite ι] (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

/-- `^Δ W = {1}`. -/
lemma mem_minReps_support_iff (v : M ≃ₗ[ℂ] M) :
    v ∈ minReps P b (b.support : Set ι) ↔ v = 1 := by
  constructor
  · rintro ⟨hvW, hv⟩
    rw [← weylSub_support P b] at hvW
    obtain ⟨l, hl, hlS, hlv⟩ := len_spec P b hvW
    cases l with
    | nil => simpa using hlv.symm
    | cons i l =>
      exfalso
      have hi : i ∈ b.support := hlS i (by simp)
      have h1 : P.reflection i * v = (l.map P.reflection).prod := by
        rw [← hlv, List.map_cons, List.prod_cons, ← mul_assoc, reflection_mul_self', one_mul]
      have h2 := len_le P b l (fun k hk => hlS k (by simp [hk]))
      rw [← h1, hv i hi] at h2
      simp at hl
      omega
  · rintro rfl
    refine ⟨one_mem _, fun i hi => ?_⟩
    rw [mul_one, len_reflection P b hi, len_one]

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
lemma ellH_one {ΦH : Set ι} (hH : IsHessenberg P b ΦH) : ellH P b ΦH 1 = 0 := by
  have : {i | i ∈ ΦH ∧ IsPositive P b ((1 : M ≃ₗ[ℂ] M) (P.root i))} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact hH.1 i
  rw [ellH, this, Set.ncard_empty]

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
lemma leviHess_support_one {ΦH : Set ι} (hH : IsHessenberg P b ΦH) :
    leviHess P b ΦH (b.support : Set ι) 1 = ΦH := by
  have h1 : ∀ x : M, (1 : M ≃ₗ[ℂ] M).symm x = x := fun _ => rfl
  ext k
  simp only [leviHess, Set.mem_ofPred_eq, h1]
  constructor
  · rintro ⟨-, hneg, hpos | ⟨m, hm, hmk⟩⟩
    · exact absurd hpos hneg
    · have : m = k := P.root.injective hmk
      exact this ▸ hm
  · intro hk
    refine ⟨?_, hH.1 k hk, Or.inr ⟨k, hk, rfl⟩⟩
    rw [← Submodule.span_int_eq_addSubgroupClosure]
    exact b.root_mem_span_int k

/-- **Caso `J = Δ`** de la conjetura (para todo `Φ_H^-` de Hessenberg y todo `j`). -/
theorem conclusion_J_total (ΦH : Set ι) (hH : IsHessenberg P b ΦH) (j : ℕ) :
    ∃ e : Coh P (weylSub P Set.univ) ΦH j ≃ₗ[ℂ]
        ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b (b.support : Set ι) ∧ ellH P b ΦH v ≤ j}) →
          Coh P (weylSub P (b.support : Set ι)) (leviHess P b ΦH (b.support : Set ι) v.1)
            (j - ellH P b ΦH v.1)),
      ∀ (x : weylSub P (b.support : Set ι)) (c : Coh P (weylSub P Set.univ) ΦH j) v,
        e (cohAct P (weylSub P Set.univ) ΦH j (inclJ P (b.support : Set ι) x) c) v =
          cohAct P (weylSub P (b.support : Set ι)) (leviHess P b ΦH (b.support : Set ι) v.1)
            (j - ellH P b ΦH v.1) x (e c v) := by
  set J := (b.support : Set ι) with hJ
  let V := {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}
  have hv1 : ∀ v : V, v.1 = 1 := fun v => (mem_minReps_support_iff P b v.1).1 v.2.1
  have hone : (1 : M ≃ₗ[ℂ] M) ∈ minReps P b J ∧ ellH P b ΦH 1 ≤ j :=
    ⟨(mem_minReps_support_iff P b 1).2 rfl, by rw [ellH_one P b hH]; exact Nat.zero_le _⟩
  let v₀ : V := ⟨1, hone⟩
  have hG : weylSub P Set.univ = weylSub P J := (weylSub_support P b).symm
  have hE : ∀ v : V, ΦH = leviHess P b ΦH J v.1 := fun v => by
    rw [hv1 v, leviHess_support_one P b hH]
  have hk : ∀ v : V, j = j - ellH P b ΦH v.1 := fun v => by
    rw [hv1 v, ellH_one P b hH, Nat.sub_zero]
  let T : ∀ v : V, Coh P (weylSub P Set.univ) ΦH j ≃ₗ[ℂ]
      Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) :=
    fun v => cohCongr P hG (hE v) (hk v)
  have hsub : ∀ v w : V, v = w := fun v w => Subtype.ext ((hv1 v).trans (hv1 w).symm)
  let e : Coh P (weylSub P Set.univ) ΦH j ≃ₗ[ℂ]
      ((v : V) → Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1)) :=
    LinearEquiv.ofLinearMap (LinearMap.pi fun v => (T v).toLinearMap)
      ((T v₀).symm.toLinearMap ∘ₗ LinearMap.proj v₀)
      (by
        ext f v
        obtain rfl := hsub v₀ v
        simp)
      (by
        ext c
        simp)
  refine ⟨e, fun x c v => ?_⟩
  show T v (cohAct P (weylSub P Set.univ) ΦH j (inclJ P J x) c) =
    cohAct P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) x (T v c)
  exact cohCongr_cohAct P hG (hE v) (hk v) (x : M ≃ₗ[ℂ] M) (inclJ P J x).2 x.2 c

end CasoTotal

/-! ### Finitud del grupo de Weyl (como en `Equivalencia.lean`) -/

section FiniteWeyl

variable {V N' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup N'] [Module ℂ N']

lemma weyl_sub_mem_rootSpan' (Q : RootPairing ι ℂ V N') {g : Q.Aut} (hg : g ∈ Q.weylGroup)
    (x : V) : Equiv.weightHom Q g x - x ∈ Q.rootSpan ℂ := by
  induction hg using RootPairing.weylGroup.induction generalizing x with
  | mem i =>
    simp only [Equiv.weightHom_apply, Equiv.reflection_weightEquiv, reflection_apply]
    rw [sub_sub_cancel_left]
    exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  | one => simp
  | mul g h _ _ hg' hh' =>
    rw [map_mul]
    have := add_mem (hg' (Equiv.weightHom Q h x)) (hh' x)
    rw [sub_add_sub_cancel] at this
    exact this

lemma finite_weylGroup' [Finite ι] (Q : RootPairing ι ℂ V N') [Q.IsCrystallographic] :
    Finite Q.weylGroup := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine Finite.of_injective (fun g : Q.weylGroup => Equiv.indexHom Q (g : Q.Aut)) ?_
  intro g h hgh
  simp only at hgh
  have hk : ((g⁻¹ * h : Q.weylGroup) : Q.Aut) = 1 := by
    apply Equiv.weightHom_injective Q
    refine LinearEquiv.ext fun x => ?_
    set k : Q.Aut := ((g⁻¹ * h : Q.weylGroup) : Q.Aut) with hk_def
    have hidx : ∀ i, k.indexEquiv i = i := by
      intro i
      have h0 : Equiv.indexHom Q k = 1 := by
        rw [hk_def, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hgh, inv_mul_cancel]
      have := congrArg (fun σ : ι ≃ ι => σ i) h0
      simpa using this
    have h1 : Equiv.weightHom Q k x - x ∈ Q.rootSpan ℂ :=
      weyl_sub_mem_rootSpan' Q (g⁻¹ * h).2 x
    have h2 : Equiv.weightHom Q k x - x ∈ LinearMap.ker Q.RootForm := by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun y => ?_
      rw [rootForm_apply_apply, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := Equiv.coroot'_weightEquiv k i x
      rw [hidx] at this
      rw [map_sub, Equiv.weightHom_apply, this, sub_self, zero_mul]
    have h3 := (Submodule.disjoint_def.1 Q.disjoint_rootSpan_ker_rootForm) _ h1 h2
    rw [sub_eq_zero] at h3
    simpa using h3
  have : g⁻¹ * h = 1 := Subtype.ext hk
  exact inv_mul_eq_one.1 this

instance finite_weylSub [Finite ι] (P : RootPairing ι ℂ M N) [P.IsCrystallographic]
    (S : Set ι) : Finite (weylSub P S) := by
  have : Finite P.weylGroup := finite_weylGroup' P
  have h1 : weylSub P Set.univ = ((Equiv.weightHom P).domRestrict P.weylGroup).range := by
    rw [range_weylGroup_weightHom, weylSub, Set.image_univ]
  have : Finite (weylSub P Set.univ) := by
    rw [h1]
    exact (Set.finite_range _).to_subtype
  have hS : weylSub P S ≤ weylSub P Set.univ :=
    Subgroup.closure_mono (Set.image_mono (Set.subset_univ S))
  exact Finite.of_injective (Subgroup.inclusion hS) (Subgroup.inclusion_injective hS)

end FiniteWeyl

/-! ### Hechos generales sobre `Pol`, `gkm` y `Coh` -/

section General

variable (P : RootPairing ι ℂ M N)

omit [AddCommGroup N] [Module ℂ N] in
lemma polAct_one : polAct (1 : M ≃ₗ[ℂ] M) = AlgHom.id ℂ (Pol M) := by
  unfold polAct
  exact SymmetricAlgebra.lift_ι

omit [AddCommGroup N] [Module ℂ N] in
lemma dot_one (G : Subgroup (M ≃ₗ[ℂ] M)) (p : G → Pol M) : dot G 1 p = p := by
  funext u
  show polAct ((1 : G) : M ≃ₗ[ℂ] M) (p (1⁻¹ * u)) = p u
  rw [inv_one, one_mul, Subgroup.coe_one, polAct_one]
  rfl

lemma cohAct_one (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (k : ℕ) (c : Coh P G E k) :
    cohAct P G E k 1 c = c := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact congrArg Submodule.Quotient.mk (Subtype.ext (dot_one G x.1))

omit [AddCommGroup N] [Module ℂ N] in
lemma algebraMapInv_aug {f : Pol M} (hf : f ∈ aug M) : SymmetricAlgebra.algebraMapInv f = 0 := by
  have : aug M ≤ RingHom.ker (SymmetricAlgebra.algebraMapInv (R := ℂ) (M := M)) := by
    rw [aug, Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    exact SymmetricAlgebra.algebraMapInv_ι m
  exact this hf

omit [AddCommGroup N] [Module ℂ N] in
lemma polDeg_le_aug {k : ℕ} (hk : 1 ≤ k) {x : Pol M} (hx : x ∈ polDeg M k) : x ∈ aug M := by
  unfold polDeg at hx
  revert hk
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => intro h; omega
  | add x y i hx hy ihx ihy => exact fun h => add_mem (ihx h) (ihy h)
  | mem_mul m hm i x hx ih =>
    intro _
    obtain ⟨m', rfl⟩ := hm
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨m', rfl⟩)

omit [AddCommGroup N] [Module ℂ N] in
lemma mem_polDeg_zero {x : Pol M} : x ∈ polDeg M 0 ↔ ∃ c : ℂ, algebraMap ℂ (Pol M) c = x := by
  rw [polDeg, pow_zero, Submodule.mem_one]

lemma gkm_empty (G : Subgroup (M ≃ₗ[ℂ] M)) : gkm P G (∅ : Set ι) = ⊤ := by
  ext p
  simp only [gkm, Submodule.mem_iInf, Submodule.mem_top, iff_true]
  intro u u' i hi
  exact absurd hi (Set.notMem_empty i)

omit [AddCommGroup N] [Module ℂ N] in
lemma polDeg_fg [Module.Finite ℂ M] (k : ℕ) : (polDeg M k).FG := by
  refine Submodule.FG.pow ?_ k
  rw [LinearMap.range_eq_map]
  exact (Module.Finite.fg_top).map _

instance finite_polDeg [Module.Finite ℂ M] (k : ℕ) : Module.Finite ℂ (polDeg M k) :=
  Module.Finite.iff_fg.2 (polDeg_fg k)

instance finite_gkmDeg [Module.Finite ℂ M] (G : Subgroup (M ≃ₗ[ℂ] M)) [Finite G] (E : Set ι)
    (k : ℕ) : Module.Finite ℂ (gkmDeg P G E k) := by
  let f : gkmDeg P G E k →ₗ[ℂ] (G → polDeg M k) :=
    { toFun := fun p u => ⟨p.1 u, (Submodule.mem_pi.1 p.2.2) u (Set.mem_univ _)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective (σ' := RingHom.id ℂ) f ?_
  intro p q hpq
  apply Subtype.ext
  funext u
  exact congrArg Subtype.val (congrFun hpq u)

instance finite_coh [Module.Finite ℂ M] (G : Subgroup (M ≃ₗ[ℂ] M)) [Finite G] (E : Set ι)
    (k : ℕ) : Module.Finite ℂ (Coh P G E k) :=
  Module.Finite.quotient ℂ _

/-- Sin aristas y en grado `k ≥ 1`, `Coh = 0`. -/
lemma coh_empty_subsingleton (G : Subgroup (M ≃ₗ[ℂ] M)) [Finite G] {k : ℕ} (hk : 1 ≤ k) :
    Subsingleton (Coh P G (∅ : Set ι) k) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have htop : (augGkmDeg P G (∅ : Set ι) k).comap (gkmDeg P G (∅ : Set ι) k).subtype = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨p, hp⟩ -
    refine ⟨?_, hp.2⟩
    have hp' : ∀ u, p u ∈ polDeg M k := fun u => (Submodule.mem_pi.1 hp.2) u (Set.mem_univ _)
    have hsum : p = ∑ u, p u • (Pi.single u 1 : G → Pol M) := by
      funext v
      simp [Finset.sum_apply, Pi.single_apply]
    show p ∈ aug M • gkm P G ∅
    rw [hsum]
    refine Submodule.sum_mem _ fun u _ => ?_
    exact Submodule.smul_mem_smul (polDeg_le_aug hk (hp' u)) (by rw [gkm_empty]; trivial)
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq, htop]
  trivial

/-- Sin aristas y en grado `0`, `Coh ≅ ℂ^G`. -/
def cohEmptyZero (G : Subgroup (M ≃ₗ[ℂ] M)) : Coh P G (∅ : Set ι) 0 ≃ₗ[ℂ] (G → ℂ) := by
  have hbot : (augGkmDeg P G (∅ : Set ι) 0).comap (gkmDeg P G (∅ : Set ι) 0).subtype = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨p, hp⟩ ⟨hpa, -⟩
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext u
    have h1 : p u ∈ aug M := by
      have key : ∀ q ∈ aug M • gkm P G (∅ : Set ι), ∀ v, q v ∈ aug M := by
        intro q hq
        refine Submodule.smul_induction_on hq ?_ ?_
        · intro r hr n _ v
          exact Ideal.mul_mem_right _ _ hr
        · intro x y hx hy v
          exact add_mem (hx v) (hy v)
      exact key p hpa u
    obtain ⟨c, hc⟩ := mem_polDeg_zero.1 ((Submodule.mem_pi.1 hp.2) u (Set.mem_univ _))
    have h2 := algebraMapInv_aug h1
    rw [← hc, SymmetricAlgebra.algebraMap_leftInverse] at h2
    simp [← hc, h2]
  let f : gkmDeg P G (∅ : Set ι) 0 ≃ₗ[ℂ] (G → ℂ) :=
    { toFun := fun p u => SymmetricAlgebra.algebraMapInv (p.1 u)
      invFun := fun c => ⟨fun u => algebraMap ℂ (Pol M) (c u), by
        refine ⟨by rw [gkm_empty]; trivial, ?_⟩
        exact Submodule.mem_pi.2 fun u _ => mem_polDeg_zero.2 ⟨c u, rfl⟩⟩
      map_add' := fun p q => by funext u; simp
      map_smul' := fun a p => by funext u; simp
      left_inv := fun p => by
        apply Subtype.ext
        funext u
        obtain ⟨c, hc⟩ := mem_polDeg_zero.1 ((Submodule.mem_pi.1 p.2.2) u (Set.mem_univ _))
        simp only
        rw [← hc, SymmetricAlgebra.algebraMap_leftInverse]
      right_inv := fun c => by
        funext u
        exact SymmetricAlgebra.algebraMap_leftInverse M (c u) }
  exact (Submodule.quotEquivOfEqBot _ hbot).trans f

lemma finrank_coh_empty [Module.Finite ℂ M] (G : Subgroup (M ≃ₗ[ℂ] M)) [Finite G]
    (E : Set ι) (hE : E = ∅) (k : ℕ) :
    Module.finrank ℂ (Coh P G E k) = if k = 0 then Nat.card G else 0 := by
  subst hE
  split_ifs with hk
  · subst hk
    have : Fintype G := Fintype.ofFinite G
    rw [(cohEmptyZero P G).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]
  · have := coh_empty_subsingleton P G (k := k) (by omega)
    exact Module.finrank_zero_of_subsingleton

end General

/-! ### El caso `J = ∅`: equivalencia con la fórmula de los números de Betti -/

section CasoVacio

variable [Finite ι] (P : RootPairing ι ℂ M N) [P.IsCrystallographic] (b : P.Base)

omit [Finite ι] [P.IsCrystallographic] in
lemma weylSub_empty : weylSub P (∅ : Set ι) = ⊥ := by
  rw [weylSub, Set.image_empty, Subgroup.closure_empty]

omit [Finite ι] [P.IsCrystallographic] in
lemma leviHess_empty (ΦH : Set ι) (v : M ≃ₗ[ℂ] M) : leviHess P b ΦH (∅ : Set ι) v = ∅ := by
  ext k
  simp only [leviHess, Set.image_empty, AddSubgroup.closure_empty, AddSubgroup.mem_bot,
    Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h
  exact absurd h (P.ne_zero k)

omit [Finite ι] [P.IsCrystallographic] in
lemma mem_minReps_empty (v : M ≃ₗ[ℂ] M) :
    v ∈ minReps P b (∅ : Set ι) ↔ v ∈ weylSub P Set.univ := by
  simp [minReps]

/-- **Caso `J = ∅`.** La conclusión de la conjetura para `J = ∅` equivale a la fórmula de los
números de Betti del modelo GKM: `dim H^{2j}(Hess(s,H)) = #{v ∈ W : ℓ_H(v) = j}`. -/
theorem conclusion_J_vacio_iff (ΦH : Set ι) (j : ℕ) :
    (∃ e : Coh P (weylSub P Set.univ) ΦH j ≃ₗ[ℂ]
        ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b (∅ : Set ι) ∧ ellH P b ΦH v ≤ j}) →
          Coh P (weylSub P (∅ : Set ι)) (leviHess P b ΦH (∅ : Set ι) v.1)
            (j - ellH P b ΦH v.1)),
      ∀ (x : weylSub P (∅ : Set ι)) (c : Coh P (weylSub P Set.univ) ΦH j) v,
        e (cohAct P (weylSub P Set.univ) ΦH j (inclJ P (∅ : Set ι) x) c) v =
          cohAct P (weylSub P (∅ : Set ι)) (leviHess P b ΦH (∅ : Set ι) v.1)
            (j - ellH P b ΦH v.1) x (e c v)) ↔
    Module.finrank ℂ (Coh P (weylSub P Set.univ) ΦH j) =
      Nat.card {v : M ≃ₗ[ℂ] M // v ∈ weylSub P Set.univ ∧ ellH P b ΦH v = j} := by
  classical
  have : Module.IsReflexive ℂ M := .of_isPerfPair P.toLinearMap
  let V := {v : M ≃ₗ[ℂ] M // v ∈ minReps P b (∅ : Set ι) ∧ ellH P b ΦH v ≤ j}
  have : Finite V := Finite.of_injective
    (fun v : V => (⟨v.1, v.2.1.1⟩ : weylSub P Set.univ))
    (fun a b h => by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h)
  let : Fintype V := Fintype.ofFinite V
  have : ∀ v : V, Module.Free ℂ (Coh P (weylSub P (∅ : Set ι))
      (leviHess P b ΦH (∅ : Set ι) v.1) (j - ellH P b ΦH v.1)) :=
    fun v => Module.Free.of_divisionRing ℂ _
  have : Module.Free ℂ (Coh P (weylSub P Set.univ) ΦH j) := Module.Free.of_divisionRing ℂ _
  have hF : ∀ v : V, Module.finrank ℂ (Coh P (weylSub P (∅ : Set ι))
      (leviHess P b ΦH (∅ : Set ι) v.1) (j - ellH P b ΦH v.1)) =
        if ellH P b ΦH v.1 = j then 1 else 0 := by
    intro v
    rw [finrank_coh_empty P _ _ (leviHess_empty P b ΦH v.1)]
    have hle := v.2.2
    by_cases h : ellH P b ΦH v.1 = j
    · have h0 : j - ellH P b ΦH v.1 = 0 := by omega
      rw [h0]
      simp only [h, ↓reduceIte]
      rw [weylSub_empty, Subgroup.card_bot]
    · have h0 : j - ellH P b ΦH v.1 ≠ 0 := by omega
      simp only [h0, h, ↓reduceIte]
  have hRHS : Module.finrank ℂ ((v : V) → Coh P (weylSub P (∅ : Set ι))
      (leviHess P b ΦH (∅ : Set ι) v.1) (j - ellH P b ΦH v.1)) =
        Nat.card {v : M ≃ₗ[ℂ] M // v ∈ weylSub P Set.univ ∧ ellH P b ΦH v = j} := by
    rw [Module.finrank_pi_fintype, Finset.sum_congr rfl (fun v _ => hF v), Finset.sum_boole,
      Nat.cast_id, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun v => ⟨v.1.1, v.1.2.1.1, v.2⟩
        invFun := fun v => ⟨⟨v.1, (mem_minReps_empty P b v.1).2 v.2.1, v.2.2.le⟩, v.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  constructor
  · rintro ⟨e, -⟩
    rw [e.finrank_eq, hRHS]
  · intro h
    refine ⟨LinearEquiv.ofFinrankEq _ _ (h.trans hRHS.symm), fun x c v => ?_⟩
    have hx : x = 1 := by
      have key : ∀ y ∈ weylSub P (∅ : Set ι), y = 1 := by
        rw [weylSub_empty]
        intro y hy
        exact Subgroup.mem_bot.1 hy
      exact Subtype.ext (key x.1 x.2)
    subst hx
    rw [map_one, cohAct_one, cohAct_one]

/-- Con `Φ_H^- = ∅` (`H = 𝔟`) la fórmula de Betti se cumple: `H^0 = ℂ^W` y `H^{2j} = 0` para
`j ≥ 1`. -/
theorem betti_borel (j : ℕ) :
    Module.finrank ℂ (Coh P (weylSub P Set.univ) (∅ : Set ι) j) =
      Nat.card {v : M ≃ₗ[ℂ] M // v ∈ weylSub P Set.univ ∧ ellH P b (∅ : Set ι) v = j} := by
  have : Module.IsReflexive ℂ M := .of_isPerfPair P.toLinearMap
  have hell : ∀ v : M ≃ₗ[ℂ] M, ellH P b (∅ : Set ι) v = 0 := by
    intro v
    simp [ellH]
  rw [finrank_coh_empty P _ _ rfl]
  split_ifs with hj
  · subst hj
    exact Nat.card_congr
      { toFun := fun v => ⟨v.1, v.2, hell v.1⟩
        invFun := fun v => ⟨v.1, v.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · symm
    rw [Nat.card_eq_zero]
    left
    exact ⟨fun v => hj (by rw [← v.2.2, hell])⟩

end CasoVacio

end

noncomputable section

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-! ### Raíces positivas y negativas -/

section Positivas

variable (P : RootPairing ι ℂ M N) (b : P.Base)

lemma mul_apply' (f g : M ≃ₗ[ℂ] M) (x : M) : (f * g) x = f (g x) := rfl

lemma closure_nat_repr' (m : M)
    (hm : m ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι))) :
    ∃ c : ι → ℕ, m = ∑ j ∈ b.support, c j • P.root j := by
  classical
  induction hm using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨Pi.single j 1, ?_⟩
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro k _ hk
      simp [hk]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib]⟩

lemma isPositive_root_iff (k : ι) : IsPositive P b (P.root k) ↔ b.IsPos k := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := closure_nat_repr' P b _ h
    have hc' : P.root k = ∑ j ∈ b.support, ((c j : ℤ)) • P.root j := by
      rw [hc]
      simp [natCast_zsmul]
    rw [Base.isPos_iff', Base.height_eq_sum hc']
    exact Finset.sum_nonneg fun j _ => Int.natCast_nonneg _
  · intro h
    rcases b.root_mem_or_neg_mem k with h' | h'
    · exact h'
    · exfalso
      obtain ⟨c, hc⟩ := closure_nat_repr' P b _ h'
      have hc' : P.root k = ∑ j ∈ b.support, (-(c j : ℤ)) • P.root j := by
        rw [← neg_neg (P.root k), hc]
        simp [neg_smul, Finset.sum_neg_distrib, natCast_zsmul]
      rw [Base.isPos_iff, Base.height_eq_sum hc'] at h
      have : ∑ j ∈ b.support, (-(c j : ℤ)) ≤ 0 := Finset.sum_nonpos fun j _ => by simp
      omega

/-- Índice de la raíz opuesta. -/
def negIdx (k : ι) : ι := P.reflectionPerm k k

omit b in
lemma root_negIdx (k : ι) : P.root (negIdx P k) = - P.root k := by
  simp [negIdx]

lemma isPositive_neg_root_iff (k : ι) :
    IsPositive P b (- P.root k) ↔ ¬ IsPositive P b (P.root k) := by
  rw [← root_negIdx, isPositive_root_iff, isPositive_root_iff]
  let _ : InvolutiveNeg ι := P.indexNeg
  exact Base.IsPos.neg_iff_not b k

lemma isPositive_simple {a : ι} (ha : a ∈ b.support) : IsPositive P b (P.root a) :=
  AddSubmonoid.subset_closure ⟨a, ha, rfl⟩

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced]

/-- `s_a` (con `a` simple) conserva el signo de toda raíz distinta de `±α_a`. -/
lemma isPositive_reflectionPerm_iff {a k : ι} (ha : a ∈ b.support) (hk1 : k ≠ a)
    (hk2 : k ≠ negIdx P a) :
    IsPositive P b (P.root (P.reflectionPerm a k)) ↔ IsPositive P b (P.root k) := by
  rw [isPositive_root_iff, isPositive_root_iff]
  constructor
  · intro h
    have hk' : P.reflectionPerm a k ≠ a := by
      intro h'
      apply hk2
      have : P.reflectionPerm a (P.reflectionPerm a k) = k := by simp
      rw [h'] at this
      exact this.symm
    have := h.reflectionPerm ha hk'
    rwa [reflectionPerm_self] at this
  · intro h
    exact h.reflectionPerm ha hk1

end Positivas

/-! ### Los elementos de `W` permutan las raíces -/

section Permutan

variable (P : RootPairing ι ℂ M N)

lemma wd_root (l : List ι) (k : ι) :
    ∃ k', (l.map P.reflection).prod (P.root k) = P.root k' := by
  induction l generalizing k with
  | nil => exact ⟨k, by simp⟩
  | cons a l ih =>
    obtain ⟨k', hk'⟩ := ih k
    refine ⟨P.reflectionPerm a k', ?_⟩
    rw [List.map_cons, List.prod_cons, mul_apply', hk', root_reflectionPerm]

lemma mem_weylSub_root {S : Set ι} {w : M ≃ₗ[ℂ] M} (hw : w ∈ weylSub P S) (k : ι) :
    ∃ k', w (P.root k) = P.root k' := by
  obtain ⟨l, -, rfl⟩ := exists_word P hw
  exact wd_root P l k

/-- Conjugación: si `w(α_a) = α_c` entonces `w s_a = s_c w`. -/
lemma wd_conj (l : List ι) (a c : ι) (h : (l.map P.reflection).prod (P.root a) = P.root c) :
    (l.map P.reflection).prod * P.reflection a = P.reflection c * (l.map P.reflection).prod := by
  induction l generalizing c with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at h ⊢
    have : a = c := P.root.injective h
    subst this
    simp
  | cons d l ih =>
    obtain ⟨c', hc'⟩ := wd_root P l a
    have h1 := ih c' hc'
    have h2 : P.reflectionPerm d c' = c := by
      apply P.root.injective
      rw [root_reflectionPerm, ← hc', ← h, List.map_cons, List.prod_cons, mul_apply']
    have h3 : P.reflection d * P.reflection c' = P.reflection c * P.reflection d := by
      rw [← h2, reflection_reflectionPerm, mul_assoc, mul_assoc, reflection_mul_self', mul_one]
    rw [List.map_cons, List.prod_cons, mul_assoc, h1, ← mul_assoc, h3, mul_assoc]

end Permutan

/-! ### Número de inversiones -/

section Inversiones

variable (P : RootPairing ι ℂ M N) (b : P.Base) [Fintype ι]

open Classical in
/-- Número de inversiones `n(w) = #{k : α_k > 0, w(α_k) ≯ 0}`. -/
def ninv (w : M ≃ₗ[ℂ] M) : ℕ :=
  ∑ k : ι, if IsPositive P b (P.root k) ∧ ¬ IsPositive P b (w (P.root k)) then 1 else 0

omit [AddCommGroup M] [Module ℂ M] in
lemma sum_two_point {X : Type*} [Fintype X] {F G : X → ℕ} {a a' : X} (haa : a ≠ a')
    (h : ∀ k, k ≠ a → k ≠ a' → F k = G k) :
    ∑ k, F k + G a + G a' = ∑ k, G k + F a + F a' := by
  classical
  have key : ∀ k, F k + (if k = a then G a else 0) + (if k = a' then G a' else 0) =
      G k + (if k = a then F a else 0) + (if k = a' then F a' else 0) := by
    intro k
    by_cases h1 : k = a
    · subst h1
      simp [haa]
      omega
    · by_cases h2 : k = a'
      · subst h2
        simp [h1]
        omega
      · simp [h1, h2, h k h1 h2]
  have := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => key k)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  exact this

variable [P.IsCrystallographic] [P.IsReduced]

open Classical in
/-- `n(w s_a) + [w(α_a) ≯ 0] = n(w) + [w(α_a) > 0]` para `a` simple. -/
lemma ninv_mul_reflection {w : M ≃ₗ[ℂ] M} (hw : ∀ k, ∃ k', w (P.root k) = P.root k')
    {a : ι} (ha : a ∈ b.support) :
    ninv P b (w * P.reflection a) + (if IsPositive P b (w (P.root a)) then 0 else 1) =
      ninv P b w + (if IsPositive P b (w (P.root a)) then 1 else 0) := by
  classical
  set σ := P.reflectionPerm a with hσ
  set a' := negIdx P a with ha'
  let F : ι → ℕ := fun k =>
    if IsPositive P b (P.root (σ k)) ∧ ¬ IsPositive P b (w (P.root k)) then 1 else 0
  let G : ι → ℕ := fun k =>
    if IsPositive P b (P.root k) ∧ ¬ IsPositive P b (w (P.root k)) then 1 else 0
  have h1 : ninv P b (w * P.reflection a) = ∑ k, F k := by
    unfold ninv
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [F, mul_apply', ← root_reflectionPerm, hσ, reflectionPerm_self]
  have h2 : ninv P b w = ∑ k, G k := rfl
  have haa' : a ≠ a' := by
    let _ : InvolutiveNeg ι := P.indexNeg
    exact P.ne_neg a
  have hpa : IsPositive P b (P.root a) := isPositive_simple P b ha
  have hna : ¬ IsPositive P b (P.root a') := by
    rw [ha', root_negIdx, isPositive_neg_root_iff]
    exact not_not.2 hpa
  have hFG : ∀ k, k ≠ a → k ≠ a' → F k = G k := by
    intro k hk1 hk2
    simp only [F, G, hσ, isPositive_reflectionPerm_iff P b ha hk1 hk2]
  have hFa : F a = 0 := by
    have : ¬ (IsPositive P b (P.root (σ a)) ∧ ¬ IsPositive P b (w (P.root a))) :=
      fun h => hna h.1
    simp [F, this]
  have hGa' : G a' = 0 := by
    have : ¬ (IsPositive P b (P.root a') ∧ ¬ IsPositive P b (w (P.root a'))) :=
      fun h => hna h.1
    simp [G, this]
  obtain ⟨k₀, hk₀⟩ := hw a
  have hwa' : w (P.root a') = - P.root k₀ := by
    rw [ha', root_negIdx, map_neg, hk₀]
  have hFa' : F a' = if IsPositive P b (w (P.root a)) then 1 else 0 := by
    have : σ a' = a := by rw [hσ, ha', negIdx, reflectionPerm_self]
    simp only [F, this, hwa', isPositive_neg_root_iff, hk₀, not_not, hpa, true_and]
  have hGa : G a = if IsPositive P b (w (P.root a)) then 0 else 1 := by
    simp only [G, hpa, true_and]
    split_ifs <;> rfl
  have := sum_two_point haa' hFG
  rw [hFa, hGa', hFa', hGa, ← h1, ← h2] at this
  omega

end Inversiones

/-! ### Longitud = número de inversiones -/

section LongitudInversiones

variable (P : RootPairing ι ℂ M N) (b : P.Base) [Fintype ι] [P.IsCrystallographic]
  [P.IsReduced]

omit [P.IsCrystallographic] [P.IsReduced] in
lemma ninv_one : ninv P b 1 = 0 := by
  unfold ninv
  apply Finset.sum_eq_zero
  intro k _
  have : (1 : M ≃ₗ[ℂ] M) (P.root k) = P.root k := rfl
  simp [this]

lemma ninv_wd_le (l : List ι) (hl : ∀ i ∈ l, i ∈ b.support) :
    ninv P b (l.map P.reflection).prod ≤ l.length := by
  classical
  induction l using List.reverseRecOn with
  | nil => simp [ninv_one]
  | append_singleton l c ih =>
    have hl' : ∀ i ∈ l, i ∈ b.support := fun i hi => hl i (List.mem_append_left _ hi)
    have hc : c ∈ b.support := hl c (List.mem_append_right _ (List.mem_singleton_self c))
    have h4 := ninv_mul_reflection P b (wd_root P l) hc
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      List.length_append, List.length_singleton]
    have h := ih hl'
    split_ifs at h4 <;> omega

/-- Propiedad de intercambio. -/
lemma exchange (l : List ι) (hl : ∀ i ∈ l, i ∈ b.support) {a : ι} (ha : a ∈ b.support)
    (hneg : ¬ IsPositive P b ((l.map P.reflection).prod (P.root a))) :
    ∃ i < l.length, (l.map P.reflection).prod * P.reflection a =
      ((l.eraseIdx i).map P.reflection).prod := by
  induction l with
  | nil => exact (hneg (isPositive_simple P b ha)).elim
  | cons c l ih =>
    have hc : c ∈ b.support := hl c (List.mem_cons_self ..)
    have hl' : ∀ i ∈ l, i ∈ b.support := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    by_cases hpos : IsPositive P b ((l.map P.reflection).prod (P.root a))
    · obtain ⟨k, hk⟩ := wd_root P l a
      have hkc : k = c := by
        by_contra hne
        apply hneg
        rw [List.map_cons, List.prod_cons, mul_apply', hk, ← root_reflectionPerm,
          isPositive_root_iff]
        rw [hk, isPositive_root_iff] at hpos
        exact hpos.reflectionPerm hc hne
      subst hkc
      refine ⟨0, by simp, ?_⟩
      have hconj := wd_conj P l a k hk
      rw [List.eraseIdx_cons_zero, List.map_cons, List.prod_cons, mul_assoc, hconj,
        ← mul_assoc, reflection_mul_self', one_mul]
    · obtain ⟨i, hi, heq⟩ := ih hl' hpos
      refine ⟨i + 1, by simp [hi], ?_⟩
      rw [List.eraseIdx_cons_succ, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        mul_assoc, heq]

/-- Si una palabra tiene más letras que inversiones, hay una palabra más corta con el mismo
producto. -/
lemma deletion (l : List ι) (hl : ∀ i ∈ l, i ∈ b.support)
    (hlt : ninv P b (l.map P.reflection).prod < l.length) :
    ∃ l' : List ι, l'.length < l.length ∧ (∀ i ∈ l', i ∈ b.support) ∧
      (l'.map P.reflection).prod = (l.map P.reflection).prod := by
  classical
  induction l using List.reverseRecOn with
  | nil => simp at hlt
  | append_singleton l c ih =>
    have hl' : ∀ i ∈ l, i ∈ b.support := fun i hi => hl i (List.mem_append_left _ hi)
    have hc : c ∈ b.support := hl c (List.mem_append_right _ (List.mem_singleton_self c))
    have hprod : ((l ++ [c]).map P.reflection).prod =
        (l.map P.reflection).prod * P.reflection c := by
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    by_cases hlt' : ninv P b (l.map P.reflection).prod < l.length
    · obtain ⟨l', hl'len, hl'S, heq⟩ := ih hl' hlt'
      refine ⟨l' ++ [c], by simp; omega, ?_, ?_⟩
      · intro i hi
        rcases List.mem_append.1 hi with h | h
        · exact hl'S i h
        · rw [List.mem_singleton] at h
          exact h ▸ hc
      · rw [hprod, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
          heq]
    · have hle := ninv_wd_le P b l hl'
      have h4 := ninv_mul_reflection P b (wd_root P l) hc
      rw [hprod, List.length_append, List.length_singleton] at hlt
      have hneg : ¬ IsPositive P b ((l.map P.reflection).prod (P.root c)) := by
        intro hpos
        simp only [hpos, ↓reduceIte] at h4
        omega
      obtain ⟨i, hi, hex⟩ := exchange P b l hl' hc hneg
      refine ⟨l.eraseIdx i, ?_, ?_, ?_⟩
      · rw [List.length_eraseIdx_of_lt hi, List.length_append, List.length_singleton]
        omega
      · intro j hj
        exact hl' j (List.mem_of_mem_eraseIdx hj)
      · rw [hprod, hex]

/-- `ℓ(w) = n(w)`: la longitud de Coxeter es el número de inversiones. -/
theorem len_eq_ninv {w : M ≃ₗ[ℂ] M} (hw : w ∈ weylSub P (b.support : Set ι)) :
    len P b w = ninv P b w := by
  obtain ⟨l, hl, hlS, rfl⟩ := len_spec P b hw
  apply le_antisymm
  · by_contra h
    rw [not_le, ← hl] at h
    obtain ⟨l', hl'len, hl'S, heq⟩ := deletion P b l hlS h
    have := len_le P b l' hl'S
    rw [heq] at this
    omega
  · rw [← hl]
    exact ninv_wd_le P b l hlS

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma len_inv_le {w : M ≃ₗ[ℂ] M} (hw : w ∈ weylSub P (b.support : Set ι)) :
    len P b w⁻¹ ≤ len P b w := by
  obtain ⟨l, hl, hlS, rfl⟩ := len_spec P b hw
  rw [← prod_reverse_eq_inv, ← hl]
  simpa using len_le P b l.reverse (fun i hi => hlS i (List.mem_reverse.1 hi))

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma len_inv {w : M ≃ₗ[ℂ] M} (hw : w ∈ weylSub P (b.support : Set ι)) :
    len P b w⁻¹ = len P b w :=
  le_antisymm (len_inv_le P b hw) (by simpa using len_inv_le P b (inv_mem hw))

open Classical in
/-- `ℓ(s_a v) = ℓ(v) ± 1`, con signo `+` si y sólo si `v⁻¹(α_a) > 0`. -/
lemma len_reflection_mul {v : M ≃ₗ[ℂ] M} (hv : v ∈ weylSub P (b.support : Set ι)) {a : ι}
    (ha : a ∈ b.support) :
    len P b (P.reflection a * v) + (if IsPositive P b (v.symm (P.root a)) then 0 else 1) =
      len P b v + (if IsPositive P b (v.symm (P.root a)) then 1 else 0) := by
  have hva : P.reflection a * v ∈ weylSub P (b.support : Set ι) :=
    mul_mem (Subgroup.subset_closure ⟨a, ha, rfl⟩) hv
  have hvi : v⁻¹ ∈ weylSub P (b.support : Set ι) := inv_mem hv
  rw [← len_inv P b hva, ← len_inv P b hv, mul_inv_rev, reflection_inv,
    len_eq_ninv P b (mul_mem hvi (Subgroup.subset_closure ⟨a, ha, rfl⟩)),
    len_eq_ninv P b hvi]
  exact ninv_mul_reflection P b (mem_weylSub_root P hvi) ha

/-- Caracterización de `^J W`: `v ∈ ^J W ↔ v ∈ W ∧ v⁻¹(α_a) > 0` para todo `a ∈ J`. -/
theorem mem_minReps_iff {J : Set ι} (hJ : J ⊆ b.support) (v : M ≃ₗ[ℂ] M) :
    v ∈ minReps P b J ↔
      v ∈ weylSub P Set.univ ∧ ∀ a ∈ J, IsPositive P b (v.symm (P.root a)) := by
  classical
  constructor
  · rintro ⟨hvW, hv⟩
    refine ⟨hvW, fun a haJ => ?_⟩
    have hvW' : v ∈ weylSub P (b.support : Set ι) := by rwa [weylSub_support P b]
    have h := len_reflection_mul P b hvW' (hJ haJ)
    rw [hv a haJ] at h
    by_contra hneg
    simp only [hneg, ↓reduceIte] at h
    omega
  · rintro ⟨hvW, hv⟩
    refine ⟨hvW, fun a haJ => ?_⟩
    have hvW' : v ∈ weylSub P (b.support : Set ι) := by rwa [weylSub_support P b]
    have h := len_reflection_mul P b hvW' (hJ haJ)
    simp only [hv a haJ, ↓reduceIte] at h
    omega

end LongitudInversiones

/-! ### Subgrupos parabólicos y representantes minimales -/

section Parabolico

variable (P : RootPairing ι ℂ M N) (b : P.Base)

/-- Coordenadas enteras de los elementos de `ℤJ`. -/
lemma closure_int_repr {J : Set ι} (hJ : J ⊆ b.support) {m : M}
    (hm : m ∈ AddSubgroup.closure (P.root '' J)) :
    ∃ z : ι → ℤ, (∀ j, j ∉ J → z j = 0) ∧ m = ∑ j ∈ b.support, z j • P.root j := by
  classical
  induction hm using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨Pi.single j 1, fun k hk => ?_, ?_⟩
    · have : k ≠ j := fun h => hk (h ▸ hj)
      simp [this]
    · rw [Finset.sum_eq_single_of_mem j (hJ hj)]
      · simp
      · intro k _ hk
        simp [hk]
  | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, rfl⟩ := hy
    exact ⟨c + d, fun k hk => by simp [hc k hk, hd k hk],
      by simp [add_smul, Finset.sum_add_distrib]⟩
  | neg x _ hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    exact ⟨-c, fun k hk => by simp [hc k hk], by simp [neg_smul, Finset.sum_neg_distrib]⟩

/-- Unicidad de las coordenadas respecto de las raíces simples. -/
lemma coeff_eq {f g : ι → ℤ}
    (h : ∑ j ∈ b.support, f j • P.root j = ∑ j ∈ b.support, g j • P.root j) :
    ∀ j ∈ b.support, f j = g j := by
  intro j hj
  rw [← Finset.sum_coe_sort b.support, ← Finset.sum_coe_sort b.support] at h
  have aux := Fintype.linearIndependent_iffₛ.mp (b.linearIndepOn_root.restrict_scalars' ℤ)
    (f ∘ (↑)) (g ∘ (↑)) (by simpa using h) ⟨j, hj⟩
  simpa using aux

/-- `W_J` conserva `ℤJ ∩ Φ`. -/
lemma wd_mem_closure {J : Set ι} [P.IsCrystallographic] (l : List ι) (hl : ∀ i ∈ l, i ∈ J)
    (k : ι) (hk : P.root k ∈ AddSubgroup.closure (P.root '' J)) :
    (l.map P.reflection).prod (P.root k) ∈ AddSubgroup.closure (P.root '' J) := by
  induction l with
  | nil => simpa using hk
  | cons a l ih =>
    have ha : a ∈ J := hl a (List.mem_cons_self ..)
    have hl' : ∀ i ∈ l, i ∈ J := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    obtain ⟨k', hk'⟩ := wd_root P l k
    have h1 := ih hl'
    rw [hk'] at h1
    have hamem : P.root a ∈ AddSubgroup.closure (P.root '' J) :=
      AddSubgroup.subset_closure ⟨a, ha, rfl⟩
    rw [List.map_cons, List.prod_cons, mul_apply', hk', P.reflection_apply_root' ℤ]
    exact sub_mem h1 (zsmul_mem hamem _)

lemma mem_closure_of_mem_weylSub {J : Set ι} [P.IsCrystallographic] {g : M ≃ₗ[ℂ] M}
    (hg : g ∈ weylSub P J) (k : ι) (hk : P.root k ∈ AddSubgroup.closure (P.root '' J)) :
    g (P.root k) ∈ AddSubgroup.closure (P.root '' J) := by
  obtain ⟨l, hl, rfl⟩ := exists_word P hg
  exact wd_mem_closure P l hl k hk

variable [Fintype ι] [P.IsCrystallographic] [P.IsReduced]

/-- `W_J` conserva las raíces positivas que no están en `ℤJ`. -/
lemma wd_pos_out {J : Set ι} (hJ : J ⊆ b.support) (l : List ι) (hl : ∀ i ∈ l, i ∈ J)
    (k : ι) (hk : IsPositive P b (P.root k))
    (hkJ : P.root k ∉ AddSubgroup.closure (P.root '' J)) :
    IsPositive P b ((l.map P.reflection).prod (P.root k)) ∧
      (l.map P.reflection).prod (P.root k) ∉ AddSubgroup.closure (P.root '' J) := by
  induction l with
  | nil => simpa using ⟨hk, hkJ⟩
  | cons a l ih =>
    have ha : a ∈ J := hl a (List.mem_cons_self ..)
    have hl' : ∀ i ∈ l, i ∈ J := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    obtain ⟨k', hk'⟩ := wd_root P l k
    obtain ⟨h1, h2⟩ := ih hl'
    rw [hk'] at h1 h2
    rw [List.map_cons, List.prod_cons, mul_apply', hk', ← root_reflectionPerm]
    have hka : k' ≠ a := by
      rintro rfl
      exact h2 (AddSubgroup.subset_closure ⟨k', ha, rfl⟩)
    have hka' : k' ≠ negIdx P a := by
      rintro rfl
      rw [root_negIdx, isPositive_neg_root_iff] at h1
      exact h1 (isPositive_simple P b (hJ ha))
    refine ⟨(isPositive_reflectionPerm_iff P b (hJ ha) hka hka').2 h1, fun h3 => h2 ?_⟩
    have := wd_mem_closure P [a] (by simpa using ha) _ h3
    simpa [root_reflectionPerm] using this

/-- Si `v ∈ ^J W`, entonces `v⁻¹(Φ_J^+) ⊆ Φ^+`. -/
lemma pos_of_minReps {J : Set ι} (hJ : J ⊆ b.support) {v : M ≃ₗ[ℂ] M}
    (hv : v ∈ minReps P b J) {k : ι} (hkJ : P.root k ∈ AddSubgroup.closure (P.root '' J))
    (hk : IsPositive P b (P.root k)) : IsPositive P b (v.symm (P.root k)) := by
  classical
  have hvJ := ((mem_minReps_iff P b hJ v).1 hv).2
  obtain ⟨c, hc⟩ := closure_nat_repr' P b _ hk
  obtain ⟨z, hz, hz'⟩ := closure_int_repr P b hJ hkJ
  have hcz : ∀ j ∈ b.support, (c j : ℤ) = z j := by
    refine coeff_eq P b ?_
    rw [← hz']
    rw [hc]
    simp [natCast_zsmul]
  rw [hc, map_sum]
  refine AddSubmonoid.sum_mem _ fun j hj => ?_
  rw [map_nsmul]
  by_cases hjJ : j ∈ J
  · exact AddSubmonoid.nsmul_mem _ (hvJ j hjJ) _
  · have h0 : c j = 0 := by
      have := hcz j hj
      rw [hz j hjJ] at this
      exact_mod_cast this
    rw [h0, zero_smul]
    exact zero_mem _

/-- Para `v ∈ ^J W` y `H = 𝔟`, el espacio de Hessenberg `H_v` del Levi es `𝔟 ∩ 𝔩_J`. -/
lemma leviHess_borel {J : Set ι} (hJ : J ⊆ b.support) {v : M ≃ₗ[ℂ] M}
    (hv : v ∈ minReps P b J) : leviHess P b (∅ : Set ι) J v = ∅ := by
  ext k
  simp only [leviHess, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hkJ hneg hpos
  rcases hpos with hpos | ⟨m, hm, -⟩
  · have h1 : P.root (negIdx P k) ∈ AddSubgroup.closure (P.root '' J) := by
      rw [root_negIdx]
      exact neg_mem hkJ
    have h2 : IsPositive P b (P.root (negIdx P k)) := by
      rw [root_negIdx, isPositive_neg_root_iff]
      exact hneg
    have h3 := pos_of_minReps P b hJ hv h1 h2
    obtain ⟨k', hk'⟩ := mem_weylSub_root P (inv_mem hv.1) k
    have hk'' : v.symm (P.root k) = P.root k' := hk'
    rw [root_negIdx, map_neg, hk'', isPositive_neg_root_iff] at h3
    rw [hk''] at hpos
    exact h3 hpos
  · exact hm

/-- Unicidad en `W = W_J · ^J W`. -/
lemma minReps_unique {J : Set ι} (hJ : J ⊆ b.support) {v v' g : M ≃ₗ[ℂ] M}
    (hv : v ∈ minReps P b J) (hv' : v' ∈ minReps P b J) (hg : g ∈ weylSub P J)
    (h : v' = g * v) : g = 1 := by
  classical
  have hgΔ : g⁻¹ ∈ weylSub P (b.support : Set ι) :=
    inv_mem (Subgroup.closure_mono (Set.image_mono hJ) hg)
  have hgi : g⁻¹ ∈ weylSub P J := inv_mem hg
  have hn : ninv P b g⁻¹ = 0 := by
    unfold ninv
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hcond
    swap
    · rfl
    exfalso
    obtain ⟨hk, hgk⟩ := hcond
    by_cases hkJ : P.root k ∈ AddSubgroup.closure (P.root '' J)
    · obtain ⟨k', hk'⟩ := mem_weylSub_root P hgi k
      rw [hk'] at hgk
      have hk'J : P.root k' ∈ AddSubgroup.closure (P.root '' J) := by
        rw [← hk']
        exact mem_closure_of_mem_weylSub P hgi k hkJ
      -- `v'⁻¹ α_k = v⁻¹ α_{k'}` es positiva, pero `-α_{k'} ∈ Φ_J^+` da `v⁻¹ α_{k'} < 0`.
      have h1 := pos_of_minReps P b hJ hv' hkJ hk
      have h2 : v'.symm (P.root k) = v.symm (P.root k') := by
        rw [h, ← hk']
        rfl
      have h3 : IsPositive P b (P.root (negIdx P k')) := by
        rw [root_negIdx, isPositive_neg_root_iff]
        exact hgk
      have h4 : P.root (negIdx P k') ∈ AddSubgroup.closure (P.root '' J) := by
        rw [root_negIdx]
        exact neg_mem hk'J
      have h5 := pos_of_minReps P b hJ hv h4 h3
      obtain ⟨k'', hk''⟩ := mem_weylSub_root P (inv_mem hv.1) k'
      have hk3 : v.symm (P.root k') = P.root k'' := hk''
      rw [root_negIdx, map_neg, hk3, isPositive_neg_root_iff] at h5
      rw [h2, hk3] at h1
      exact h5 h1
    · obtain ⟨l, hl, hlg⟩ := exists_word P hgi
      have := (wd_pos_out P b hJ l hl k hk hkJ).1
      rw [hlg] at this
      exact hgk this
  have hlen : len P b g⁻¹ = 0 := by rw [len_eq_ninv P b hgΔ, hn]
  obtain ⟨l, hl, -, hlg⟩ := len_spec P b hgΔ
  rw [hlen, List.length_eq_zero_iff] at hl
  subst hl
  have : g⁻¹ = 1 := by simpa using hlg.symm
  exact inv_eq_one.1 this

/-- Existencia en `W = W_J · ^J W`. -/
lemma exists_minReps_factor {J : Set ι} (hJ : J ⊆ b.support) {x : M ≃ₗ[ℂ] M}
    (hx : x ∈ weylSub P Set.univ) :
    ∃ u ∈ weylSub P J, ∃ v ∈ minReps P b J, x = u * v := by
  classical
  have hJW : weylSub P J ≤ weylSub P Set.univ :=
    Subgroup.closure_mono (Set.image_mono (Set.subset_univ J))
  let S : Set ℕ := {n | ∃ u ∈ weylSub P J, len P b (u * x) = n}
  have hS : S.Nonempty := ⟨_, 1, one_mem _, rfl⟩
  obtain ⟨u₀, hu₀, hlen⟩ := Nat.sInf_mem hS
  have hmin : ∀ u ∈ weylSub P J, len P b (u₀ * x) ≤ len P b (u * x) := by
    intro u hu
    rw [hlen]
    exact Nat.sInf_le ⟨u, hu, rfl⟩
  have hvW : u₀ * x ∈ weylSub P Set.univ := mul_mem (hJW hu₀) hx
  refine ⟨u₀⁻¹, inv_mem hu₀, u₀ * x, ?_, by group⟩
  rw [mem_minReps_iff P b hJ]
  refine ⟨hvW, fun a ha => ?_⟩
  by_contra hneg
  have hvW' : u₀ * x ∈ weylSub P (b.support : Set ι) := by rwa [weylSub_support P b]
  have h1 := len_reflection_mul P b hvW' (hJ ha)
  simp only [hneg, ↓reduceIte] at h1
  have h2 := hmin (P.reflection a * u₀)
    (mul_mem (Subgroup.subset_closure ⟨a, ha, rfl⟩) hu₀)
  rw [mul_assoc] at h2
  omega

end Parabolico

/-! ### El caso `H = 𝔟` (`Φ_H^- = ∅`) para todo `J` -/

section CasoBorel

variable (P : RootPairing ι ℂ M N) (b : P.Base)

lemma cohEmptyZero_mk (G : Subgroup (M ≃ₗ[ℂ] M)) (q : gkmDeg P G (∅ : Set ι) 0) (u : G) :
    cohEmptyZero P G (Submodule.Quotient.mk q) u = SymmetricAlgebra.algebraMapInv (q.1 u) :=
  rfl

/-- En grado `0` y sin aristas, la acción punto es la traslación a la izquierda en `ℂ^G`. -/
lemma cohEmptyZero_cohAct (G : Subgroup (M ≃ₗ[ℂ] M)) (g : G) (c : Coh P G (∅ : Set ι) 0)
    (u : G) : cohEmptyZero P G (cohAct P G ∅ 0 g c) u = cohEmptyZero P G c (g⁻¹ * u) := by
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨c₀, hc₀⟩ := mem_polDeg_zero.1 ((Submodule.mem_pi.1 q.2.2) (g⁻¹ * u) (Set.mem_univ _))
  show SymmetricAlgebra.algebraMapInv (polAct (g : M ≃ₗ[ℂ] M) (q.1 (g⁻¹ * u))) =
    SymmetricAlgebra.algebraMapInv (q.1 (g⁻¹ * u))
  rw [← hc₀, AlgHom.commutes]

variable [Fintype ι] [P.IsCrystallographic] [P.IsReduced]

/-- **Caso `H = 𝔟`** (`Φ_H^- = ∅`) de la conjetura, para todo `J ⊆ Δ` y todo `j`. -/
theorem conclusion_borel {J : Set ι} (hJ : J ⊆ b.support) (j : ℕ) :
    ∃ e : Coh P (weylSub P Set.univ) (∅ : Set ι) j ≃ₗ[ℂ]
        ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b (∅ : Set ι) v ≤ j}) →
          Coh P (weylSub P J) (leviHess P b (∅ : Set ι) J v.1)
            (j - ellH P b (∅ : Set ι) v.1)),
      ∀ (x : weylSub P J) (c : Coh P (weylSub P Set.univ) (∅ : Set ι) j) v,
        e (cohAct P (weylSub P Set.univ) (∅ : Set ι) j (inclJ P J x) c) v =
          cohAct P (weylSub P J) (leviHess P b (∅ : Set ι) J v.1)
            (j - ellH P b (∅ : Set ι) v.1) x (e c v) := by
  classical
  have : Module.IsReflexive ℂ M := .of_isPerfPair P.toLinearMap
  have hJW : weylSub P J ≤ weylSub P Set.univ :=
    Subgroup.closure_mono (Set.image_mono (Set.subset_univ J))
  let V := {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b (∅ : Set ι) v ≤ j}
  have hell : ∀ v : M ≃ₗ[ℂ] M, ellH P b (∅ : Set ι) v = 0 := fun v => by simp [ellH]
  have hE : ∀ v : V, (∅ : Set ι) = leviHess P b (∅ : Set ι) J v.1 :=
    fun v => (leviHess_borel P b hJ v.2.1).symm
  have hk : ∀ v : V, j = j - ellH P b (∅ : Set ι) v.1 := fun v => by rw [hell, Nat.sub_zero]
  let T : ∀ v : V, Coh P (weylSub P J) (∅ : Set ι) j ≃ₗ[ℂ]
      Coh P (weylSub P J) (leviHess P b (∅ : Set ι) J v.1) (j - ellH P b (∅ : Set ι) v.1) :=
    fun v => cohCongr P rfl (hE v) (hk v)
  suffices h : ∃ e' : Coh P (weylSub P Set.univ) (∅ : Set ι) j ≃ₗ[ℂ]
      (V → Coh P (weylSub P J) (∅ : Set ι) j),
      ∀ (x : weylSub P J) c v, e' (cohAct P (weylSub P Set.univ) ∅ j (inclJ P J x) c) v =
        cohAct P (weylSub P J) ∅ j x (e' c v) by
    obtain ⟨e', he'⟩ := h
    refine ⟨e'.trans (LinearEquiv.piCongrRight T), fun x c v => ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, LinearEquiv.trans_apply,
      LinearEquiv.piCongrRight_apply, he']
    exact cohCongr_cohAct P rfl (hE v) (hk v) (x : M ≃ₗ[ℂ] M) x.2 x.2 (e' c v)
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    -- `W_J × ^J W ≅ W`, `(u, v) ↦ u v`.
    let m : V × weylSub P J → weylSub P Set.univ :=
      fun p => ⟨p.2.1 * p.1.1, mul_mem (hJW p.2.2) p.1.2.1.1⟩
    have hm : Function.Bijective m := by
      constructor
      · rintro ⟨v, u⟩ ⟨v', u'⟩ h
        have h' : u.1 * v.1 = u'.1 * v'.1 := congrArg Subtype.val h
        have hg := minReps_unique P b hJ v.2.1 v'.2.1 (g := u'.1⁻¹ * u.1)
          (mul_mem (inv_mem u'.2) u.2)
          (by rw [mul_assoc, h', ← mul_assoc, inv_mul_cancel, one_mul])
        have hu : u = u' := Subtype.ext (inv_mul_eq_one.1 hg).symm
        subst hu
        have hv : v = v' := Subtype.ext (mul_left_cancel h')
        rw [hv]
      · rintro ⟨x, hx⟩
        obtain ⟨u, hu, v, hv, rfl⟩ := exists_minReps_factor P b hJ hx
        exact ⟨(⟨v, hv, by rw [hell]⟩, ⟨u, hu⟩), rfl⟩
    let mE : V × weylSub P J ≃ weylSub P Set.univ := Equiv.ofBijective m hm
    let Φ : (weylSub P Set.univ → ℂ) ≃ₗ[ℂ] (V → weylSub P J → ℂ) :=
      (LinearEquiv.funCongrLeft ℂ ℂ mE).trans (LinearEquiv.curry ℂ ℂ V (weylSub P J))
    have hΦ : ∀ f v u, Φ f v u = f (m (v, u)) := fun _ _ _ => rfl
    let e' : Coh P (weylSub P Set.univ) (∅ : Set ι) 0 ≃ₗ[ℂ]
        (V → Coh P (weylSub P J) (∅ : Set ι) 0) :=
      (cohEmptyZero P (weylSub P Set.univ)).trans
        (Φ.trans (LinearEquiv.piCongrRight fun _ => (cohEmptyZero P (weylSub P J)).symm))
    have he' : ∀ c v u, cohEmptyZero P (weylSub P J) (e' c v) u =
        cohEmptyZero P (weylSub P Set.univ) c (m (v, u)) := by
      intro c v u
      simp only [e', LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
        LinearEquiv.apply_symm_apply, hΦ]
    refine ⟨e', fun x c v => ?_⟩
    apply (cohEmptyZero P (weylSub P J)).injective
    funext u
    rw [he', cohEmptyZero_cohAct, cohEmptyZero_cohAct, he']
    congr 1
  · have : Subsingleton (Coh P (weylSub P Set.univ) (∅ : Set ι) j) :=
      coh_empty_subsingleton P _ hj
    have : Subsingleton (Coh P (weylSub P J) (∅ : Set ι) j) := coh_empty_subsingleton P _ hj
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun x c v => Subsingleton.elim _ _⟩

end CasoBorel

/-! ### La longitud de Hessenberg en las coclases (Lema 3.3 de la prueba escrita) -/

section LongitudHessenberg

variable (P : RootPairing ι ℂ M N) (b : P.Base) [Fintype ι] [P.IsCrystallographic]
  [P.IsReduced]

/-- La permutación de las raíces inducida por `w ∈ W`. -/
def wperm {S : Set ι} {w : M ≃ₗ[ℂ] M} (hw : w ∈ weylSub P S) : ι ≃ ι :=
  Equiv.ofBijective (fun i => (mem_weylSub_root P hw i).choose)
    (Finite.injective_iff_bijective.1 fun i j h => by
      have hi := (mem_weylSub_root P hw i).choose_spec
      have hj := (mem_weylSub_root P hw j).choose_spec
      rw [h, ← hj] at hi
      exact P.root.injective (w.injective hi))

omit [P.IsCrystallographic] [P.IsReduced] in
lemma root_wperm {S : Set ι} {w : M ≃ₗ[ℂ] M} (hw : w ∈ weylSub P S) (i : ι) :
    P.root (wperm P hw i) = w (P.root i) :=
  (mem_weylSub_root P hw i).choose_spec.symm

omit [P.IsCrystallographic] [P.IsReduced] in
open Classical in
lemma ellH_eq_sum (E : Set ι) (w : M ≃ₗ[ℂ] M) :
    ellH P b E w = ∑ i, if i ∈ E ∧ IsPositive P b (w (P.root i)) then 1 else 0 := by
  rw [ellH, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]

/-- `W_J` conserva el signo de las raíces que no están en `ℤJ`. -/
lemma pos_iff_of_not_mem {J : Set ι} (hJ : J ⊆ b.support) {u : M ≃ₗ[ℂ] M}
    (hu : u ∈ weylSub P J) (k : ι) (hkJ : P.root k ∉ AddSubgroup.closure (P.root '' J)) :
    IsPositive P b (u (P.root k)) ↔ IsPositive P b (P.root k) := by
  obtain ⟨l, hl, rfl⟩ := exists_word P hu
  constructor
  · intro h
    by_contra hk
    have h1 : IsPositive P b (P.root (negIdx P k)) := by
      rw [root_negIdx, isPositive_neg_root_iff]
      exact hk
    have h2 : P.root (negIdx P k) ∉ AddSubgroup.closure (P.root '' J) := by
      rw [root_negIdx]
      intro h3
      exact hkJ (by simpa using neg_mem h3)
    have h4 := (wd_pos_out P b hJ l hl _ h1 h2).1
    obtain ⟨k', hk'⟩ := wd_root P l k
    rw [root_negIdx, map_neg, hk', isPositive_neg_root_iff] at h4
    rw [hk'] at h
    exact h4 h
  · intro h
    exact (wd_pos_out P b hJ l hl k h hkJ).1

/-- Descripción de `Φ_{H_v}^-` para `v ∈ ^J W`: `γ = v(β)` con `β ∈ Φ_H^-` y `v(β) ∈ ℤJ`. -/
lemma mem_leviHess_wperm {ΦH J : Set ι} (hH : IsHessenberg P b ΦH) (hJ : J ⊆ b.support)
    {v : M ≃ₗ[ℂ] M} (hv : v ∈ minReps P b J) (i : ι) :
    wperm P hv.1 i ∈ leviHess P b ΦH J v ↔
      i ∈ ΦH ∧ v (P.root i) ∈ AddSubgroup.closure (P.root '' J) := by
  have hk : P.root (wperm P hv.1 i) = v (P.root i) := root_wperm P hv.1 i
  have hsymm : v.symm (P.root (wperm P hv.1 i)) = P.root i := by
    rw [hk, LinearEquiv.symm_apply_apply]
  simp only [leviHess, Set.mem_ofPred_eq, hsymm]
  constructor
  · rintro ⟨hJ', hneg, hpos | ⟨m, hm, hmi⟩⟩
    · exfalso
      have h1 : P.root (negIdx P (wperm P hv.1 i)) ∈ AddSubgroup.closure (P.root '' J) := by
        rw [root_negIdx]
        exact neg_mem hJ'
      have h2 : IsPositive P b (P.root (negIdx P (wperm P hv.1 i))) := by
        rw [root_negIdx, isPositive_neg_root_iff]
        exact hneg
      have h3 := pos_of_minReps P b hJ hv h1 h2
      rw [root_negIdx, map_neg, hsymm, isPositive_neg_root_iff] at h3
      exact h3 hpos
    · have : m = i := P.root.injective hmi
      subst this
      exact ⟨hm, hk ▸ hJ'⟩
  · rintro ⟨hi, hJ'⟩
    refine ⟨hk ▸ hJ', fun hpos => ?_, Or.inr ⟨i, hi, rfl⟩⟩
    have := pos_of_minReps P b hJ hv (hk ▸ hJ') hpos
    rw [hsymm] at this
    exact hH.1 i hi this

/-- **Lema 3.3(c)**: `ℓ_H(uv) = ℓ_H(v) + ℓ_{H_v}(u)` para `u ∈ W_J` y `v ∈ ^J W`. -/
theorem ellH_mul {ΦH J : Set ι} (hH : IsHessenberg P b ΦH) (hJ : J ⊆ b.support)
    {u v : M ≃ₗ[ℂ] M} (hu : u ∈ weylSub P J) (hv : v ∈ minReps P b J) :
    ellH P b ΦH (u * v) = ellH P b ΦH v + ellH P b (leviHess P b ΦH J v) u := by
  classical
  rw [ellH_eq_sum, ellH_eq_sum, ellH_eq_sum,
    ← Equiv.sum_comp (wperm P hv.1)
      (fun k => if k ∈ leviHess P b ΦH J v ∧ IsPositive P b (u (P.root k)) then 1 else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mem_leviHess_wperm P b hH hJ hv, root_wperm, mul_apply']
  by_cases hi : i ∈ ΦH
  · obtain ⟨k, hk⟩ := mem_weylSub_root P hv.1 i
    by_cases hA : v (P.root i) ∈ AddSubgroup.closure (P.root '' J)
    · have hnp : ¬ IsPositive P b (v (P.root i)) := by
        intro hp
        have := pos_of_minReps P b hJ hv (k := k) (by rw [← hk]; exact hA)
          (by rw [← hk]; exact hp)
        rw [← hk, LinearEquiv.symm_apply_apply] at this
        exact hH.1 i hi this
      simp [hi, hA, hnp]
    · have hiff := pos_iff_of_not_mem P b hJ hu k (by rw [← hk]; exact hA)
      rw [← hk] at hiff
      simp [hi, hA, hiff]
  · simp [hi]

/-- `^J W × W_J ≅ W`, `(v, u) ↦ u v`. -/
def factorEquiv {J : Set ι} (hJ : J ⊆ b.support) :
    {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J} × weylSub P J ≃ weylSub P Set.univ :=
  Equiv.ofBijective
    (fun p => ⟨p.2.1 * p.1.1,
      mul_mem (Subgroup.closure_mono (Set.image_mono (Set.subset_univ J)) p.2.2) p.1.2.1⟩)
    ⟨by
      rintro ⟨v, u⟩ ⟨v', u'⟩ h
      have h' : u.1 * v.1 = u'.1 * v'.1 := congrArg Subtype.val h
      have hg := minReps_unique P b hJ v.2 v'.2 (g := u'.1⁻¹ * u.1)
        (mul_mem (inv_mem u'.2) u.2)
        (by rw [mul_assoc, h', ← mul_assoc, inv_mul_cancel, one_mul])
      have hu : u = u' := Subtype.ext (inv_mul_eq_one.1 hg).symm
      subst hu
      have hv : v = v' := Subtype.ext (mul_left_cancel h')
      rw [hv],
    by
      rintro ⟨x, hx⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := exists_minReps_factor P b hJ hx
      exact ⟨(⟨v, hv⟩, ⟨u, hu⟩), rfl⟩⟩

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma natCard_subgroup_filter (G : Subgroup (M ≃ₗ[ℂ] M)) [Fintype G]
    (Q : (M ≃ₗ[ℂ] M) → Prop) [DecidablePred Q] :
    Nat.card {u : M ≃ₗ[ℂ] M // u ∈ G ∧ Q u} = ∑ u : G, if Q u.1 then 1 else 0 := by
  rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Lema 3.3(d)** en forma de recuento:
`#{x ∈ W : ℓ_H(x) = j} = ∑_{v ∈ ^J W} #{u ∈ W_J : ℓ_H(v) + ℓ_{H_v}(u) = j}`. -/
theorem card_ellH_eq {ΦH J : Set ι} (hH : IsHessenberg P b ΦH) (hJ : J ⊆ b.support) (j : ℕ)
    [Fintype {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J}] :
    Nat.card {x : M ≃ₗ[ℂ] M // x ∈ weylSub P Set.univ ∧ ellH P b ΦH x = j} =
      ∑ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J},
        Nat.card {u : M ≃ₗ[ℂ] M // u ∈ weylSub P J ∧
          ellH P b ΦH v.1 + ellH P b (leviHess P b ΦH J v.1) u = j} := by
  classical
  let : Fintype (weylSub P J) := Fintype.ofFinite _
  let : Fintype (weylSub P Set.univ) := Fintype.ofFinite _
  rw [natCard_subgroup_filter, ← Equiv.sum_comp (factorEquiv P b hJ), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [natCard_subgroup_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  have : ((factorEquiv P b hJ (v, u) : weylSub P Set.univ) : M ≃ₗ[ℂ] M) = u.1 * v.1 := rfl
  rw [this, ellH_mul P b hH hJ u.2 v.2]

/-- Igualdad de dimensiones (versión no equivariante de la conjetura), **suponiendo** la fórmula
de Betti del modelo GKM para `(W, Φ_H^-)` en grado `j` y para cada Levi `(W_J, Φ_{H_v}^-)`. -/
theorem finrank_eq_of_betti {ΦH J : Set ι} (hH : IsHessenberg P b ΦH) (hJ : J ⊆ b.support)
    (j : ℕ)
    (hW : Module.finrank ℂ (Coh P (weylSub P Set.univ) ΦH j) =
      Nat.card {x : M ≃ₗ[ℂ] M // x ∈ weylSub P Set.univ ∧ ellH P b ΦH x = j})
    (hL : ∀ v ∈ minReps P b J, ∀ k,
      Module.finrank ℂ (Coh P (weylSub P J) (leviHess P b ΦH J v) k) =
        Nat.card {u : M ≃ₗ[ℂ] M // u ∈ weylSub P J ∧ ellH P b (leviHess P b ΦH J v) u = k}) :
    Module.finrank ℂ (Coh P (weylSub P Set.univ) ΦH j) =
      Module.finrank ℂ ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}) →
        Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1)) := by
  classical
  have : Module.IsReflexive ℂ M := .of_isPerfPair P.toLinearMap
  let R := {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J}
  let V := {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}
  have : Finite R := Finite.of_injective (fun v : R => (⟨v.1, v.2.1⟩ : weylSub P Set.univ))
    (fun a b h => by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h)
  let : Fintype R := Fintype.ofFinite R
  have : Finite V := Finite.of_injective (fun v : V => (⟨v.1, v.2.1⟩ : R))
    (fun a b h => by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h)
  let : Fintype V := Fintype.ofFinite V
  have : ∀ v : V, Module.Free ℂ (Coh P (weylSub P J) (leviHess P b ΦH J v.1)
      (j - ellH P b ΦH v.1)) := fun v => Module.Free.of_divisionRing ℂ _
  rw [hW, card_ellH_eq P b hH hJ j, Module.finrank_pi_fintype]
  have hzero : ∀ v : R, ¬ ellH P b ΦH v.1 ≤ j →
      Nat.card {u : M ≃ₗ[ℂ] M // u ∈ weylSub P J ∧
        ellH P b ΦH v.1 + ellH P b (leviHess P b ΦH J v.1) u = j} = 0 := by
    intro v hv
    rw [Nat.card_eq_zero]
    left
    exact ⟨fun u => hv (by have := u.2.2; omega)⟩
  have h0 : ∑ i : {v : R // ¬ ellH P b ΦH v.1 ≤ j},
      Nat.card {u : M ≃ₗ[ℂ] M // u ∈ weylSub P J ∧
        ellH P b ΦH i.1.1 + ellH P b (leviHess P b ΦH J i.1.1) u = j} = 0 :=
    Finset.sum_eq_zero (fun v _ => hzero v.1 v.2)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : R => ellH P b ΦH v.1 ≤ j), h0, add_zero]
  let eV : V ≃ {v : R // ellH P b ΦH v.1 ≤ j} :=
    { toFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      invFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eV]
  refine Finset.sum_congr rfl fun v _ => ?_
  show Nat.card {u : M ≃ₗ[ℂ] M // u ∈ weylSub P J ∧
    ellH P b ΦH v.1 + ellH P b (leviHess P b ΦH J v.1) u = j} = _
  rw [hL v.1 v.2.1]
  have hle := v.2.2
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun u => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

end LongitudHessenberg

end

/-! ### Enunciados finales: instancias de `Conjetura` -/

/-- **Caso `J = Δ`** de `Conjetura`: la conclusión se cumple para `J = b.support`, para todo
sistema de raíces, todo `Φ_H^-` de Hessenberg y todo `j`. -/
theorem conjetura_J_total :
    ∀ (ι M N : Type) [Finite ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
      (s : N), (∀ i, P.toLinearMap (P.root i) s ≠ 0) →
      ∀ ΦH : Set ι, IsHessenberg P b ΦH → ∀ j : ℕ,
        ∃ e : Coh P (weylSub P Set.univ) ΦH j ≃ₗ[ℂ]
            ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b (b.support : Set ι) ∧ ellH P b ΦH v ≤ j}) →
              Coh P (weylSub P (b.support : Set ι)) (leviHess P b ΦH (b.support : Set ι) v.1)
                (j - ellH P b ΦH v.1)),
          ∀ (x : weylSub P (b.support : Set ι)) (c : Coh P (weylSub P Set.univ) ΦH j) v,
            e (cohAct P (weylSub P Set.univ) ΦH j (inclJ P (b.support : Set ι) x) c) v =
              cohAct P (weylSub P (b.support : Set ι)) (leviHess P b ΦH (b.support : Set ι) v.1)
                (j - ellH P b ΦH v.1) x (e c v) :=
  fun _ _ _ _ _ _ _ _ P _ _ b _ _ ΦH hH j => conclusion_J_total P b ΦH hH j

/-- **Caso `J = ∅`** de `Conjetura`, reducido: para cada `P`, `b`, `Φ_H^-` y `j`, la conclusión
de `Conjetura` con `J = ∅` equivale a la fórmula de Betti del modelo GKM,
`dim H^{2j}(Hess(s,H)) = #{v ∈ W : ℓ_H(v) = j}` (el Hecho A3 de la prueba escrita). -/
theorem conjetura_J_vacio_iff_betti :
    ∀ (ι M N : Type) [Finite ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      (P : RootPairing ι ℂ M N) [P.IsCrystallographic] (b : P.Base) (ΦH : Set ι) (j : ℕ),
      (∃ e : Coh P (weylSub P Set.univ) ΦH j ≃ₗ[ℂ]
          ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b (∅ : Set ι) ∧ ellH P b ΦH v ≤ j}) →
            Coh P (weylSub P (∅ : Set ι)) (leviHess P b ΦH (∅ : Set ι) v.1)
              (j - ellH P b ΦH v.1)),
        ∀ (x : weylSub P (∅ : Set ι)) (c : Coh P (weylSub P Set.univ) ΦH j) v,
          e (cohAct P (weylSub P Set.univ) ΦH j (inclJ P (∅ : Set ι) x) c) v =
            cohAct P (weylSub P (∅ : Set ι)) (leviHess P b ΦH (∅ : Set ι) v.1)
              (j - ellH P b ΦH v.1) x (e c v)) ↔
      Module.finrank ℂ (Coh P (weylSub P Set.univ) ΦH j) =
        Nat.card {v : M ≃ₗ[ℂ] M // v ∈ weylSub P Set.univ ∧ ellH P b ΦH v = j} :=
  fun _ _ _ _ _ _ _ _ P _ b ΦH j => conclusion_J_vacio_iff P b ΦH j

/-- **Caso `J = ∅`, `Φ_H^- = ∅`** (`H = 𝔟`) de `Conjetura`. -/
theorem conjetura_J_vacio_borel :
    ∀ (ι M N : Type) [Finite ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      (P : RootPairing ι ℂ M N) [P.IsCrystallographic] (b : P.Base) (j : ℕ),
      ∃ e : Coh P (weylSub P Set.univ) (∅ : Set ι) j ≃ₗ[ℂ]
          ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b (∅ : Set ι) ∧ ellH P b (∅ : Set ι) v ≤ j}) →
            Coh P (weylSub P (∅ : Set ι)) (leviHess P b (∅ : Set ι) (∅ : Set ι) v.1)
              (j - ellH P b (∅ : Set ι) v.1)),
        ∀ (x : weylSub P (∅ : Set ι)) (c : Coh P (weylSub P Set.univ) (∅ : Set ι) j) v,
          e (cohAct P (weylSub P Set.univ) (∅ : Set ι) j (inclJ P (∅ : Set ι) x) c) v =
            cohAct P (weylSub P (∅ : Set ι)) (leviHess P b (∅ : Set ι) (∅ : Set ι) v.1)
              (j - ellH P b (∅ : Set ι) v.1) x (e c v) :=
  fun _ _ _ _ _ _ _ _ P _ b j => (conclusion_J_vacio_iff P b ∅ j).2 (betti_borel P b j)

/-- **Caso `H = 𝔟`** (`Φ_H^- = ∅`) de `Conjetura`, para todo `J ⊆ Δ` y todo `j`. -/
theorem conjetura_borel :
    ∀ (ι M N : Type) [Finite ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
      (s : N), (∀ i, P.toLinearMap (P.root i) s ≠ 0) →
      ∀ (J : Set ι), J ⊆ (b.support : Set ι) → ∀ j : ℕ,
        ∃ e : Coh P (weylSub P Set.univ) (∅ : Set ι) j ≃ₗ[ℂ]
            ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b (∅ : Set ι) v ≤ j}) →
              Coh P (weylSub P J) (leviHess P b (∅ : Set ι) J v.1)
                (j - ellH P b (∅ : Set ι) v.1)),
          ∀ (x : weylSub P J) (c : Coh P (weylSub P Set.univ) (∅ : Set ι) j) v,
            e (cohAct P (weylSub P Set.univ) (∅ : Set ι) j (inclJ P J x) c) v =
              cohAct P (weylSub P J) (leviHess P b (∅ : Set ι) J v.1)
                (j - ellH P b (∅ : Set ι) v.1) x (e c v) := by
  intro ι M N _ _ _ _ _ P _ _ b _ _ J hJ j
  have := Fintype.ofFinite ι
  exact conclusion_borel P b hJ j

/-- **Versión no equivariante de `Conjetura`, condicionada al Hecho A3.** Si la fórmula de los
números de Betti del modelo GKM vale para `(W, Φ_H^-)` en grado `j` y, en todo grado, para cada
Levi `(W_J, Φ_{H_v}^-)` con `v ∈ ^J W`, entonces los dos lados de `Conjetura` son isomorfos como
espacios vectoriales. No se afirma nada sobre la acción de `W_J`, y las hipótesis de Betti no
están demostradas aquí. -/
theorem conjetura_dimensiones_de_betti :
    ∀ (ι M N : Type) [Finite ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
      (ΦH : Set ι), IsHessenberg P b ΦH → ∀ (J : Set ι), J ⊆ (b.support : Set ι) → ∀ j : ℕ,
      Module.finrank ℂ (Coh P (weylSub P Set.univ) ΦH j) =
          Nat.card {x : M ≃ₗ[ℂ] M // x ∈ weylSub P Set.univ ∧ ellH P b ΦH x = j} →
      (∀ v ∈ minReps P b J, ∀ k,
        Module.finrank ℂ (Coh P (weylSub P J) (leviHess P b ΦH J v) k) =
          Nat.card {u : M ≃ₗ[ℂ] M // u ∈ weylSub P J ∧ ellH P b (leviHess P b ΦH J v) u = k}) →
      Nonempty (Coh P (weylSub P Set.univ) ΦH j ≃ₗ[ℂ]
        ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}) →
          Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1))) := by
  intro ι M N _ _ _ _ _ P _ _ b ΦH hH J hJ j hW hL
  have := Fintype.ofFinite ι
  have : Module.IsReflexive ℂ M := .of_isPerfPair P.toLinearMap
  let V := {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}
  have : Finite V := Finite.of_injective (fun v : V => (⟨v.1, v.2.1.1⟩ : weylSub P Set.univ))
    (fun a b h => by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h)
  have : ∀ v : V, Module.Free ℂ (Coh P (weylSub P J) (leviHess P b ΦH J v.1)
      (j - ellH P b ΦH v.1)) := fun v => Module.Free.of_divisionRing ℂ _
  have : Module.Free ℂ (Coh P (weylSub P Set.univ) ΦH j) := Module.Free.of_divisionRing ℂ _
  let : Fintype V := Fintype.ofFinite V
  exact ⟨LinearEquiv.ofFinrankEq _ _ (finrank_eq_of_betti P b hH hJ j hW hL)⟩

end Conjeturas.Arxiv26100411001
