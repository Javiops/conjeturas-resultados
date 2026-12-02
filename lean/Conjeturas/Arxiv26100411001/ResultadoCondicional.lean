import Conjeturas.Arxiv26100411001.Hipotesis

/-!
# Prueba condicional de `Conjetura` (arXiv 2610.04110) a partir del Hecho A

Resultado principal: `demostracion_condicional : HechoA → Conjetura`.

`HechoA` (definido en `Hipotesis.lean`, que no se modifica) es el único ingrediente geométrico de
la prueba escrita (`casos/arxiv-2610-04110-01/prueba.md`): en el modelo GKM del enunciado afirma
que el módulo GKM es libre sobre `S = Sym(𝔱^*)` (A2) y la fórmula de los números de Betti (A3),
para `(G, B, H)` y para los Levi `(L_J, B_J, H_v)`. Aquí se formaliza el resto del argumento
(§§2–5 de la prueba escrita). Este archivo sólo depende de `Enunciado.lean` y de `Hipotesis.lean`.

## Estructura de la prueba

0. **Resultados previos** (`namespace Previo`): combinatoria de Coxeter para `RootPairing`,
   finitud del grupo de Weyl, factorización `W = W_J · ^J W` y Lema 3.3
   (`ℓ_H(uv) = ℓ_H(v) + ℓ_{H_v}(u)`), copiados de `Resultado.lean`, donde ya estaban demostrados.
1. **Graduación de `Sym(M)`** (`gradHom`, `compH`): componentes homogéneas definidas con el
   homomorfismo `ι m ↦ (ι m)·X` hacia `Sym(M)[X]`; el módulo GKM y `𝔪 · gkm` son graduados
   (`compF_mem_gkm`, `augGkmDeg_le_span`); división de homogéneos (`polDeg_of_mul_mem`).
2. **Divisibilidad en `Sym(M)`** (Lemas 2.3 y 2.4): formas lineales independientes son primas
   entre sí (`ι_dvd_of_dvd_ι_mul`, vía el endomorfismo `killHom`), y `s_δ(g) - g ∈ δ·S`
   (`ι_root_dvd_polAct_reflection_sub`).
3. **Función de orden de las coclases** (Lema 3.4): `ordF x = ∑_{α>0} h_J(xα)` es constante en
   las coclases `W_J x` y crece a lo largo de las aristas que salen de la coclase (`ordF_lt`); de
   ahí una numeración `ρ` de las coclases (`exists_orden`, `EsOrden`).
4. **Clase de Euler y Lemas 4.2–4.4** (`eul`, `eul_dvd`, `quot_mem_gkm`, `map_resv_Lev_le`): la
   restricción a la coclase `W_J v` de un elemento del nivel de `v` es `e · q` con `q` en el
   módulo GKM del Levi, con el grado desplazado en `ℓ_H(v)`; recuento por la filtración
   (`finrank_gkmDeg_le_sum`).
5. **Nakayama graduado** (Lema 2.2): de A3 salen generadores homogéneos (`exists_esGen`), que
   generan cada grado (`gkmDeg_le_range_genMap`) y, si el módulo es libre (A2), son linealmente
   independientes sobre `S` (`esGen_linearIndependent`). Esto da las cotas de la serie de Hilbert
   (`finrank_gkmDeg_le`, `le_finrank_gkmDeg`).
6. **Proposición 4.5** (`map_mulE_le_map_resv`): por recuento de dimensiones, `ψ_v` es
   sobreyectiva en cada grado.
7. **Conclusión** (§5): la acción punto de `W_J` conserva los niveles (`dot_mem_Lev`) y `ψ_v`,
   `φ_v` son equivariantes (`psi_actLev`, `phi_actLev`). Con secciones equivariantes de las `φ_v`
   (promedio de Maschke, `exists_equivariant_section`) se construye
   `Θ : ⨁_v H^{2(j-ℓ_H(v))}(Hess(s,H_v)) → H^{2j}(Hess(s,H))`, equivariante y sobreyectiva
   (`Theta_surjective`, inducción sobre los niveles), y biyectiva por A3 (`Theta_bijective`).

## Diferencias con la prueba escrita

* El último paso no usa caracteres: en vez de comparar caracteres graduados (Lema 2.2 con
  `det(1 - tw)^{-1}`) y concluir por teoría de caracteres, se construye directamente el
  isomorfismo `W_J`-equivariante `Θ⁻¹`.
* Del Hecho A se usan: A2 sólo para `(G, B, H)`; A3 para `(G, B, H)` y para los Levi. La libertad
  de los módulos GKM de los Levi no se usa.
-/

namespace Conjeturas.Arxiv26100411001

noncomputable section

open RootPairing

/-! ## Resultados previos (copiados de `Resultado.lean`) -/

namespace Previo

section

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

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

end Longitud

/-! ### Finitud del grupo de Weyl -/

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
  change polAct ((1 : G) : M ≃ₗ[ℂ] M) (p (1⁻¹ * u)) = p u
  rw [inv_one, one_mul, Subgroup.coe_one, polAct_one]
  rfl

lemma cohAct_one (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (k : ℕ) (c : Coh P G E k) :
    cohAct P G E k 1 c = c := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact congrArg Submodule.Quotient.mk (Subtype.ext (dot_one G x.1))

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

end General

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
  change Nat.card {u : M ≃ₗ[ℂ] M // u ∈ weylSub P J ∧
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

end Previo

open Previo

/-! ## La prueba condicional -/

/-! ### Graduación de `Pol M = Sym(M)` -/

section Graduacion

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Homomorfismo que marca el grado: `ι m ↦ (ι m) · X`. -/
def gradHom (M : Type*) [AddCommGroup M] [Module ℂ M] : Pol M →ₐ[ℂ] Polynomial (Pol M) :=
  SymmetricAlgebra.lift
    (((Polynomial.monomial 1 : Pol M →ₗ[Pol M] Polynomial (Pol M)).restrictScalars ℂ) ∘ₗ
      SymmetricAlgebra.ι ℂ M)

lemma gradHom_ι (m : M) :
    gradHom M (SymmetricAlgebra.ι ℂ M m) = Polynomial.monomial 1 (SymmetricAlgebra.ι ℂ M m) := by
  simp [gradHom]

/-- Componente homogénea de grado `d`. -/
def compH (d : ℕ) : Pol M →ₗ[ℂ] Pol M :=
  ((Polynomial.lcoeff (Pol M) d).restrictScalars ℂ) ∘ₗ (gradHom M).toLinearMap

lemma compH_apply (d : ℕ) (f : Pol M) : compH d f = (gradHom M f).coeff d := rfl

lemma ι_mem_polDeg_one (m : M) : SymmetricAlgebra.ι ℂ M m ∈ polDeg M 1 := by
  unfold polDeg
  rw [pow_one]
  exact ⟨m, rfl⟩

lemma algebraMap_mem_polDeg_zero (r : ℂ) : algebraMap ℂ (Pol M) r ∈ polDeg M 0 :=
  mem_polDeg_zero.2 ⟨r, rfl⟩

lemma polDeg_mul {a b : ℕ} {x y : Pol M} (hx : x ∈ polDeg M a) (hy : y ∈ polDeg M b) :
    x * y ∈ polDeg M (a + b) := by
  unfold polDeg at *
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy

lemma gradHom_of_mem_polDeg {j : ℕ} {x : Pol M} (hx : x ∈ polDeg M j) :
    gradHom M x = Polynomial.monomial j x := by
  unfold polDeg at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.monomial_zero_left]
  | add x y i hx hy ihx ihy => rw [map_add, ihx, ihy, map_add]
  | mem_mul m hm i x hx ih =>
    obtain ⟨m', rfl⟩ := hm
    rw [map_mul, gradHom_ι, ih, Polynomial.monomial_mul_monomial, add_comm]

lemma compH_of_mem_polDeg {j : ℕ} {x : Pol M} (hx : x ∈ polDeg M j) (d : ℕ) :
    compH d x = if d = j then x else 0 := by
  rw [compH_apply, gradHom_of_mem_polDeg hx, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> simp

lemma compH_mul (d : ℕ) (f g : Pol M) :
    compH d (f * g) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, compH p.1 f * compH p.2 g := by
  simp only [compH_apply, map_mul, Polynomial.coeff_mul]

lemma compH_mem_polDeg (d : ℕ) (f : Pol M) : compH d f ∈ polDeg M d := by
  induction f using SymmetricAlgebra.induction generalizing d with
  | algebraMap r =>
    rw [compH_of_mem_polDeg (algebraMap_mem_polDeg_zero r) d]
    split_ifs with hd
    · subst hd
      exact algebraMap_mem_polDeg_zero r
    · exact zero_mem _
  | ι m =>
    rw [compH_of_mem_polDeg (ι_mem_polDeg_one m) d]
    split_ifs with hd
    · subst hd
      exact ι_mem_polDeg_one m
    · exact zero_mem _
  | mul a b ha hb =>
    rw [compH_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [← this]
    exact polDeg_mul (ha p.1) (hb p.2)
  | add a b ha hb =>
    rw [map_add]
    exact add_mem (ha d) (hb d)

lemma eval_one_gradHom (f : Pol M) : (gradHom M f).eval 1 = f := by
  have h : ((Polynomial.aeval (1 : Pol M)).restrictScalars ℂ).comp (gradHom M) =
      AlgHom.id ℂ (Pol M) := by
    apply SymmetricAlgebra.algHom_ext
    ext m
    simp [gradHom_ι]
  have h2 := congrArg (fun φ : Pol M →ₐ[ℂ] Pol M => φ f) h
  simpa [Polynomial.coe_aeval_eq_eval] using h2

lemma sum_compH_of_lt (f : Pol M) {D : ℕ} (hD : (gradHom M f).natDegree < D) :
    ∑ d ∈ Finset.range D, compH d f = f := by
  conv_rhs => rw [← eval_one_gradHom f, Polynomial.eval_eq_sum_range' hD]
  simp [compH_apply]

lemma exists_sum_compH (f : Pol M) :
    ∃ D, ∀ D', D ≤ D' → ∑ d ∈ Finset.range D', compH d f = f :=
  ⟨(gradHom M f).natDegree + 1, fun _ h => sum_compH_of_lt f (by omega)⟩

lemma compH_mul_of_mem_polDeg {l : ℕ} {e : Pol M} (he : e ∈ polDeg M l) (d : ℕ) (g : Pol M) :
    compH d (e * g) = if l ≤ d then e * compH (d - l) g else 0 := by
  rw [compH_apply, map_mul, gradHom_of_mem_polDeg he, ← Polynomial.C_mul_X_pow_eq_monomial,
    mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp [compH_apply]

lemma compH_zero_of_mem_aug {f : Pol M} (hf : f ∈ aug M) : compH 0 f = 0 := by
  unfold aug at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    rw [compH_of_mem_polDeg (ι_mem_polDeg_one m)]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx =>
    rw [smul_eq_mul, compH_mul]
    simp [hx]

lemma compH_mem_aug {f : Pol M} (hf : f ∈ aug M) (i : ℕ) : compH i f ∈ aug M := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [compH_zero_of_mem_aug hf]
    exact zero_mem _
  · exact polDeg_le_aug h (compH_mem_polDeg i f)

lemma sub_algebraMapInv_mem_aug (f : Pol M) :
    f - algebraMap ℂ (Pol M) (SymmetricAlgebra.algebraMapInv f) ∈ aug M := by
  induction f using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [SymmetricAlgebra.algebraMap_leftInverse, sub_self]
    exact zero_mem _
  | ι m =>
    rw [SymmetricAlgebra.algebraMapInv_ι, map_zero, sub_zero]
    exact Ideal.subset_span ⟨m, rfl⟩
  | mul a b ha hb =>
    have : a * b - algebraMap ℂ (Pol M) (SymmetricAlgebra.algebraMapInv (a * b)) =
        (a - algebraMap ℂ (Pol M) (SymmetricAlgebra.algebraMapInv a)) * b +
        algebraMap ℂ (Pol M) (SymmetricAlgebra.algebraMapInv a) *
          (b - algebraMap ℂ (Pol M) (SymmetricAlgebra.algebraMapInv b)) := by
      rw [map_mul, map_mul]
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)
  | add a b ha hb =>
    have : a + b - algebraMap ℂ (Pol M) (SymmetricAlgebra.algebraMapInv (a + b)) =
        (a - algebraMap ℂ (Pol M) (SymmetricAlgebra.algebraMapInv a)) +
          (b - algebraMap ℂ (Pol M) (SymmetricAlgebra.algebraMapInv b)) := by
      rw [map_add, map_add]
      ring
    rw [this]
    exact add_mem ha hb

lemma compH_eq_zero_of_mem_aug_pow {m : ℕ} : ∀ {d : ℕ}, d < m → ∀ {g : Pol M},
    g ∈ aug M ^ m → compH d g = 0 := by
  induction m with
  | zero => intro d hd; omega
  | succ m ih =>
    intro d hd g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg ?_ ?_
    · intro a ha b hb
      rw [compH_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rcases Nat.eq_zero_or_pos p.2 with h0 | h0
      · rw [h0, compH_zero_of_mem_aug hb, mul_zero]
      · rw [ih (by omega) ha, zero_mul]
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]

lemma eq_zero_of_forall_mem_aug_pow {g : Pol M} (hg : ∀ m, g ∈ aug M ^ m) : g = 0 := by
  obtain ⟨D, hD⟩ := exists_sum_compH g
  rw [← hD D le_rfl]
  exact Finset.sum_eq_zero fun d _ =>
    compH_eq_zero_of_mem_aug_pow (Nat.lt_succ_self d) (hg (d + 1))

/-- División de homogéneos: si `e` es homogéneo no nulo de grado `l` y `e * q` es homogéneo de
grado `d`, entonces `q` es homogéneo de grado `d - l` (y nulo si `d < l`). -/
lemma polDeg_of_mul_mem {l d : ℕ} {e q : Pol M} (he : e ∈ polDeg M l) (he0 : e ≠ 0)
    (h : e * q ∈ polDeg M d) : (l ≤ d → q ∈ polDeg M (d - l)) ∧ (d < l → q = 0) := by
  have key : ∀ a, l + a ≠ d → compH a q = 0 := by
    intro a ha
    have h1 := compH_mul_of_mem_polDeg he (l + a) q
    rw [compH_of_mem_polDeg h, ite_eq_right ha, ite_eq_left (Nat.le_add_right l a),
      Nat.add_sub_cancel_left] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left he0
  obtain ⟨D, hD⟩ := exists_sum_compH q
  constructor
  · intro hld
    have h2 := hD (D + (d - l) + 1) (by omega)
    rw [Finset.sum_eq_single (d - l)] at h2
    · rw [← h2]
      exact compH_mem_polDeg _ _
    · intro a _ ha
      exact key a (by omega)
    · intro hn
      exact absurd (Finset.mem_range.2 (by omega)) hn
  · intro hdl
    rw [← hD D le_rfl]
    exact Finset.sum_eq_zero fun a _ => key a (by omega)

end Graduacion

/-! ### Graduación del módulo GKM -/

section GraduacionFunciones

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- Componente homogénea de grado `d`, coordenada a coordenada. -/
def compF {G : Type*} (d : ℕ) : (G → Pol M) →ₗ[ℂ] (G → Pol M) :=
  LinearMap.pi fun x => compH d ∘ₗ LinearMap.proj x

lemma compF_apply {G : Type*} (d : ℕ) (p : G → Pol M) (x : G) :
    compF d p x = compH d (p x) := rfl

lemma compF_smul {G : Type*} (d : ℕ) (f : Pol M) (p : G → Pol M) :
    compF d (f • p) =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal d, compH a.1 f • compF a.2 p := by
  funext x
  simp [compF_apply, compH_mul, Finset.sum_apply]

lemma compF_of_mem {G : Type*} {j : ℕ} {p : G → Pol M} (hp : ∀ u, p u ∈ polDeg M j) (d : ℕ) :
    compF d p = if d = j then p else 0 := by
  funext x
  rw [compF_apply, compH_of_mem_polDeg (hp x)]
  split_ifs <;> rfl

lemma exists_sum_compF {G : Type*} [Finite G] (p : G → Pol M) :
    ∃ D, ∀ D', D ≤ D' → ∑ d ∈ Finset.range D', compF d p = p := by
  classical
  have := Fintype.ofFinite G
  choose D hD using fun x => exists_sum_compH (p x)
  refine ⟨Finset.univ.sup D, fun D' hD' => ?_⟩
  funext x
  rw [Finset.sum_apply]
  exact hD x D' ((Finset.le_sup (Finset.mem_univ x)).trans hD')

variable (P : RootPairing ι ℂ M N)

lemma mem_gkm_iff (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (p : G → Pol M) :
    p ∈ gkm P G E ↔ ∀ (u u' : G) (i : ι), i ∈ E → (u' : M ≃ₗ[ℂ] M) = u * P.reflection i →
      SymmetricAlgebra.ι ℂ M ((u : M ≃ₗ[ℂ] M) (P.root i)) ∣ p u - p u' := by
  simp only [gkm, Submodule.mem_iInf, Submodule.mem_comap, Ideal.mem_span_singleton,
    LinearMap.sub_apply, LinearMap.proj_apply]

lemma mem_gkmDeg_iff (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (j : ℕ) (p : G → Pol M) :
    p ∈ gkmDeg P G E j ↔ p ∈ gkm P G E ∧ ∀ u, p u ∈ polDeg M j := by
  simp [gkmDeg, Submodule.mem_pi]

lemma mem_augGkmDeg_iff (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (j : ℕ) (p : G → Pol M) :
    p ∈ augGkmDeg P G E j ↔ p ∈ aug M • gkm P G E ∧ ∀ u, p u ∈ polDeg M j := by
  simp [augGkmDeg, Submodule.mem_pi]

lemma aug_smul_gkm_le (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) :
    aug M • gkm P G E ≤ gkm P G E :=
  Submodule.smul_le.2 fun _ _ _ hn => Submodule.smul_mem _ _ hn

lemma augGkmDeg_le_gkmDeg (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (j : ℕ) :
    augGkmDeg P G E j ≤ gkmDeg P G E j := by
  intro p hp
  rw [mem_augGkmDeg_iff] at hp
  exact (mem_gkmDeg_iff P G E j p).2 ⟨aug_smul_gkm_le P G E hp.1, hp.2⟩

lemma compF_mem_gkm (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (d : ℕ) {p : G → Pol M}
    (hp : p ∈ gkm P G E) : compF d p ∈ gkm P G E := by
  rw [mem_gkm_iff] at hp ⊢
  intro u u' i hi h
  obtain ⟨g, hg⟩ := hp u u' i hi h
  rw [compF_apply, compF_apply, ← map_sub, hg, compH_mul_of_mem_polDeg (ι_mem_polDeg_one _)]
  split_ifs
  · exact dvd_mul_right _ _
  · exact dvd_zero _

lemma compF_mem_gkmDeg (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (d : ℕ) {p : G → Pol M}
    (hp : p ∈ gkm P G E) : compF d p ∈ gkmDeg P G E d :=
  (mem_gkmDeg_iff P G E d _).2 ⟨compF_mem_gkm P G E d hp, fun u => compH_mem_polDeg d (p u)⟩

lemma compF_mem_aug_smul (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (d : ℕ) {p : G → Pol M}
    (hp : p ∈ aug M • gkm P G E) : compF d p ∈ aug M • gkm P G E := by
  refine Submodule.smul_induction_on hp ?_ ?_
  · intro f hf q hq
    rw [compF_smul]
    refine Submodule.sum_mem _ fun a _ => ?_
    exact Submodule.smul_mem_smul (compH_mem_aug hf a.1) (compF_mem_gkm P G E a.2 hq)
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

/-- Generadores de la parte de grado `k` de `𝔪 · gkm`: productos `f • q` con `f` homogéneo de
grado `a ≥ 1` y `q` de grado `k - a` en el módulo GKM. -/
def augGens (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (k : ℕ) : Set (G → Pol M) :=
  {x | ∃ (a : ℕ) (f : Pol M) (q : G → Pol M), 1 ≤ a ∧ a ≤ k ∧ f ∈ polDeg M a ∧
    q ∈ gkmDeg P G E (k - a) ∧ x = f • q}

lemma augGkmDeg_le_span (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (k : ℕ) :
    augGkmDeg P G E k ≤ Submodule.span ℂ (augGens P G E k) := by
  intro p hp
  rw [mem_augGkmDeg_iff] at hp
  have key : ∀ p ∈ aug M • gkm P G E, compF k p ∈ Submodule.span ℂ (augGens P G E k) := by
    intro p hp
    refine Submodule.smul_induction_on hp ?_ ?_
    · intro f hf q hq
      rw [compF_smul]
      refine Submodule.sum_mem _ fun a ha => ?_
      have ha' := Finset.HasAntidiagonal.mem_antidiagonal.1 ha
      rcases Nat.eq_zero_or_pos a.1 with h0 | h0
      · rw [h0, compH_zero_of_mem_aug hf, zero_smul]
        exact zero_mem _
      · refine Submodule.subset_span
          ⟨a.1, compH a.1 f, compF a.2 q, h0, by omega, compH_mem_polDeg _ _, ?_, rfl⟩
        have : k - a.1 = a.2 := by omega
        rw [this]
        exact compF_mem_gkmDeg P G E a.2 hq
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy
  have := key p hp.1
  rwa [compF_of_mem hp.2, ite_eq_left rfl] at this

end GraduacionFunciones

/-! ### Divisibilidad en `Pol M` -/

section Divisibilidad

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

lemma polAct_ι (g : M ≃ₗ[ℂ] M) (m : M) :
    polAct g (SymmetricAlgebra.ι ℂ M m) = SymmetricAlgebra.ι ℂ M (g m) := by
  simp [polAct]

lemma polAct_mul (g h : M ≃ₗ[ℂ] M) : polAct (g * h) = (polAct g).comp (polAct h) := by
  apply SymmetricAlgebra.algHom_ext
  ext m
  simp [polAct_ι]

lemma polAct_mul_apply (g h : M ≃ₗ[ℂ] M) (f : Pol M) :
    polAct (g * h) f = polAct g (polAct h f) := by
  rw [polAct_mul]
  rfl

lemma exists_dual_eq_one {m : M} (hm : m ≠ 0) : ∃ φ : Module.Dual ℂ M, φ m = 1 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ M, ψ m ≠ 0 := by
    by_contra hcon
    exact hm ((Module.forall_dual_apply_eq_zero_iff ℂ m).1
      fun ψ => by_contra fun h => hcon ⟨ψ, h⟩)
  exact ⟨(ψ m)⁻¹ • ψ, by simp [hψ]⟩

lemma ι_ne_zero {m : M} (hm : m ≠ 0) : SymmetricAlgebra.ι ℂ M m ≠ 0 := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_dual_eq_one hm
  have h2 := congrArg (SymmetricAlgebra.lift φ) h
  rw [SymmetricAlgebra.lift_ι_apply, map_zero, hφ] at h2
  exact one_ne_zero h2

/-- El endomorfismo de `Sym(M)` inducido por `x ↦ x - φ(x) m` (anula `m` si `φ m = 1`). -/
def killHom (φ : Module.Dual ℂ M) (m : M) : Pol M →ₐ[ℂ] Pol M :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ M ∘ₗ (LinearMap.id - φ.smulRight m))

lemma killHom_ι (φ : Module.Dual ℂ M) (m x : M) :
    killHom φ m (SymmetricAlgebra.ι ℂ M x) = SymmetricAlgebra.ι ℂ M (x - φ x • m) := by
  simp [killHom]

lemma dvd_sub_killHom (φ : Module.Dual ℂ M) (m : M) (f : Pol M) :
    SymmetricAlgebra.ι ℂ M m ∣ f - killHom φ m f := by
  induction f using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, sub_self]
    exact dvd_zero _
  | ι x =>
    rw [killHom_ι, ← map_sub, sub_sub_cancel, map_smul, Algebra.smul_def]
    exact dvd_mul_left _ _
  | mul a b ha hb =>
    have : a * b - killHom φ m (a * b) =
        (a - killHom φ m a) * b + killHom φ m a * (b - killHom φ m b) := by
      rw [map_mul]
      ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right ha _) (Dvd.dvd.mul_left hb _)
  | add a b ha hb =>
    have : a + b - killHom φ m (a + b) = (a - killHom φ m a) + (b - killHom φ m b) := by
      rw [map_add]
      ring
    rw [this]
    exact dvd_add ha hb

lemma ι_dvd_iff {φ : Module.Dual ℂ M} {m : M} (hφ : φ m = 1) (f : Pol M) :
    SymmetricAlgebra.ι ℂ M m ∣ f ↔ killHom φ m f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [map_mul, killHom_ι, hφ, one_smul, sub_self, map_zero, zero_mul]
  · intro h
    have := dvd_sub_killHom φ m f
    rwa [h, sub_zero] at this

/-- Lema clave (formas lineales independientes son «primas entre sí»): si `m, m'` son linealmente
independientes y `m ∣ m' · a` en `Sym(M)`, entonces `m ∣ a`. -/
lemma ι_dvd_of_dvd_ι_mul {m m' : M} (h : LinearIndependent ℂ ![m, m']) {a : Pol M}
    (hd : SymmetricAlgebra.ι ℂ M m ∣ SymmetricAlgebra.ι ℂ M m' * a) :
    SymmetricAlgebra.ι ℂ M m ∣ a := by
  have hm : m ≠ 0 := by simpa using h.ne_zero 0
  obtain ⟨φ, hφ⟩ := exists_dual_eq_one hm
  rw [ι_dvd_iff hφ] at hd ⊢
  rw [map_mul, killHom_ι] at hd
  rcases mul_eq_zero.1 hd with h1 | h1
  · exfalso
    have h2 : m' - φ m' • m = 0 := by
      by_contra hne
      exact ι_ne_zero hne h1
    have h3 := (LinearIndependent.pair_iff.1 h) (-(φ m')) 1
      (by rw [neg_smul, one_smul, neg_add_eq_sub]; exact h2)
    exact one_ne_zero h3.2
  · exact h1

lemma ι_dvd_of_dvd_prod_mul {α : Type*} (s : Finset α) (r : α → M) {m : M}
    (h : ∀ a ∈ s, LinearIndependent ℂ ![m, r a]) {g : Pol M}
    (hd : SymmetricAlgebra.ι ℂ M m ∣ (∏ a ∈ s, SymmetricAlgebra.ι ℂ M (r a)) * g) :
    SymmetricAlgebra.ι ℂ M m ∣ g := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty => simpa using hd
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_assoc] at hd
    have h1 := ι_dvd_of_dvd_ι_mul (h a (Finset.mem_insert_self a s)) hd
    exact ih (fun b hb => h b (Finset.mem_insert_of_mem hb)) h1

lemma prod_ι_dvd {α : Type*} (s : Finset α) (r : α → M)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → LinearIndependent ℂ ![r a, r b]) {g : Pol M}
    (hd : ∀ a ∈ s, SymmetricAlgebra.ι ℂ M (r a) ∣ g) :
    ∏ a ∈ s, SymmetricAlgebra.ι ℂ M (r a) ∣ g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨g', hg'⟩ := ih
      (fun x hx y hy => h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      (fun x hx => hd x (Finset.mem_insert_of_mem hx))
    have h1 : SymmetricAlgebra.ι ℂ M (r a) ∣ (∏ x ∈ s, SymmetricAlgebra.ι ℂ M (r x)) * g' :=
      hg' ▸ hd a (Finset.mem_insert_self a s)
    obtain ⟨g'', hg''⟩ := ι_dvd_of_dvd_prod_mul s r
      (fun b hb => h a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (by rintro rfl; exact ha hb)) h1
    exact ⟨g'', by rw [hg', hg'']; ring⟩

lemma prod_ι_mem_polDeg {α : Type*} (s : Finset α) (r : α → M) :
    ∏ a ∈ s, SymmetricAlgebra.ι ℂ M (r a) ∈ polDeg M s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using algebraMap_mem_polDeg_zero (M := M) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact polDeg_mul (ι_mem_polDeg_one _) ih

end Divisibilidad

section Reflexion

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N)

/-- Lema 2.3 de la prueba escrita: `s_δ(g) - g ∈ δ · S`. -/
lemma ι_root_dvd_polAct_reflection_sub (k : ι) (g : Pol M) :
    SymmetricAlgebra.ι ℂ M (P.root k) ∣ polAct (P.reflection k) g - g := by
  induction g using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, sub_self]
    exact dvd_zero _
  | ι x =>
    rw [polAct_ι, ← map_sub, P.reflection_apply, sub_sub_cancel_left, map_neg, map_smul,
      Algebra.smul_def]
    exact (dvd_mul_left _ _).neg_right
  | mul a b ha hb =>
    have : polAct (P.reflection k) (a * b) - a * b =
        (polAct (P.reflection k) a - a) * polAct (P.reflection k) b +
          a * (polAct (P.reflection k) b - b) := by
      rw [map_mul]
      ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right ha _) (Dvd.dvd.mul_left hb _)
  | add a b ha hb =>
    have : polAct (P.reflection k) (a + b) - (a + b) =
        (polAct (P.reflection k) a - a) + (polAct (P.reflection k) b - b) := by
      rw [map_add]
      ring
    rw [this]
    exact dvd_add ha hb

end Reflexion

/-! ### Función de orden de las coclases (Lema 3.4 de la prueba escrita) -/

section Orden

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N) (b : P.Base)

/-- Altura ponderada: si `α_i = ∑ z_j α_j` (raíces simples), `wht w i = ∑ w_j z_j`. -/
def wht (w : ι → ℤ) (i : ι) : ℤ :=
  ∑ j ∈ b.support, w j * (b.exists_root_eq_sum_int i).choose j

lemma wht_eq_sum (w : ι → ℤ) {i : ι} {f : ι → ℤ}
    (h : P.root i = ∑ j ∈ b.support, f j • P.root j) :
    wht P b w i = ∑ j ∈ b.support, w j * f j := by
  obtain ⟨-, -, h'⟩ := (b.exists_root_eq_sum_int i).choose_spec
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeff_eq P b (h'.symm.trans h) j hj]

lemma wht_add_zsmul (w : ι → ℤ) {i j k : ι} {z : ℤ}
    (hk : P.root k = P.root i + z • P.root j) :
    wht P b w k = wht P b w i + z * wht P b w j := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  obtain ⟨g, -, -, hg⟩ := b.exists_root_eq_sum_int j
  have hfg : P.root k = ∑ l ∈ b.support, (f l + z * g l) • P.root l := by
    simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ← hf, ← hg, hk]
  rw [wht_eq_sum P b w hf, wht_eq_sum P b w hg, wht_eq_sum P b w hfg, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma wht_simple (w : ι → ℤ) {j : ι} (hj : j ∈ b.support) : wht P b w j = w j := by
  classical
  have h : P.root j = ∑ l ∈ b.support, (Pi.single j 1 : ι → ℤ) l • P.root l := by
    rw [Finset.sum_eq_single_of_mem j hj (by intro l _ hl; simp [hl])]
    simp
  rw [wht_eq_sum P b w h, Finset.sum_eq_single_of_mem j hj (by intro l _ hl; simp [hl])]
  simp

open Classical in
/-- Peso `0` en `J` y `1` fuera de `J`. -/
def wJ (J : Set ι) (j : ι) : ℤ := if j ∈ J then 0 else 1

lemma wht_wJ_pos {J : Set ι} {k : ι} (hk : IsPositive P b (P.root k))
    (hkJ : P.root k ∉ AddSubgroup.closure (P.root '' J)) : 0 < wht P b (wJ J) k := by
  classical
  obtain ⟨c, hc⟩ := closure_nat_repr' P b _ hk
  have hc' : P.root k = ∑ j ∈ b.support, ((c j : ℤ)) • P.root j := by
    rw [hc]
    simp [natCast_zsmul]
  rw [wht_eq_sum P b _ hc']
  apply Finset.sum_pos'
  · intro j _
    unfold wJ
    split_ifs <;> simp
  · by_contra hcon
    apply hkJ
    rw [hc]
    refine AddSubgroup.sum_mem _ fun j hj => ?_
    by_cases hjJ : j ∈ J
    · exact nsmul_mem (AddSubgroup.subset_closure (Set.mem_image_of_mem P.root hjJ)) _
    · have h0 : c j = 0 := by
        by_contra hne
        apply hcon
        refine ⟨j, hj, ?_⟩
        rw [wJ, ite_eq_right hjJ, one_mul]
        omega
      rw [h0, zero_smul]
      exact zero_mem _

lemma wht_wJ_reflectionPerm [P.IsCrystallographic] {J : Set ι} (hJ : J ⊆ b.support) {a : ι}
    (ha : a ∈ J) (k : ι) :
    wht P b (wJ J) (P.reflectionPerm a k) = wht P b (wJ J) k := by
  have h' : P.root (P.reflectionPerm a k) = P.root k + (-P.pairingIn ℤ k a) • P.root a := by
    rw [root_reflectionPerm, P.reflection_apply_root' ℤ, neg_smul, sub_eq_add_neg]
  rw [wht_add_zsmul P b _ h', wht_simple P b _ (hJ ha)]
  simp [wJ, ha]

lemma wht_wJ_wd [P.IsCrystallographic] {J : Set ι} (hJ : J ⊆ b.support) (l : List ι)
    (hl : ∀ i ∈ l, i ∈ J) (k k' : ι) (h : (l.map P.reflection).prod (P.root k) = P.root k') :
    wht P b (wJ J) k' = wht P b (wJ J) k := by
  induction l generalizing k' with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at h
    have : k = k' := P.root.injective h
    rw [this]
  | cons a l ih =>
    obtain ⟨k'', hk''⟩ := wd_root P l k
    have ha : a ∈ J := hl a (List.mem_cons_self ..)
    have h2 : P.reflectionPerm a k'' = k' := by
      apply P.root.injective
      rw [root_reflectionPerm, ← hk'', ← h, List.map_cons, List.prod_cons, mul_apply']
    rw [← h2, wht_wJ_reflectionPerm P b hJ ha,
      ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) k'' hk'']

lemma wht_wJ_of_mem_weylSub [P.IsCrystallographic] {J : Set ι} (hJ : J ⊆ b.support)
    {u : M ≃ₗ[ℂ] M} (hu : u ∈ weylSub P J) {k k' : ι} (h : u (P.root k) = P.root k') :
    wht P b (wJ J) k' = wht P b (wJ J) k := by
  obtain ⟨l, hl, rfl⟩ := exists_word P hu
  exact wht_wJ_wd P b hJ l hl k k' h

variable [Fintype ι] [P.IsCrystallographic] [P.IsReduced]

open Classical in
/-- `⟨2ρ, α_i^∨⟩ = ∑_{α > 0} ⟨α, α_i^∨⟩`. -/
def dosRho (i : ι) : ℤ := ∑ k : ι, if IsPositive P b (P.root k) then P.pairingIn ℤ k i else 0

omit [P.IsReduced] in
lemma dosRho_mul_height_pos (i : ι) : 0 < dosRho P b i * b.height i := by
  classical
  have hht : ∀ k, b.height (P.reflectionPerm i k) =
      b.height k - P.pairingIn ℤ k i * b.height i := by
    intro k
    have h' : P.root (P.reflectionPerm i k) = P.root k + (-P.pairingIn ℤ k i) • P.root i := by
      rw [root_reflectionPerm, P.reflection_apply_root' ℤ, neg_smul, sub_eq_add_neg]
    rw [b.height_add_zsmul h', smul_eq_mul]
    ring
  have hpos : ∀ k, IsPositive P b (P.root k) → 0 < b.height k := fun k hk => by
    rwa [isPositive_root_iff, b.isPos_iff] at hk
  have hneg : ∀ k, ¬ IsPositive P b (P.root k) → b.height k < 0 := fun k hk => by
    rw [isPositive_root_iff, b.isPos_iff'] at hk
    omega
  have h1 : ∑ k : ι, (if IsPositive P b (P.root k) then b.height (P.reflectionPerm i k) else 0) =
      ∑ k : ι, (if IsPositive P b (P.root (P.reflectionPerm i k)) then b.height k else 0) := by
    rw [← Equiv.sum_comp (P.reflectionPerm i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [P.reflectionPerm_self]
  have h2 : dosRho P b i * b.height i =
      ∑ k : ι, ((if IsPositive P b (P.root k) then b.height k else 0) -
        (if IsPositive P b (P.root (P.reflectionPerm i k)) then b.height k else 0)) := by
    rw [Finset.sum_sub_distrib, ← h1, ← Finset.sum_sub_distrib, dosRho, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [hht k]
      ring
    · simp
  have hself : P.root (P.reflectionPerm i i) = - P.root i := root_negIdx P i
  rw [h2]
  apply Finset.sum_pos'
  · intro k _
    by_cases hk : IsPositive P b (P.root k) <;>
      by_cases hk' : IsPositive P b (P.root (P.reflectionPerm i k))
    · rw [ite_eq_left hk, ite_eq_left hk', sub_self]
    · rw [ite_eq_left hk, ite_eq_right hk', sub_zero]
      exact (hpos k hk).le
    · rw [ite_eq_right hk, ite_eq_left hk', zero_sub]
      exact neg_nonneg.2 (hneg k hk).le
    · rw [ite_eq_right hk, ite_eq_right hk', sub_self]
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    by_cases hi : IsPositive P b (P.root i)
    · have hi' : ¬ IsPositive P b (P.root (P.reflectionPerm i i)) := by
        rw [hself, isPositive_neg_root_iff]
        exact not_not.2 hi
      rw [ite_eq_left hi, ite_eq_right hi', sub_zero]
      exact hpos i hi
    · have hi' : IsPositive P b (P.root (P.reflectionPerm i i)) := by
        rw [hself, isPositive_neg_root_iff]
        exact hi
      rw [ite_eq_right hi, ite_eq_left hi', zero_sub]
      exact neg_pos.2 (hneg i hi)

omit [P.IsReduced] in
lemma dosRho_neg {i : ι} (hi : ¬ IsPositive P b (P.root i)) : dosRho P b i < 0 := by
  have h1 := dosRho_mul_height_pos P b i
  have h2 : b.height i < 0 := by
    rw [isPositive_root_iff, b.isPos_iff'] at hi
    omega
  by_contra h3
  have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h3) h2.le
  omega

open Classical in
/-- `f(x) = ∑_{α > 0} h_J(x α)`, con `h_J` la altura respecto de las raíces simples fuera de
`J`. -/
def ordF (J : Set ι) (x : weylSub P Set.univ) : ℤ :=
  ∑ k : ι, if IsPositive P b (P.root k) then wht P b (wJ J) (wperm P x.2 k) else 0

omit [P.IsReduced] in
lemma ordF_mul_left {J : Set ι} (hJ : J ⊆ b.support) (u : weylSub P J)
    (x : weylSub P Set.univ) : ordF P b J (inclJ P J u * x) = ordF P b J x := by
  classical
  unfold ordF
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · refine wht_wJ_of_mem_weylSub P b hJ u.2 ?_
    rw [root_wperm, root_wperm]
    rfl
  · rfl

omit [P.IsReduced] in
lemma ordF_lt {J : Set ι} (x x' : weylSub P Set.univ) (i : ι)
    (hx' : x'.1 = x.1 * P.reflection i) (hi : ¬ IsPositive P b (P.root i))
    (hpos : IsPositive P b (x.1 (P.root i)))
    (hJ' : x.1 (P.root i) ∉ AddSubgroup.closure (P.root '' J)) :
    ordF P b J x < ordF P b J x' := by
  classical
  have key : ∀ k, wht P b (wJ J) (wperm P x'.2 k) =
      wht P b (wJ J) (wperm P x.2 k) +
        (-P.pairingIn ℤ k i) * wht P b (wJ J) (wperm P x.2 i) := by
    intro k
    apply wht_add_zsmul
    rw [root_wperm, root_wperm, root_wperm, hx', mul_apply', P.reflection_apply_root' ℤ,
      map_sub, map_zsmul, neg_smul, sub_eq_add_neg]
  have h1 : ordF P b J x' =
      ordF P b J x - dosRho P b i * wht P b (wJ J) (wperm P x.2 i) := by
    unfold ordF dosRho
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [key k]
      ring
    · simp
  have h2 : 0 < wht P b (wJ J) (wperm P x.2 i) := by
    apply wht_wJ_pos
    · rw [root_wperm]
      exact hpos
    · rw [root_wperm]
      exact hJ'
  have h3 := dosRho_neg P b hi
  rw [h1]
  nlinarith

/-- Propiedades de una numeración de las coclases `W_J v` compatible con la filtración:
es constante en cada coclase, distingue coclases distintas y decrece estrictamente a lo largo de
las aristas `x — x s_α` (`α ∈ Φ⁻`) con `x(α) ∈ Φ⁺ ∖ Φ_J`. -/
structure EsOrden (J : Set ι) (ρ : weylSub P Set.univ → ℕ) : Prop where
  inv : ∀ (u : weylSub P J) (x : weylSub P Set.univ), ρ (inclJ P J u * x) = ρ x
  lt : ∀ (x x' : weylSub P Set.univ) (i : ι), x'.1 = x.1 * P.reflection i →
    ¬ IsPositive P b (P.root i) → IsPositive P b (x.1 (P.root i)) →
    x.1 (P.root i) ∉ AddSubgroup.closure (P.root '' J) → ρ x' < ρ x
  inj : ∀ x y : weylSub P Set.univ, ρ x = ρ y → ∃ u : weylSub P J, y = inclJ P J u * x

lemma factorEquiv_symm_mul {J : Set ι} (hJ : J ⊆ b.support) (u : weylSub P J)
    (x : weylSub P Set.univ) :
    (factorEquiv P b hJ).symm (inclJ P J u * x) =
      (((factorEquiv P b hJ).symm x).1, u * ((factorEquiv P b hJ).symm x).2) := by
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  have h1 : (x : M ≃ₗ[ℂ] M) =
      ((factorEquiv P b hJ).symm x).2.1 * ((factorEquiv P b hJ).symm x).1.1 :=
    congrArg Subtype.val ((factorEquiv P b hJ).apply_symm_apply x).symm
  change (u : M ≃ₗ[ℂ] M) * (x : M ≃ₗ[ℂ] M) =
    ((u : M ≃ₗ[ℂ] M) * ((factorEquiv P b hJ).symm x).2.1) * ((factorEquiv P b hJ).symm x).1.1
  rw [mul_assoc, ← h1]

omit [Fintype ι] in
/-- Existe una numeración de las coclases con las propiedades de `EsOrden`. -/
theorem exists_orden [Finite ι] {J : Set ι} (hJ : J ⊆ b.support) :
    ∃ ρ : weylSub P Set.univ → ℕ, EsOrden P b J ρ := by
  classical
  have := Fintype.ofFinite ι
  have : Fintype (weylSub P Set.univ) := Fintype.ofFinite _
  let C := {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J}
  have : Finite C := Finite.of_injective (fun v : C => (⟨v.1, v.2.1⟩ : weylSub P Set.univ))
    (fun a b h => by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h)
  let e := Finite.equivFin C
  let K := Nat.card C
  let g : weylSub P Set.univ → ℕ := fun x => (e ((factorEquiv P b hJ).symm x).1 : ℕ)
  have hg : ∀ x, g x < K := fun x => (e ((factorEquiv P b hJ).symm x).1).2
  let ρ₀ : weylSub P Set.univ → ℕ := fun x =>
    (Finset.univ.filter (fun y : weylSub P Set.univ => ordF P b J x < ordF P b J y)).card
  have hρ₀ : ∀ x x', ordF P b J x < ordF P b J x' → ρ₀ x' < ρ₀ x := by
    intro x x' h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x', by simp [h], by simp⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact h.trans hy
  refine ⟨fun x => ρ₀ x * K + g x, ?_, ?_, ?_⟩
  · intro u x
    have h1 : ρ₀ (inclJ P J u * x) = ρ₀ x := by
      simp only [ρ₀, ordF_mul_left P b hJ u x]
    have h2 : g (inclJ P J u * x) = g x := by
      simp only [g, factorEquiv_symm_mul P b hJ u x]
    simp only [h1, h2]
  · intro x x' i hx' hi hpos hJ'
    have h1 := hρ₀ x x' (ordF_lt P b x x' i hx' hi hpos hJ')
    have h2 := hg x'
    have h3 : (ρ₀ x' + 1) * K ≤ ρ₀ x * K := Nat.mul_le_mul_right K h1
    rw [Nat.succ_mul] at h3
    change ρ₀ x' * K + g x' < ρ₀ x * K + g x
    omega
  · intro x y hxy
    have h1 : g x = g y := by
      have := congrArg (· % K) hxy
      simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hg x), Nat.mod_eq_of_lt (hg y)]
        using this
    have h2 : ((factorEquiv P b hJ).symm x).1 = ((factorEquiv P b hJ).symm y).1 :=
      e.injective (Fin.ext h1)
    refine ⟨((factorEquiv P b hJ).symm y).2 * (((factorEquiv P b hJ).symm x).2)⁻¹, ?_⟩
    apply Subtype.ext
    have hx : (x : M ≃ₗ[ℂ] M) =
        ((factorEquiv P b hJ).symm x).2.1 * ((factorEquiv P b hJ).symm x).1.1 :=
      congrArg Subtype.val ((factorEquiv P b hJ).apply_symm_apply x).symm
    have hy : (y : M ≃ₗ[ℂ] M) =
        ((factorEquiv P b hJ).symm y).2.1 * ((factorEquiv P b hJ).symm y).1.1 :=
      congrArg Subtype.val ((factorEquiv P b hJ).apply_symm_apply y).symm
    change (y : M ≃ₗ[ℂ] M) = (((factorEquiv P b hJ).symm y).2.1 *
      (((factorEquiv P b hJ).symm x).2.1)⁻¹) * (x : M ≃ₗ[ℂ] M)
    rw [hy, hx, ← h2]
    group

end Orden

/-! ### La clase de Euler `e(x)` y los Lemas 4.2–4.4 de la prueba escrita -/

section Euler

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N) (b : P.Base) [Fintype ι] [P.IsCrystallographic] [P.IsReduced]
  (ΦH J : Set ι)

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma weylSub_le : weylSub P J ≤ weylSub P Set.univ :=
  Subgroup.closure_mono (Set.image_mono (Set.subset_univ J))

open Classical in
/-- Índices `i ∈ Φ_H^-` con `x(α_i) ∈ Φ⁺ ∖ Φ_J`. -/
def eulSet (x : M ≃ₗ[ℂ] M) : Finset ι :=
  Finset.univ.filter fun i => i ∈ ΦH ∧ IsPositive P b (x (P.root i)) ∧
    x (P.root i) ∉ AddSubgroup.closure (P.root '' J)

/-- Clase de Euler: `e(x) = ∏ x(α_i)`, `i ∈ eulSet x`. -/
def eul (x : M ≃ₗ[ℂ] M) : Pol M :=
  ∏ i ∈ eulSet P b ΦH J x, SymmetricAlgebra.ι ℂ M (x (P.root i))

omit [P.IsCrystallographic] [P.IsReduced] in
lemma mem_eulSet (x : M ≃ₗ[ℂ] M) (i : ι) :
    i ∈ eulSet P b ΦH J x ↔ i ∈ ΦH ∧ IsPositive P b (x (P.root i)) ∧
      x (P.root i) ∉ AddSubgroup.closure (P.root '' J) := by
  classical
  simp [eulSet]

omit [Fintype ι] [P.IsReduced] in
lemma mem_closure_iff_of_mem_weylSub {u : M ≃ₗ[ℂ] M} (hu : u ∈ weylSub P J) (k : ι) :
    u (P.root k) ∈ AddSubgroup.closure (P.root '' J) ↔
      P.root k ∈ AddSubgroup.closure (P.root '' J) := by
  constructor
  · intro h
    obtain ⟨k', hk'⟩ := mem_weylSub_root P hu k
    rw [hk'] at h
    have h2 := mem_closure_of_mem_weylSub P (inv_mem hu) k' h
    rw [← hk'] at h2
    have h3 : u⁻¹ (u (P.root k)) = P.root k := u.symm_apply_apply (P.root k)
    rwa [h3] at h2
  · exact mem_closure_of_mem_weylSub P hu k

lemma eulSet_mul (hJ : J ⊆ b.support) {u x : M ≃ₗ[ℂ] M} (hu : u ∈ weylSub P J)
    (hx : x ∈ weylSub P Set.univ) : eulSet P b ΦH J (u * x) = eulSet P b ΦH J x := by
  ext i
  rw [mem_eulSet, mem_eulSet, mul_apply']
  obtain ⟨k, hk⟩ := mem_weylSub_root P hx i
  rw [hk, mem_closure_iff_of_mem_weylSub P J hu k]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (pos_iff_of_not_mem P b hJ hu k h3).1 h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (pos_iff_of_not_mem P b hJ hu k h3).2 h2, h3⟩

lemma eul_mul (hJ : J ⊆ b.support) {u x : M ≃ₗ[ℂ] M} (hu : u ∈ weylSub P J)
    (hx : x ∈ weylSub P Set.univ) :
    eul P b ΦH J (u * x) = polAct u (eul P b ΦH J x) := by
  unfold eul
  rw [eulSet_mul P b ΦH J hJ hu hx, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [polAct_ι, mul_apply']

lemma card_eulSet_of_minReps {ΦH J : Set ι} (hH : IsHessenberg P b ΦH) (hJ : J ⊆ b.support)
    {v : M ≃ₗ[ℂ] M} (hv : v ∈ minReps P b J) :
    (eulSet P b ΦH J v).card = ellH P b ΦH v := by
  classical
  rw [ellH_eq_sum, ← Finset.card_filter]
  congr 1
  ext i
  rw [mem_eulSet]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, fun h3 => ?_⟩
    obtain ⟨k, hk⟩ := mem_weylSub_root P hv.1 i
    have := pos_of_minReps P b hJ hv (k := k) (by rw [← hk]; exact h3) (by rw [← hk]; exact h2)
    rw [← hk, LinearEquiv.symm_apply_apply] at this
    exact hH.1 i h1 this

omit [P.IsCrystallographic] [P.IsReduced] in
lemma eul_mem_polDeg (x : M ≃ₗ[ℂ] M) :
    eul P b ΦH J x ∈ polDeg M (eulSet P b ΦH J x).card :=
  prod_ι_mem_polDeg _ _

lemma eul_mul_mem_polDeg {ΦH J : Set ι} (hH : IsHessenberg P b ΦH) (hJ : J ⊆ b.support)
    {u v : M ≃ₗ[ℂ] M} (hu : u ∈ weylSub P J) (hv : v ∈ minReps P b J) :
    eul P b ΦH J (u * v) ∈ polDeg M (ellH P b ΦH v) := by
  have := eul_mem_polDeg P b ΦH J (u * v)
  rwa [eulSet_mul P b ΦH J hJ hu hv.1, card_eulSet_of_minReps P b hH hJ hv] at this

omit [P.IsCrystallographic] [P.IsReduced] in
lemma eul_ne_zero (x : M ≃ₗ[ℂ] M) : eul P b ΦH J x ≠ 0 := by
  unfold eul
  rw [Finset.prod_ne_zero_iff]
  intro i _
  apply ι_ne_zero
  intro h
  exact P.ne_zero i (x.injective (h.trans (map_zero x).symm))

omit [P.IsCrystallographic] in
/-- Lema 4.2: si `p` se anula en los niveles anteriores al de `x`, `e(x) ∣ p(x)`. -/
lemma eul_dvd {ΦH J : Set ι} (hH : IsHessenberg P b ΦH) {ρ : weylSub P Set.univ → ℕ}
    (hρ : EsOrden P b J ρ) {p : weylSub P Set.univ → Pol M}
    (hp : p ∈ gkm P (weylSub P Set.univ) ΦH) (x : weylSub P Set.univ)
    (hvan : ∀ y, ρ y < ρ x → p y = 0) : eul P b ΦH J x.1 ∣ p x := by
  unfold eul
  apply prod_ι_dvd
  · intro i hi i' hi' hne
    rw [mem_eulSet] at hi hi'
    obtain ⟨k, hk⟩ := mem_weylSub_root P x.2 i
    obtain ⟨k', hk'⟩ := mem_weylSub_root P x.2 i'
    rw [hk, hk']
    apply IsReduced.linearIndependent P
    · rintro rfl
      exact hne (P.root.injective (x.1.injective (hk.trans hk'.symm)))
    · intro hcon
      have h1 := hi.2.1
      rw [hk, hcon, isPositive_neg_root_iff] at h1
      have h2 := hi'.2.1
      rw [hk'] at h2
      exact h1 h2
  · intro i hi
    rw [mem_eulSet] at hi
    let x' : weylSub P Set.univ := ⟨x.1 * P.reflection i,
      mul_mem x.2 (Subgroup.subset_closure ⟨i, Set.mem_univ i, rfl⟩)⟩
    have h1 := (mem_gkm_iff P _ _ p).1 hp x x' i hi.1 rfl
    have h2 := hρ.lt x x' i rfl (hH.1 i hi.1) hi.2.1 hi.2.2
    rwa [hvan x' h2, sub_zero] at h1

omit [P.IsCrystallographic] in
lemma ι_dvd_of_dvd_eul_mul {x : M ≃ₗ[ℂ] M} (hx : x ∈ weylSub P Set.univ) {k : ι}
    (hk : P.root k ∈ AddSubgroup.closure (P.root '' J)) {a : Pol M}
    (hd : SymmetricAlgebra.ι ℂ M (P.root k) ∣ eul P b ΦH J x * a) :
    SymmetricAlgebra.ι ℂ M (P.root k) ∣ a := by
  unfold eul at hd
  refine ι_dvd_of_dvd_prod_mul _ _ ?_ hd
  intro i hi
  rw [mem_eulSet] at hi
  obtain ⟨k', hk'⟩ := mem_weylSub_root P hx i
  rw [hk']
  apply IsReduced.linearIndependent P
  · rintro rfl
    exact hi.2.2 (hk' ▸ hk)
  · intro hcon
    apply hi.2.2
    rw [hk', ← neg_neg (P.root k'), ← hcon]
    exact neg_mem hk

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma conj_reflection {S : Set ι} {w : M ≃ₗ[ℂ] M} (hw : w ∈ weylSub P S) {a c : ι}
    (h : w (P.root a) = P.root c) : w * P.reflection a = P.reflection c * w := by
  obtain ⟨l, -, rfl⟩ := exists_word P hw
  exact wd_conj P l a c h

/-- Lema 4.3: el cociente `q(u) = p(uv)/e(uv)` cumple las condiciones GKM del Levi. -/
lemma quot_mem_gkm {ΦH J : Set ι} (hJ : J ⊆ b.support) {v : M ≃ₗ[ℂ] M}
    (hv : v ∈ minReps P b J)
    {p : weylSub P Set.univ → Pol M} (hp : p ∈ gkm P (weylSub P Set.univ) ΦH)
    {q : weylSub P J → Pol M}
    (hq : ∀ (u : weylSub P J) (hu : u.1 * v ∈ weylSub P Set.univ),
      p ⟨u.1 * v, hu⟩ = eul P b ΦH J (u.1 * v) * q u) :
    q ∈ gkm P (weylSub P J) (leviHess P b ΦH J v) := by
  rw [mem_gkm_iff]
  intro u u' k hk h
  obtain ⟨hkJ, hkneg, hk3⟩ := hk
  have hWJ := weylSub_le P J
  obtain ⟨m, hm, hmk⟩ : ∃ m ∈ ΦH, P.root m = v.symm (P.root k) := by
    rcases hk3 with hpos | h3
    · exfalso
      have h1 : P.root (negIdx P k) ∈ AddSubgroup.closure (P.root '' J) := by
        rw [root_negIdx]
        exact neg_mem hkJ
      have h2 : IsPositive P b (P.root (negIdx P k)) := by
        rw [root_negIdx, isPositive_neg_root_iff]
        exact hkneg
      have h3 := pos_of_minReps P b hJ hv h1 h2
      obtain ⟨k', hk'⟩ := mem_weylSub_root P (inv_mem hv.1) k
      have hk'' : v.symm (P.root k) = P.root k' := hk'
      rw [root_negIdx, map_neg, hk'', isPositive_neg_root_iff] at h3
      rw [hk''] at hpos
      exact h3 hpos
    · exact h3
  have hvm : v (P.root m) = P.root k := by rw [hmk, LinearEquiv.apply_symm_apply]
  have hconj : v * P.reflection m = P.reflection k * v := conj_reflection P hv.1 hvm
  have hx : u.1 * v ∈ weylSub P Set.univ := mul_mem (hWJ u.2) hv.1
  have hx' : u'.1 * v ∈ weylSub P Set.univ := mul_mem (hWJ u'.2) hv.1
  have hxx' : u'.1 * v = u.1 * v * P.reflection m := by
    rw [h, mul_assoc, mul_assoc, hconj]
  have h1 := (mem_gkm_iff P _ _ p).1 hp ⟨u.1 * v, hx⟩ ⟨u'.1 * v, hx'⟩ m hm hxx'
  rw [hq u hx, hq u' hx'] at h1
  have h2 : (u.1 * v) (P.root m) = u.1 (P.root k) := by rw [mul_apply', hvm]
  rw [h2] at h1
  have h3 : eul P b ΦH J (u'.1 * v) =
      polAct u.1 (polAct (P.reflection k) (eul P b ΦH J v)) := by
    rw [← polAct_mul_apply, ← h]
    exact eul_mul P b ΦH J hJ u'.2 hv.1
  have h4 : eul P b ΦH J (u.1 * v) = polAct u.1 (eul P b ΦH J v) :=
    eul_mul P b ΦH J hJ u.2 hv.1
  have h5 : SymmetricAlgebra.ι ℂ M (u.1 (P.root k)) ∣
      eul P b ΦH J (u'.1 * v) - eul P b ΦH J (u.1 * v) := by
    rw [h3, h4, ← map_sub, ← polAct_ι]
    exact map_dvd (polAct u.1) (ι_root_dvd_polAct_reflection_sub P k _)
  have h6 : SymmetricAlgebra.ι ℂ M (u.1 (P.root k)) ∣
      eul P b ΦH J (u.1 * v) * (q u - q u') := by
    have : eul P b ΦH J (u.1 * v) * (q u - q u') =
        (eul P b ΦH J (u.1 * v) * q u - eul P b ΦH J (u'.1 * v) * q u') +
          (eul P b ΦH J (u'.1 * v) - eul P b ΦH J (u.1 * v)) * q u' := by
      ring
    rw [this]
    exact dvd_add h1 (Dvd.dvd.mul_right h5 _)
  obtain ⟨k'', hk''⟩ := mem_weylSub_root P u.2 k
  rw [hk''] at h6 ⊢
  exact ι_dvd_of_dvd_eul_mul P b ΦH J hx (hk'' ▸ mem_closure_of_mem_weylSub P u.2 k hkJ) h6

end Euler

/-! ### La filtración por niveles y las aplicaciones de restricción -/

section Filtracion

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N) (b : P.Base) [Fintype ι] [P.IsCrystallographic] [P.IsReduced]
  (ΦH J : Set ι)

/-- Restricción a la coclase `W_J v`: `(res p)(u) = p(u v)`. -/
def resv {v : M ≃ₗ[ℂ] M} (hv : v ∈ weylSub P Set.univ) :
    (weylSub P Set.univ → Pol M) →ₗ[ℂ] (weylSub P J → Pol M) :=
  LinearMap.pi fun u =>
    LinearMap.proj (⟨u.1 * v, mul_mem (weylSub_le P J u.2) hv⟩ : weylSub P Set.univ)

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma resv_apply {v : M ≃ₗ[ℂ] M} (hv : v ∈ weylSub P Set.univ)
    (p : weylSub P Set.univ → Pol M) (u : weylSub P J) :
    resv P J hv p u = p ⟨u.1 * v, mul_mem (weylSub_le P J u.2) hv⟩ := rfl

/-- Multiplicación por la clase de Euler: `(mulE q)(u) = e(u v) · q(u)`. -/
def mulE (v : M ≃ₗ[ℂ] M) : (weylSub P J → Pol M) →ₗ[ℂ] (weylSub P J → Pol M) :=
  LinearMap.pi fun u => (LinearMap.mulLeft ℂ (eul P b ΦH J (u.1 * v))) ∘ₗ LinearMap.proj u

omit [P.IsCrystallographic] [P.IsReduced] in
lemma mulE_apply (v : M ≃ₗ[ℂ] M) (q : weylSub P J → Pol M) (u : weylSub P J) :
    mulE P b ΦH J v q u = eul P b ΦH J (u.1 * v) * q u := rfl

omit [P.IsCrystallographic] [P.IsReduced] in
lemma mulE_injective (v : M ≃ₗ[ℂ] M) : Function.Injective (mulE P b ΦH J v) := by
  intro q q' h
  funext u
  have := congrFun h u
  rw [mulE_apply, mulE_apply] at this
  exact mul_left_cancel₀ (eul_ne_zero P b ΦH J _) this

/-- Funciones que se anulan en todos los puntos de nivel `< n`. -/
def vanish (ρ : weylSub P Set.univ → ℕ) (n : ℕ) :
    Submodule ℂ (weylSub P Set.univ → Pol M) where
  carrier := {p | ∀ y, ρ y < n → p y = 0}
  add_mem' := fun {p q} hp hq y hy => by rw [Pi.add_apply, hp y hy, hq y hy, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c p hp y hy => by rw [Pi.smul_apply, hp y hy, smul_zero]

/-- Nivel `n` de la filtración, en grado `d`: elementos de grado `d` del módulo GKM que se
anulan en los puntos de nivel `< n`. -/
def Lev (ρ : weylSub P Set.univ → ℕ) (n d : ℕ) :
    Submodule ℂ (weylSub P Set.univ → Pol M) :=
  gkmDeg P (weylSub P Set.univ) ΦH d ⊓ vanish P ρ n

/-- Lemas 4.2–4.4 (grado): la restricción de un nivel a su coclase cae en `e · R_{H_v}`, con el
grado desplazado en `ℓ_H(v)`. -/
lemma map_resv_Lev_le {ΦH J : Set ι} (hH : IsHessenberg P b ΦH) (hJ : J ⊆ b.support)
    {ρ : weylSub P Set.univ → ℕ} (hρ : EsOrden P b J ρ) {v : M ≃ₗ[ℂ] M}
    (hv : v ∈ minReps P b J) (d : ℕ) :
    (Lev P ΦH ρ (ρ ⟨v, hv.1⟩) d).map (resv P J hv.1) ≤
      if ellH P b ΦH v ≤ d then
        (gkmDeg P (weylSub P J) (leviHess P b ΦH J v) (d - ellH P b ΦH v)).map
          (mulE P b ΦH J v)
      else ⊥ := by
  intro y hy
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hy
  have hp1 := (mem_gkmDeg_iff P _ _ _ p).1 hp.1
  have hvan : ∀ y, ρ y < ρ ⟨v, hv.1⟩ → p y = 0 := hp.2
  have hmem : ∀ u : weylSub P J, u.1 * v ∈ weylSub P Set.univ :=
    fun u => mul_mem (weylSub_le P J u.2) hv.1
  have hρu : ∀ u : weylSub P J, ρ ⟨u.1 * v, hmem u⟩ = ρ ⟨v, hv.1⟩ :=
    fun u => hρ.inv u ⟨v, hv.1⟩
  have hdiv : ∀ u : weylSub P J, eul P b ΦH J (u.1 * v) ∣ p ⟨u.1 * v, hmem u⟩ :=
    fun u => eul_dvd P b hH hρ hp1.1 ⟨u.1 * v, hmem u⟩
      (fun y hy => hvan y (by rwa [hρu u] at hy))
  choose q hq using hdiv
  have hqg : q ∈ gkm P (weylSub P J) (leviHess P b ΦH J v) :=
    quot_mem_gkm P b hJ hv hp1.1 (fun u _ => hq u)
  have hres : resv P J hv.1 p = mulE P b ΦH J v q := by
    funext u
    exact hq u
  have hdeg := fun u : weylSub P J =>
    polDeg_of_mul_mem (eul_mul_mem_polDeg P b hH hJ u.2 hv) (eul_ne_zero P b ΦH J _)
      (by rw [← hq u]; exact hp1.2 _)
  by_cases h : ellH P b ΦH v ≤ d
  · rw [ite_eq_left h]
    exact Submodule.mem_map.2
      ⟨q, (mem_gkmDeg_iff P _ _ _ q).2 ⟨hqg, fun u => (hdeg u).1 h⟩, hres.symm⟩
  · rw [ite_eq_right h, Submodule.mem_bot, hres]
    funext u
    rw [mulE_apply, (hdeg u).2 (by omega), mul_zero]
    rfl

omit [Fintype ι] in
lemma exists_factor [Finite ι] {J : Set ι} (hJ : J ⊆ b.support) (y : weylSub P Set.univ) :
    ∃ v, ∃ hv : v ∈ minReps P b J, ∃ u : weylSub P J, y = inclJ P J u * ⟨v, hv.1⟩ := by
  have := Fintype.ofFinite ι
  obtain ⟨u, hu, v, hv, h⟩ := exists_minReps_factor P b hJ y.2
  exact ⟨v, hv, ⟨u, hu⟩, Subtype.ext h⟩

omit [Fintype ι] in
lemma Lev_succ_of_forall_ne [Finite ι] {J : Set ι} (hJ : J ⊆ b.support)
    {ρ : weylSub P Set.univ → ℕ}
    (hρ : EsOrden P b J ρ) {n : ℕ} (d : ℕ)
    (h : ∀ v (hv : v ∈ minReps P b J), ρ ⟨v, hv.1⟩ ≠ n) :
    Lev P ΦH ρ n d ≤ Lev P ΦH ρ (n + 1) d := by
  intro p hp
  refine ⟨hp.1, fun y hy => ?_⟩
  obtain ⟨v, hv, u, rfl⟩ := exists_factor P b hJ y
  rw [hρ.inv] at hy
  have := h v hv
  exact hp.2 _ (by rw [hρ.inv]; omega)

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma Lev_inf_ker_le {J : Set ι} {ρ : weylSub P Set.univ → ℕ} (hρ : EsOrden P b J ρ)
    {v : M ≃ₗ[ℂ] M} (hv : v ∈ minReps P b J) (d : ℕ) :
    Lev P ΦH ρ (ρ ⟨v, hv.1⟩) d ⊓ LinearMap.ker (resv P J hv.1) ≤
      Lev P ΦH ρ (ρ ⟨v, hv.1⟩ + 1) d := by
  rintro p ⟨hp, hker⟩
  refine ⟨hp.1, fun y hy => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hy with h | h
  · exact hp.2 y h
  · obtain ⟨u, rfl⟩ := hρ.inj ⟨v, hv.1⟩ y h.symm
    exact congrFun (LinearMap.mem_ker.1 hker) u

end Filtracion

section Rango

lemma finrank_le_map_add {V V₂ : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₂]
    [Module ℂ V₂] (f : V →ₗ[ℂ] V₂) (p q : Submodule ℂ V) [Module.Finite ℂ p]
    [Module.Finite ℂ q] (h : p ⊓ LinearMap.ker f ≤ q) :
    Module.finrank ℂ p ≤ Module.finrank ℂ (p.map f) + Module.finrank ℂ q := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict p)
  have h2 : LinearMap.range (f.domRestrict p) = p.map f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have h3 : Module.finrank ℂ (LinearMap.ker (f.domRestrict p)) ≤ Module.finrank ℂ q := by
    let g : LinearMap.ker (f.domRestrict p) →ₗ[ℂ] q :=
      LinearMap.codRestrict q (p.subtype ∘ₗ (LinearMap.ker (f.domRestrict p)).subtype)
        (fun x => h ⟨x.1.2, x.2⟩)
    refine LinearMap.finrank_le_finrank_of_injective (f := g) (fun x y hxy => ?_)
    have hxy' : (g x : V) = (g y : V) := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext hxy')
  rw [h2] at h1
  omega

end Rango

section Recuento

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N) (b : P.Base) [Fintype ι] [P.IsCrystallographic] [P.IsReduced]
  (ΦH J : Set ι) [Module.Finite ℂ M]

omit [Fintype ι] [P.IsReduced] in
instance finite_Lev [Finite ι] (ρ : weylSub P Set.univ → ℕ) (n d : ℕ) :
    Module.Finite ℂ (Lev P ΦH ρ n d) :=
  Submodule.finiteDimensional_of_le inf_le_left

omit [Fintype ι] in
lemma finrank_Lev_le_succ [Finite ι] {J : Set ι} (hJ : J ⊆ b.support)
    {ρ : weylSub P Set.univ → ℕ}
    (hρ : EsOrden P b J ρ) (n d : ℕ) [Fintype {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J}] :
    Module.finrank ℂ (Lev P ΦH ρ n d) ≤ Module.finrank ℂ (Lev P ΦH ρ (n + 1) d) +
      ∑ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J},
        if ρ ⟨v.1, v.2.1⟩ = n then
          Module.finrank ℂ ((Lev P ΦH ρ (ρ ⟨v.1, v.2.1⟩) d).map (resv P J v.2.1))
        else 0 := by
  classical
  by_cases h : ∃ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J}, ρ ⟨v.1, v.2.1⟩ = n
  · obtain ⟨v, rfl⟩ := h
    have h1 := finrank_le_map_add (resv P J v.2.1) (Lev P ΦH ρ (ρ ⟨v.1, v.2.1⟩) d)
      (Lev P ΦH ρ (ρ ⟨v.1, v.2.1⟩ + 1) d) (Lev_inf_ker_le P b ΦH hρ v.2 d)
    have h2 := Finset.single_le_sum
      (f := fun w : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J} =>
        if ρ ⟨w.1, w.2.1⟩ = ρ ⟨v.1, v.2.1⟩ then
          Module.finrank ℂ ((Lev P ΦH ρ (ρ ⟨w.1, w.2.1⟩) d).map (resv P J w.2.1))
        else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    simp only [↓reduceIte] at h2
    omega
  · have h1 : Lev P ΦH ρ n d ≤ Lev P ΦH ρ (n + 1) d :=
      Lev_succ_of_forall_ne P b ΦH hJ hρ d (fun v hv hvn => h ⟨⟨v, hv⟩, hvn⟩)
    have := Submodule.finrank_mono h1
    omega

omit [Fintype ι] in
/-- Recuento por la filtración: `dim (R_H)_d ≤ ∑_v dim res_v(F^v_d)`. -/
lemma finrank_gkmDeg_le_sum [Finite ι] {J : Set ι} (hJ : J ⊆ b.support)
    {ρ : weylSub P Set.univ → ℕ}
    (hρ : EsOrden P b J ρ) (d : ℕ) [Fintype {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J}] :
    Module.finrank ℂ (gkmDeg P (weylSub P Set.univ) ΦH d) ≤
      ∑ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J},
        Module.finrank ℂ ((Lev P ΦH ρ (ρ ⟨v.1, v.2.1⟩) d).map (resv P J v.2.1)) := by
  classical
  have : Fintype (weylSub P Set.univ) := Fintype.ofFinite _
  set g : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J} → ℕ := fun v =>
    Module.finrank ℂ ((Lev P ΦH ρ (ρ ⟨v.1, v.2.1⟩) d).map (resv P J v.2.1)) with hg
  have htel : ∀ N : ℕ, Module.finrank ℂ (Lev P ΦH ρ 0 d) ≤
      Module.finrank ℂ (Lev P ΦH ρ N d) +
        ∑ n ∈ Finset.range N, ∑ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J},
          if ρ ⟨v.1, v.2.1⟩ = n then g v else 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 : Module.finrank ℂ (Lev P ΦH ρ N d) ≤ Module.finrank ℂ (Lev P ΦH ρ (N + 1) d) +
          ∑ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J},
            if ρ ⟨v.1, v.2.1⟩ = N then g v else 0 := finrank_Lev_le_succ P b ΦH hJ hρ N d
      rw [Finset.sum_range_succ]
      omega
  obtain ⟨N, hN⟩ : ∃ N, ∀ y : weylSub P Set.univ, ρ y < N :=
    ⟨Finset.univ.sup ρ + 1, fun y => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ y))⟩
  have h0 : Lev P ΦH ρ 0 d = gkmDeg P (weylSub P Set.univ) ΦH d := by
    apply le_antisymm inf_le_left
    intro p hp
    exact ⟨hp, fun y hy => absurd hy (Nat.not_lt_zero _)⟩
  have hbot : Lev P ΦH ρ N d = ⊥ := by
    rw [eq_bot_iff]
    intro p hp
    rw [Submodule.mem_bot]
    funext y
    exact hp.2 y (hN y)
  have hsum : ∑ n ∈ Finset.range N, ∑ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J},
      (if ρ ⟨v.1, v.2.1⟩ = n then g v else 0) = ∑ v, g v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (hN _))]
  have := htel N
  rw [h0, hbot, hsum, finrank_bot] at this
  simpa using this

end Recuento

/-! ### Generadores homogéneos del módulo GKM (Nakayama graduado, Lema 2.2) -/

section Generadores

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N)

/-- `S_{d-l}` (cero si `l > d`). -/
def polDeg' (M : Type*) [AddCommGroup M] [Module ℂ M] (d l : ℕ) : Submodule ℂ (Pol M) :=
  if l ≤ d then polDeg M (d - l) else ⊥

omit [AddCommGroup N] [Module ℂ N] in
lemma mem_polDeg'_of_le {d l : ℕ} (h : l ≤ d) {f : Pol M} :
    f ∈ polDeg' M d l ↔ f ∈ polDeg M (d - l) := by
  rw [polDeg', ite_eq_left h]

omit [AddCommGroup N] [Module ℂ N] in
lemma eq_zero_of_mem_polDeg' {d l : ℕ} (h : ¬ l ≤ d) {f : Pol M} (hf : f ∈ polDeg' M d l) :
    f = 0 := by
  rw [polDeg', ite_eq_right h] at hf
  exact (Submodule.mem_bot ℂ).1 hf

instance finite_polDeg' [Module.Finite ℂ M] (d l : ℕ) : Module.Finite ℂ (polDeg' M d l) := by
  by_cases h : l ≤ d
  · have h1 : polDeg' M d l = polDeg M (d - l) := by rw [polDeg', ite_eq_left h]
    rw [h1]
    infer_instance
  · have h1 : polDeg' M d l = ⊥ := by rw [polDeg', ite_eq_right h]
    rw [h1]
    exact Module.Finite.bot ℂ (Pol M)

omit [AddCommGroup N] [Module ℂ N] in
lemma mul_mem_polDeg' {a d l : ℕ} (ha : a ≤ d) {f g : Pol M} (hf : f ∈ polDeg M a)
    (hg : g ∈ polDeg' M (d - a) l) : f * g ∈ polDeg' M d l := by
  by_cases h : l ≤ d - a
  · rw [mem_polDeg'_of_le h] at hg
    rw [mem_polDeg'_of_le (by omega)]
    have := polDeg_mul hf hg
    have he : a + (d - a - l) = d - l := by omega
    rwa [he] at this
  · rw [eq_zero_of_mem_polDeg' h hg, mul_zero]
    exact zero_mem _

lemma smul_mem_gkmDeg (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) {a k : ℕ} {f : Pol M}
    {q : G → Pol M} (hf : f ∈ polDeg M a) (hq : q ∈ gkmDeg P G E k) :
    f • q ∈ gkmDeg P G E (a + k) := by
  rw [mem_gkmDeg_iff] at hq ⊢
  exact ⟨Submodule.smul_mem _ _ hq.1, fun u => polDeg_mul hf (hq.2 u)⟩

/-- Sistema de generadores homogéneos de `gkm P G E` indexado por `G`: `u x` tiene grado `l x`
y las clases de los `u x` forman una base de `Coh P G E k` en cada grado `k`. -/
structure EsGen (G : Subgroup (M ≃ₗ[ℂ] M)) [Fintype G] (E : Set ι) (l : G → ℕ)
    (u : G → (G → Pol M)) : Prop where
  mem : ∀ x, u x ∈ gkmDeg P G E (l x)
  span : ∀ k, ∀ p ∈ gkmDeg P G E k, ∃ c : G → ℂ,
    p - ∑ x, (if l x = k then c x else 0) • u x ∈ aug M • gkm P G E
  indep : ∀ c : G → ℂ, ∑ x, c x • u x ∈ aug M • gkm P G E → c = 0

/-- La aplicación cociente `(R_H)_k → H^{2k}`. -/
def cohMk (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (k : ℕ) : gkmDeg P G E k →ₗ[ℂ] Coh P G E k :=
  Submodule.mkQ _

lemma cohMk_eq_zero_iff (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (k : ℕ) (p : gkmDeg P G E k) :
    cohMk P G E k p = 0 ↔ (p : G → Pol M) ∈ augGkmDeg P G E k := by
  unfold cohMk
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  rfl

lemma cohMk_surjective (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (k : ℕ) :
    Function.Surjective (cohMk P G E k) :=
  Submodule.mkQ_surjective _

lemma sum_ite_smul_eq {G : Type*} [Fintype G] [DecidableEq ℕ] (l : G → ℕ) (k : ℕ)
    (c : G → ℂ) (u : G → (G → Pol M)) [Fintype {x : G // l x = k}] :
    ∑ x, (if l x = k then c x else 0) • u x = ∑ i : {x : G // l x = k}, c i.1 • u i.1 := by
  classical
  have h1 : ∑ x, (if l x = k then c x else 0) • u x =
      ∑ x ∈ Finset.univ.filter (fun x => l x = k), c x • u x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rfl
    · rw [zero_smul]
  rw [h1]
  exact Finset.sum_subtype _ (by simp) _

/-- A partir de los números de Betti (Hecho A3) se obtiene un sistema de generadores
homogéneos. -/
theorem exists_esGen [Module.Finite ℂ M] (G : Subgroup (M ≃ₗ[ℂ] M)) [Fintype G] (E : Set ι)
    (l : G → ℕ)
    (hB : ∀ k, Module.finrank ℂ (Coh P G E k) = Nat.card {x : G // l x = k}) :
    ∃ u : G → (G → Pol M), EsGen P G E l u := by
  classical
  let B : ∀ k, Module.Basis {x : G // l x = k} ℂ (Coh P G E k) := fun k =>
    (Module.finBasis ℂ (Coh P G E k)).reindex (Finite.equivFinOfCardEq (hB k).symm).symm
  have hex : ∀ x : G, ∃ q : gkmDeg P G E (l x), cohMk P G E (l x) q = B (l x) ⟨x, rfl⟩ :=
    fun x => cohMk_surjective P G E (l x) _
  choose q hq using hex
  have hmem : ∀ k (i : {x : G // l x = k}), (q i.1 : G → Pol M) ∈ gkmDeg P G E k := by
    rintro k ⟨x, rfl⟩
    exact (q x).2
  have hB' : ∀ k (i : {x : G // l x = k}), cohMk P G E k ⟨q i.1, hmem k i⟩ = B k i := by
    rintro k ⟨x, rfl⟩
    exact hq x
  have hcomb : ∀ k (c : G → ℂ), ∃ t : gkmDeg P G E k,
      (t : G → Pol M) = ∑ x, (if l x = k then c x else 0) • (q x : G → Pol M) ∧
      cohMk P G E k t = ∑ i : {x : G // l x = k}, c i.1 • B k i := by
    intro k c
    refine ⟨∑ i : {x : G // l x = k}, c i.1 • (⟨q i.1, hmem k i⟩ : gkmDeg P G E k), ?_, ?_⟩
    · rw [sum_ite_smul_eq l k c (fun x => (q x : G → Pol M)), Submodule.coe_sum]
      rfl
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hB' k i]
  refine ⟨fun x => (q x : G → Pol M), fun x => (q x).2, ?_, ?_⟩
  · intro k p hp
    let c₀ := (B k).repr (cohMk P G E k ⟨p, hp⟩)
    let c : G → ℂ := fun x => if h : l x = k then c₀ ⟨x, h⟩ else 0
    obtain ⟨t, ht1, ht2⟩ := hcomb k c
    refine ⟨c, ?_⟩
    have h1 : cohMk P G E k (⟨p, hp⟩ - t) = 0 := by
      rw [map_sub, ht2, sub_eq_zero]
      have h2 := (B k).sum_repr (cohMk P G E k ⟨p, hp⟩)
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : c i.1 = c₀ i := by
        simp only [c]
        rw [dite_eq_left i.2]
      rw [this]
    rw [cohMk_eq_zero_iff] at h1
    have h3 := ((mem_augGkmDeg_iff P G E k _).1 h1).1
    rw [← ht1]
    exact h3
  · intro c hc
    funext x₀
    obtain ⟨t, ht1, ht2⟩ := hcomb (l x₀) c
    have h1 : (t : G → Pol M) = compF (l x₀) (∑ x, c x • (q x : G → Pol M)) := by
      rw [ht1, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, compF_of_mem ((mem_gkmDeg_iff P G E _ _).1 (q x).2).2]
      by_cases hx : l x = l x₀
      · rw [ite_eq_left hx, ite_eq_left hx.symm]
      · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.symm), zero_smul, smul_zero]
    have h2 : (t : G → Pol M) ∈ augGkmDeg P G E (l x₀) := by
      rw [mem_augGkmDeg_iff]
      refine ⟨?_, ((mem_gkmDeg_iff P G E _ _).1 t.2).2⟩
      rw [h1]
      exact compF_mem_aug_smul P G E _ hc
    rw [← cohMk_eq_zero_iff, ht2] at h2
    have h3 := Fintype.linearIndependent_iff.1 (B (l x₀)).linearIndependent
      (fun i => c i.1) h2 ⟨x₀, rfl⟩
    exact h3

/-- La aplicación `F ↦ ∑ F_x • u_x` con `F_x` homogéneo de grado `d - l x`. -/
def genMap (G : Type*) [Fintype G] (l : G → ℕ) (u : G → (G → Pol M)) (d : ℕ) :
    ((x : G) → polDeg' M d (l x)) →ₗ[ℂ] (G → Pol M) where
  toFun F := ∑ x, (F x : Pol M) • u x
  map_add' F F' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c F := by simp [Finset.smul_sum, smul_assoc]

omit [AddCommGroup N] [Module ℂ N] in
lemma genMap_apply {G : Type*} [Fintype G] (l : G → ℕ) (u : G → (G → Pol M)) (d : ℕ)
    (F : (x : G) → polDeg' M d (l x)) : genMap G l u d F = ∑ x, (F x : Pol M) • u x := rfl

variable (G : Subgroup (M ≃ₗ[ℂ] M)) [Fintype G] (E : Set ι) {l : G → ℕ}
  {u : G → (G → Pol M)}

/-- Nakayama graduado (parte fácil): los `u x` generan cada grado. -/
theorem gkmDeg_le_range_genMap (hu : EsGen P G E l u) (d : ℕ) :
    gkmDeg P G E d ≤ LinearMap.range (genMap G l u d) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hp
  obtain ⟨c, hc⟩ := hu.span d p hp
  have hs_deg : ∀ y, (∑ x, (if l x = d then c x else 0) • u x) y ∈ polDeg M d := by
    intro y
    rw [Finset.sum_apply]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases hx : l x = d
    · rw [ite_eq_left hx, Pi.smul_apply]
      exact Submodule.smul_mem _ _ (hx ▸ ((mem_gkmDeg_iff P G E _ _).1 (hu.mem x)).2 y)
    · rw [ite_eq_right hx, zero_smul]
      exact zero_mem _
  have hp1 : p - ∑ x, (if l x = d then c x else 0) • u x ∈ augGkmDeg P G E d :=
    (mem_augGkmDeg_iff P G E d _).2
      ⟨hc, fun y => sub_mem (((mem_gkmDeg_iff P G E d p).1 hp).2 y) (hs_deg y)⟩
  have h1 : p - ∑ x, (if l x = d then c x else 0) • u x ∈
      LinearMap.range (genMap G l u d) := by
    refine Submodule.span_le.2 ?_ (augGkmDeg_le_span P G E d hp1)
    rintro _ ⟨a, f, q, ha1, had, hf, hq, rfl⟩
    obtain ⟨F, hF⟩ := ih (d - a) (by omega) hq
    refine ⟨fun x => ⟨f * (F x : Pol M), mul_mem_polDeg' had hf (F x).2⟩, ?_⟩
    rw [← hF, genMap_apply, genMap_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_smul]
  have h2 : ∑ x, (if l x = d then c x else 0) • u x ∈ LinearMap.range (genMap G l u d) := by
    refine ⟨fun x => ⟨algebraMap ℂ (Pol M) (if l x = d then c x else 0), ?_⟩, ?_⟩
    · by_cases hx : l x = d
      · rw [mem_polDeg'_of_le hx.le, hx, Nat.sub_self]
        exact algebraMap_mem_polDeg_zero _
      · rw [ite_eq_right hx, map_zero]
        exact zero_mem _
    · rw [genMap_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [algebraMap_smul]
  have := add_mem h1 h2
  rwa [sub_add_cancel] at this

lemma range_genMap_le (hu : EsGen P G E l u) (d : ℕ) :
    LinearMap.range (genMap G l u d) ≤ gkmDeg P G E d := by
  rintro _ ⟨F, rfl⟩
  rw [genMap_apply]
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases hx : l x ≤ d
  · have h1 := smul_mem_gkmDeg P G E ((mem_polDeg'_of_le hx).1 (F x).2) (hu.mem x)
    have he : d - l x + l x = d := by omega
    rwa [he] at h1
  · rw [eq_zero_of_mem_polDeg' hx (F x).2, zero_smul]
    exact zero_mem _

/-- Los `u x` generan `gkm P G E` como módulo sobre `Pol M`. -/
lemma exists_eq_sum_smul [Finite G] (hu : EsGen P G E l u) {p : G → Pol M}
    (hp : p ∈ gkm P G E) : ∃ F : G → Pol M, p = ∑ x, F x • u x := by
  obtain ⟨D, hD⟩ := exists_sum_compF p
  have h : ∀ d, ∃ Fd : G → Pol M, compF d p = ∑ x, Fd x • u x := by
    intro d
    obtain ⟨F, hF⟩ := gkmDeg_le_range_genMap P G E hu d (compF_mem_gkmDeg P G E d hp)
    exact ⟨fun x => (F x : Pol M), hF.symm⟩
  choose Fd hFd using h
  refine ⟨fun x => ∑ d ∈ Finset.range D, Fd d x, ?_⟩
  conv_lhs => rw [← hD D le_rfl]
  simp_rw [hFd, Finset.sum_smul]
  exact Finset.sum_comm

/-- Nakayama graduado (parte que usa la libertad, Hecho A2): los `u x` son linealmente
independientes sobre `Pol M`. -/
theorem esGen_linearIndependent [Finite G] (hu : EsGen P G E l u)
    [Module.Projective (Pol M) (gkm P G E)] (F : G → Pol M) (hF : ∑ x, F x • u x = 0) :
    F = 0 := by
  classical
  have hug : ∀ x, u x ∈ gkm P G E := fun x => ((mem_gkmDeg_iff P G E _ _).1 (hu.mem x)).1
  -- `π : S^G → gkm`, `F ↦ ∑ F_x u_x`, es sobreyectiva. Como `gkm` es proyectivo tiene una
  -- sección `s`, y `z ↦ z - s (π z)` es una proyección `S`-lineal sobre `ker π`.
  let π : (G → Pol M) →ₗ[Pol M] gkm P G E :=
    Fintype.linearCombination (Pol M) (fun x => (⟨u x, hug x⟩ : gkm P G E))
  have hπ : ∀ F : G → Pol M, ((π F : gkm P G E) : G → Pol M) = ∑ x, F x • u x := by
    intro F
    simp only [π, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul]
  have hsurj : Function.Surjective π := by
    rintro ⟨p, hp⟩
    obtain ⟨F, hF⟩ := exists_eq_sum_smul P G E hu hp
    exact ⟨F, Subtype.ext ((hπ F).trans hF.symm)⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hsurj
  have hκ : ∀ z : G → Pol M, π (z - s (π z)) = 0 := by
    intro z
    have h1 : π (s (π z)) = π z := LinearMap.congr_fun hs (π z)
    rw [map_sub, h1, sub_self]
  -- Las coordenadas de todo elemento de `ker π` están en `𝔪^m` para todo `m` (inducción en `m`),
  -- luego son nulas porque `⋂ 𝔪^m = 0`.
  have key : ∀ m : ℕ, ∀ F : G → Pol M, π F = 0 → ∀ y, F y ∈ aug M ^ m := by
    intro m
    induction m with
    | zero =>
      intro F _ y
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ m ih =>
      intro F hF y
      have hF0 : ∑ x, F x • u x = 0 := by
        rw [← hπ, hF]
        rfl
      -- Los términos constantes de las `F x` son nulos: dan una relación módulo `𝔪 · gkm`.
      have hc : (fun x => SymmetricAlgebra.algebraMapInv (F x)) = 0 := by
        apply hu.indep
        have h1 : ∑ x, SymmetricAlgebra.algebraMapInv (F x) • u x =
            ∑ x, (-(F x - algebraMap ℂ (Pol M) (SymmetricAlgebra.algebraMapInv (F x)))) • u x +
              ∑ x, F x • u x := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← add_smul, neg_sub, sub_add_cancel, algebraMap_smul]
        rw [h1, hF0, add_zero]
        refine Submodule.sum_mem _ fun x _ => ?_
        exact Submodule.smul_mem_smul (neg_mem (sub_algebraMapInv_mem_aug (F x))) (hug x)
      have ha : ∀ x, F x ∈ aug M := by
        intro x
        have h1 := sub_algebraMapInv_mem_aug (F x)
        have h2 : SymmetricAlgebra.algebraMapInv (F x) = 0 := congrFun hc x
        rwa [h2, map_zero, sub_zero] at h1
      -- `F = ∑ F_x • (e_x - s (π e_x))`, con `F_x ∈ 𝔪` y `e_x - s (π e_x) ∈ ker π`.
      have h1 : F = ∑ x, F x • (Pi.single x (1 : Pol M) : G → Pol M) := by
        funext z
        simp [Finset.sum_apply, Pi.single_apply]
      have h2 : s (π F) = 0 := by rw [hF, map_zero]
      have hb : F = ∑ x, F x •
          ((Pi.single x (1 : Pol M) : G → Pol M) - s (π (Pi.single x (1 : Pol M)))) := by
        have h3 : F - s (π F) = ∑ x, F x •
            ((Pi.single x (1 : Pol M) : G → Pol M) - s (π (Pi.single x (1 : Pol M)))) := by
          conv_lhs => rw [h1]
          simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
        rw [h2, sub_zero] at h3
        exact h3
      rw [hb, Finset.sum_apply]
      refine Ideal.sum_mem _ fun x _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, pow_succ']
      exact Ideal.mul_mem_mul (ha x) (ih _ (hκ _) y)
  funext y
  apply eq_zero_of_forall_mem_aug_pow
  intro m
  refine key m F (Subtype.ext ?_) y
  rw [hπ, hF]
  rfl

lemma genMap_injective [Finite G] (hu : EsGen P G E l u)
    [Module.Projective (Pol M) (gkm P G E)] (d : ℕ) :
    Function.Injective (genMap G l u d) := by
  intro F F' h
  have h1 : ∑ x, ((F x : Pol M) - (F' x : Pol M)) • u x = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact h
  have h2 := esGen_linearIndependent P G E hu _ h1
  funext x
  apply Subtype.ext
  exact sub_eq_zero.1 (congrFun h2 x)

/-- Cota superior de la serie de Hilbert (sin usar la libertad). -/
theorem finrank_gkmDeg_le [Module.Finite ℂ M] (hu : EsGen P G E l u) (d : ℕ) :
    Module.finrank ℂ (gkmDeg P G E d) ≤ ∑ x, Module.finrank ℂ (polDeg' M d (l x)) := by
  have h1 := Submodule.finrank_mono (gkmDeg_le_range_genMap P G E hu d)
  have h2 := LinearMap.finrank_range_le (genMap G l u d)
  rw [Module.finrank_pi_fintype] at h2
  exact h1.trans h2

/-- Cota inferior de la serie de Hilbert (usa la libertad, Hecho A2). -/
theorem le_finrank_gkmDeg [Module.Finite ℂ M] (hu : EsGen P G E l u)
    [Module.Projective (Pol M) (gkm P G E)] (d : ℕ) :
    ∑ x, Module.finrank ℂ (polDeg' M d (l x)) ≤ Module.finrank ℂ (gkmDeg P G E d) := by
  have h1 := LinearMap.finrank_range_of_inj (genMap_injective P G E hu d)
  have h2 := Submodule.finrank_mono (range_genMap_le P G E hu d)
  rw [Module.finrank_pi_fintype] at h1
  omega

end Generadores

/-! ### Sobreyectividad de `ψ` por recuento de dimensiones (Proposición 4.5) -/

section Sobreyectividad

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N) (b : P.Base)

/-- El Hecho A3 con el conjunto de índices escrito como subtipo del subgrupo. -/
lemma hechoA3_card (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (h : HechoA3 P b G E) (k : ℕ) :
    Module.finrank ℂ (Coh P G E k) = Nat.card {x : G // ellH P b E x.1 = k} := by
  rw [h k]
  exact Nat.card_congr
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [AddCommGroup N] [Module ℂ N] in
lemma polDeg'_sub {d l : ℕ} (a : ℕ) (h : l ≤ d) :
    polDeg' M (d - l) a = polDeg' M d (l + a) := by
  unfold polDeg'
  by_cases h1 : a ≤ d - l
  · rw [ite_eq_left h1, ite_eq_left (by omega : l + a ≤ d), Nat.sub_sub]
  · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ l + a ≤ d)]

omit [AddCommGroup N] [Module ℂ N] in
lemma finrank_polDeg'_sub {d l : ℕ} (a : ℕ) (h : l ≤ d) :
    Module.finrank ℂ (polDeg' M (d - l) a) = Module.finrank ℂ (polDeg' M d (l + a)) := by
  rw [polDeg'_sub a h]

variable [Fintype ι] [P.IsCrystallographic] [P.IsReduced] [Module.Finite ℂ M]

/-- Proposición 4.5: toda clase de `e · R_{H_v}` en grado `d` es la restricción a la coclase
`W_J v` de un elemento de grado `d` del nivel de `v`. Usa los Hechos A2 y A3. -/
theorem map_mulE_le_map_resv {ΦH J : Set ι} (hH : IsHessenberg P b ΦH) (hJ : J ⊆ b.support)
    {ρ : weylSub P Set.univ → ℕ} (hρ : EsOrden P b J ρ)
    (hfree : Module.Free (Pol M) (gkm P (weylSub P Set.univ) ΦH))
    (hB : HechoA3 P b (weylSub P Set.univ) ΦH)
    (hBL : ∀ v ∈ minReps P b J, HechoA3 P b (weylSub P J) (leviHess P b ΦH J v))
    {v : M ≃ₗ[ℂ] M} (hv : v ∈ minReps P b J) (d : ℕ) (hd : ellH P b ΦH v ≤ d) :
    (gkmDeg P (weylSub P J) (leviHess P b ΦH J v) (d - ellH P b ΦH v)).map
        (mulE P b ΦH J v) ≤
      (Lev P ΦH ρ (ρ ⟨v, hv.1⟩) d).map (resv P J hv.1) := by
  classical
  have : Fintype (weylSub P Set.univ) := Fintype.ofFinite _
  have : Fintype (weylSub P J) := Fintype.ofFinite _
  have : Finite {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J} :=
    Finite.of_injective (fun v => (⟨v.1, v.2.1⟩ : weylSub P Set.univ))
      (fun a b h => by
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h)
  have : Fintype {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J} := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := exists_esGen P (weylSub P Set.univ) ΦH (fun x => ellH P b ΦH x.1)
    (hechoA3_card P b _ _ hB)
  have hL : ∀ w : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J}, ∃ uL,
      EsGen P (weylSub P J) (leviHess P b ΦH J w.1)
        (fun x => ellH P b (leviHess P b ΦH J w.1) x.1) uL :=
    fun w => exists_esGen P (weylSub P J) _ _ (hechoA3_card P b _ _ (hBL w.1 w.2))
  choose uL huL using hL
  -- Recuento. Para cada coclase `w`:
  --   `g w`  = dimensión de la restricción del nivel de `w` (en grado `d`) a su coclase;
  --   `Bw w` = dimensión de `(R_{H_w})_{d - ℓ_H(w)}`;
  --   `D w`  = cota de la serie de Hilbert, `∑_{x ∈ W_J} dim S_{d - ℓ_H(w) - ℓ_{H_w}(x)}`.
  -- Se tiene `g ≤ Bw ≤ D` término a término (Lemas 4.2–4.4 y Nakayama graduado) y
  -- `∑ D = ∑_{x ∈ W} dim S_{d - ℓ_H(x)} ≤ dim (R_H)_d ≤ ∑ g` (Lema 3.3, libertad y filtración);
  -- por tanto `g = Bw` para toda coclase.
  let g : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J} → ℕ := fun w =>
    Module.finrank ℂ ((Lev P ΦH ρ (ρ ⟨w.1, w.2.1⟩) d).map (resv P J w.2.1))
  let Bw : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J} → ℕ := fun w =>
    if ellH P b ΦH w.1 ≤ d then
      Module.finrank ℂ (gkmDeg P (weylSub P J) (leviHess P b ΦH J w.1) (d - ellH P b ΦH w.1))
    else 0
  let D : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J} → ℕ := fun w =>
    ∑ x : weylSub P J, Module.finrank ℂ
      (polDeg' M d (ellH P b ΦH w.1 + ellH P b (leviHess P b ΦH J w.1) x.1))
  have h1 : ∑ x : weylSub P Set.univ, Module.finrank ℂ (polDeg' M d (ellH P b ΦH x.1)) ≤
      Module.finrank ℂ (gkmDeg P (weylSub P Set.univ) ΦH d) :=
    le_finrank_gkmDeg P _ _ hu d
  have h2 : Module.finrank ℂ (gkmDeg P (weylSub P Set.univ) ΦH d) ≤ ∑ w, g w :=
    finrank_gkmDeg_le_sum P b ΦH hJ hρ d
  have h3 : ∀ w, g w ≤ Bw w := by
    intro w
    have hle := map_resv_Lev_le P b hH hJ hρ w.2 d
    by_cases hw : ellH P b ΦH w.1 ≤ d
    · rw [ite_eq_left hw] at hle
      have h := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
      change _ ≤ (if ellH P b ΦH w.1 ≤ d then _ else 0)
      rw [ite_eq_left hw]
      exact h
    · rw [ite_eq_right hw] at hle
      have h := Submodule.finrank_mono hle
      rw [finrank_bot] at h
      change _ ≤ (if ellH P b ΦH w.1 ≤ d then _ else 0)
      rw [ite_eq_right hw]
      exact h
  have h4 : ∀ w, Bw w ≤ D w := by
    intro w
    change (if ellH P b ΦH w.1 ≤ d then _ else 0) ≤ _
    by_cases hw : ellH P b ΦH w.1 ≤ d
    · rw [ite_eq_left hw]
      have h := finrank_gkmDeg_le P (weylSub P J) (leviHess P b ΦH J w.1) (huL w)
        (d - ellH P b ΦH w.1)
      simp only [finrank_polDeg'_sub _ hw] at h
      exact h
    · rw [ite_eq_right hw]
      exact Nat.zero_le _
  have h5 : ∑ x : weylSub P Set.univ, Module.finrank ℂ (polDeg' M d (ellH P b ΦH x.1)) =
      ∑ w, D w := by
    rw [← Equiv.sum_comp (factorEquiv P b hJ), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ((factorEquiv P b hJ (w, x) : weylSub P Set.univ) : M ≃ₗ[ℂ] M) = x.1 * w.1 := rfl
    rw [this, ellH_mul P b hH hJ x.2 w.2]
  have h6 : ∑ w, g w = ∑ w, D w :=
    le_antisymm (Finset.sum_le_sum fun w _ => (h3 w).trans (h4 w))
      (by rw [← h5]; exact h1.trans h2)
  have h7 := (Finset.sum_eq_sum_iff_of_le (fun w _ => (h3 w).trans (h4 w))).1 h6
    ⟨v, hv⟩ (Finset.mem_univ _)
  have h8 : Bw ⟨v, hv⟩ ≤ g ⟨v, hv⟩ := by
    rw [h7]
    exact h4 _
  have h8' : (if ellH P b ΦH v ≤ d then
      Module.finrank ℂ (gkmDeg P (weylSub P J) (leviHess P b ΦH J v) (d - ellH P b ΦH v))
        else 0) ≤
      Module.finrank ℂ ((Lev P ΦH ρ (ρ ⟨v, hv.1⟩) d).map (resv P J hv.1)) := h8
  rw [ite_eq_left hd] at h8'
  have hle := map_resv_Lev_le P b hH hJ hρ hv d
  rw [ite_eq_left hd] at hle
  have e := (Submodule.equivMapOfInjective (mulE P b ΦH J v) (mulE_injective P b ΦH J v)
    (gkmDeg P (weylSub P J) (leviHess P b ΦH J v) (d - ellH P b ΦH v))).finrank_eq
  exact (Submodule.eq_of_le_of_finrank_le hle (by rw [← e]; exact h8')).ge

end Sobreyectividad

/-! ### La acción punto: propiedades básicas -/

section Punto

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N)

omit [AddCommGroup N] [Module ℂ N] in
lemma dot_apply (G : Subgroup (M ≃ₗ[ℂ] M)) (w : G) (p : G → Pol M) (u : G) :
    dot G w p u = polAct (w : M ≃ₗ[ℂ] M) (p (w⁻¹ * u)) := rfl

omit [AddCommGroup N] [Module ℂ N] in
lemma dot_mul (G : Subgroup (M ≃ₗ[ℂ] M)) (w₁ w₂ : G) (p : G → Pol M) :
    dot G (w₁ * w₂) p = dot G w₁ (dot G w₂ p) := by
  funext u
  rw [dot_apply, dot_apply, dot_apply, Subgroup.coe_mul, polAct_mul_apply, mul_inv_rev,
    mul_assoc]

omit [AddCommGroup N] [Module ℂ N] in
lemma polAct_mem_polDeg (g : M ≃ₗ[ℂ] M) {j : ℕ} {x : Pol M} (hx : x ∈ polDeg M j) :
    polAct g x ∈ polDeg M j := by
  have h1 : (LinearMap.range (SymmetricAlgebra.ι ℂ M)).map (polAct g).toLinearMap ≤
      LinearMap.range (SymmetricAlgebra.ι ℂ M) := by
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨g m, (polAct_ι g m).symm⟩
  have h2 := Submodule.mem_map_of_mem (f := (polAct g).toLinearMap) hx
  rw [polDeg, Submodule.map_pow] at h2
  exact pow_le_pow_left' h1 j h2

lemma dot_mem_gkm (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (w : G) {p : G → Pol M}
    (hp : p ∈ gkm P G E) : dot G w p ∈ gkm P G E := by
  rw [mem_gkm_iff] at hp ⊢
  intro u u' i hi h
  have h' : ((w⁻¹ * u' : G) : M ≃ₗ[ℂ] M) =
      ((w⁻¹ * u : G) : M ≃ₗ[ℂ] M) * P.reflection i := by
    simp [h, mul_assoc]
  have := map_dvd (polAct (w : M ≃ₗ[ℂ] M)) (hp (w⁻¹ * u) (w⁻¹ * u') i hi h')
  rw [map_sub, polAct_ι] at this
  rw [dot_apply, dot_apply]
  convert this using 2
  simp

lemma dot_mem_gkmDeg (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (j : ℕ) (w : G) {p : G → Pol M}
    (hp : p ∈ gkmDeg P G E j) : dot G w p ∈ gkmDeg P G E j := by
  rw [mem_gkmDeg_iff] at hp ⊢
  exact ⟨dot_mem_gkm P G E w hp.1, fun u => polAct_mem_polDeg _ (hp.2 _)⟩

lemma cohAct_mk (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (j : ℕ) (w : G)
    (p : gkmDeg P G E j) :
    cohAct P G E j w (cohMk P G E j p) =
      cohMk P G E j ⟨dot G w p.1, dot_mem_gkmDeg P G E j w p.2⟩ := rfl

lemma cohAct_mul (G : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (j : ℕ) (w₁ w₂ : G)
    (c : Coh P G E j) :
    cohAct P G E j (w₁ * w₂) c = cohAct P G E j w₁ (cohAct P G E j w₂ c) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact congrArg Submodule.Quotient.mk (Subtype.ext (dot_mul G w₁ w₂ x.1))

end Punto

/-! ### Secciones equivariantes (Maschke) -/

section Maschke

/-- Promedio de Maschke: una sobreyección equivariante entre representaciones complejas de un
grupo finito tiene una sección equivariante. -/
theorem exists_equivariant_section {G : Type*} [Group G] [Finite G] {X Q : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Q] [Module ℂ Q]
    (aX : G → X →ₗ[ℂ] X) (aQ : G → Q →ₗ[ℂ] Q)
    (haX : ∀ g h x, aX (g * h) x = aX g (aX h x))
    (haQ : ∀ g h c, aQ (g * h) c = aQ g (aQ h c)) (haQ1 : ∀ c, aQ 1 c = c)
    (φ : X →ₗ[ℂ] Q) (hφ : Function.Surjective φ) (heq : ∀ g x, φ (aX g x) = aQ g (φ x)) :
    ∃ τ : Q →ₗ[ℂ] X, (∀ c, φ (τ c) = c) ∧ ∀ g c, τ (aQ g c) = aX g (τ c) := by
  have := Fintype.ofFinite G
  obtain ⟨τ₀, hτ₀⟩ := LinearMap.exists_rightInverse_of_surjective φ (LinearMap.range_eq_top.2 hφ)
  have hτ₀' : ∀ c, φ (τ₀ c) = c := fun c => LinearMap.congr_fun hτ₀ c
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨(Fintype.card G : ℂ)⁻¹ • ∑ g : G, aX g ∘ₗ τ₀ ∘ₗ aQ g⁻¹, ?_, ?_⟩
  · intro c
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
      map_sum, heq, hτ₀', ← haQ, mul_inv_cancel, haQ1, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · intro h c
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
      map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft h)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_mulLeft, haX, ← haQ]
    congr 3
    group

end Maschke

/-! ### Las aplicaciones `ψ_v` y `φ_v` -/

section Psi

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N) (b : P.Base) [Fintype ι] [P.IsCrystallographic] [P.IsReduced]
  {ΦH J : Set ι} {ρ : weylSub P Set.univ → ℕ}

/-- Contexto de la filtración: hipótesis y la sobreyectividad de la Proposición 4.5. -/
structure Ctx (ΦH J : Set ι) (ρ : weylSub P Set.univ → ℕ) : Prop where
  hH : IsHessenberg P b ΦH
  hJ : J ⊆ b.support
  hρ : EsOrden P b J ρ
  surj : ∀ (v : M ≃ₗ[ℂ] M) (hv : v ∈ minReps P b J) (d : ℕ), ellH P b ΦH v ≤ d →
    (gkmDeg P (weylSub P J) (leviHess P b ΦH J v) (d - ellH P b ΦH v)).map
        (mulE P b ΦH J v) ≤
      (Lev P ΦH ρ (ρ ⟨v, hv.1⟩) d).map (resv P J hv.1)

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma resv_dot {v : M ≃ₗ[ℂ] M} (hv : v ∈ weylSub P Set.univ) (x : weylSub P J)
    (p : weylSub P Set.univ → Pol M) :
    resv P J hv (dot (weylSub P Set.univ) (inclJ P J x) p) =
      dot (weylSub P J) x (resv P J hv p) := by
  funext u
  rw [resv_apply, dot_apply, dot_apply, resv_apply]
  change polAct (x : M ≃ₗ[ℂ] M) (p _) = polAct (x : M ≃ₗ[ℂ] M) (p _)
  congr 2

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma resv_smul' {v : M ≃ₗ[ℂ] M} (hv : v ∈ weylSub P Set.univ) (f : Pol M)
    (p : weylSub P Set.univ → Pol M) : resv P J hv (f • p) = f • resv P J hv p := rfl

omit [P.IsCrystallographic] [P.IsReduced] in
lemma mulE_smul' (v : M ≃ₗ[ℂ] M) (f : Pol M) (q : weylSub P J → Pol M) :
    mulE P b ΦH J v (f • q) = f • mulE P b ΦH J v q := by
  funext u
  simp only [mulE_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma mulE_dot (hJ : J ⊆ b.support) {v : M ≃ₗ[ℂ] M} (hv : v ∈ weylSub P Set.univ)
    (x : weylSub P J) (q : weylSub P J → Pol M) :
    mulE P b ΦH J v (dot (weylSub P J) x q) = dot (weylSub P J) x (mulE P b ΦH J v q) := by
  funext u
  rw [mulE_apply, dot_apply, dot_apply, mulE_apply, map_mul]
  congr 1
  rw [← eul_mul P b ΦH J hJ x.2 (mul_mem (weylSub_le P J (x⁻¹ * u).2) hv)]
  congr 1
  change (u : M ≃ₗ[ℂ] M) * v = (x : M ≃ₗ[ℂ] M) * ((x : M ≃ₗ[ℂ] M)⁻¹ * (u : M ≃ₗ[ℂ] M) * v)
  group

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma dot_mem_Lev (hρ : EsOrden P b J ρ) (x : weylSub P J) {n d : ℕ}
    {p : weylSub P Set.univ → Pol M} (hp : p ∈ Lev P ΦH ρ n d) :
    dot (weylSub P Set.univ) (inclJ P J x) p ∈ Lev P ΦH ρ n d := by
  refine ⟨dot_mem_gkmDeg P _ _ _ _ hp.1, fun y hy => ?_⟩
  rw [dot_apply]
  have h1 : ρ ((inclJ P J x)⁻¹ * y) = ρ y := by
    have := hρ.inv x⁻¹ y
    rwa [map_inv] at this
  rw [hp.2 _ (by rw [h1]; exact hy), map_zero]

/-- Acción punto de `W_J` sobre un nivel de la filtración. -/
def actLev (hρ : EsOrden P b J ρ) (x : weylSub P J) (n d : ℕ) :
    Lev P ΦH ρ n d →ₗ[ℂ] Lev P ΦH ρ n d :=
  (dot (weylSub P Set.univ) (inclJ P J x)).restrict (fun _ hp => dot_mem_Lev P b hρ x hp)

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma actLev_coe (hρ : EsOrden P b J ρ) (x : weylSub P J) (n d : ℕ) (p : Lev P ΦH ρ n d) :
    (actLev P b hρ x n d p : weylSub P Set.univ → Pol M) =
      dot (weylSub P Set.univ) (inclJ P J x) p.1 := rfl

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma actLev_mul (hρ : EsOrden P b J ρ) (x y : weylSub P J) (n d : ℕ) (p : Lev P ΦH ρ n d) :
    actLev P b hρ (x * y) n d p = actLev P b hρ x n d (actLev P b hρ y n d p) := by
  apply Subtype.ext
  rw [actLev_coe, actLev_coe, actLev_coe, map_mul, dot_mul]

variable {P b}

/-- `ψ_v`: división por la clase de Euler de la restricción a la coclase `W_J v`. -/
def psi (C : Ctx P b ΦH J ρ) {v : M ≃ₗ[ℂ] M} (hv : v ∈ minReps P b J) {d : ℕ}
    (hd : ellH P b ΦH v ≤ d) :
    Lev P ΦH ρ (ρ ⟨v, hv.1⟩) d →ₗ[ℂ]
      gkmDeg P (weylSub P J) (leviHess P b ΦH J v) (d - ellH P b ΦH v) :=
  (Submodule.equivMapOfInjective (mulE P b ΦH J v) (mulE_injective P b ΦH J v)
      (gkmDeg P (weylSub P J) (leviHess P b ΦH J v) (d - ellH P b ΦH v))).symm.toLinearMap ∘ₗ
    (resv P J hv.1).restrict (fun p hp => by
      have := map_resv_Lev_le P b C.hH C.hJ C.hρ hv d (Submodule.mem_map_of_mem hp)
      rwa [ite_eq_left hd] at this)

lemma mulE_psi (C : Ctx P b ΦH J ρ) {v : M ≃ₗ[ℂ] M} (hv : v ∈ minReps P b J) {d : ℕ}
    (hd : ellH P b ΦH v ≤ d) (p : Lev P ΦH ρ (ρ ⟨v, hv.1⟩) d) :
    mulE P b ΦH J v (psi C hv hd p).1 = resv P J hv.1 p.1 := by
  have := (Submodule.equivMapOfInjective (mulE P b ΦH J v) (mulE_injective P b ΦH J v)
    (gkmDeg P (weylSub P J) (leviHess P b ΦH J v) (d - ellH P b ΦH v))).apply_symm_apply
      ((resv P J hv.1).restrict (fun p hp => by
        have := map_resv_Lev_le P b C.hH C.hJ C.hρ hv d (Submodule.mem_map_of_mem hp)
        rwa [ite_eq_left hd] at this) p)
  exact congrArg Subtype.val this

lemma psi_surjective (C : Ctx P b ΦH J ρ) {v : M ≃ₗ[ℂ] M} (hv : v ∈ minReps P b J) {d : ℕ}
    (hd : ellH P b ΦH v ≤ d) : Function.Surjective (psi C hv hd) := by
  intro q
  obtain ⟨p, hp, hpq⟩ := Submodule.mem_map.1 (C.surj v hv d hd (Submodule.mem_map_of_mem q.2))
  refine ⟨⟨p, hp⟩, Subtype.ext (mulE_injective P b ΦH J v ?_)⟩
  rw [mulE_psi C hv hd ⟨p, hp⟩]
  exact hpq

lemma psi_actLev (C : Ctx P b ΦH J ρ) {v : M ≃ₗ[ℂ] M} (hv : v ∈ minReps P b J) {d : ℕ}
    (hd : ellH P b ΦH v ≤ d) (x : weylSub P J) (p : Lev P ΦH ρ (ρ ⟨v, hv.1⟩) d) :
    (psi C hv hd (actLev P b C.hρ x _ d p)).1 = dot (weylSub P J) x (psi C hv hd p).1 := by
  apply mulE_injective P b ΦH J v
  rw [mulE_psi, actLev_coe, resv_dot, mulE_dot P b C.hJ hv.1, mulE_psi]

/-- `φ_v`: la clase de `ψ_v(p)` en la cohomología del Levi. -/
def phi (C : Ctx P b ΦH J ρ) {v : M ≃ₗ[ℂ] M} (hv : v ∈ minReps P b J) {d : ℕ}
    (hd : ellH P b ΦH v ≤ d) :
    Lev P ΦH ρ (ρ ⟨v, hv.1⟩) d →ₗ[ℂ]
      Coh P (weylSub P J) (leviHess P b ΦH J v) (d - ellH P b ΦH v) :=
  cohMk P _ _ _ ∘ₗ psi C hv hd

lemma phi_surjective (C : Ctx P b ΦH J ρ) {v : M ≃ₗ[ℂ] M} (hv : v ∈ minReps P b J) {d : ℕ}
    (hd : ellH P b ΦH v ≤ d) : Function.Surjective (phi C hv hd) :=
  (cohMk_surjective P _ _ _).comp (psi_surjective C hv hd)

lemma phi_actLev (C : Ctx P b ΦH J ρ) {v : M ≃ₗ[ℂ] M} (hv : v ∈ minReps P b J) {d : ℕ}
    (hd : ellH P b ΦH v ≤ d) (x : weylSub P J) (p : Lev P ΦH ρ (ρ ⟨v, hv.1⟩) d) :
    phi C hv hd (actLev P b C.hρ x _ d p) =
      cohAct P (weylSub P J) (leviHess P b ΦH J v) (d - ellH P b ΦH v) x (phi C hv hd p) := by
  change cohMk P _ _ _ (psi C hv hd (actLev P b C.hρ x _ d p)) =
    cohAct P _ _ _ x (cohMk P _ _ _ (psi C hv hd p))
  rw [cohAct_mk]
  congr 1
  exact Subtype.ext (psi_actLev C hv hd x p)

omit [P.IsCrystallographic] [P.IsReduced] in
/-- Elevación de `𝔪 · R_{H_v}` (en grado `j - ℓ_H(v)`) a `𝔪 · R_H` (en grado `j`) dentro del
nivel de `v`, usando la sobreyectividad de `ψ_v` en grados menores. -/
lemma exists_aug_lift (C : Ctx P b ΦH J ρ) {v : M ≃ₗ[ℂ] M} (hv : v ∈ minReps P b J) {j : ℕ}
    (hd : ellH P b ΦH v ≤ j) {q : weylSub P J → Pol M}
    (hq : q ∈ augGkmDeg P (weylSub P J) (leviHess P b ΦH J v) (j - ellH P b ΦH v)) :
    ∃ a ∈ augGkmDeg P (weylSub P Set.univ) ΦH j, a ∈ vanish P ρ (ρ ⟨v, hv.1⟩) ∧
      resv P J hv.1 a = mulE P b ΦH J v q := by
  have hq' := augGkmDeg_le_span P _ _ _ hq
  clear hq
  induction hq' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a₀, f, q₀, ha1, ha2, hf, hq₀, rfl⟩ := hx
    have he : j - ellH P b ΦH v - a₀ = j - a₀ - ellH P b ΦH v := by omega
    rw [he] at hq₀
    obtain ⟨p₀, hp₀, hres⟩ := Submodule.mem_map.1
      (C.surj v hv (j - a₀) (by omega) (Submodule.mem_map_of_mem hq₀))
    refine ⟨f • p₀, ?_, ?_, ?_⟩
    · rw [mem_augGkmDeg_iff]
      have h1 := smul_mem_gkmDeg P _ _ hf hp₀.1
      have he2 : a₀ + (j - a₀) = j := by omega
      rw [he2] at h1
      exact ⟨Submodule.smul_mem_smul (polDeg_le_aug ha1 hf)
        ((mem_gkmDeg_iff P _ _ _ _).1 hp₀.1).1, ((mem_gkmDeg_iff P _ _ _ _).1 h1).2⟩
    · intro y hy
      rw [Pi.smul_apply, hp₀.2 y hy, smul_zero]
    · rw [resv_smul', hres, mulE_smul']
  | zero => exact ⟨0, zero_mem _, zero_mem _, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a₁, h1, h2, h3⟩ := hx
    obtain ⟨a₂, h1', h2', h3'⟩ := hy
    exact ⟨a₁ + a₂, add_mem h1 h1', add_mem h2 h2', by rw [map_add, map_add, h3, h3']⟩
  | smul c x _ hx =>
    obtain ⟨a₁, h1, h2, h3⟩ := hx
    exact ⟨c • a₁, Submodule.smul_mem _ c h1, Submodule.smul_mem _ c h2,
      by rw [map_smul, map_smul, h3]⟩

/-- Si `φ_v(p) = 0`, entonces `p` es, módulo `𝔪 · R_H`, un elemento del nivel siguiente. -/
lemma exists_aug_of_phi_eq_zero (C : Ctx P b ΦH J ρ) {v : M ≃ₗ[ℂ] M}
    (hv : v ∈ minReps P b J) {j : ℕ} (hd : ellH P b ΦH v ≤ j)
    (p : Lev P ΦH ρ (ρ ⟨v, hv.1⟩) j) (hp : phi C hv hd p = 0) :
    ∃ a ∈ augGkmDeg P (weylSub P Set.univ) ΦH j,
      (p : weylSub P Set.univ → Pol M) - a ∈ Lev P ΦH ρ (ρ ⟨v, hv.1⟩ + 1) j := by
  have h1 : ((psi C hv hd p : gkmDeg P (weylSub P J) (leviHess P b ΦH J v)
      (j - ellH P b ΦH v)) : weylSub P J → Pol M) ∈
      augGkmDeg P (weylSub P J) (leviHess P b ΦH J v) (j - ellH P b ΦH v) :=
    (cohMk_eq_zero_iff P _ _ _ _).1 hp
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_aug_lift C hv hd h1
  refine ⟨a, ha1, ?_⟩
  apply Lev_inf_ker_le P b ΦH C.hρ hv j
  refine ⟨⟨sub_mem p.2.1 (augGkmDeg_le_gkmDeg P _ _ _ ha1), sub_mem p.2.2 ha2⟩, ?_⟩
  change resv P J hv.1 ((p : weylSub P Set.univ → Pol M) - a) = 0
  rw [map_sub, ha3, ← mulE_psi C hv hd p, sub_self]

lemma Lev_le_succ_of_not_le (C : Ctx P b ΦH J ρ) {v : M ≃ₗ[ℂ] M} (hv : v ∈ minReps P b J)
    {j : ℕ} (hd : ¬ ellH P b ΦH v ≤ j) :
    Lev P ΦH ρ (ρ ⟨v, hv.1⟩) j ≤ Lev P ΦH ρ (ρ ⟨v, hv.1⟩ + 1) j := by
  intro p hp
  apply Lev_inf_ker_le P b ΦH C.hρ hv j
  refine ⟨hp, ?_⟩
  have := map_resv_Lev_le P b C.hH C.hJ C.hρ hv j (Submodule.mem_map_of_mem hp)
  rw [ite_eq_right hd] at this
  exact LinearMap.mem_ker.2 ((Submodule.mem_bot ℂ).1 this)

end Psi

/-! ### Conclusión: el isomorfismo equivariante -/

section Abstracto

/-- La inversa de una biyección lineal que entrelaza dos aplicaciones también las entrelaza. -/
lemma symm_ofBijective_comm {A B : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B]
    [Module ℂ B] (Θ : A →ₗ[ℂ] B) (hΘ : Function.Bijective Θ) (aA : A → A) (aB : B → B)
    (h : ∀ q, aB (Θ q) = Θ (aA q)) (c : B) :
    (LinearEquiv.ofBijective Θ hΘ).symm (aB c) = aA ((LinearEquiv.ofBijective Θ hΘ).symm c) := by
  apply (LinearEquiv.ofBijective Θ hΘ).injective
  rw [LinearEquiv.apply_symm_apply]
  change aB c = Θ (aA ((LinearEquiv.ofBijective Θ hΘ).symm c))
  rw [← h]
  congr 1
  exact ((LinearEquiv.ofBijective Θ hΘ).apply_symm_apply c).symm

/-- Una sobreyección lineal de un producto finito de espacios de dimensión finita sobre un
espacio de la misma dimensión es inyectiva. -/
lemma injective_of_surjective_of_finrank_eq {V : Type*} [Finite V] {Q : V → Type*}
    [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)] [∀ v, Module.Finite ℂ (Q v)]
    {B : Type*} [AddCommGroup B] [Module ℂ B] [Module.Finite ℂ B]
    (Θ : ((v : V) → Q v) →ₗ[ℂ] B)
    (h : Module.finrank ℂ ((v : V) → Q v) = Module.finrank ℂ B)
    (hs : Function.Surjective Θ) : Function.Injective Θ :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).2 hs

end Abstracto

section Conclusion

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} {b : P.Base} [Fintype ι] [P.IsCrystallographic] [P.IsReduced]
  {ΦH J : Set ι} {ρ : weylSub P Set.univ → ℕ}

/-- Secciones `W_J`-equivariantes de las `φ_v` (Maschke). -/
theorem exists_sections (C : Ctx P b ΦH J ρ) (j : ℕ) :
    ∃ τ : ∀ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j},
        Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) →ₗ[ℂ]
          Lev P ΦH ρ (ρ ⟨v.1, v.2.1.1⟩) j,
      (∀ v c, phi C v.2.1 v.2.2 (τ v c) = c) ∧
      ∀ v (x : weylSub P J) c, τ v (cohAct P _ _ _ x c) = actLev P b C.hρ x _ j (τ v c) := by
  have h : ∀ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j},
      ∃ τ : Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) →ₗ[ℂ]
          Lev P ΦH ρ (ρ ⟨v.1, v.2.1.1⟩) j,
        (∀ c, phi C v.2.1 v.2.2 (τ c) = c) ∧
        ∀ (x : weylSub P J) c, τ (cohAct P _ _ _ x c) = actLev P b C.hρ x _ j (τ c) := by
    intro v
    exact exists_equivariant_section (fun x => actLev P b C.hρ x _ j)
      (fun x => cohAct P _ _ _ x)
      (fun x y p => actLev_mul P b C.hρ x y _ j p) (fun x y c => cohAct_mul P _ _ _ x y c)
      (fun c => cohAct_one P _ _ _ c)
      (phi C v.2.1 v.2.2) (phi_surjective C v.2.1 v.2.2)
      (fun x p => phi_actLev C v.2.1 v.2.2 x p)
  choose τ hτ using h
  exact ⟨τ, fun v c => (hτ v).1 c, fun v x c => (hτ v).2 x c⟩

/-- Paso al cociente de una aplicación con valores en un nivel de la filtración. -/
def thetaV {Q : Type*} [AddCommGroup Q] [Module ℂ Q] {n j : ℕ}
    (t : Q →ₗ[ℂ] Lev P ΦH ρ n j) : Q →ₗ[ℂ] Coh P (weylSub P Set.univ) ΦH j :=
  cohMk P (weylSub P Set.univ) ΦH j ∘ₗ Submodule.inclusion inf_le_left ∘ₗ t

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma thetaV_apply {Q : Type*} [AddCommGroup Q] [Module ℂ Q] {n j : ℕ}
    (t : Q →ₗ[ℂ] Lev P ΦH ρ n j) (c : Q) :
    thetaV t c = cohMk P (weylSub P Set.univ) ΦH j ⟨(t c).1, (t c).2.1⟩ := rfl

/-- La aplicación `Θ : ⨁_v H^{2(j-ℓ_H(v))}(Hess(s,H_v)) → H^{2j}(Hess(s,H))`, suma de las
secciones `τ_v` seguidas del paso al cociente. -/
def Theta (j : ℕ) [Fintype {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}]
    (τ : ∀ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j},
      Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) →ₗ[ℂ]
        Lev P ΦH ρ (ρ ⟨v.1, v.2.1.1⟩) j) :
    ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}) →
      Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1)) →ₗ[ℂ]
      Coh P (weylSub P Set.univ) ΦH j :=
  ∑ v, thetaV (τ v) ∘ₗ LinearMap.proj v

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma Theta_apply (j : ℕ) [Fintype {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}]
    (τ : ∀ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j},
      Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) →ₗ[ℂ]
        Lev P ΦH ρ (ρ ⟨v.1, v.2.1.1⟩) j)
    (q : (v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}) →
      Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1)) :
    Theta j τ q = ∑ v, thetaV (τ v) (q v) := by
  simp only [Theta, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
lemma Theta_single (j : ℕ) [Fintype {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}]
    [DecidableEq {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}]
    (τ : ∀ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j},
      Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) →ₗ[ℂ]
        Lev P ΦH ρ (ρ ⟨v.1, v.2.1.1⟩) j)
    (v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j})
    (c : Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1)) :
    Theta j τ (Pi.single v c) = thetaV (τ v) c := by
  rw [Theta_apply, Finset.sum_eq_single v]
  · rw [Pi.single_eq_same]
  · intro w _ hw
    rw [Pi.single_eq_of_ne hw, map_zero]
  · intro h
    exact absurd (Finset.mem_univ v) h

omit [P.IsCrystallographic] [P.IsReduced] in
lemma Theta_equivariant (C : Ctx P b ΦH J ρ) (j : ℕ)
    [Fintype {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}]
    (τ : ∀ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j},
      Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) →ₗ[ℂ]
        Lev P ΦH ρ (ρ ⟨v.1, v.2.1.1⟩) j)
    (hτ : ∀ v (x : weylSub P J) c,
      τ v (cohAct P _ _ _ x c) = actLev P b C.hρ x _ j (τ v c))
    (x : weylSub P J)
    (q : (v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}) →
      Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1)) :
    cohAct P (weylSub P Set.univ) ΦH j (inclJ P J x) (Theta j τ q) =
      Theta j τ (fun v => cohAct P _ _ _ x (q v)) := by
  rw [Theta_apply, Theta_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [thetaV_apply, thetaV_apply, cohAct_mk]
  congr 1
  apply Subtype.ext
  change dot (weylSub P Set.univ) (inclJ P J x) (τ v (q v)).1 = (τ v (cohAct P _ _ _ x (q v))).1
  rw [hτ v x (q v), actLev_coe]

/-- `Θ` es sobreyectiva: inducción descendente sobre los niveles de la filtración. -/
theorem Theta_surjective (C : Ctx P b ΦH J ρ) (j : ℕ)
    [Fintype {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}]
    (τ : ∀ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j},
      Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) →ₗ[ℂ]
        Lev P ΦH ρ (ρ ⟨v.1, v.2.1.1⟩) j)
    (hτ : ∀ v c, phi C v.2.1 v.2.2 (τ v c) = c) :
    Function.Surjective (Theta j τ) := by
  classical
  have : Fintype (weylSub P Set.univ) := Fintype.ofFinite _
  obtain ⟨N, hN⟩ : ∃ N, ∀ y : weylSub P Set.univ, ρ y < N :=
    ⟨Finset.univ.sup ρ + 1, fun y => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ y))⟩
  -- La clase de todo elemento del nivel `n` está en la imagen de `Θ`: inducción en `N - n`.
  have key : ∀ k n, N ≤ n + k → ∀ p (hp : p ∈ Lev P ΦH ρ n j),
      cohMk P (weylSub P Set.univ) ΦH j ⟨p, hp.1⟩ ∈ LinearMap.range (Theta j τ) := by
    intro k
    induction k with
    | zero =>
      -- Si `n ≥ N`, el nivel `n` es nulo.
      intro n hn p hp
      have hp0 : p = 0 := by
        funext y
        exact hp.2 y (lt_of_lt_of_le (hN y) (by omega))
      subst hp0
      have h0 : (⟨0, hp.1⟩ : gkmDeg P (weylSub P Set.univ) ΦH j) = 0 := rfl
      rw [h0, map_zero]
      exact zero_mem _
    | succ k ih =>
      intro n hn p hp
      by_cases h : ∃ v, ∃ hv : v ∈ minReps P b J, ρ ⟨v, hv.1⟩ = n
      · obtain ⟨v, hv, rfl⟩ := h
        by_cases hd : ellH P b ΦH v ≤ j
        · -- El nivel `n` corresponde a la coclase de `v`, con `ℓ_H(v) ≤ j`: se resta
          -- `τ_v (φ_v p)`; la diferencia está en `ker φ_v`, luego es, módulo `𝔪 · R_H`, un
          -- elemento del nivel `n + 1`.
          have hc : phi C hv hd ((⟨p, hp⟩ : Lev P ΦH ρ (ρ ⟨v, hv.1⟩) j) -
              τ ⟨v, hv, hd⟩ (phi C hv hd ⟨p, hp⟩)) = 0 := by
            rw [map_sub, hτ ⟨v, hv, hd⟩ (phi C hv hd ⟨p, hp⟩), sub_self]
          obtain ⟨a, ha, hlev⟩ := exists_aug_of_phi_eq_zero C hv hd _ hc
          have h1 := ih (ρ ⟨v, hv.1⟩ + 1) (by omega) _ hlev
          have h4 : cohMk P (weylSub P Set.univ) ΦH j ⟨a, augGkmDeg_le_gkmDeg P _ _ _ ha⟩ = 0 :=
            (cohMk_eq_zero_iff P _ _ _ _).2 ha
          have h3 : (⟨p, hp.1⟩ : gkmDeg P (weylSub P Set.univ) ΦH j) =
              ⟨_, hlev.1⟩ + ⟨a, augGkmDeg_le_gkmDeg P _ _ _ ha⟩ +
                ⟨(τ ⟨v, hv, hd⟩ (phi C hv hd ⟨p, hp⟩)).1,
                  (τ ⟨v, hv, hd⟩ (phi C hv hd ⟨p, hp⟩)).2.1⟩ := by
            apply Subtype.ext
            change p = (p - (τ ⟨v, hv, hd⟩ (phi C hv hd ⟨p, hp⟩)).1 - a) + a +
              (τ ⟨v, hv, hd⟩ (phi C hv hd ⟨p, hp⟩)).1
            abel
          rw [h3, map_add, map_add, h4, add_zero, ← thetaV_apply, ← Theta_single j τ]
          exact add_mem h1 ⟨_, rfl⟩
        · -- Si `ℓ_H(v) > j`, por grado `p` se anula en la coclase de `v`.
          exact ih _ (by omega) p (Lev_le_succ_of_not_le C hv hd hp)
      · -- Ninguna coclase tiene nivel `n`: los niveles `n` y `n + 1` coinciden.
        exact ih (n + 1) (by omega) p
          (Lev_succ_of_forall_ne P b ΦH C.hJ C.hρ j (fun v hv hvn => h ⟨v, hv, hvn⟩) hp)
  intro c
  obtain ⟨p, rfl⟩ := cohMk_surjective P _ _ j c
  exact key N 0 (by omega) p.1 ⟨p.2, fun y hy => absurd hy (Nat.not_lt_zero _)⟩

/-- `Θ` es biyectiva (por recuento de dimensiones, Hecho A3). -/
theorem Theta_bijective [Module.Finite ℂ M] (C : Ctx P b ΦH J ρ)
    (hB : HechoA3 P b (weylSub P Set.univ) ΦH)
    (hBL : ∀ v ∈ minReps P b J, HechoA3 P b (weylSub P J) (leviHess P b ΦH J v)) (j : ℕ)
    [Fintype {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}]
    (τ : ∀ v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j},
      Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) →ₗ[ℂ]
        Lev P ΦH ρ (ρ ⟨v.1, v.2.1.1⟩) j)
    (hτ : ∀ v c, phi C v.2.1 v.2.2 (τ v c) = c) :
    Function.Bijective (Theta j τ) := by
  have hsurj := Theta_surjective C j τ hτ
  have hfr : Module.finrank ℂ
      ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}) →
        Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1)) =
      Module.finrank ℂ (Coh P (weylSub P Set.univ) ΦH j) :=
    (finrank_eq_of_betti P b C.hH C.hJ j (hB j) (fun v hv k => hBL v hv k)).symm
  exact ⟨injective_of_surjective_of_finrank_eq
    (Q := fun v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j} =>
        Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1))
    (B := Coh P (weylSub P Set.univ) ΦH j) (Theta j τ) hfr hsurj, hsurj⟩

/-- La conclusión de `Conjetura` a partir del contexto `Ctx` y de los números de Betti. -/
theorem conclusion_general [Module.Finite ℂ M] (C : Ctx P b ΦH J ρ)
    (hB : HechoA3 P b (weylSub P Set.univ) ΦH)
    (hBL : ∀ v ∈ minReps P b J, HechoA3 P b (weylSub P J) (leviHess P b ΦH J v)) (j : ℕ) :
    ∃ e : Coh P (weylSub P Set.univ) ΦH j ≃ₗ[ℂ]
        ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}) →
          Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1)),
      ∀ (x : weylSub P J) (c : Coh P (weylSub P Set.univ) ΦH j) v,
        e (cohAct P (weylSub P Set.univ) ΦH j (inclJ P J x) c) v =
          cohAct P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) x (e c v) := by
  classical
  have : Finite {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j} :=
    Finite.of_injective (fun v => (⟨v.1, v.2.1.1⟩ : weylSub P Set.univ))
      (fun a b h => by
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h)
  have : Fintype {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j} :=
    Fintype.ofFinite _
  obtain ⟨τ, hτ1, hτ2⟩ := exists_sections C j
  have hbij := Theta_bijective C hB hBL j τ hτ1
  refine ⟨(LinearEquiv.ofBijective (Theta j τ) hbij).symm, fun x c v => ?_⟩
  exact congrFun (symm_ofBijective_comm
    (A := (v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}) →
        Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1))
    (B := Coh P (weylSub P Set.univ) ΦH j) (Theta j τ) hbij
    (fun q v => cohAct P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) x (q v))
    (cohAct P (weylSub P Set.univ) ΦH j (inclJ P J x))
    (fun q => Theta_equivariant C j τ hτ2 x q) c) v

end Conclusion

end

/-- **Prueba condicional**: el Hecho A (libertad del módulo GKM y números de Betti, para `G` y
para los Levi `L_J`) implica la conjetura principal de arXiv 2610.04110. -/
theorem demostracion_condicional : HechoA → Conjetura := by
  intro hA ι M N _ _ _ _ _ P _ _ b s hs ΦH hH J hJ j
  have := Fintype.ofFinite ι
  have : Module.IsReflexive ℂ M := .of_isPerfPair P.toLinearMap
  obtain ⟨⟨hfree, hB⟩, hL⟩ := hA ι M N P b s hs ΦH hH
  obtain ⟨ρ, hρ⟩ := exists_orden P b hJ
  have C : Ctx P b ΦH J ρ := ⟨hH, hJ, hρ, fun v hv d hd =>
    map_mulE_le_map_resv P b hH hJ hρ hfree hB (fun v hv => (hL J hJ v hv).2) hv d hd⟩
  exact conclusion_general C hB (fun v hv => (hL J hJ v hv).2) j

end Conjeturas.Arxiv26100411001
