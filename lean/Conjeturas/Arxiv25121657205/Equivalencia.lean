import Conjeturas.Arxiv25121657205.Enunciado
import Conjeturas.Arxiv25121657205.EnunciadoB

/-!
# Equivalencia de las dos formalizaciones de la conjetura de arXiv:2512.16572

`Conjetura` (Enunciado.lean) usa complejos simpliciales geométricos de Mathlib, la altura como
relación `EsAltura` y una `∑ᶠ` sobre el conjunto de alturas; `B.Conjetura` (EnunciadoB.lean)
usa la familia (finita) de símplices maximales con vértices en `ℤⁿ`, la altura `latticeDist`
y una suma sobre la imagen finita de las alturas.

Puntos clave de la prueba:
* `P_{G∖ij}` tiene dimensión `n - 1` (porque `G ∖ ij` es conexo, al ser `G` 2-conexo), y está
  en el hiperplano `∑ xₖ = 0`.
* `pureza`: toda triangulación (de Mathlib) de la región visible es pura de dimensión `n - 2`
  (las facetas tienen `n - 1` vértices).
* `altura_iff`: para un `(n-2)`-símplice del hiperplano `∑ xₖ = 0`, `EsAltura` determina un
  único valor, que coincide con `latticeDist`.
* Las dos nociones de unimodularidad coinciden y pasan a las caras.
* Los dos polinomios `h` coinciden (`hPolinomio_eq_hPoly`).
-/

namespace Conjeturas.Arxiv25121657205

open Finset

/-! ### Identificaciones básicas -/

section Basico

variable {n : ℕ}

lemma vecArista_eq (u v : Fin n) : vecArista u v = B.toR (B.eDiff u v) := by
  funext k
  simp only [vecArista, B.toR, B.eDiff, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp

lemma politopo_eq (H : SimpleGraph (Fin n)) : politopoSimetrico H = B.symEdgePolytope H := by
  simp only [politopoSimetrico, B.symEdgePolytope, vecArista_eq]

lemma hEstrella_eq (H : SimpleGraph (Fin n)) : hEstrella H = B.hStar (B.symEdgePolytope H) := by
  rw [hEstrella, politopo_eq]; rfl

lemma unionVisibles_eq (P : Set (Fin n → ℝ)) (p : Fin n → ℝ) :
    unionVisibles P p = B.visibleRegion P p := by
  ext x
  constructor
  · rintro ⟨a, b, h1, h2, h3, hx, hxb⟩
    exact ⟨_, ⟨a, b, h1, rfl, h2, h3⟩, hx, hxb⟩
  · rintro ⟨F, ⟨a, b, h1, rfl, h2, h3⟩, hx, hxb⟩
    exact ⟨a, b, h1, h2, h3, hx, hxb⟩

lemma mem_P_of_mem_visible {P : Set (Fin n → ℝ)} {p x : Fin n → ℝ}
    (hx : x ∈ B.visibleRegion P p) : x ∈ P := by
  obtain ⟨F, ⟨a, b, _, rfl, _, _⟩, hxF⟩ := hx
  exact hxF.1

lemma toR_injective : Function.Injective (B.toR (n := n)) := by
  intro x y h
  funext k
  have := congrFun h k
  simpa [B.toR] using this

lemma sum_toR_eDiff (u v : Fin n) : ∑ k, B.toR (B.eDiff u v) k = 0 := by
  simp [B.toR, B.eDiff, Finset.sum_sub_distrib, Pi.single_apply]

lemma sum_eq_zero_of_mem_P (H : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : x ∈ B.symEdgePolytope H) : ∑ k, x k = 0 := by
  have hconv : Convex ℝ {x : Fin n → ℝ | ∑ k, x k = 0} := by
    intro x hx y hy a b _ _ _
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hx hy ⊢
    rw [hx, hy]; ring
  refine convexHull_min ?_ hconv hx
  rintro _ ⟨u, v, _, rfl⟩
  exact sum_toR_eDiff u v

/-- La forma lineal `x ↦ ∑ₖ xₖ`. -/
noncomputable def sumL : (Fin n → ℝ) →ₗ[ℝ] ℝ where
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

lemma vectorSpan_P_le (H : SimpleGraph (Fin n)) :
    vectorSpan ℝ (B.symEdgePolytope H) ≤ LinearMap.ker (sumL (n := n)) := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  simp [sumL, Finset.sum_sub_distrib, sum_eq_zero_of_mem_P H hx, sum_eq_zero_of_mem_P H hy]

lemma edge_mem_vectorSpan (H : SimpleGraph (Fin n)) {u v : Fin n} (huv : H.Adj u v) :
    B.toR (B.eDiff u v) ∈ vectorSpan ℝ (B.symEdgePolytope H) := by
  have h1 : B.toR (B.eDiff u v) ∈ B.symEdgePolytope H :=
    subset_convexHull ℝ _ ⟨u, v, huv, rfl⟩
  have h2 : B.toR (B.eDiff v u) ∈ B.symEdgePolytope H :=
    subset_convexHull ℝ _ ⟨v, u, huv.symm, rfl⟩
  have h3 := vsub_mem_vectorSpan ℝ h1 h2
  have h4 : B.toR (B.eDiff v u) = - B.toR (B.eDiff u v) := by
    funext k; simp only [B.toR, B.eDiff, Pi.sub_apply, Pi.neg_apply, Int.cast_sub]; ring
  rw [h4, vsub_eq_sub, sub_neg_eq_add, ← two_smul ℝ] at h3
  have := Submodule.smul_mem _ (1/2 : ℝ) h3
  rwa [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul] at this

lemma eDiff_mem_vectorSpan (H : SimpleGraph (Fin n)) (hH : H.Connected) (u v : Fin n) :
    B.toR (B.eDiff u v) ∈ vectorSpan ℝ (B.symEdgePolytope H) := by
  obtain ⟨W⟩ := hH.preconnected u v
  induction W with
  | nil =>
    rename_i a
    have : B.toR (B.eDiff a a) = 0 := by funext k; simp [B.toR, B.eDiff]
    rw [this]; exact Submodule.zero_mem _
  | cons hadj W ih =>
    rename_i a b c
    have : B.toR (B.eDiff a c) = B.toR (B.eDiff a b) + B.toR (B.eDiff b c) := by
      funext k; simp only [B.toR, B.eDiff, Pi.sub_apply, Pi.add_apply, Int.cast_sub]; ring
    rw [this]
    exact Submodule.add_mem _ (edge_mem_vectorSpan H hadj) ih

lemma ker_le_vectorSpan (H : SimpleGraph (Fin n)) (hH : H.Connected) (hn : 0 < n) :
    LinearMap.ker (sumL (n := n)) ≤ vectorSpan ℝ (B.symEdgePolytope H) := by
  intro x hx
  have hx0 : ∑ k, x k = 0 := mem_ker_sumL.1 hx
  set k0 : Fin n := ⟨0, hn⟩
  have hxeq : x = ∑ k, x k • B.toR (B.eDiff k k0) := by
    funext m
    simp only [B.toR, B.eDiff, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply,
      smul_eq_mul, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    split_ifs with h <;> simp [hx0]
  rw [hxeq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (eDiff_mem_vectorSpan H hH k k0)

/-- Si `H` es conexo, `P_H` tiene dimensión `n - 1`. -/
lemma finrank_vectorSpan_P (H : SimpleGraph (Fin n)) (hH : H.Connected) :
    Module.finrank ℝ (vectorSpan ℝ (B.symEdgePolytope H)) = n - 1 := by
  have hn : 0 < n := by
    obtain ⟨v⟩ := hH.nonempty
    exact Fin.pos v
  rw [le_antisymm (vectorSpan_P_le H) (ker_le_vectorSpan H hH hn), finrank_ker_sumL hn]

end Basico

/-! ### `G ∖ ij` es conexo -/

section Grafo

variable {n : ℕ}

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

/-! ### Alturas: `EsAltura` y `latticeDist` coinciden -/

section Alturas

variable {n : ℕ}

/-- Forma lineal real asociada a `f ∈ ℤⁿ`. -/
noncomputable def linF (f : Fin n → ℤ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ k, (f k : ℝ) * x k
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

lemma linF_toR (f z : Fin n → ℤ) : linF f (B.toR z) = ((f ⬝ᵥ z : ℤ) : ℝ) := by
  simp [linF, B.toR, dotProduct]

lemma linF_vanish {S : Finset (Fin n → ℤ)} {f : Fin n → ℤ} {c : ℤ}
    (hf : ∀ s ∈ S, f ⬝ᵥ s = c) :
    vectorSpan ℝ (Set.range (fun s : S => B.toR (s : Fin n → ℤ))) ≤ LinearMap.ker (linF f) := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, linF_toR, hf s s.2,
    hf t t.2, sub_self]

/-- Rigidez: si `f₀` es constante sobre el `(n-2)`-símplice `S ⊂ {∑ = 0}` y primitiva sobre
`Λ = ℤⁿ ∩ {∑ = 0}` (con `f₀ z₀ = 1`), toda `f` constante sobre `S` es, sobre `Λ`, el múltiplo
`(f z₀) · f₀`. -/
lemma rigidez (hn : 3 ≤ n) {S : Finset (Fin n → ℤ)} (hcard : S.card + 1 = n)
    (hind : AffineIndependent ℝ (fun s : S => B.toR (s : Fin n → ℤ)))
    (hsum : ∀ s ∈ S, ∑ k, s k = 0)
    {f₀ : Fin n → ℤ} {c₀ : ℤ} (hf₀ : ∀ s ∈ S, f₀ ⬝ᵥ s = c₀) {z₀ : Fin n → ℤ}
    (hz₀ : ∑ k, z₀ k = 0) (hfz₀ : f₀ ⬝ᵥ z₀ = 1)
    {f : Fin n → ℤ} {c : ℤ} (hf : ∀ s ∈ S, f ⬝ᵥ s = c)
    {w : Fin n → ℤ} (hw : ∑ k, w k = 0) : f ⬝ᵥ w = (f ⬝ᵥ z₀) * (f₀ ⬝ᵥ w) := by
  have hn0 : 0 < n := by omega
  set g : Fin n → ℤ := f - (f ⬝ᵥ z₀) • f₀ with hg
  have hgS : ∀ s ∈ S, g ⬝ᵥ s = c - (f ⬝ᵥ z₀) * c₀ := by
    intro s hs
    simp only [hg, sub_dotProduct, smul_dotProduct, smul_eq_mul, hf s hs, hf₀ s hs]
  set V := vectorSpan ℝ (Set.range (fun s : S => B.toR (s : Fin n → ℤ))) with hV
  have hVfin : Module.finrank ℝ V = n - 2 := by
    apply hind.finrank_vectorSpan
    simp only [Fintype.card_coe]; omega
  have hgV : V ≤ LinearMap.ker (linF g) := linF_vanish hgS
  have hf₀V : V ≤ LinearMap.ker (linF f₀) := linF_vanish hf₀
  set u : Fin n → ℝ := B.toR z₀ with hu
  have hu_notin : u ∉ V := fun h => by
    have := hf₀V h
    rw [LinearMap.mem_ker, hu, linF_toR, hfz₀] at this
    norm_num at this
  have hsum_toR : ∀ z : Fin n → ℤ, ∑ k, z k = 0 → B.toR z ∈ LinearMap.ker (sumL (n := n)) := by
    intro z hz
    rw [mem_ker_sumL]
    simp only [B.toR]
    exact_mod_cast hz
  have hVH : V ≤ LinearMap.ker (sumL (n := n)) := by
    rw [hV, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
    exact Submodule.sub_mem _ (hsum_toR s (hsum s s.2)) (hsum_toR t (hsum t t.2))
  have huH : u ∈ LinearMap.ker (sumL (n := n)) := hsum_toR z₀ hz₀
  have hsupH : V ⊔ Submodule.span ℝ {u} ≤ LinearMap.ker (sumL (n := n)) :=
    sup_le hVH ((Submodule.span_singleton_le_iff_mem _ _).2 huH)
  have hsup : V ⊔ Submodule.span ℝ {u} = LinearMap.ker (sumL (n := n)) := by
    apply Submodule.eq_of_le_of_finrank_eq hsupH
    have hlt : V < V ⊔ Submodule.span ℝ {u} := by
      rw [IsConcreteLE.lt_iff_le_and_exists]
      exact ⟨le_sup_left, u, Submodule.mem_sup_right (Submodule.mem_span_singleton_self u),
        hu_notin⟩
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Submodule.finrank_mono hsupH
    rw [finrank_ker_sumL hn0] at h2 ⊢
    omega
  have hgu : linF g u = 0 := by
    rw [hu, linF_toR]
    simp only [hg, sub_dotProduct, smul_dotProduct, smul_eq_mul, hfz₀, mul_one, sub_self,
      Int.cast_zero]
  have hker : LinearMap.ker (sumL (n := n)) ≤ LinearMap.ker (linF g) := by
    rw [← hsup]
    exact sup_le hgV ((Submodule.span_singleton_le_iff_mem _ _).2 hgu)
  have := hker (hsum_toR w hw)
  rw [LinearMap.mem_ker, linF_toR] at this
  have hgw : g ⬝ᵥ w = 0 := by exact_mod_cast this
  simp only [hg, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hgw
  linarith

/-- Existe una forma entera constante sobre `S` y primitiva sobre `Λ = ℤⁿ ∩ {∑ = 0}`. -/
lemma existe_primitiva (hn : 3 ≤ n) {S : Finset (Fin n → ℤ)} (hcard : S.card + 1 = n)
    (hsum : ∀ s ∈ S, ∑ k, s k = 0) :
    ∃ f₀ : Fin n → ℤ, ∃ c₀ : ℤ, (∀ s ∈ S, f₀ ⬝ᵥ s = c₀) ∧
      ∃ z₀ : Fin n → ℤ, ∑ k, z₀ k = 0 ∧ f₀ ⬝ᵥ z₀ = 1 := by
  classical
  obtain ⟨s₀, hs₀⟩ : S.Nonempty := by rw [← Finset.card_pos]; omega
  set T := S.erase s₀ with hT
  have hTcard : T.card = n - 2 := by rw [Finset.card_erase_of_mem hs₀]; omega
  let L : (Fin n → ℤ) →ₗ[ℤ] (T → ℤ) :=
    { toFun := fun f t => f ⬝ᵥ ((t : Fin n → ℤ) - s₀)
      map_add' := fun f g => by
        funext t; simp only [Pi.add_apply]; exact add_dotProduct f g _
      map_smul' := fun a f => by
        funext t; simp only [Pi.smul_apply, RingHom.id_apply]; exact smul_dotProduct a f _ }
  have hLker : ∀ f, f ∈ LinearMap.ker L ↔ ∀ t ∈ T, f ⬝ᵥ (t - s₀) = 0 := by
    intro f
    rw [LinearMap.mem_ker]
    constructor
    · intro h t ht; exact congrFun h ⟨t, ht⟩
    · intro h; funext t; exact h t t.2
  have hrank : 2 ≤ Module.finrank ℤ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_fin_fun] at h1
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hTcard] at h2
    omega
  set one : Fin n → ℤ := fun _ => 1 with hone_def
  have hone : one ∈ LinearMap.ker L := by
    rw [hLker]
    intro t ht
    have ht' : t ∈ S := Finset.mem_of_mem_erase ht
    simp [one, dotProduct, Finset.sum_sub_distrib, hsum t ht', hsum s₀ hs₀]
  obtain ⟨g, hgL, hgone⟩ : ∃ g ∈ LinearMap.ker L, g ∉ Submodule.span ℤ {one} := by
    by_contra hcon
    push Not at hcon
    have hle : LinearMap.ker L ≤ Submodule.span ℤ {one} := fun g hg => hcon g hg
    have h1 := Submodule.finrank_mono hle
    have h2 := finrank_span_le_card (R := ℤ) ({one} : Set (Fin n → ℤ))
    simp at h2
    omega
  set k₀ : Fin n := ⟨0, by omega⟩
  set g' : Fin n → ℤ := g - g k₀ • one with hg'
  have hg'L : ∀ t ∈ T, g' ⬝ᵥ (t - s₀) = 0 := by
    have : g' ∈ LinearMap.ker L := Submodule.sub_mem _ hgL (Submodule.smul_mem _ _ hone)
    exact (hLker g').1 this
  have hg'k₀ : g' k₀ = 0 := by simp [hg', one]
  have hg'ne : g' ≠ 0 := by
    intro h
    apply hgone
    have : g = g k₀ • one := by rw [← sub_eq_zero]; exact h
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self one)
  set I : Ideal ℤ := Ideal.span (Set.range g')
  set d : ℤ := Submodule.IsPrincipal.generator I
  have hdI : d ∈ I := Submodule.IsPrincipal.generator_mem I
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hdI
  have hdvd : ∀ k, d ∣ g' k := by
    intro k
    have hk : g' k ∈ I := Ideal.subset_span ⟨k, rfl⟩
    obtain ⟨a, ha⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).1 hk
    exact ⟨a, by rw [ha, smul_eq_mul, mul_comm]⟩
  have hd0 : d ≠ 0 := by
    intro h0
    apply hg'ne
    funext k
    obtain ⟨a, ha⟩ := hdvd k
    simp [ha, h0]
  set f₀ : Fin n → ℤ := fun k => g' k / d with hf₀_def
  have hf₀d : ∀ k, d * f₀ k = g' k := fun k => Int.mul_ediv_cancel' (hdvd k)
  have hf₀k₀ : f₀ k₀ = 0 := by simp [f₀, hg'k₀]
  have hdot : ∀ v : Fin n → ℤ, d * (f₀ ⬝ᵥ v) = g' ⬝ᵥ v := by
    intro v
    simp only [dotProduct, Finset.mul_sum, ← mul_assoc, hf₀d]
  have hconst : ∀ s ∈ S, f₀ ⬝ᵥ s = f₀ ⬝ᵥ s₀ := by
    intro s hs
    by_cases hss : s = s₀
    · rw [hss]
    · have ht : s ∈ T := Finset.mem_erase.2 ⟨hss, hs⟩
      have h1 := hg'L s ht
      rw [← hdot] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left hd0
      rw [dotProduct_sub] at h2
      linarith
  have hcf : ∑ k, c k * f₀ k = 1 := by
    have h1 : d * ∑ k, c k * f₀ k = d * 1 := by
      rw [Finset.mul_sum, mul_one]
      conv_rhs => rw [← hc]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, ← hf₀d k]; ring
    exact mul_left_cancel₀ hd0 h1
  refine ⟨f₀, f₀ ⬝ᵥ s₀, hconst, c - Pi.single k₀ (∑ k, c k), ?_, ?_⟩
  · simp [Finset.sum_sub_distrib]
  · rw [dotProduct_sub, dotProduct_single, hf₀k₀, zero_mul, sub_zero]
    simpa [dotProduct, mul_comm] using hcf

/-- Para un `(n-2)`-símplice `S ⊂ ℤⁿ ∩ {∑ = 0}` y `p ∈ ℤⁿ ∩ {∑ = 0}`, la relación de
`EsAltura` (versión entera) tiene un único valor, que es `latticeDist p S`. -/
lemma altura_iff (hn : 3 ≤ n) {S : Finset (Fin n → ℤ)} (hcard : S.card + 1 = n)
    (hind : AffineIndependent ℝ (fun s : S => B.toR (s : Fin n → ℤ)))
    (hsum : ∀ s ∈ S, ∑ k, s k = 0) {p : Fin n → ℤ} (hp : ∑ k, p k = 0) (h : ℕ) :
    (∃ f : Fin n → ℤ, ∃ c : ℤ, (∀ s ∈ S, f ⬝ᵥ s = c) ∧
      (∃ z : Fin n → ℤ, ∑ k, z k = 0 ∧ f ⬝ᵥ z = 1) ∧ h = (f ⬝ᵥ p - c).natAbs) ↔
    h = B.latticeDist p S := by
  obtain ⟨f₀, c₀, hf₀, z₀, hz₀, hfz₀⟩ := existe_primitiva hn hcard hsum
  obtain ⟨s₀, hs₀⟩ : S.Nonempty := by rw [← Finset.card_pos]; omega
  have hw : ∑ k, (p - s₀) k = 0 := by simp [Finset.sum_sub_distrib, hp, hsum s₀ hs₀]
  have claimA : ∀ f c, (∀ s ∈ S, f ⬝ᵥ s = c) →
      f ⬝ᵥ p - c = (f ⬝ᵥ z₀) * (f₀ ⬝ᵥ p - c₀) := by
    intro f c hf
    have := rigidez hn hcard hind hsum hf₀ hz₀ hfz₀ hf hw
    rw [dotProduct_sub, dotProduct_sub, hf s₀ hs₀, hf₀ s₀ hs₀] at this
    exact this
  set e₀ := f₀ ⬝ᵥ p - c₀ with he₀
  have hLD : B.latticeDist p S = e₀.natAbs := by
    unfold B.latticeDist
    by_cases he : e₀ = 0
    · rw [he, Int.natAbs_zero]
      have hempty :
          {d : ℕ | 0 < d ∧ ∃ f : Fin n → ℤ, ∀ s ∈ S, f ⬝ᵥ (p - s) = (d : ℤ)} = ∅ := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro hd ⟨f, hf⟩
        have hfc : ∀ s ∈ S, f ⬝ᵥ s = f ⬝ᵥ p - d := by
          intro s hs; have := hf s hs; rw [dotProduct_sub] at this; linarith
        have := claimA f _ hfc
        rw [he, mul_zero] at this
        omega
      rw [hempty, Nat.sInf_empty]
    · have hmem : e₀.natAbs ∈
          {d : ℕ | 0 < d ∧ ∃ f : Fin n → ℤ, ∀ s ∈ S, f ⬝ᵥ (p - s) = (d : ℤ)} := by
        refine ⟨Int.natAbs_pos.2 he, Int.sign e₀ • f₀, fun s hs => ?_⟩
        rw [smul_dotProduct, dotProduct_sub, hf₀ s hs, smul_eq_mul, ← he₀,
          Int.sign_mul_self_eq_natAbs]
      apply le_antisymm (Nat.sInf_le hmem)
      apply le_csInf ⟨_, hmem⟩
      rintro d ⟨hd, f, hf⟩
      have hfc : ∀ s ∈ S, f ⬝ᵥ s = f ⬝ᵥ p - d := by
        intro s hs; have := hf s hs; rw [dotProduct_sub] at this; linarith
      have h1 := claimA f _ hfc
      have hd' : (d : ℤ) = (f ⬝ᵥ z₀) * e₀ := by linarith
      have h2 : d = (f ⬝ᵥ z₀).natAbs * e₀.natAbs := by
        have := congrArg Int.natAbs hd'
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      rw [h2]
      have h3 : (f ⬝ᵥ z₀).natAbs ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h2; omega
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h3)
  rw [hLD]
  constructor
  · rintro ⟨f, c, hf, ⟨z, hz, hfz⟩, rfl⟩
    have h1 := claimA f c hf
    have h2 := rigidez hn hcard hind hsum hf hz hfz hf₀ hz₀
    rw [hfz₀] at h2
    have hu : (f ⬝ᵥ z₀) * (f₀ ⬝ᵥ z) = 1 := by rw [mul_comm]; exact h2.symm
    rw [h1, Int.natAbs_mul]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h | h <;> rw [h] <;> simp
  · rintro rfl
    exact ⟨f₀, c₀, hf₀, ⟨z₀, hz₀, hfz₀⟩, rfl⟩

lemma esAltura_iff (i j : Fin n) (S : Finset (Fin n → ℤ)) (h : ℕ) :
    EsAltura i j (S.image B.toR) h ↔
    ∃ f : Fin n → ℤ, ∃ c : ℤ, (∀ s ∈ S, f ⬝ᵥ s = c) ∧
      (∃ z : Fin n → ℤ, ∑ k, z k = 0 ∧ f ⬝ᵥ z = 1) ∧ h = (f ⬝ᵥ B.eDiff i j - c).natAbs := by
  have key : ∀ (f : Fin n → ℤ) (c : ℤ),
      (∀ v ∈ S.image B.toR, ∑ k, (f k : ℝ) * v k = (c : ℝ)) ↔ (∀ s ∈ S, f ⬝ᵥ s = c) := by
    intro f c
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun s _ => ?_
    have : ∑ k, (f k : ℝ) * B.toR s k = ((f ⬝ᵥ s : ℤ) : ℝ) := by
      simp [B.toR, dotProduct]
    rw [this, Int.cast_inj]
  have hdiff : ∀ f : Fin n → ℤ, f ⬝ᵥ B.eDiff i j = f i - f j := by
    intro f; simp [B.eDiff, dotProduct_sub, dotProduct_single]
  unfold EsAltura
  simp only [key, hdiff]
  rfl

end Alturas

/-! ### Pureza de las triangulaciones de la región visible -/

section Pureza

variable {n : ℕ}

lemma centro_sub {σ T : Finset (Fin n → ℝ)}
    (hind : AffineIndependent ℝ ((↑) : σ → (Fin n → ℝ))) (hT : T ⊆ σ) (hne : σ.Nonempty)
    (hx : σ.centerMass (fun _ => (1 : ℝ)) id ∈ convexHull ℝ (T : Set (Fin n → ℝ))) :
    σ ⊆ T := by
  classical
  rw [Finset.mem_convexHull'] at hx
  obtain ⟨w, -, hw1, hwx⟩ := hx
  intro v hv
  by_contra hvT
  have hcard : (σ.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have key := hind.eq_of_sum_eq_sum_subtype (w₁ := fun _ => (σ.card : ℝ)⁻¹)
    (w₂ := fun y => if y ∈ T then w y else 0) ?_ ?_ v hv
  · simp only [hvT, ite_false] at key
    exact inv_ne_zero hcard key
  · simp only [Finset.sum_const, nsmul_eq_mul]
    rw [mul_inv_cancel₀ hcard, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hT, hw1]
  · have h1 : ∑ i ∈ σ, (fun _ => (σ.card : ℝ)⁻¹) i • i = σ.centerMass (fun _ => (1 : ℝ)) id := by
      simp [Finset.centerMass, Finset.smul_sum]
    rw [h1, ← hwx]
    simp only [ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT]

/-- Toda faceta (cara maximal) de una triangulación de la región visible de un polítopo
convexo `P` de dimensión `n - 1` tiene `n - 1` vértices. -/
lemma pureza {P : Set (Fin n → ℝ)} (hPconv : Convex ℝ P)
    (hP : Module.finrank ℝ (vectorSpan ℝ P) = n - 1) {p : Fin n → ℝ}
    (Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hfin : Γ.faces.Finite)
    (hspace : Γ.space = B.visibleRegion P p)
    {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ Γ.facets) : σ.card = n - 1 := by
  classical
  have hσf : σ ∈ Γ.faces := hσ.1
  have hne : σ.Nonempty := Geometry.SimplicialComplex.nonempty_of_mem_faces hσf
  have hind := Γ.indep hσf
  set x := σ.centerMass (fun _ => (1:ℝ)) id with hxdef
  have hxσ : x ∈ convexHull ℝ (σ : Set (Fin n → ℝ)) :=
    Finset.centerMass_mem_convexHull _ (fun _ _ => zero_le_one) (by simp [hne.card_pos])
      (fun i hi => hi)
  have hxR : x ∈ B.visibleRegion P p :=
    hspace ▸ Geometry.SimplicialComplex.convexHull_subset_space hσf hxσ
  obtain ⟨F, ⟨a, b, hab, rfl, hFdim, hbp⟩, hxF⟩ := hxR
  set F := {y | y ∈ P ∧ a ⬝ᵥ y = b} with hF
  have hσdim : Module.finrank ℝ (vectorSpan ℝ (σ : Set (Fin n → ℝ))) + 1 = σ.card := by
    have hc := hne.card_pos
    have h := hind.finrank_vectorSpan (n := σ.card - 1) (by simp; omega)
    have hr : vectorSpan ℝ (Set.range (Subtype.val : σ → (Fin n → ℝ))) =
        vectorSpan ℝ (σ : Set (Fin n → ℝ)) := congrArg (vectorSpan ℝ) (by ext; simp)
    have h2 := (LinearEquiv.ofEq _ _ hr).finrank_eq
    omega
  have hσP : ∀ v ∈ σ, v ∈ P := fun v hv =>
    mem_P_of_mem_visible (hspace ▸ Geometry.SimplicialComplex.subset_space hσf hv)
  -- cota superior: `σ` está contenido en la faceta `F` de `P` que contiene a su baricentro
  have hσF : (σ : Set (Fin n → ℝ)) ⊆ F := by
    have hax : a ⬝ᵥ x = b := hxF.2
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
    exact ⟨hσP v hv, by linarith [hz v hv]⟩
  have hle : Module.finrank ℝ (vectorSpan ℝ (σ : Set (Fin n → ℝ))) ≤
      Module.finrank ℝ (vectorSpan ℝ F) :=
    Submodule.finrank_mono (vectorSpan_mono ℝ hσF)
  -- cota inferior: si `σ` tuviera dimensión menor que `F`, los puntos de `F` cercanos al
  -- baricentro de `σ` estarían en `σ` (por ser `σ` maximal), contradicción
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
      exact (Set.Finite.isCompact_convexHull ℝ τ.finite_toSet).isClosed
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
    have hγtR : γ t ∈ Γ.space := hspace ▸ ⟨F, ⟨a, b, hab, rfl, hFdim, hbp⟩, hγtF⟩
    obtain ⟨τ, hτ, hγτ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hγtR
    have hxτ : x ∈ convexHull ℝ (τ : Set (Fin n → ℝ)) := by
      by_contra hxτ
      exact hγt (Set.mem_biUnion (show τ ∈ bad from ⟨hτ, hxτ⟩) hγτ)
    have hστ : σ ⊆ τ := by
      have hinter := Γ.inter_subset_convexHull hσf hτ ⟨hxσ, hxτ⟩
      rw [← Finset.coe_inter] at hinter
      exact (centro_sub hind Finset.inter_subset_left hne hinter).trans Finset.inter_subset_right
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
  omega

end Pureza

/-! ### Unimodularidad -/

section Unimodular

variable {n : ℕ}

/-- `toR` como homomorfismo aditivo. -/
def toRHom : (Fin n → ℤ) →+ (Fin n → ℝ) := AddMonoidHom.compLeft (Int.castAddHom ℝ) (Fin n)

lemma toRHom_apply (z : Fin n → ℤ) : toRHom z = B.toR z := rfl

lemma toR_add (x y : Fin n → ℤ) : B.toR (x + y) = B.toR x + B.toR y := by
  funext k; simp [B.toR]

/-- Inversa de `toR` sobre los puntos enteros. -/
noncomputable def toZ (x : Fin n → ℝ) : Fin n → ℤ := fun k => ⌊x k⌋

lemma toZ_toR (z : Fin n → ℤ) : toZ (B.toR z) = z := by
  funext k; simp [toZ, B.toR]

lemma toR_toZ {x : Fin n → ℝ} (hx : EsEntero x) : B.toR (toZ x) = x := by
  funext k
  obtain ⟨z, hz⟩ := hx k
  simp [toZ, B.toR, hz]

/-- Unimodularidad afín de un conjunto finito de puntos de `ℝⁿ`: todo punto entero de su
envolvente afín es combinación afín entera de sus puntos. -/
def AffUni (σ : Finset (Fin n → ℝ)) : Prop :=
  ∀ z : Fin n → ℤ, B.toR z ∈ affineSpan ℝ (σ : Set (Fin n → ℝ)) →
    ∃ c : (Fin n → ℝ) → ℤ, ∑ v ∈ σ, c v = 1 ∧ ∑ v ∈ σ, c v • v = B.toR z

lemma affUni_image_iff (S : Finset (Fin n → ℤ)) :
    AffUni (S.image B.toR) ↔ ∀ z : Fin n → ℤ,
      B.toR z ∈ affineSpan ℝ (B.toR '' (S : Set (Fin n → ℤ))) →
      ∃ c : (Fin n → ℤ) → ℤ, ∑ s ∈ S, c s = 1 ∧ ∑ s ∈ S, c s • s = z := by
  classical
  unfold AffUni
  rw [Finset.coe_image]
  have hinj : Set.InjOn B.toR (S : Set (Fin n → ℤ)) := fun x _ y _ h => toR_injective h
  refine forall_congr' fun z => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨c, hc1, hc2⟩
    refine ⟨fun s => c (B.toR s), ?_, ?_⟩
    · rwa [Finset.sum_image hinj] at hc1
    · apply toR_injective
      rw [Finset.sum_image hinj] at hc2
      rw [← hc2, ← toRHom_apply, map_sum]
      simp only [map_zsmul, toRHom_apply]
  · rintro ⟨c, hc1, hc2⟩
    refine ⟨fun v => c (toZ v), ?_, ?_⟩
    · rw [Finset.sum_image hinj]; simpa [toZ_toR] using hc1
    · rw [Finset.sum_image hinj]
      simp only [toZ_toR]
      rw [← hc2, ← toRHom_apply, map_sum]
      simp only [map_zsmul, toRHom_apply]

lemma esUnimodular_iff {σ : Finset (Fin n → ℝ)} (hne : σ.Nonempty) :
    EsUnimodular σ ↔ (∀ v ∈ σ, EsEntero v) ∧ AffUni σ := by
  classical
  unfold EsUnimodular
  refine and_congr_right fun hint => ?_
  constructor
  · intro h z hz
    obtain ⟨v₀, hv₀⟩ := hne
    set x := B.toR z - v₀ with hx
    have hxint : EsEntero x := by
      intro k
      obtain ⟨m, hm⟩ := hint v₀ hv₀ k
      exact ⟨z k - m, by simp [hx, B.toR, hm]⟩
    have hxspan : x ∈ Submodule.span ℝ ((· - v₀) '' (σ : Set (Fin n → ℝ))) := by
      have h1 : x ∈ vectorSpan ℝ (σ : Set (Fin n → ℝ)) := by
        rw [← direction_affineSpan]
        exact AffineSubspace.vsub_mem_direction hz (mem_affineSpan ℝ (Finset.mem_coe.2 hv₀))
      rwa [vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.2 hv₀)] at h1
    have hxZ := h v₀ hv₀ x hxint hxspan
    rw [← Finset.coe_image, Submodule.mem_span_finset] at hxZ
    obtain ⟨f, -, hf⟩ := hxZ
    rw [Finset.sum_image (fun a _ b _ h => sub_left_injective h)] at hf
    refine ⟨fun v => f (v - v₀) + if v = v₀ then 1 - ∑ w ∈ σ, f (w - v₀) else 0, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' σ v₀]
      simp only [hv₀, ↓reduceIte]; ring
    · simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        hv₀, ↓reduceIte]
      have : ∑ v ∈ σ, f (v - v₀) • v = x + (∑ w ∈ σ, f (w - v₀)) • v₀ := by
        rw [← hf, Finset.sum_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [smul_sub]; abel
      rw [this, hx, sub_smul, one_smul]; abel
  · intro h v₀ hv₀ x hxint hxspan
    obtain ⟨zx, rfl⟩ : ∃ zx, x = B.toR zx := ⟨toZ x, (toR_toZ hxint).symm⟩
    obtain ⟨z₀, rfl⟩ : ∃ z₀, v₀ = B.toR z₀ := ⟨toZ v₀, (toR_toZ (hint v₀ hv₀)).symm⟩
    have hmem : B.toR (zx + z₀) ∈ affineSpan ℝ (σ : Set (Fin n → ℝ)) := by
      rw [toR_add]
      have h1 : B.toR zx ∈ (affineSpan ℝ (σ : Set (Fin n → ℝ))).direction := by
        rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.2 hv₀)]
        exact hxspan
      exact AffineSubspace.vadd_mem_of_mem_direction h1 (mem_affineSpan ℝ (Finset.mem_coe.2 hv₀))
    obtain ⟨c, hc1, hc2⟩ := h _ hmem
    have hx : B.toR zx = ∑ v ∈ σ, c v • (v - B.toR z₀) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc1, one_smul, hc2,
        toR_add, add_sub_cancel_right]
    rw [hx]
    exact Submodule.sum_mem _ fun v hv =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)

lemma affUni_mono {σ T : Finset (Fin n → ℝ)}
    (hind : AffineIndependent ℝ ((↑) : σ → (Fin n → ℝ))) (hT : T ⊆ σ) (h : AffUni σ) :
    AffUni T := by
  classical
  intro z hz
  obtain ⟨c, hc1, hc2⟩ := h z (affineSpan_mono ℝ (Finset.coe_subset.2 hT) hz)
  have hc0 : ∀ v ∈ σ, v ∉ T → c v = 0 := by
    intro v hv hvT
    have hW1 : ∑ i ∈ (Finset.univ : Finset σ), (c i : ℝ) = 1 := by
      rw [Finset.sum_coe_sort σ (fun v => (c v : ℝ))]
      exact_mod_cast hc1
    have himg : ((↑) : σ → (Fin n → ℝ)) '' {i : σ | (i : Fin n → ℝ) ∈ T} =
        (T : Set (Fin n → ℝ)) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right, Finset.mem_coe]
      exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨hT hy, hy⟩⟩
    have hm : (Finset.univ : Finset σ).affineCombination ℝ ((↑) : σ → (Fin n → ℝ))
        (fun i => (c i : ℝ)) ∈
        affineSpan ℝ (((↑) : σ → (Fin n → ℝ)) '' {i : σ | (i : Fin n → ℝ) ∈ T}) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hW1, himg,
        Finset.sum_coe_sort σ (fun v => (c v : ℝ) • v)]
      convert hz using 1
      rw [← hc2]
      exact Finset.sum_congr rfl fun v _ => Int.cast_smul_eq_zsmul ℝ (c v) v
    have := hind.eq_zero_of_affineCombination_mem_affineSpan hW1 hm
      (Finset.mem_univ ⟨v, hv⟩) (by simpa using hvT)
    exact_mod_cast this
  refine ⟨c, ?_, ?_⟩
  · rw [← hc1]
    exact Finset.sum_subset hT (fun v hv hvT => hc0 v hv hvT)
  · rw [← hc2]
    exact Finset.sum_subset hT (fun v hv hvT => by rw [hc0 v hv hvT, zero_smul])

end Unimodular

/-! ### Polinomios `h` -/

section HPoly

variable {n : ℕ}

lemma hPolinomio_eq_hPoly {N : ℕ} (𝓕 : Finset (Finset (Fin n → ℤ)))
    (h𝓕 : ∀ S ∈ 𝓕, S.card ≤ N) :
    hPolinomio N {τ | ∃ S ∈ 𝓕, τ ⊆ S.image B.toR} = B.hPoly N 𝓕 := by
  classical
  set U := 𝓕.biUnion Finset.powerset with hU
  set φ : Finset (Fin n → ℤ) → Finset (Fin n → ℝ) := fun T => T.image B.toR with hφ
  have hφinj : Function.Injective φ := Finset.image_injective toR_injective
  have hφcard : ∀ T, (φ T).card = T.card := fun T =>
    Finset.card_image_of_injective _ toR_injective
  have hset : {τ | ∃ S ∈ 𝓕, τ ⊆ S.image B.toR} = ↑(U.image φ) := by
    ext τ
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, hU,
      Finset.mem_biUnion, Finset.mem_powerset]
    constructor
    · rintro ⟨S, hS, hτ⟩
      obtain ⟨T, hTS, rfl⟩ := Finset.subset_image_iff.1 hτ
      exact ⟨T, ⟨S, hS, hTS⟩, rfl⟩
    · rintro ⟨T, ⟨S, hS, hTS⟩, rfl⟩
      exact ⟨S, hS, Finset.image_subset_image hTS⟩
  have hcardU : ∀ T ∈ U, T.card ≤ N := by
    intro T hT
    rw [hU, Finset.mem_biUnion] at hT
    obtain ⟨S, hS, hTS⟩ := hT
    exact (Finset.card_le_card (Finset.mem_powerset.1 hTS)).trans (h𝓕 S hS)
  unfold hPolinomio B.hPoly
  rw [hset, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))
    (fun T hT => Finset.mem_range.2 (Nat.lt_succ_of_le (hcardU T hT)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : {τ ∈ (↑(U.image φ) : Set (Finset (Fin n → ℝ))) | τ.card = i} =
      ↑((U.filter (fun T => T.card = i)).image φ) := by
    ext τ
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image,
      Finset.mem_coe]
    constructor
    · rintro ⟨⟨T, hT, rfl⟩, hc⟩
      exact ⟨T, ⟨hT, by rwa [hφcard] at hc⟩, rfl⟩
    · rintro ⟨T, ⟨hT, hc⟩, rfl⟩
      exact ⟨⟨T, hT, rfl⟩, by rw [hφcard, hc]⟩
  rw [h1, Set.ncard_coe_finset, Finset.card_image_of_injective _ hφinj]
  rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.1 hT).2]), Finset.sum_const,
    nsmul_eq_mul]
  ring

end HPoly

/-! ### De una familia de símplices maximales a un complejo de Mathlib, y viceversa -/

section Construcciones

variable {n : ℕ}

lemma indep_image {S : Finset (Fin n → ℤ)}
    (h : AffineIndependent ℝ (fun s : S => B.toR (s : Fin n → ℤ))) :
    AffineIndependent ℝ ((↑) : (S.image B.toR) → (Fin n → ℝ)) := by
  have h1 := h.range
  have h2 : Set.range (fun s : S => B.toR (s : Fin n → ℤ)) =
      ((S.image B.toR : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    ext y; simp
  rw [h2] at h1
  exact h1

lemma indep_of_image {S : Finset (Fin n → ℤ)}
    (h : AffineIndependent ℝ ((↑) : (S.image B.toR) → (Fin n → ℝ))) :
    AffineIndependent ℝ (fun s : S => B.toR (s : Fin n → ℤ)) := by
  let e : S ↪ (S.image B.toR) :=
    ⟨fun s => ⟨B.toR s, Finset.mem_image_of_mem _ s.2⟩,
      fun a b hab => Subtype.ext (toR_injective (congrArg Subtype.val hab))⟩
  have h2 := h.comp_embedding e
  have h3 : ((↑) : (S.image B.toR) → (Fin n → ℝ)) ∘ e = fun s : S => B.toR (s : Fin n → ℤ) := by
    funext s; rfl
  rwa [h3] at h2

lemma indep_mono {A τ : Finset (Fin n → ℝ)}
    (hA : AffineIndependent ℝ ((↑) : A → (Fin n → ℝ))) (h : τ ⊆ A) :
    AffineIndependent ℝ ((↑) : τ → (Fin n → ℝ)) :=
  AffineIndependent.mono (s := (τ : Set (Fin n → ℝ))) (t := (A : Set (Fin n → ℝ))) hA
    (Finset.coe_subset.2 h)

lemma image_toR_inter (S T : Finset (Fin n → ℤ)) :
    B.toR '' ((S ∩ T : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)) =
      ((S.image B.toR : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) ∩ ↑(T.image B.toR) := by
  rw [Finset.coe_inter, Set.image_inter toR_injective, Finset.coe_image, Finset.coe_image]

/-- El complejo simplicial (de Mathlib) generado por una familia de símplices maximales. -/
noncomputable def complejoDe (Γ : Finset (Finset (Fin n → ℤ)))
    (hind : ∀ S ∈ Γ, AffineIndependent ℝ (fun s : S => B.toR (s : Fin n → ℤ)))
    (hint : ∀ S ∈ Γ, ∀ T ∈ Γ,
      convexHull ℝ (B.toR '' (S : Set (Fin n → ℤ))) ∩
          convexHull ℝ (B.toR '' (T : Set (Fin n → ℤ))) =
        convexHull ℝ (B.toR '' ((S ∩ T : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)))) :
    Geometry.SimplicialComplex ℝ (Fin n → ℝ) where
  faces := {τ | τ.Nonempty ∧ ∃ S ∈ Γ, τ ⊆ S.image B.toR}
  isRelLowerSet_faces := by
    rintro τ ⟨hne, S, hS, hτ⟩
    exact ⟨hne, fun τ' hτ' hne' => ⟨hne', S, hS, (show τ' ⊆ τ from hτ').trans hτ⟩⟩
  indep := by
    rintro τ ⟨_, S, hS, hτ⟩
    exact indep_mono (indep_image (hind S hS)) hτ
  inter_subset_convexHull := by
    classical
    rintro τ₁ τ₂ ⟨_, S₁, hS₁, h₁⟩ ⟨_, S₂, hS₂, h₂⟩ x ⟨hx₁, hx₂⟩
    have hA₁ := indep_image (hind S₁ hS₁)
    have hA₂ := indep_image (hind S₂ hS₂)
    have hint' := hint S₁ hS₁ S₂ hS₂
    rw [image_toR_inter, ← Finset.coe_image, ← Finset.coe_image] at hint'
    have hxA₁ : x ∈ convexHull ℝ ((S₁.image B.toR : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
      convexHull_mono (Finset.coe_subset.2 h₁) hx₁
    have hxA₂ : x ∈ convexHull ℝ ((S₂.image B.toR : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
      convexHull_mono (Finset.coe_subset.2 h₂) hx₂
    have hx12 : x ∈ convexHull ℝ
        (((S₁.image B.toR ∩ S₂.image B.toR : Finset (Fin n → ℝ))) : Set (Fin n → ℝ)) := by
      rw [Finset.coe_inter, ← hint']
      exact ⟨hxA₁, hxA₂⟩
    have hstep1 : x ∈ convexHull ℝ
        (((τ₁ ∩ (S₁.image B.toR ∩ S₂.image B.toR) : Finset (Fin n → ℝ))) :
          Set (Fin n → ℝ)) := by
      rw [Finset.coe_inter, hA₁.convexHull_inter h₁ Finset.inter_subset_left]
      exact ⟨hx₁, hx12⟩
    have hsub : τ₁ ∩ (S₁.image B.toR ∩ S₂.image B.toR) ⊆ S₂.image B.toR :=
      Finset.inter_subset_right.trans Finset.inter_subset_right
    have hstep2 : x ∈ convexHull ℝ
        (((τ₁ ∩ (S₁.image B.toR ∩ S₂.image B.toR) : Finset (Fin n → ℝ)) :
          Set (Fin n → ℝ)) ∩ ↑τ₂) := by
      rw [hA₂.convexHull_inter hsub h₂]
      exact ⟨hstep1, hx₂⟩
    refine convexHull_mono ?_ hstep2
    rintro y ⟨hy1, hy2⟩
    exact ⟨(Finset.mem_inter.1 hy1).1, hy2⟩

lemma complejoDe_space (Γ : Finset (Finset (Fin n → ℤ)))
    (hind : ∀ S ∈ Γ, AffineIndependent ℝ (fun s : S => B.toR (s : Fin n → ℤ)))
    (hint : ∀ S ∈ Γ, ∀ T ∈ Γ,
      convexHull ℝ (B.toR '' (S : Set (Fin n → ℤ))) ∩
          convexHull ℝ (B.toR '' (T : Set (Fin n → ℤ))) =
        convexHull ℝ (B.toR '' ((S ∩ T : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)))) :
    (complejoDe Γ hind hint).space =
      ⋃ S ∈ Γ, convexHull ℝ (B.toR '' (S : Set (Fin n → ℤ))) := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨τ, ⟨_, S, hS, hτ⟩, hx⟩
    refine ⟨S, hS, ?_⟩
    rw [← Finset.coe_image]
    exact convexHull_mono (Finset.coe_subset.2 hτ) hx
  · rintro ⟨S, hS, hx⟩
    rw [← Finset.coe_image] at hx
    refine ⟨S.image B.toR, ⟨?_, S, hS, subset_refl _⟩, hx⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.coe_empty, convexHull_empty] at hx
    exact hx

lemma complejoDe_facets (Γ : Finset (Finset (Fin n → ℤ)))
    (hind : ∀ S ∈ Γ, AffineIndependent ℝ (fun s : S => B.toR (s : Fin n → ℤ)))
    (hint : ∀ S ∈ Γ, ∀ T ∈ Γ,
      convexHull ℝ (B.toR '' (S : Set (Fin n → ℤ))) ∩
          convexHull ℝ (B.toR '' (T : Set (Fin n → ℤ))) =
        convexHull ℝ (B.toR '' ((S ∩ T : Finset (Fin n → ℤ)) : Set (Fin n → ℤ))))
    {d : ℕ} (hcard : ∀ S ∈ Γ, S.card = d + 1) (σ : Finset (Fin n → ℝ)) :
    σ ∈ (complejoDe Γ hind hint).facets ↔ ∃ S ∈ Γ, S.image B.toR = σ := by
  constructor
  · rintro ⟨⟨hne, S, hS, hσ⟩, hmax⟩
    exact ⟨S, hS, (hmax ⟨hne.mono hσ, S, hS, subset_refl _⟩ hσ).symm⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨⟨?_, S, hS, subset_refl _⟩, ?_⟩
    · rw [Finset.image_nonempty, ← Finset.card_pos, hcard S hS]; omega
    · rintro τ ⟨_, S', hS', hτ⟩ hsub
      apply Finset.eq_of_subset_of_card_le hsub
      have h1 := Finset.card_le_card hτ
      rw [Finset.card_image_of_injective _ toR_injective, hcard S' hS'] at h1
      rw [Finset.card_image_of_injective _ toR_injective, hcard S hS]
      exact h1

lemma complejoDe_finite (Γ : Finset (Finset (Fin n → ℤ)))
    (hind : ∀ S ∈ Γ, AffineIndependent ℝ (fun s : S => B.toR (s : Fin n → ℤ)))
    (hint : ∀ S ∈ Γ, ∀ T ∈ Γ,
      convexHull ℝ (B.toR '' (S : Set (Fin n → ℤ))) ∩
          convexHull ℝ (B.toR '' (T : Set (Fin n → ℤ))) =
        convexHull ℝ (B.toR '' ((S ∩ T : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)))) :
    (complejoDe Γ hind hint).faces.Finite := by
  classical
  refine (((Γ.biUnion Finset.powerset).image (fun T => T.image B.toR)).finite_toSet).subset ?_
  rintro τ ⟨_, S, hS, hτ⟩
  obtain ⟨T, hTS, rfl⟩ := Finset.subset_image_iff.1 hτ
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion,
    Finset.mem_powerset]
  exact ⟨T, ⟨S, hS, hTS⟩, rfl⟩

lemma complejoDe_unimodular (Γ : Finset (Finset (Fin n → ℤ)))
    (hind : ∀ S ∈ Γ, AffineIndependent ℝ (fun s : S => B.toR (s : Fin n → ℤ)))
    (hint : ∀ S ∈ Γ, ∀ T ∈ Γ,
      convexHull ℝ (B.toR '' (S : Set (Fin n → ℤ))) ∩
          convexHull ℝ (B.toR '' (T : Set (Fin n → ℤ))) =
        convexHull ℝ (B.toR '' ((S ∩ T : Finset (Fin n → ℤ)) : Set (Fin n → ℤ))))
    (huni : ∀ S ∈ Γ, ∀ z : Fin n → ℤ,
      B.toR z ∈ affineSpan ℝ (B.toR '' (S : Set (Fin n → ℤ))) →
      ∃ c : (Fin n → ℤ) → ℤ, ∑ s ∈ S, c s = 1 ∧ ∑ s ∈ S, c s • s = z) :
    ∀ τ ∈ (complejoDe Γ hind hint).faces, EsUnimodular τ := by
  rintro τ ⟨hne, S, hS, hτ⟩
  rw [esUnimodular_iff hne]
  refine ⟨fun v hv => ?_,
    affUni_mono (indep_image (hind S hS)) hτ ((affUni_image_iff S).2 (huni S hS))⟩
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 (hτ hv)
  exact fun k => ⟨s k, rfl⟩

lemma exists_facet (Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hfin : Γ.faces.Finite)
    {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ Γ.faces) : ∃ σ ∈ Γ.facets, τ ⊆ σ := by
  obtain ⟨σ, ⟨hσ, hτσ⟩, hmax⟩ := Set.exists_max_image {σ | σ ∈ Γ.faces ∧ τ ⊆ σ} Finset.card
    (hfin.subset fun σ h => h.1) ⟨τ, hτ, subset_refl _⟩
  exact ⟨σ, ⟨hσ, fun t ht hσt =>
    Finset.eq_of_subset_of_card_le hσt (hmax t ⟨ht, hτσ.trans hσt⟩)⟩, hτσ⟩

lemma image_toR_image_toZ {σ : Finset (Fin n → ℝ)} (h : ∀ v ∈ σ, EsEntero v) :
    (σ.image toZ).image B.toR = σ := by
  classical
  ext x
  simp only [Finset.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [toR_toZ (h v hv)]
    exact hv
  · intro hx
    exact ⟨x, hx, toR_toZ (h x hx)⟩

/-- De una triangulación (de Mathlib) a la familia de sus símplices maximales. -/
lemma existe_B {P : Set (Fin n → ℝ)} (hn : 3 ≤ n) (hPconv : Convex ℝ P)
    (hP : Module.finrank ℝ (vectorSpan ℝ P) = n - 1) {p : Fin n → ℝ}
    (Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ))
    (hΓ : EsTriangulacionUnimodular Γ (B.visibleRegion P p)) :
    ∃ ΓB : Finset (Finset (Fin n → ℤ)),
      B.IsUnimodularTriangulation (n - 2) (B.visibleRegion P p) ΓB ∧
      ∀ σ, σ ∈ Γ.facets ↔ ∃ S ∈ ΓB, S.image B.toR = σ := by
  classical
  obtain ⟨hfin, huni, hspace⟩ := hΓ
  have hfacfin : Γ.facets.Finite := hfin.subset Geometry.SimplicialComplex.facets_subset
  have hint : ∀ σ ∈ Γ.facets, ∀ v ∈ σ, EsEntero v := fun σ hσ => (huni σ hσ.1).1
  have hmem : ∀ S ∈ hfacfin.toFinset.image (fun σ => σ.image toZ),
      S.image B.toR ∈ Γ.facets := by
    intro S hS
    obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 hS
    rw [hfacfin.mem_toFinset] at hσ'
    rwa [image_toR_image_toZ (hint σ' hσ')]
  refine ⟨hfacfin.toFinset.image (fun σ => σ.image toZ),
    ⟨fun S hS => ⟨?_, ?_⟩, fun S hS => ?_, fun S hS T hT => ?_, ?_⟩, fun σ => ⟨?_, ?_⟩⟩
  · have := pureza hPconv hP Γ hfin hspace (hmem S hS)
    rw [Finset.card_image_of_injective _ toR_injective] at this
    omega
  · exact indep_of_image (Γ.indep (hmem S hS).1)
  · have hσ := hmem S hS
    have hne : (S.image B.toR).Nonempty := Geometry.SimplicialComplex.nonempty_of_mem_faces hσ.1
    exact (affUni_image_iff S).1 ((esUnimodular_iff hne).1 (huni _ hσ.1)).2
  · rw [image_toR_inter, ← Finset.coe_image, ← Finset.coe_image]
    exact Geometry.SimplicialComplex.convexHull_inter_convexHull (hmem S hS).1 (hmem T hT).1
  · rw [← hspace]
    ext x
    simp only [Set.mem_iUnion, exists_prop, Geometry.SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨S, hS, hx⟩
      exact ⟨S.image B.toR, (hmem S hS).1, by rwa [Finset.coe_image]⟩
    · rintro ⟨τ, hτ, hx⟩
      obtain ⟨σ, hσ, hτσ⟩ := exists_facet Γ hfin hτ
      refine ⟨σ.image toZ, Finset.mem_image.2 ⟨σ, hfacfin.mem_toFinset.2 hσ, rfl⟩, ?_⟩
      rw [← Finset.coe_image, image_toR_image_toZ (hint σ hσ)]
      exact convexHull_mono (Finset.coe_subset.2 hτσ) hx
  · intro hσ
    exact ⟨σ.image toZ, Finset.mem_image.2 ⟨σ, hfacfin.mem_toFinset.2 hσ, rfl⟩,
      image_toR_image_toZ (hint σ hσ)⟩
  · rintro ⟨S, hS, rfl⟩
    exact hmem S hS

end Construcciones

/-! ### Transferencia de la conclusión -/

section Transferencia

variable {n : ℕ}

/-- El conjunto de alturas del enunciado A. -/
def altA (i j : Fin n) (Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) : Set ℕ :=
  {h | ∃ σ ∈ Γ.facets, EsAltura i j σ h}

/-- El polinomio `q_s` del enunciado A. -/
noncomputable def qA (i j : Fin n) (Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (h : ℕ) :
    Polynomial ℤ :=
  (hPolinomio (n - 1) {τ | ∃ σ ∈ Γ.facets, (∃ h', h ≤ h' ∧ EsAltura i j σ h') ∧ τ ⊆ σ} -
    hPolinomio (n - 1) {τ | ∃ σ ∈ Γ.facets, (∃ h', h < h' ∧ EsAltura i j σ h') ∧ τ ⊆ σ}) *
    ∑ r ∈ Finset.range h, Polynomial.X ^ r

lemma alturas_ok (hn : 3 ≤ n) (H : SimpleGraph (Fin n)) (i j : Fin n)
    {S : Finset (Fin n → ℤ)} (hcard : S.card = n - 2 + 1)
    (hind : AffineIndependent ℝ (fun s : S => B.toR (s : Fin n → ℤ)))
    (hR : ∀ s ∈ S, B.toR s ∈ B.visibleRegion (B.symEdgePolytope H) (B.toR (B.eDiff i j)))
    (h : ℕ) :
    EsAltura i j (S.image B.toR) h ↔ h = B.latticeDist (B.eDiff i j) S := by
  rw [esAltura_iff]
  apply altura_iff hn (by omega) hind
  · intro s hs
    have := sum_eq_zero_of_mem_P H (mem_P_of_mem_visible (hR s hs))
    simp only [B.toR] at this
    exact_mod_cast this
  · simp [B.eDiff, Finset.sum_sub_distrib, Pi.single_apply]

lemma transfer (i j : Fin n) (ΓA : Geometry.SimplicialComplex ℝ (Fin n → ℝ))
    (ΓB : Finset (Finset (Fin n → ℤ)))
    (hfac : ∀ σ, σ ∈ ΓA.facets ↔ ∃ S ∈ ΓB, S.image B.toR = σ)
    (hcard : ∀ S ∈ ΓB, S.card ≤ n - 1)
    (halt : ∀ S ∈ ΓB, ∀ h, EsAltura i j (S.image B.toR) h ↔
      h = B.latticeDist (B.eDiff i j) S) :
    altA i j ΓA = ↑(ΓB.image (B.latticeDist (B.eDiff i j))) ∧
    qA i j ΓA = B.qPoly (B.eDiff i j) ΓB := by
  have key : ∀ (c : ℕ → Prop) [DecidablePred c],
      hPolinomio (n - 1) {τ | ∃ σ ∈ ΓA.facets, (∃ h', c h' ∧ EsAltura i j σ h') ∧ τ ⊆ σ} =
      B.hPoly (n - 1) (ΓB.filter (fun S => c (B.latticeDist (B.eDiff i j) S))) := by
    intro c _
    rw [← hPolinomio_eq_hPoly _ (fun S hS => hcard S (Finset.mem_filter.1 hS).1)]
    congr 1
    ext τ
    simp only [Set.mem_ofPred_eq, Finset.mem_filter]
    constructor
    · rintro ⟨σ, hσ, ⟨h', hc, hh'⟩, hτ⟩
      obtain ⟨S, hS, rfl⟩ := (hfac σ).1 hσ
      rw [halt S hS] at hh'
      exact ⟨S, ⟨hS, hh' ▸ hc⟩, hτ⟩
    · rintro ⟨S, ⟨hS, hc⟩, hτ⟩
      exact ⟨S.image B.toR, (hfac _).2 ⟨S, hS, rfl⟩, ⟨_, hc, (halt S hS _).2 rfl⟩, hτ⟩
  refine ⟨?_, ?_⟩
  · ext h
    simp only [altA, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨σ, hσ, hh⟩
      obtain ⟨S, hS, rfl⟩ := (hfac σ).1 hσ
      exact ⟨S, hS, ((halt S hS h).1 hh).symm⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨S.image B.toR, (hfac _).2 ⟨S, hS, rfl⟩, (halt S hS _).2 rfl⟩
  · funext h
    exact congrArg₂ (fun a b => (a - b) * ∑ r ∈ Finset.range h, Polynomial.X ^ r)
      (key (fun h' => h ≤ h')) (key (fun h' => h < h'))

end Transferencia

/-! ### Teorema principal -/

theorem equivalencia : Conjetura ↔ B.Conjetura := by
  constructor
  · intro hA n G i j ΓB hn h2 hij hT
    obtain ⟨_, hGc, hGv⟩ := h2
    have hGv' : ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected := hGv
    obtain ⟨hTci, hTuni, hTint, hTunion⟩ := hT
    set ΓA := complejoDe ΓB (fun S hS => (hTci S hS).2) hTint with hΓAdef
    have hR : unionVisibles (politopoSimetrico (G.deleteEdges {s(i, j)})) (vecArista i j) =
        B.visibleRegion (B.symEdgePolytope (G.deleteEdges {s(i, j)})) (B.toR (B.eDiff i j)) := by
      rw [unionVisibles_eq, politopo_eq, vecArista_eq]
    have hΓA : EsTriangulacionUnimodular ΓA
        (unionVisibles (politopoSimetrico (G.deleteEdges {s(i, j)})) (vecArista i j)) := by
      refine ⟨complejoDe_finite _ _ _, complejoDe_unimodular _ _ _ hTuni, ?_⟩
      rw [hR, complejoDe_space, hTunion]
    have hfac := complejoDe_facets ΓB (fun S hS => (hTci S hS).2) hTint (d := n - 2)
      (fun S hS => (hTci S hS).1)
    have halt : ∀ S ∈ ΓB, ∀ h, EsAltura i j (S.image B.toR) h ↔
        h = B.latticeDist (B.eDiff i j) S := by
      intro S hS h
      refine alturas_ok hn (G.deleteEdges {s(i, j)}) i j (hTci S hS).1 (hTci S hS).2
        (fun s hs => ?_) h
      rw [← hTunion]
      exact Set.mem_iUnion₂.2 ⟨S, hS, subset_convexHull ℝ _ ⟨s, hs, rfl⟩⟩
    obtain ⟨haltA, hqA⟩ := transfer i j ΓA ΓB hfac
      (fun S hS => by rw [(hTci S hS).1]; omega) halt
    have hAc : (hEstrella G - hEstrella (G.deleteEdges {s(i, j)}) =
          ((2 * Polynomial.X * ∑ᶠ h ∈ altA i j ΓA, qA i j ΓA h : Polynomial ℤ) :
            PowerSeries ℤ)) ∧
        ∀ h ∈ altA i j ΓA, (∀ k, 0 ≤ (qA i j ΓA h).coeff k) ∧
          ∀ k, (qA i j ΓA h).coeff k =
            if k ≤ n - 3 then (qA i j ΓA h).coeff (n - 3 - k) else 0 :=
      hA n G hn hGc hGv' i j hij ΓA hΓA
    rw [haltA, hqA, finsum_mem_coe_finset, hEstrella_eq, hEstrella_eq] at hAc
    exact ⟨hAc.1, fun h hh => hAc.2 h (Finset.mem_coe.2 hh)⟩
  · intro hB n G hn hGc hGv i j hij ΓA hΓA
    have hHc := connected_deleteEdges hn hGc hGv hij
    have hR : unionVisibles (politopoSimetrico (G.deleteEdges {s(i, j)})) (vecArista i j) =
        B.visibleRegion (B.symEdgePolytope (G.deleteEdges {s(i, j)})) (B.toR (B.eDiff i j)) := by
      rw [unionVisibles_eq, politopo_eq, vecArista_eq]
    rw [hR] at hΓA
    have hPconv : Convex ℝ (B.symEdgePolytope (G.deleteEdges {s(i, j)})) := by
      unfold B.symEdgePolytope; exact convex_convexHull ℝ _
    obtain ⟨ΓB, hTB, hfac⟩ :=
      existe_B hn hPconv (finrank_vectorSpan_P _ hHc) ΓA hΓA
    have h2 : B.IsTwoConnected G := ⟨by simpa using hn, hGc, hGv⟩
    have hBc := hB n G i j ΓB hn h2 hij hTB
    have halt : ∀ S ∈ ΓB, ∀ h, EsAltura i j (S.image B.toR) h ↔
        h = B.latticeDist (B.eDiff i j) S := by
      intro S hS h
      have hσ := (hfac (S.image B.toR)).2 ⟨S, hS, rfl⟩
      refine alturas_ok hn (G.deleteEdges {s(i, j)}) i j (hTB.1 S hS).1 (hTB.1 S hS).2
        (fun s hs => ?_) h
      rw [← hΓA.2.2]
      exact Geometry.SimplicialComplex.subset_space hσ.1 (Finset.mem_image_of_mem _ hs)
    obtain ⟨haltA, hqA⟩ := transfer i j ΓA ΓB hfac
      (fun S hS => by rw [(hTB.1 S hS).1]; omega) halt
    show (hEstrella G - hEstrella (G.deleteEdges {s(i, j)}) =
          ((2 * Polynomial.X * ∑ᶠ h ∈ altA i j ΓA, qA i j ΓA h : Polynomial ℤ) :
            PowerSeries ℤ)) ∧
        ∀ h ∈ altA i j ΓA, (∀ k, 0 ≤ (qA i j ΓA h).coeff k) ∧
          ∀ k, (qA i j ΓA h).coeff k =
            if k ≤ n - 3 then (qA i j ΓA h).coeff (n - 3 - k) else 0
    rw [haltA, hqA, finsum_mem_coe_finset, hEstrella_eq, hEstrella_eq]
    exact ⟨hBc.1, fun h hh => hBc.2 h (Finset.mem_coe.1 hh)⟩

end Conjeturas.Arxiv25121657205
