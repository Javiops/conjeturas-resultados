import Conjeturas.Arxiv26072229701.Enunciado

/-!
# Refutation of `conj:m2` (arXiv 2607.22297)

Part (i) fails for `p = 7`. Let `T = {(x, y, x + 4y², 3x⁵ + y³) : x, y ∈ GF(7)}`, a set of
`49 = 7²` points of `AG(4,7)`. Every line of `PG(3,7)` (a `2`-dimensional subspace `W` of
`GF(7)^4`) contains a point that is not a direction determined by `T`:

* `T` is a graph over the first two coordinates, so no difference `t - t'` with `t ≠ t'` has its
  first two coordinates equal to zero: the points of the line `{x₀ = x₁ = 0}` are not determined.
  This handles every `W` meeting `{x₀ = x₁ = 0}` nontrivially.
* Otherwise the projection of `W` onto the first two coordinates is injective, hence bijective,
  and `W` contains `w₁ = (1, 0, a, b)` and `w₂ = (0, 1, c, d)`. For each of the eight points
  `(α, β)` of `PG(1,7)`, `U` lists the `(γ, δ)` for which `[α : β : γ : δ]` is not determined
  (`no_det`, checked by `decide +kernel` over all `k ≠ 0` and all `(x, y)`), and `exists_undet`
  checks by `decide +kernel` that for every `(a, b, c, d)` some `(α, β)` has
  `(αa + βc, αb + βd)` in its list; the point `[α w₁ + β w₂]` of the line `W` is then not
  determined.
-/

namespace Conjeturas.Arxiv26072229701

open scoped LinearAlgebra.Projectivization

instance fact_prime_siete : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Third coordinate of the points of the counterexample: `x + 4y²`. -/
def g₂ (x y : ZMod 7) : ZMod 7 := x + 4 * y ^ 2

/-- Fourth coordinate of the points of the counterexample: `3x⁵ + y³`. -/
def g₃ (x y : ZMod 7) : ZMod 7 := 3 * x ^ 5 + y ^ 3

/-- The point `(x, y, x + 4y², 3x⁵ + y³)` of `AG(4,7)`. -/
def g (x y : ZMod 7) : Fin 4 → ZMod 7 := ![x, y, g₂ x y, g₃ x y]

/-- The counterexample `T = {(x, y, x + 4y², 3x⁵ + y³) : x, y ∈ GF(7)}`. -/
def T₇ : Finset (Fin 4 → ZMod 7) := Finset.univ.image fun q : ZMod 7 × ZMod 7 => g q.1 q.2

theorem card_T₇ : T₇.card = 7 ^ 2 := by
  have hinj : Function.Injective fun q : ZMod 7 × ZMod 7 => g q.1 q.2 := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [h0, h1]
  rw [T₇, Finset.card_image_of_injective _ hinj]
  simp [ZMod.card]

/-- If `[x]` is a direction determined by `T₇`, then `k • x = g x₀ y₀ - g x₁ y₁` for some
`k ≠ 0` and some `x₀, y₀, x₁, y₁`. -/
theorem exists_of_mem_direcciones {x : Fin 4 → ZMod 7} (hx : x ≠ 0)
    (h : Projectivization.mk (ZMod 7) x hx ∈ direcciones 7 T₇) :
    ∃ k : ZMod 7, k ≠ 0 ∧ ∃ x₀ y₀ x₁ y₁ : ZMod 7, k • x = g x₀ y₀ - g x₁ y₁ := by
  obtain ⟨t, ht, t', ht', hne, heq⟩ := h
  obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 7) _ _ hne hx).1 heq
  simp only [T₇, Finset.mem_image, Finset.mem_univ, true_and] at ht ht'
  obtain ⟨⟨x₀, y₀⟩, rfl⟩ := ht
  obtain ⟨⟨x₁, y₁⟩, rfl⟩ := ht'
  refine ⟨k, ?_, x₀, y₀, x₁, y₁, hk⟩
  rintro rfl
  rw [zero_smul] at hk
  exact hne hk.symm

/-- The first two coordinates of `k • x = g x₀ y₀ - g x₁ y₁`. -/
theorem coords₀₁ {x : Fin 4 → ZMod 7} {k x₀ y₀ x₁ y₁ : ZMod 7}
    (h : k • x = g x₀ y₀ - g x₁ y₁) : k * x 0 = x₀ - x₁ ∧ k * x 1 = y₀ - y₁ :=
  ⟨by simpa [g] using congrFun h 0, by simpa [g] using congrFun h 1⟩

/-- The last two coordinates of `k • x = g x₀ y₀ - g x₁ y₁` (with `k ≠ 0`, so `k⁻¹ = k⁵`). -/
theorem coords {x : Fin 4 → ZMod 7} {k x₀ y₀ x₁ y₁ : ZMod 7} (hk : k ≠ 0)
    (h : k • x = g x₀ y₀ - g x₁ y₁) :
    (x 2, x 3) = (k ^ 5 * (g₂ (x₁ + k * x 0) (y₁ + k * x 1) - g₂ x₁ y₁),
      k ^ 5 * (g₃ (x₁ + k * x 0) (y₁ + k * x 1) - g₃ x₁ y₁)) := by
  obtain ⟨h0, h1⟩ := coords₀₁ h
  have h2 : k * x 2 = g₂ x₀ y₀ - g₂ x₁ y₁ := by simpa [g] using congrFun h 2
  have h3 : k * x 3 = g₃ x₀ y₀ - g₃ x₁ y₁ := by simpa [g] using congrFun h 3
  have hk6 : k ^ 5 * k = 1 := by
    have h6 : k ^ 6 = 1 := ZMod.pow_card_sub_one_eq_one hk
    linear_combination h6
  have e0 : x₀ = x₁ + k * x 0 := by linear_combination -h0
  have e1 : y₀ = y₁ + k * x 1 := by linear_combination -h1
  rw [← e0, ← e1]
  ext
  · linear_combination (-(x 2)) * hk6 + k ^ 5 * h2
  · linear_combination (-(x 3)) * hk6 + k ^ 5 * h3

/-- First coordinate of the `8` points `(1, 0), (1, 1), …, (1, 6), (0, 1)` of `PG(1,7)`. -/
def dα : Fin 8 → ZMod 7 := ![1, 1, 1, 1, 1, 1, 1, 0]

/-- Second coordinate of the `8` points `(1, 0), (1, 1), …, (1, 6), (0, 1)` of `PG(1,7)`. -/
def dβ : Fin 8 → ZMod 7 := ![0, 1, 2, 3, 4, 5, 6, 1]

/-- `U i` lists the `(γ, δ)` such that `[dα i : dβ i : γ : δ]` is not a direction determined by
`T₇` (`no_det` certifies that these directions are not determined). -/
def U : Fin 8 → List (ZMod 7 × ZMod 7) := ![
  -- (1, 0)
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3),
    (2, 4), (2, 5), (2, 6), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (4, 0), (4, 1),
    (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6),
    (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6)],
  -- (1, 1)
  [(0, 2), (0, 4), (1, 1), (1, 6), (2, 2), (2, 4), (3, 4), (3, 6), (4, 0), (4, 5), (5, 0), (5, 5),
    (6, 4), (6, 6)],
  -- (1, 2)
  [(0, 4), (0, 6), (1, 1), (1, 6), (2, 4), (2, 6), (3, 0), (3, 5), (4, 2), (4, 4), (5, 2), (5, 4),
    (6, 0), (6, 5)],
  -- (1, 3)
  [(0, 0), (1, 6), (2, 0), (3, 3), (4, 1), (5, 1), (6, 3)],
  -- (1, 4)
  [(0, 0), (0, 5), (1, 1), (1, 6), (2, 0), (2, 5), (3, 2), (3, 4), (4, 4), (4, 6), (5, 4), (5, 6),
    (6, 2), (6, 4)],
  -- (1, 5)
  [(0, 1), (1, 6), (2, 1), (3, 0), (4, 3), (5, 3), (6, 0)],
  -- (1, 6)
  [(0, 3), (1, 6), (2, 3), (3, 1), (4, 0), (5, 0), (6, 1)],
  -- (0, 1)
  [(0, 0), (0, 3), (0, 5), (0, 6), (1, 1), (1, 2), (1, 3), (1, 6), (2, 1), (2, 3), (2, 4), (2, 5),
    (3, 2), (3, 4), (3, 5), (3, 6), (4, 2), (4, 4), (4, 5), (4, 6), (5, 1), (5, 3), (5, 4), (5, 5),
    (6, 1), (6, 2), (6, 3), (6, 6)]]

/-- Certificate 1: the directions listed in `U` are not determined. If `[dα i : dβ i : γ : δ]`
were determined, `k • (dα i, dβ i, γ, δ) = g (x + k dα i) (y + k dβ i) - g x y` for some
`k ≠ 0` and `(x, y)`, and `(γ, δ)` would be the pair below. -/
theorem no_det : ∀ (i : Fin 8) (k x y : ZMod 7), k ≠ 0 →
    (k ^ 5 * (g₂ (x + k * dα i) (y + k * dβ i) - g₂ x y),
      k ^ 5 * (g₃ (x + k * dα i) (y + k * dβ i) - g₃ x y)) ∉ U i := by
  decide +kernel

/-- Certificate 2: for every `(a, b, c, d)`, some point `(α, β)` of `PG(1,7)` has
`(αa + βc, αb + βd)` in its list `U`. -/
theorem exists_undet : ∀ a b c d : ZMod 7,
    ∃ i : Fin 8, (dα i * a + dβ i * c, dα i * b + dβ i * d) ∈ U i := by
  decide +kernel

theorem dir_ne_zero : ∀ i : Fin 8, ¬(dα i = 0 ∧ dβ i = 0) := by
  decide

/-- Part (i) fails for `p = 7`. -/
theorem no_parteI : ¬ParteI 7 := by
  intro h
  obtain ⟨W, hW2, hW⟩ := h T₇ card_T₇
  have key : ∀ x ∈ W, ∀ hx : x ≠ 0,
      ∃ k : ZMod 7, k ≠ 0 ∧ ∃ x₀ y₀ x₁ y₁ : ZMod 7, k • x = g x₀ y₀ - g x₁ y₁ := by
    intro x hxW hx
    refine exists_of_mem_direcciones hx (hW _ ?_)
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact hxW
  by_cases hV : ∃ x ∈ W, x ≠ 0 ∧ x 0 = 0 ∧ x 1 = 0
  · -- `W` meets the line `{x₀ = x₁ = 0}`, none of whose points is determined.
    obtain ⟨x, hxW, hx, h0, h1⟩ := hV
    obtain ⟨k, hk, x₀, y₀, x₁, y₁, hkx⟩ := key x hxW hx
    obtain ⟨e0, e1⟩ := coords₀₁ hkx
    rw [h0, mul_zero, eq_comm, sub_eq_zero] at e0
    rw [h1, mul_zero, eq_comm, sub_eq_zero] at e1
    rw [e0, e1, sub_self, smul_eq_zero] at hkx
    exact hx (hkx.resolve_left hk)
  · -- The projection of `W` onto the first two coordinates is injective, hence bijective.
    push Not at hV
    let π : (Fin 4 → ZMod 7) →ₗ[ZMod 7] (Fin 2 → ZMod 7) :=
      LinearMap.funLeft (ZMod 7) (ZMod 7) ![0, 1]
    let φ := π.comp W.subtype
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      by_contra hne
      have h0 : (w : Fin 4 → ZMod 7) 0 = 0 := congrFun hw 0
      have h1 : (w : Fin 4 → ZMod 7) 1 = 0 := congrFun hw 1
      exact hV w w.prop (fun h => hne (Subtype.ext h)) h0 h1
    have hsurj : Function.Surjective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hW2, Module.finrank_fin_fun])).1 hinj
    obtain ⟨w₁, hw₁⟩ := hsurj ![1, 0]
    obtain ⟨w₂, hw₂⟩ := hsurj ![0, 1]
    have h10 : (w₁ : Fin 4 → ZMod 7) 0 = 1 := congrFun hw₁ 0
    have h11 : (w₁ : Fin 4 → ZMod 7) 1 = 0 := congrFun hw₁ 1
    have h20 : (w₂ : Fin 4 → ZMod 7) 0 = 0 := congrFun hw₂ 0
    have h21 : (w₂ : Fin 4 → ZMod 7) 1 = 1 := congrFun hw₂ 1
    -- `w₁ = (1, 0, a, b)` and `w₂ = (0, 1, c, d)`; pick the point `(α, β)` given by `exists_undet`.
    obtain ⟨i, hi⟩ := exists_undet (w₁.val 2) (w₁.val 3) (w₂.val 2) (w₂.val 3)
    obtain ⟨x, hx_def⟩ : ∃ x : Fin 4 → ZMod 7, x = dα i • w₁.val + dβ i • w₂.val := ⟨_, rfl⟩
    have hxW : x ∈ W := hx_def ▸ W.add_mem (W.smul_mem _ w₁.prop) (W.smul_mem _ w₂.prop)
    have hx0 : x 0 = dα i := by simp [hx_def, h10, h20]
    have hx1 : x 1 = dβ i := by simp [hx_def, h11, h21]
    have hx2 : x 2 = dα i * w₁.val 2 + dβ i * w₂.val 2 := by simp [hx_def]
    have hx3 : x 3 = dα i * w₁.val 3 + dβ i * w₂.val 3 := by simp [hx_def]
    have hx : x ≠ 0 := by
      intro hx
      rw [hx] at hx0 hx1
      exact dir_ne_zero i ⟨hx0.symm, hx1.symm⟩
    obtain ⟨k, hk, x₀, y₀, x₁, y₁, hkx⟩ := key x hxW hx
    have hc := coords hk hkx
    rw [hx0, hx1, hx2, hx3] at hc
    rw [hc] at hi
    exact no_det i k x₁ y₁ hk hi

theorem refutacion : ¬Conjetura := fun h => no_parteI (h 7).1

end Conjeturas.Arxiv26072229701
