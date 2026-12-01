import Conjeturas.Arxiv26061109402.Enunciado

/-!
# Refutación de la conjetura de Blachar–Pajot–Salez

Contraejemplo: el grafo de Cayley `Cay(D₁₂, S)` del grupo diédrico de orden 24
(`DihedralGroup 12` de Mathlib), con `S = {r 4, r 8, sr 0, sr 2, sr 8, sr 11}` y
`x ∼ y ↔ x⁻¹ * y ∈ S`. Es 6-regular y:

* cumple `CD(0, ∞)`: en el vértice `1`, `Γ₂(f,f)(1)` es una suma explícita de 18 cuadrados con
  coeficientes racionales positivos (`gamma2_uno`); como las traslaciones a la izquierda son
  automorfismos del grafo, `Γ₂(f,f)(a) = Γ₂(f(a ·), f(a ·))(1) ≥ 0` en todo vértice `a`;
* no cumple `CD(0, 6)`: para la función entera `fT`, `Γ₂(fT,fT)(1) = 2688` y `ΔfT(1) = 128`,
  y `128² / 6 = 8192/3 > 2688`.
-/

namespace Conjeturas.Arxiv26061109402

open DihedralGroup Finset

namespace Contraejemplo

/-! ## 1. El grafo de Cayley -/

/-- Conjunto generador, cerrado por inversos y sin el neutro. -/
def S : Finset (DihedralGroup 12) := {r 4, r 8, sr 0, sr 2, sr 8, sr 11}

lemma inv_mem_S : ∀ s ∈ S, s⁻¹ ∈ S := by decide

lemma one_notMem_S : (1 : DihedralGroup 12) ∉ S := by decide

/-- El grafo de Cayley `Cay(D₁₂, S)`: `x ∼ y ↔ x⁻¹ * y ∈ S`. -/
def G : SimpleGraph (DihedralGroup 12) where
  Adj x y := x⁻¹ * y ∈ S
  symm := ⟨fun x y h => by
    have := inv_mem_S _ h
    rwa [mul_inv_rev, inv_inv] at this⟩
  loopless := ⟨fun x h => one_notMem_S (by rwa [inv_mul_cancel] at h)⟩

instance : DecidableRel G.Adj := fun x y => inferInstanceAs (Decidable (x⁻¹ * y ∈ S))

lemma adj_iff {x y : DihedralGroup 12} : G.Adj x y ↔ x⁻¹ * y ∈ S := Iff.rfl

lemma neighborFinset_eq (x : DihedralGroup 12) : G.neighborFinset x = S.image (x * ·) := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, adj_iff, mem_image]
  constructor
  · intro h
    exact ⟨x⁻¹ * y, h, mul_inv_cancel_left x y⟩
  · rintro ⟨s, hs, rfl⟩
    rwa [inv_mul_cancel_left]

lemma regular : G.IsRegularOfDegree 6 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq,
    card_image_of_injective _ (mul_right_injective v)]
  rfl

lemma sum_S (h : DihedralGroup 12 → ℝ) :
    ∑ s ∈ S, h s = h (r 4) + h (r 8) + h (sr 0) + h (sr 2) + h (sr 8) + h (sr 11) := by
  rw [S, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

/-- El laplaciano en `Cay(D₁₂, S)`: `Δg(x) = ∑_{s ∈ S} (g(x s) - g(x))`. -/
lemma lap_eq (g : DihedralGroup 12 → ℝ) (x : DihedralGroup 12) :
    laplaciano G g x = g (x * r 4) + g (x * r 8) + g (x * sr 0) + g (x * sr 2)
      + g (x * sr 8) + g (x * sr 11) - 6 * g x := by
  rw [laplaciano, neighborFinset_eq, sum_image (mul_right_injective x).injOn, sum_S]
  ring

/-! ## 2. Las traslaciones a la izquierda son automorfismos -/

lemma lap_mul (a x : DihedralGroup 12) (g : DihedralGroup 12 → ℝ) :
    laplaciano G g (a * x) = laplaciano G (fun y => g (a * y)) x := by
  simp only [lap_eq, mul_assoc]

lemma gamma1_mul (a x : DihedralGroup 12) (f g : DihedralGroup 12 → ℝ) :
    gamma1 G f g (a * x) = gamma1 G (fun y => f (a * y)) (fun y => g (a * y)) x := by
  simp only [gamma1, lap_mul]
  rfl

lemma gamma2_mul (a x : DihedralGroup 12) (f : DihedralGroup 12 → ℝ) :
    gamma2 G f f (a * x) = gamma2 G (fun y => f (a * y)) (fun y => f (a * y)) x := by
  have h1 : (fun y => gamma1 G f f (a * y)) =
      gamma1 G (fun y => f (a * y)) (fun y => f (a * y)) := funext fun y => gamma1_mul a y f f
  have h2 : (fun y => laplaciano G f (a * y)) = laplaciano G (fun y => f (a * y)) :=
    funext fun y => lap_mul a y f
  rw [gamma2, gamma2, lap_mul, h1, gamma1_mul, h2]

/-! ## 3. `Γ₂(f,f)(1)` como suma de cuadrados -/

/-- Productos `x * s` con `x, s ∈ S` (la bola `B₂(1)`). -/
lemma tabla :
    (r 4 : DihedralGroup 12) * r 4 = r 8 ∧ (r 4 : DihedralGroup 12) * r 8 = 1 ∧
    (r 4 : DihedralGroup 12) * sr 0 = sr 8 ∧ (r 4 : DihedralGroup 12) * sr 2 = sr 10 ∧
    (r 4 : DihedralGroup 12) * sr 8 = sr 4 ∧ (r 4 : DihedralGroup 12) * sr 11 = sr 7 ∧
    (r 8 : DihedralGroup 12) * r 4 = 1 ∧ (r 8 : DihedralGroup 12) * r 8 = r 4 ∧
    (r 8 : DihedralGroup 12) * sr 0 = sr 4 ∧ (r 8 : DihedralGroup 12) * sr 2 = sr 6 ∧
    (r 8 : DihedralGroup 12) * sr 8 = sr 0 ∧ (r 8 : DihedralGroup 12) * sr 11 = sr 3 ∧
    (sr 0 : DihedralGroup 12) * r 4 = sr 4 ∧ (sr 0 : DihedralGroup 12) * r 8 = sr 8 ∧
    (sr 0 : DihedralGroup 12) * sr 0 = 1 ∧ (sr 0 : DihedralGroup 12) * sr 2 = r 2 ∧
    (sr 0 : DihedralGroup 12) * sr 8 = r 8 ∧ (sr 0 : DihedralGroup 12) * sr 11 = r 11 ∧
    (sr 2 : DihedralGroup 12) * r 4 = sr 6 ∧ (sr 2 : DihedralGroup 12) * r 8 = sr 10 ∧
    (sr 2 : DihedralGroup 12) * sr 0 = r 10 ∧ (sr 2 : DihedralGroup 12) * sr 2 = 1 ∧
    (sr 2 : DihedralGroup 12) * sr 8 = r 6 ∧ (sr 2 : DihedralGroup 12) * sr 11 = r 9 ∧
    (sr 8 : DihedralGroup 12) * r 4 = sr 0 ∧ (sr 8 : DihedralGroup 12) * r 8 = sr 4 ∧
    (sr 8 : DihedralGroup 12) * sr 0 = r 4 ∧ (sr 8 : DihedralGroup 12) * sr 2 = r 6 ∧
    (sr 8 : DihedralGroup 12) * sr 8 = 1 ∧ (sr 8 : DihedralGroup 12) * sr 11 = r 3 ∧
    (sr 11 : DihedralGroup 12) * r 4 = sr 3 ∧ (sr 11 : DihedralGroup 12) * r 8 = sr 7 ∧
    (sr 11 : DihedralGroup 12) * sr 0 = r 1 ∧ (sr 11 : DihedralGroup 12) * sr 2 = r 3 ∧
    (sr 11 : DihedralGroup 12) * sr 8 = r 9 ∧ (sr 11 : DihedralGroup 12) * sr 11 = 1 := by
  decide

/-- Certificado de `CD(0, ∞)` en el vértice `1`: `Γ₂(f,f)(1)` es una suma de cuadrados.
Los doce primeros corresponden a los vértices `z` de la esfera `S₂(1)`, de la forma
`(w/4) (f z + f 1 - (2/w) ∑ f y)²`, con `y` recorriendo los `w` vecinos de `z` en `S₁(1)`;
los seis últimos son la factorización `L D Lᵀ` del resto, una forma cuadrática en `B₁(1)`. -/
theorem gamma2_uno (f : DihedralGroup 12 → ℝ) :
    gamma2 G f f 1 =
      1/4 * (f (r 1) + f 1 - 2 * f (sr 11)) ^ 2
      + 1/4 * (f (r 2) + f 1 - 2 * f (sr 0)) ^ 2
      + 1/2 * (f (r 3) + f 1 - f (sr 8) - f (sr 11)) ^ 2
      + 1/2 * (f (r 6) + f 1 - f (sr 2) - f (sr 8)) ^ 2
      + 1/2 * (f (r 9) + f 1 - f (sr 2) - f (sr 11)) ^ 2
      + 1/4 * (f (r 10) + f 1 - 2 * f (sr 2)) ^ 2
      + 1/4 * (f (r 11) + f 1 - 2 * f (sr 0)) ^ 2
      + 1/2 * (f (sr 3) + f 1 - f (r 8) - f (sr 11)) ^ 2
      + 1/4 * (2 * f (sr 4) + 2 * f 1 - f (r 4) - f (r 8) - f (sr 0) - f (sr 8)) ^ 2
      + 1/2 * (f (sr 6) + f 1 - f (r 8) - f (sr 2)) ^ 2
      + 1/2 * (f (sr 7) + f 1 - f (r 4) - f (sr 11)) ^ 2
      + 1/2 * (f (sr 10) + f 1 - f (r 4) - f (sr 2)) ^ 2
      + 1/2 * (f (sr 2) + f (sr 0) - 2 * f 1) ^ 2
      + 1/2 * (f (sr 11) + f (sr 0) - 2 * f 1) ^ 2
      + 1/44 * (11 * f (r 4) - 3 * f (r 8) + f (sr 0) - 3 * f (sr 8) - 6 * f 1) ^ 2
      + 1/1232 * (56 * f (r 8) - 15 * f (sr 0) + f (sr 8) - 42 * f 1) ^ 2
      + 1/6832 * (61 * f (sr 0) - 75 * f (sr 8) + 14 * f 1) ^ 2
      + 105/61 * (f (sr 8) - f 1) ^ 2 := by
  simp only [gamma2, gamma1, lap_eq, Pi.mul_apply, one_mul, tabla]
  ring

lemma gamma2_uno_nonneg (f : DihedralGroup 12 → ℝ) : 0 ≤ gamma2 G f f 1 := by
  rw [gamma2_uno]
  positivity

/-! ## 4. `CD(0, ∞)` en todos los vértices -/

theorem cdInfinito : CDInfinito G 0 := by
  intro o f
  rw [zero_mul, ← mul_one o, gamma2_mul]
  exact gamma2_uno_nonneg _

/-! ## 5. `CD(0, 6)` falla en el vértice `1` -/

/-- Función de prueba (valores enteros; nula fuera de `B₂(1)` y en `1`). -/
def fT : DihedralGroup 12 → ℝ
  | r i => ![0, 132, -48, 70, 12, 0, 70, 0, 4, 132, 132, -48] i
  | sr i => ![-24, 0, 66, 70, -2, 0, 70, 78, 4, 0, 78, 66] i

lemma fT_valores :
    fT 1 = 0 ∧ fT (r 1) = 132 ∧ fT (r 2) = -48 ∧ fT (r 3) = 70 ∧ fT (r 4) = 12 ∧
    fT (r 6) = 70 ∧ fT (r 8) = 4 ∧ fT (r 9) = 132 ∧ fT (r 10) = 132 ∧ fT (r 11) = -48 ∧
    fT (sr 0) = -24 ∧ fT (sr 2) = 66 ∧ fT (sr 3) = 70 ∧ fT (sr 4) = -2 ∧ fT (sr 6) = 70 ∧
    fT (sr 7) = 78 ∧ fT (sr 8) = 4 ∧ fT (sr 10) = 78 ∧ fT (sr 11) = 66 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma gamma2_fT : gamma2 G fT fT 1 = 2688 := by
  rw [gamma2_uno]
  simp only [fT_valores]
  norm_num

lemma lap_fT : laplaciano G fT 1 = 128 := by
  rw [lap_eq]
  simp only [one_mul, fT_valores]
  norm_num

theorem no_cd : ¬ CD G 0 ((6 : ℕ) : ℝ) := by
  intro h
  have h1 := h 1 fT
  rw [gamma2_fT, lap_fT] at h1
  norm_num at h1

end Contraejemplo

open Contraejemplo in
/-- **La conjetura es falsa.** `Cay(D₁₂, S)` es 6-regular y cumple `CD(0, ∞)`,
pero no `CD(0, 6)`. -/
theorem refutacion : ¬ Conjetura := fun h =>
  no_cd (h (DihedralGroup 12) G 6 regular cdInfinito)

end Conjeturas.Arxiv26061109402
