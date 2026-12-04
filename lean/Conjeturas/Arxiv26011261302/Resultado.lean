import Conjeturas.Arxiv26011261302.Enunciado

/-!
# Refutación de la conjetura de Lindzey (arXiv:2601.12613), tal como está formalizada

`Conjetura` afirma que en `GL_n(𝔽_q)` (`q = p ^ a`, `n ≥ 2`) una familia es extremal (familia
`p`-singular de cardinal máximo) si y solo si es un doble trasladado `g P h` de un `p`-subgrupo de
Sylow. Aquí se demuestra que la implicación `→` (unicidad) falla en `GL_2(𝔽_3)` (`p = 3`, `a = 1`,
`n = 2`), con la familia `F1` de `casos/arxiv-2601-12613-02/contraejemplo.json`:

  `F = {I, u, c}`,  `u = (1 1; 0 1)`,  `c = -u⁻¹ = -u² = (2 1; 0 2)`.

El elemento `c` tiene orden `6` (`orderOf_c`) y `c ^ 2 = u` (`c_sq`), así que `F = {1, c, c ^ 2}`.
La prueba tiene tres partes, que se demuestran en un grupo abstracto y al final se aplican a
`GL_2(𝔽_3)`:

* **`F` es `3`-singular** (`esFamiliaPSingular_of_orderOf_eq_six`): los cocientes `σ * π⁻¹` con
  `σ ≠ π` son `c`, `c⁻¹` (orden `6`) y `c ^ 2`, `(c ^ 2)⁻¹` (orden `3`).
* **`F` no es un doble trasladado** (`not_esDobleTrasladado_of_orderOf_eq_six`): si `F = g P h` con
  `P` un `3`-subgrupo de Sylow, como `1, c ∈ F` se tendría `c = (g b h) (g a h)⁻¹ = g (b a⁻¹) g⁻¹`
  con `a, b ∈ P`, luego `c` sería un `3`-elemento; pero su orden es `6`.
* **Cota superior: toda familia `3`-singular tiene a lo sumo `3` elementos**
  (`card_le_tres_of_card_eq`). Certificado por partición en clases laterales: `|GL_2(𝔽_3)| = 48`
  (`Matrix.card_GL_field`), así que hay un subgrupo `Q` de orden `2 ^ 4` (Sylow), de índice `3`,
  cuyos elementos tienen orden potencia de `2`. Dos elementos distintos `σ, π` de una familia
  `3`-singular no pueden estar en la misma clase `Q g`, porque entonces `σ * π⁻¹ ∈ Q` tendría
  orden no divisible por `3` (`card_le_index_of_regular`). Luego la familia tiene a lo sumo
  `[G : Q] = 3` elementos y `F`, que tiene `3`, es extremal.

Toda la prueba es simbólica y la comprueba el núcleo: no hay enumeración por fuerza bruta ni
evaluación nativa.

Alcance: solo se refuta la caracterización de las familias extremales (implicación `→`), y con la
definición de familia `p`-singular de `Enunciado.lean` (el orden de `σ * π⁻¹` es divisible por
`p`). El valor del máximo sí es el conjeturado en este grupo: `3 = q ^ (n.choose 2)`, el orden de
un `3`-subgrupo de Sylow.
-/

namespace Conjeturas.Arxiv26011261302

/-! ### Familias `p`-singulares en un grupo cualquiera -/

section Grupo

variable {G : Type*} [Group G]

/-- **Certificado de cota superior.** Si ningún elemento del subgrupo `Q` tiene orden divisible
por `p`, toda familia `p`-singular tiene a lo sumo `[G : Q]` elementos: dos elementos distintos
`σ, π` de la familia no pueden estar en la misma clase lateral `Q g`, porque `σ * π⁻¹ ∈ Q`. -/
theorem card_le_index_of_regular [Finite G] {p : ℕ} (Q : Subgroup G)
    (hQ : ∀ x ∈ Q, ¬ p ∣ orderOf x) {ℬ : Finset G} (hℬ : EsFamiliaPSingular p ℬ) :
    ℬ.card ≤ Q.index := by
  have : Fintype (G ⧸ Q) := Fintype.ofFinite _
  have hinj : Set.InjOn (fun σ : G => (QuotientGroup.mk σ⁻¹ : G ⧸ Q)) (ℬ : Set G) := by
    intro σ hσ π hπ h
    by_contra hne
    refine hQ (σ * π⁻¹) ?_ (hℬ σ hσ π hπ hne)
    have h' : σ⁻¹⁻¹ * π⁻¹ ∈ Q := QuotientGroup.eq.mp h
    rwa [inv_inv] at h'
  calc ℬ.card ≤ (Finset.univ : Finset (G ⧸ Q)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = Q.index := by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl

/-- En un grupo de orden `48` toda familia `3`-singular tiene a lo sumo `3` elementos: un subgrupo
de orden `2 ^ 4` (existe por el teorema de Sylow) tiene índice `3` y sus elementos tienen orden
potencia de `2`, luego se aplica `card_le_index_of_regular`. -/
theorem card_le_tres_of_card_eq (hG : Nat.card G = 48) {ℬ : Finset G}
    (hℬ : EsFamiliaPSingular 3 ℬ) : ℬ.card ≤ 3 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  obtain ⟨Q, hQ⟩ : ∃ Q : Subgroup G, Nat.card Q = 2 ^ 4 :=
    Sylow.exists_subgroup_card_pow_prime 2 (by rw [hG]; norm_num)
  have hidx : Q.index = 3 := by
    have h := Q.card_mul_index
    rw [hQ, hG] at h
    omega
  rw [← hidx]
  refine card_le_index_of_regular Q (fun x hx h3 => ?_) hℬ
  have h1 : orderOf x ∣ 2 ^ 4 := by
    have h := orderOf_dvd_natCard (⟨x, hx⟩ : Q)
    rwa [Subgroup.orderOf_mk, hQ] at h
  have h2 : 3 ∣ 2 ^ 4 := h3.trans h1
  norm_num at h2

/-- Si `x` tiene orden `6`, la familia `{1, x, x ^ 2}` es `3`-singular: los cocientes de dos
elementos distintos son `x`, `x⁻¹` (orden `6`) y `x ^ 2`, `(x ^ 2)⁻¹` (orden `3`). -/
theorem esFamiliaPSingular_of_orderOf_eq_six [DecidableEq G] {x : G} (hx : orderOf x = 6) :
    EsFamiliaPSingular 3 ({1, x, x ^ 2} : Finset G) := by
  have h6 : 3 ∣ orderOf x := by rw [hx]; norm_num
  have h3 : 3 ∣ orderOf (x ^ 2) := by rw [orderOf_pow' x two_ne_zero, hx]; norm_num
  have e1 : 3 ∣ orderOf (1 * x⁻¹) := by rwa [one_mul, orderOf_inv]
  have e2 : 3 ∣ orderOf (1 * (x ^ 2)⁻¹) := by rwa [one_mul, orderOf_inv]
  have e3 : 3 ∣ orderOf (x * 1⁻¹) := by rwa [inv_one, mul_one]
  have e4 : 3 ∣ orderOf (x * (x ^ 2)⁻¹) := by
    have h : x * (x ^ 2)⁻¹ = x⁻¹ := by group
    rwa [h, orderOf_inv]
  have e5 : 3 ∣ orderOf (x ^ 2 * 1⁻¹) := by rwa [inv_one, mul_one]
  have e6 : 3 ∣ orderOf (x ^ 2 * x⁻¹) := by
    have h : x ^ 2 * x⁻¹ = x := by group
    rwa [h]
  intro σ hσ π hπ hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ hπ
  rcases hσ with rfl | rfl | rfl <;> rcases hπ with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | assumption

/-- Si `x` tiene orden `6`, los elementos `1`, `x`, `x ^ 2` son distintos. -/
theorem card_familia_of_orderOf_eq_six [DecidableEq G] {x : G} (hx : orderOf x = 6) :
    ({1, x, x ^ 2} : Finset G).card = 3 := by
  have h1 : x ≠ 1 := by
    rintro rfl
    simp at hx
  have h2 : x ^ 2 ≠ 1 := by
    intro h
    have h' := orderOf_dvd_of_pow_eq_one h
    rw [hx] at h'
    norm_num at h'
  have h3 : x ≠ x ^ 2 := by
    intro h
    apply h1
    have h' : x * 1 = x * x := by rw [mul_one, ← pow_two]; exact h
    exact (mul_left_cancel h').symm
  rw [Finset.card_eq_three]
  exact ⟨1, x, x ^ 2, h1.symm, h2.symm, h3, rfl⟩

/-- Si un doble trasladado `g P h` de un `p`-subgrupo de Sylow `P` contiene a `1` y a `x`,
entonces `x` es un `p`-elemento: `x = (g b h) (g a h)⁻¹ = g (b a⁻¹) g⁻¹` con `a, b ∈ P`. -/
theorem exists_pow_eq_one_of_esDobleTrasladado {p : ℕ} {𝒜 : Finset G}
    (h𝒜 : EsDobleTrasladadoDeSylow p 𝒜) {x : G} (h1 : (1 : G) ∈ 𝒜) (hx : x ∈ 𝒜) :
    ∃ k : ℕ, x ^ p ^ k = 1 := by
  obtain ⟨P, g, h, hP⟩ := h𝒜
  have h1' : (1 : G) ∈ (𝒜 : Set G) := h1
  have hx' : x ∈ (𝒜 : Set G) := hx
  rw [hP] at h1' hx'
  obtain ⟨a, ha, ha'⟩ := h1'
  obtain ⟨b, hb, hb'⟩ := hx'
  have ha'' : g * a * h = 1 := ha'
  have hb'' : g * b * h = x := hb'
  have hconj : x = g * (b * a⁻¹) * g⁻¹ := by
    have h3 : x = (g * b * h) * (g * a * h)⁻¹ := by rw [ha'', hb'']; simp
    rw [h3]
    group
  obtain ⟨k, hk⟩ := P.isPGroup ⟨b * a⁻¹, mul_mem hb (inv_mem ha)⟩
  have hk' : (b * a⁻¹) ^ p ^ k = 1 := by simpa using congrArg Subtype.val hk
  exact ⟨k, by rw [hconj, conj_pow, hk', mul_one, mul_inv_cancel]⟩

/-- Si `x` tiene orden `6`, la familia `{1, x, x ^ 2}` no es un doble trasladado de un
`3`-subgrupo de Sylow: lo impide `exists_pow_eq_one_of_esDobleTrasladado`, porque `6` no divide a
ninguna potencia de `3`. -/
theorem not_esDobleTrasladado_of_orderOf_eq_six [DecidableEq G] {x : G} (hx : orderOf x = 6) :
    ¬ EsDobleTrasladadoDeSylow 3 ({1, x, x ^ 2} : Finset G) := by
  intro h
  obtain ⟨k, hk⟩ := exists_pow_eq_one_of_esDobleTrasladado h (x := x) (by simp) (by simp)
  have h6 : 6 ∣ 3 ^ k := by
    rw [← hx]
    exact orderOf_dvd_of_pow_eq_one hk
  have h2 : 2 ∣ 3 ^ k := Dvd.dvd.trans (by norm_num) h6
  have h3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  norm_num at h3

end Grupo

/-! ### El grupo `GL_2(K)` sobre un cuerpo `K` de característica `3` -/

section GL2

variable (K : Type*) [Field K]

/-- La matriz unitriangular `u = (1 1; 0 1)` como elemento de `GL_2(K)`. -/
def u : GL (Fin 2) K where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- El elemento `c = -u⁻¹` de `GL_2(K)`. En característica `3` es `-u² = (2 1; 0 2)`
(`coe_c`). -/
def c : GL (Fin 2) K := -(u K)⁻¹

variable {K}

/-- Las potencias de `u`: `u ^ k = (1 k; 0 1)`. -/
theorem coe_u_pow (k : ℕ) :
    ((u K ^ k : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![1, (k : K); 0, 1] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih =>
    rw [pow_succ', Units.val_mul, ih]
    simp [u]

/-- `u ≠ 1`: la entrada `(0, 1)` de `u` es `1 ≠ 0`. -/
theorem u_ne_one : u K ≠ 1 := by
  intro h
  have h' : (u K : Matrix (Fin 2) (Fin 2) K) 0 1 = (1 : Matrix (Fin 2) (Fin 2) K) 0 1 := by
    rw [h]; rfl
  simp [u] at h'

/-- `|GL_2(K)| = (3² - 1)(3² - 3) = 48` si `K` es un cuerpo con `3` elementos. -/
theorem card_GL_dos [Finite K] (hK : Nat.card K = 3) : Nat.card (GL (Fin 2) K) = 48 := by
  have : Fintype K := Fintype.ofFinite K
  rw [Matrix.card_GL_field 2, ← Nat.card_eq_fintype_card, hK]
  simp [Fin.prod_univ_two]

variable [CharP K 3]

/-- `u ^ 3 = (1 3; 0 1) = 1` en característica `3`. -/
theorem u_pow_three : u K ^ 3 = 1 := by
  ext : 1
  rw [coe_u_pow, CharP.cast_eq_zero, Units.val_one, Matrix.one_fin_two]

/-- La matriz escalar `-1` no es la identidad, porque `-1 ≠ 1` en característica `3`. -/
theorem neg_one_GL_ne_one : (-1 : GL (Fin 2) K) ≠ 1 := by
  intro h
  have h' : ((-1 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 0 =
      (1 : Matrix (Fin 2) (Fin 2) K) 0 0 := by
    rw [h]; rfl
  have h'' : (-1 : K) = 1 := by simpa using h'
  have : Fact (2 < 3) := ⟨by norm_num⟩
  exact CharP.neg_one_ne_one K 3 h''

/-- `u` tiene orden `3`. -/
theorem orderOf_u : orderOf (u K) = 3 := orderOf_eq_prime u_pow_three u_ne_one

/-- La matriz escalar `-1` tiene orden `2`. -/
theorem orderOf_neg_one_GL : orderOf (-1 : GL (Fin 2) K) = 2 :=
  orderOf_eq_prime neg_one_sq neg_one_GL_ne_one

/-- `c = (-1) * u⁻¹` tiene orden `2 * 3 = 6`: `-1` es central de orden `2` y `u⁻¹` tiene
orden `3`. -/
theorem orderOf_c : orderOf (c K) = 6 := by
  have hcomm : Commute (-1 : GL (Fin 2) K) (u K)⁻¹ := Commute.neg_one_left _
  have h : c K = -1 * (u K)⁻¹ := by rw [c, neg_one_mul]
  rw [h, hcomm.orderOf_mul_eq_mul_orderOf_of_coprime, orderOf_neg_one_GL, orderOf_inv, orderOf_u]
  rw [orderOf_neg_one_GL, orderOf_inv, orderOf_u]
  norm_num

/-- `c ^ 2 = u`, porque `u ^ 3 = 1`. -/
theorem c_sq : c K ^ 2 = u K := by
  rw [c, neg_sq]
  calc (u K)⁻¹ ^ 2 = (u K)⁻¹ ^ 2 * u K ^ 3 := by rw [u_pow_three, mul_one]
    _ = u K := by group

/-- Las entradas de `c`: es la matriz `(2 1; 0 2)` de `contraejemplo.json`. -/
theorem coe_c : (c K : Matrix (Fin 2) (Fin 2) K) = !![2, 1; 0, 2] := by
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h2 : (2 : K) = -1 := by linear_combination h3
  have h : (c K : Matrix (Fin 2) (Fin 2) K) = -!![1, -1; 0, 1] := rfl
  rw [h, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Contraejemplo.** Si `K` es un cuerpo con `3` elementos, la familia `{I, u, c}` de
`GL_2(K)` (la familia `F1` de `contraejemplo.json`) es extremal y no es un doble trasladado de
un `3`-subgrupo de Sylow. -/
theorem contraejemplo [Finite K] (hK : Nat.card K = 3) [DecidableEq (GL (Fin 2) K)] :
    EsExtremal 3 ({1, u K, c K} : Finset (GL (Fin 2) K)) ∧
      ¬ EsDobleTrasladadoDeSylow 3 ({1, u K, c K} : Finset (GL (Fin 2) K)) := by
  have hF : ({1, u K, c K} : Finset (GL (Fin 2) K)) = {1, c K, c K ^ 2} := by
    rw [c_sq, Finset.pair_comm]
  have hc : orderOf (c K) = 6 := orderOf_c
  rw [hF]
  refine ⟨⟨esFamiliaPSingular_of_orderOf_eq_six hc, fun ℬ hℬ => ?_⟩,
    not_esDobleTrasladado_of_orderOf_eq_six hc⟩
  rw [card_familia_of_orderOf_eq_six hc]
  exact card_le_tres_of_card_eq (card_GL_dos hK) hℬ

end GL2

/-! ### Refutación -/

/-- **`Conjetura` es falsa**: en `GL_2(𝔽_3)` (`p = 3`, `a = 1`, `n = 2`) la familia `{I, u, c}`
es extremal pero no es un doble trasladado de un `3`-subgrupo de Sylow. -/
theorem refutacion : ¬ Conjetura := by
  intro hconj
  classical
  have hK : Nat.card (GaloisField 3 1) = 3 := (GaloisField.card 3 1 one_ne_zero).trans (pow_one 3)
  obtain ⟨hext, hno⟩ := contraejemplo (K := GaloisField 3 1) hK
  exact hno ((hconj 3 1 2 le_rfl le_rfl _).mp hext)

end Conjeturas.Arxiv26011261302
