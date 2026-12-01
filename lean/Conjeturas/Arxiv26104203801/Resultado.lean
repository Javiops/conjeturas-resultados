import Conjeturas.Arxiv26104203801.Enunciado

/-!
# Refutación de la positividad de Ehrhart para `c_{tλ,tν}^{tμ}` en tipo `C₃`

Se refuta la tercera componente de `Conjetura` (tipo `C_n`) con `n = 3` (`𝔰𝔭₆`) y los pesos
dominantes (coordenadas `ε`)

* `lam = (3,3,2) = ω₂ + 2ω₃`, `nu = (3,3,3) = 3ω₃`, `mu = (5,3,1) = 2ω₁ + 2ω₂ + ω₃`,

es decir, `c(t) = tensorMult (posRootsC 3) (t • lam) (t • nu) (t • mu)`. (Es el contraejemplo
`λ = ω₂ + 2ω₃`, `ν = 2ω₁ + 2ω₂ + ω₃`, `μ = 3ω₃` con los papeles de `ν` y `μ` intercambiados; en
tipo `C` todas las representaciones son autoduales y ambas multiplicidades coinciden, pero la
prueba no usa este hecho: calcula directamente la suma de Steinberg para esta ordenación.)

Se demuestra, a partir de la definición (fórmula de Steinberg con la función de partición de
Kostant), que para todo `s`

  `c(2s+1) = B₃(s) := #{particiones de (2s, 4s+1, 10s+7) con las raíces ε₀+ε₁, ε₀+ε₂, 2εᵢ}`,

con `B₃(0) = 0` y `B₃(s) ≥ 1` si `s ≥ 1` (de hecho `B₃(s) = s(s+1)/2`, pero esta fórmula cerrada
no se formaliza porque no hace falta).
Si `c(t) = f_{t mod p}(t)` con coeficientes no negativos, el constituyente `f_{1 mod p}` se
anula en `1`, luego es nulo, y `c(2p+1) = f_{1 mod p}(2p+1) = 0`, contradicción.

Estructura de la prueba de `c(2s+1) = B₃(s)`:

1. `posRootsC 3` es la imagen de una tabla `R` de 9 vectores enteros, `ρ = (3,2,1)`, y
   `kostant (posRootsC 3) x = K ∅ x`, donde `K Z x` cuenta las soluciones `n : Fin 9 → ℕ` de
   `∑ nᵢ Rᵢ = x` con `nᵢ = 0` para `i ∈ Z`.
2. `weylGroup (posRootsC 3)` es exactamente la imagen de las 48 permutaciones con signo
   (`toMat`), con `det = sgn`; así `tensorMult` es una suma finita de `48 × 48` términos.
3. Se reindexa por clases laterales de los estabilizadores `⟨s_{α₁}⟩` de `lam` y `S₃` de `nu`
   (`gL`, `gM`, biyecciones comprobadas por `decide +kernel`). La recursión elemental
   `K Z x = K (Z ∪ {i}) x + K Z (x - Rᵢ)` (`K_split`) da la fórmula del denominador de Weyl de
   la Levi `A₂` (`K_S3`), y cada uno de los 192 bloques se reduce a
   `± (K Zⱼ x - K Zⱼ (x - α))` con funciones de partición de 6 raíces.
4. Un certificado lineal (`bad_out`, `decide +kernel`) muestra que 186 bloques son nulos para
   todo `t ≥ 1`; los 6 restantes se evalúan con `K_DM`/`K_split` y se reducen a funciones de
   partición de 5 raíces, relacionadas por biyecciones explícitas (`C1`, `C3`) o anuladas por un
   funcional lineal (`C2`, bloques `(2,0)` y `(6,0)`).

Toda la verificación es comprobada por el kernel (`decide +kernel`, `simp`, `omega`, `ring`,
`linarith`); no se usa `native_decide`.
-/

namespace Conjeturas.Arxiv26104203801

open Matrix

namespace Refut

/-! ## Funciones de partición de Kostant de `C₃` en coordenadas enteras -/

/-- Raíces positivas de `C₃` en coordenadas enteras: `ε₀-ε₁, ε₀-ε₂, ε₁-ε₂, ε₀+ε₁, ε₀+ε₂, ε₁+ε₂,
2ε₀, 2ε₁, 2ε₂`. -/
def R : Fin 9 → Fin 3 → ℤ :=
  ![![1, -1, 0], ![1, 0, -1], ![0, 1, -1], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![2, 0, 0],
    ![0, 2, 0], ![0, 0, 2]]

/-- Particiones de `x` con las raíces fuera de `Z`. -/
def sols (Z : Finset (Fin 9)) (x : Fin 3 → ℤ) : Set (Fin 9 → ℕ) :=
  {n | (∀ i ∈ Z, n i = 0) ∧ ∀ c, ∑ i, (n i : ℤ) * R i c = x c}

/-- Función de partición de Kostant restringida a las raíces fuera de `Z`. -/
noncomputable def K (Z : Finset (Fin 9)) (x : Fin 3 → ℤ) : ℕ := (sols Z x).ncard

theorem sumR0 (n : Fin 9 → ℕ) :
    ∑ i, (n i : ℤ) * R i 0 = n 0 + n 1 + n 3 + n 4 + 2 * n 6 := by
  simp [Fin.sum_univ_succ, R]; ring

theorem sumR1 (n : Fin 9 → ℕ) :
    ∑ i, (n i : ℤ) * R i 1 = -n 0 + n 2 + n 3 + n 5 + 2 * n 7 := by
  simp [Fin.sum_univ_succ, R]; ring

theorem sumR2 (n : Fin 9 → ℕ) :
    ∑ i, (n i : ℤ) * R i 2 = -n 1 - n 2 + n 4 + n 5 + 2 * n 8 := by
  simp [Fin.sum_univ_succ, R]; ring

theorem mem_sols {Z : Finset (Fin 9)} {x : Fin 3 → ℤ} {n : Fin 9 → ℕ} :
    n ∈ sols Z x ↔ (∀ i ∈ Z, n i = 0) ∧
      (n 0 + n 1 + n 3 + n 4 + 2 * n 6 : ℤ) = x 0 ∧
      (-n 0 + n 2 + n 3 + n 5 + 2 * n 7 : ℤ) = x 1 ∧
      (-n 1 - n 2 + n 4 + n 5 + 2 * n 8 : ℤ) = x 2 := by
  simp only [sols, Set.mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    ← sumR0, ← sumR1, ← sumR2]
  rfl

theorem sols_finite (Z : Finset (Fin 9)) (x : Fin 3 → ℤ) : (sols Z x).Finite := by
  apply Set.Finite.subset
    (Set.Finite.pi (t := fun _ : Fin 9 => Set.Iic (3 * x 0 + 2 * x 1 + x 2).toNat)
      (fun _ => Set.finite_Iic _))
  intro n hn
  rw [mem_sols] at hn
  obtain ⟨-, h0, h1, h2⟩ := hn
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_const]
  intro i
  fin_cases i <;> simp <;> omega

/-- Recursión elemental: las particiones con `n i = 0` y las demás (restando `α_i`). -/
theorem K_split (Z : Finset (Fin 9)) (i : Fin 9) (hi : i ∉ Z) (x : Fin 3 → ℤ) :
    (K Z x : ℤ) = K (insert i Z) x + K Z (x - R i) := by
  have hset : sols Z x =
      sols (insert i Z) x ∪ (fun m => m + Pi.single i 1) '' sols Z (x - R i) := by
    ext n
    simp only [sols, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨hZ, hx⟩
      by_cases hn : n i = 0
      · left
        refine ⟨?_, hx⟩
        rintro j (rfl | hj)
        · exact hn
        · exact hZ j hj
      · right
        refine ⟨n - Pi.single i 1, ⟨?_, ?_⟩, ?_⟩
        · intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simp [hZ j hj]
        · intro c
          have key : ∀ j, (((n - Pi.single i 1 : Fin 9 → ℕ) j : ℕ) : ℤ) * R j c =
              (n j : ℤ) * R j c - (Pi.single i (R i c) : Fin 9 → ℤ) j := by
            intro j
            by_cases hj : j = i
            · subst hj
              have : 1 ≤ n j := Nat.one_le_iff_ne_zero.mpr hn
              simp only [Pi.sub_apply, Pi.single_eq_same]
              push_cast [Nat.cast_sub this]
              ring
            · simp [hj]
          rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_sub_distrib, hx c]
          simp
        · funext j
          by_cases hj : j = i
          · subst hj; simp; omega
          · simp [hj]
    · rintro (⟨hZ, hx⟩ | ⟨m, ⟨hZ, hx⟩, rfl⟩)
      · exact ⟨fun j hj => hZ j (Or.inr hj), hx⟩
      · refine ⟨?_, ?_⟩
        · intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simp [hZ j hj, hji]
        · intro c
          simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib, hx c,
            Pi.sub_apply]
          simp [Pi.single_apply]
  have hdisj :
      Disjoint (sols (insert i Z) x) ((fun m => m + Pi.single i 1) '' sols Z (x - R i)) := by
    rw [Set.disjoint_left]
    rintro n ⟨hZ, -⟩ ⟨m, -, rfl⟩
    have := hZ i (Finset.mem_insert_self i Z)
    simp at this
  have hinj : Function.Injective (fun m : Fin 9 → ℕ => m + Pi.single i 1) := by
    intro a b h
    simpa using h
  unfold K
  rw [hset, Set.ncard_union_eq hdisj (sols_finite _ _) ((sols_finite _ _).image _),
    Set.ncard_image_of_injective _ hinj]
  push_cast
  ring

/-- Criterio de anulación: un funcional lineal no negativo en las raíces disponibles y negativo
en `x`. -/
theorem K_eq_zero (Z : Finset (Fin 9)) (x : Fin 3 → ℤ) (f : Fin 3 → ℤ)
    (hf : ∀ i, i ∉ Z → 0 ≤ ∑ c, f c * R i c) (hx : ∑ c, f c * x c < 0) : K Z x = 0 := by
  have : sols Z x = ∅ := by
    ext n
    simp only [sols, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hZ hn
    have h1 : ∑ c, f c * x c = ∑ i, (n i : ℤ) * ∑ c, f c * R i c := by
      simp only [← hn, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
    have h2 : 0 ≤ ∑ i, (n i : ℤ) * ∑ c, f c * R i c := by
      apply Finset.sum_nonneg
      intro i _
      by_cases hi : i ∈ Z
      · simp [hZ i hi]
      · exact mul_nonneg (by positivity) (hf i hi)
    linarith
  unfold K
  rw [this, Set.ncard_empty]

/-! ## Reducciones de tipo denominador de Weyl -/

/-- Signo de la permutación `c` de `S₃` (en la numeración de `perm`). -/
def psign : Fin 6 → ℤ := ![1, -1, -1, 1, 1, -1]
/-- `P_c ρ - ρ = -(k1 c • α₁ + k2 c • α₂)` para la permutación `c`. -/
def k1 : Fin 6 → ℤ := ![0, 0, 1, 1, 2, 2]
def k2 : Fin 6 → ℤ := ![0, 1, 0, 2, 1, 2]

/-- Denominador de Weyl de una Levi `A₂` con raíces positivas `α_p, α_q, α_r = α_p + α_q`:
`∑_{w ∈ S₃} det(w) K_Z(x + w ρ - ρ) = K_{Z ∪ {p,q,r}}(x)`. -/
theorem K_S3 (Z : Finset (Fin 9)) (p q r : Fin 9) (hp : p ∉ Z) (hq : q ∉ insert p Z)
    (hr : r ∉ insert q (insert p Z)) (hR : R r = R p + R q) (x : Fin 3 → ℤ) :
    ∑ c : Fin 6, psign c * (K Z (x - (k1 c • R p + k2 c • R q)) : ℤ) =
      K (insert r (insert q (insert p Z))) x := by
  have e1 := K_split (insert q (insert p Z)) r hr x
  have e2 := K_split (insert p Z) q hq x
  have e3 := K_split (insert p Z) q hq (x - R r)
  have e4 := K_split Z p hp x
  have e5 := K_split Z p hp (x - R q)
  have e6 := K_split Z p hp (x - R r)
  have e7 := K_split Z p hp (x - R r - R q)
  have v1 : x - R q - R p = x - R r := by rw [hR]; abel
  rw [v1] at e5
  have w0 : x - ((0:ℤ) • R p + (0:ℤ) • R q) = x := by simp
  have w1 : x - ((0:ℤ) • R p + (1:ℤ) • R q) = x - R q := by simp
  have w2 : x - ((1:ℤ) • R p + (0:ℤ) • R q) = x - R p := by simp
  have w3 : x - ((1:ℤ) • R p + (2:ℤ) • R q) = x - R r - R q := by
    rw [hR]; funext c; simp; ring
  have w4 : x - ((2:ℤ) • R p + (1:ℤ) • R q) = x - R r - R p := by
    rw [hR]; funext c; simp; ring
  have w5 : x - ((2:ℤ) • R p + (2:ℤ) • R q) = x - R r - R q - R p := by
    rw [hR]; funext c; simp; ring
  rw [Fin.sum_univ_six]
  simp only [show psign 0 = 1 from rfl, show psign 1 = -1 from rfl, show psign 2 = -1 from rfl,
    show psign 3 = 1 from rfl, show psign 4 = 1 from rfl, show psign 5 = -1 from rfl,
    show k1 0 = 0 from rfl, show k1 1 = 0 from rfl, show k1 2 = 1 from rfl,
    show k1 3 = 1 from rfl, show k1 4 = 2 from rfl, show k1 5 = 2 from rfl,
    show k2 0 = 0 from rfl, show k2 1 = 1 from rfl, show k2 2 = 0 from rfl,
    show k2 3 = 2 from rfl, show k2 4 = 1 from rfl, show k2 5 = 2 from rfl]
  rw [w0, w1, w2, w3, w4, w5]
  linarith

/-- Paso de Dahmen–Micchelli: si `α_q = α_m + α_r`, la diferencia en la dirección `α_m` es
una diferencia de dos funciones de partición con una raíz menos. -/
theorem K_DM (Z : Finset (Fin 9)) (m q r : Fin 9) (hq : q ∉ Z) (hr : r ∉ Z)
    (hR : R q = R m + R r) (x : Fin 3 → ℤ) :
    (K Z x : ℤ) - K Z (x - R m) = K (insert q Z) x - K (insert r Z) (x - R m) := by
  have e1 := K_split Z q hq x
  have e2 := K_split Z r hr (x - R m)
  have v : x - R m - R r = x - R q := by rw [hR]; abel
  rw [v] at e2
  linarith

/-! ## Las raíces de `posRootsC 3` -/

/-- Las raíces como vectores racionales. -/
def rootQ (i : Fin 9) : Fin 3 → ℚ := fun c => (R i c : ℚ)

/-- Paso de vectores enteros a racionales. -/
def toQ (v : Fin 3 → ℤ) : Fin 3 → ℚ := fun c => (v c : ℚ)

theorem R_injective : Function.Injective R := by decide

theorem rootQ_injective : Function.Injective rootQ := by
  intro i j h
  apply R_injective
  funext c
  have := congrFun h c
  simpa [rootQ] using this

theorem pairsLt_three : pairsLt 3 = {(0, 1), (0, 2), (1, 2)} := by decide

theorem rootQ_eq : rootQ = ![eps 0 - eps 1, eps 0 - eps 2, eps 1 - eps 2, eps 0 + eps 1,
    eps 0 + eps 2, eps 1 + eps 2, (2 : ℚ) • eps 0, (2 : ℚ) • eps 1, (2 : ℚ) • eps 2] := by
  funext k c
  fin_cases k <;> fin_cases c <;> simp [rootQ, R, eps]

theorem posRootsC_three : posRootsC 3 = Finset.univ.image rootQ := by
  ext α
  simp only [posRootsC, posRootsD, pairsLt_three, Finset.mem_union, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and, exists_eq_or_imp,
    exists_eq_left, Fin.exists_fin_succ, rootQ_eq]
  simp
  tauto

theorem kostant_eq_K (x : Fin 3 → ℤ) : kostant (posRootsC 3) (toQ x) = K ∅ x := by
  rw [posRootsC_three]
  have hmem : ∀ i, rootQ i ∈ Finset.univ.image rootQ :=
    fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let e : Fin 9 ≃ (Finset.univ.image rootQ) := Equiv.ofBijective (fun i => ⟨rootQ i, hmem i⟩)
    ⟨fun i j h => rootQ_injective (congrArg Subtype.val h), fun ⟨α, hα⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hα
      exact ⟨i, rfl⟩⟩
  unfold kostant K
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.arrowCongr e.symm (Equiv.refl ℕ)) ?_
  intro k
  have hsum : ∑ α : (Finset.univ.image rootQ), k α • (α : Fin 3 → ℚ) =
      ∑ i, k (e i) • rootQ i := by
    rw [← e.sum_comp]
    rfl
  rw [hsum]
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id, Equiv.symm_symm,
    sols, Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and]
  constructor
  · intro h c
    have := congrFun h c
    simp only [Finset.sum_apply, Pi.smul_apply, toQ, rootQ] at this
    simp only [nsmul_eq_mul] at this
    exact_mod_cast this
  · intro h
    funext c
    simp only [Finset.sum_apply, Pi.smul_apply, toQ, rootQ]
    simp only [nsmul_eq_mul]
    exact_mod_cast h c

theorem rho_C3 : rho (posRootsC 3) = toQ ![3, 2, 1] := by
  rw [rho, posRootsC_three, Finset.sum_image (fun i _ j _ h => rootQ_injective h)]
  funext c
  fin_cases c <;> simp [Fin.sum_univ_succ, rootQ, R, toQ] <;> norm_num

/-! ## El grupo de Weyl de `C₃`: las 48 permutaciones con signo -/

/-- Las seis permutaciones de `Fin 3` (la fila `i` de la matriz tiene su entrada en `perm a i`). -/
def perm : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

/-- Los ocho vectores de signos. -/
def sb : Fin 8 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![-1, 1, 1], ![1, -1, 1], ![-1, -1, 1], ![1, 1, -1], ![-1, 1, -1], ![1, -1, -1],
    ![-1, -1, -1]]

/-- Índice de una permutación de `Fin 3`. -/
def permIdx (f : Fin 3 → Fin 3) : Fin 6 :=
  if f 0 = 0 then (if f 1 = 1 then 0 else 1)
  else if f 0 = 1 then (if f 1 = 0 then 2 else 3)
  else (if f 1 = 0 then 4 else 5)

/-- Índice de un vector de signos. -/
def signIdx (f : Fin 3 → ℤ) : Fin 8 :=
  ⟨(if f 0 = 1 then 0 else 1) + (if f 1 = 1 then 0 else 2) + (if f 2 = 1 then 0 else 4), by
    split_ifs <;> omega⟩

/-- Permutación con signo `(a, b)`: `x ↦ (sb b i * x (perm a i))_i`. -/
abbrev SP := Fin 6 × Fin 8

/-- Composición: `toMat (comp g h) = toMat g * toMat h`. -/
def comp (g h : SP) : SP :=
  (permIdx fun i => perm h.1 (perm g.1 i), signIdx fun i => sb g.2 i * sb h.2 (perm g.1 i))

/-- Acción sobre vectores enteros. -/
def act (g : SP) (x : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => sb g.2 i * x (perm g.1 i)

/-- Determinante. -/
def sgn (g : SP) : ℤ := psign g.1 * (sb g.2 0 * sb g.2 1 * sb g.2 2)

/-- La matriz racional. -/
def toMat (g : SP) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j => if perm g.1 i = j then (sb g.2 i : ℚ) else 0

/-- Las reflexiones de las nueve raíces positivas. -/
def gen : Fin 9 → SP := ![(2, 0), (5, 0), (1, 0), (2, 3), (5, 5), (1, 6), (0, 1), (0, 2), (0, 4)]

theorem comp_perm : ∀ a a' : Fin 6, ∀ i : Fin 3,
    perm (permIdx fun j => perm a' (perm a j)) i = perm a' (perm a i) := by decide

theorem comp_sb : ∀ b b' : Fin 8, ∀ a : Fin 6, ∀ i : Fin 3,
    sb (signIdx fun j => sb b j * sb b' (perm a j)) i = sb b i * sb b' (perm a i) := by decide

theorem toMat_mul (g h : SP) : toMat g * toMat h = toMat (comp g h) := by
  ext i k
  simp only [toMat, Matrix.mul_apply, Matrix.of_apply, comp]
  rw [Finset.sum_eq_single (perm g.1 i)]
  · simp only [comp_perm, comp_sb]
    split_ifs <;> push_cast <;> ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem toMat_one : toMat (0, 0) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, perm, sb]

theorem toMat_mulVec (g : SP) (x : Fin 3 → ℤ) : toMat g *ᵥ toQ x = toQ (act g x) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, toMat, Matrix.of_apply, toQ, act, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  ring

theorem act_test_injective : ∀ g h : SP, act g ![1, 2, 4] = act h ![1, 2, 4] → g = h := by
  decide

theorem toMat_injective : Function.Injective toMat := by
  intro g h hgh
  apply act_test_injective
  have := congrArg (· *ᵥ toQ ![1, 2, 4]) hgh
  simp only [toMat_mulVec] at this
  funext i
  have := congrFun this i
  simpa [toQ] using this

theorem toMat_gen (k : Fin 9) : toMat (gen k) = reflection (rootQ k) := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [toMat, gen, perm, sb, reflection, rootQ, R, vecMulVec, dotProduct,
      Fin.sum_univ_three] <;> norm_num

/-- Palabras en los generadores. -/
def permWord : Fin 6 → List (Fin 9) := ![[], [2], [0], [2, 0], [0, 2], [1]]
def signWord (b : Fin 8) : List (Fin 9) :=
  (if sb b 0 = 1 then [] else [6]) ++ (if sb b 1 = 1 then [] else [7]) ++
    (if sb b 2 = 1 then [] else [8])
def word (g : SP) : List (Fin 9) := signWord g.2 ++ permWord g.1

theorem word_spec : ∀ g : SP, (word g).foldr (fun k acc => comp (gen k) acc) (0, 0) = g := by
  decide +kernel

theorem sgn_comp : ∀ g h : SP, sgn (comp g h) = sgn g * sgn h := by decide +kernel

theorem sgn_gen : ∀ k : Fin 9, sgn (gen k) = -1 := by decide

theorem det_toMat_gen (k : Fin 9) : (toMat (gen k)).det = -1 := by
  fin_cases k <;> simp [Matrix.det_fin_three, toMat, gen, perm, sb]

theorem det_toMat (g : SP) : (toMat g).det = (sgn g : ℚ) := by
  rw [← word_spec g]
  generalize word g = l
  induction l with
  | nil => simp [toMat_one, sgn, psign, sb]
  | cons k l ih =>
    simp only [List.foldr_cons]
    rw [← toMat_mul, Matrix.det_mul, ih, det_toMat_gen, sgn_comp, sgn_gen]
    push_cast
    ring

/-- El submonoide imagen de `toMat`. -/
def Wsub : Submonoid (Matrix (Fin 3) (Fin 3) ℚ) where
  carrier := Set.range toMat
  mul_mem' := by
    rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨comp g h, (toMat_mul g h).symm⟩
  one_mem' := ⟨(0, 0), toMat_one⟩

theorem weylGroup_eq :
    (weylGroup (posRootsC 3) : Set (Matrix (Fin 3) (Fin 3) ℚ)) = Set.range toMat := by
  apply Set.Subset.antisymm
  · have : weylGroup (posRootsC 3) ≤ Wsub := by
      rw [weylGroup, Submonoid.closure_le]
      rintro _ ⟨α, hα, rfl⟩
      rw [Finset.mem_coe, posRootsC_three] at hα
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hα
      exact ⟨gen k, toMat_gen k⟩
    exact this
  · rintro _ ⟨g, rfl⟩
    rw [← word_spec g]
    generalize word g = l
    induction l with
    | nil => rw [List.foldr_nil, toMat_one]; exact (weylGroup _).one_mem
    | cons k l ih =>
      rw [List.foldr_cons, ← toMat_mul]
      refine (weylGroup _).mul_mem (Submonoid.subset_closure ⟨rootQ k, ?_, (toMat_gen k).symm⟩) ih
      rw [Finset.mem_coe, posRootsC_three]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)

theorem finsum_weyl (F : Matrix (Fin 3) (Fin 3) ℚ → ℚ) :
    ∑ᶠ w ∈ weylGroup (posRootsC 3), F w = ∑ g : SP, F (toMat g) := by
  have h : ∑ᶠ w ∈ weylGroup (posRootsC 3), F w =
      ∑ᶠ w ∈ (weylGroup (posRootsC 3) : Set (Matrix (Fin 3) (Fin 3) ℚ)), F w := rfl
  rw [h, weylGroup_eq, finsum_mem_range toMat_injective, finsum_eq_sum_of_fintype]

/-! ## Los pesos y la suma de Steinberg como suma entera -/

/-- `lam = ω₂ + 2ω₃`, `nu = 3ω₃` y `mu = 2ω₁ + 2ω₂ + ω₃` (coordenadas `ε`), y `ρ`. -/
def lamZ : Fin 3 → ℤ := ![3, 3, 2]
def nuZ : Fin 3 → ℤ := ![3, 3, 3]
def muZ : Fin 3 → ℤ := ![5, 3, 1]
def rhoZ : Fin 3 → ℤ := ![3, 2, 1]

theorem span_top (v : Fin 3 → ℚ) : v ∈ Submodule.span ℚ (posRootsC 3 : Set (Fin 3 → ℚ)) := by
  have hmem : ∀ i, rootQ i ∈ (posRootsC 3 : Set (Fin 3 → ℚ)) := fun i => by
    rw [Finset.mem_coe, posRootsC_three]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hv : v = (v 0 / 2) • rootQ 6 + (v 1 / 2) • rootQ 7 + (v 2 / 2) • rootQ 8 := by
    funext c; fin_cases c <;> simp [rootQ, R]
  rw [hv]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hmem _))

theorem dominant (v : Fin 3 → ℤ)
    (h : ∀ i : Fin 9, ∃ k : ℕ, corootPairing (toQ v) (rootQ i) = k) :
    IsDominantWeight (posRootsC 3) (toQ v) := by
  refine ⟨span_top _, fun α hα => ?_⟩
  rw [posRootsC_three] at hα
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hα
  exact h i

theorem dom_lam : IsDominantWeight (posRootsC 3) (toQ lamZ) := by
  refine dominant _ fun i => ?_
  fin_cases i
  · exact ⟨0, by norm_num [corootPairing, toQ, rootQ, R, lamZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨1, by norm_num [corootPairing, toQ, rootQ, R, lamZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨1, by norm_num [corootPairing, toQ, rootQ, R, lamZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨6, by norm_num [corootPairing, toQ, rootQ, R, lamZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨5, by norm_num [corootPairing, toQ, rootQ, R, lamZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨5, by norm_num [corootPairing, toQ, rootQ, R, lamZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨3, by norm_num [corootPairing, toQ, rootQ, R, lamZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨3, by norm_num [corootPairing, toQ, rootQ, R, lamZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨2, by norm_num [corootPairing, toQ, rootQ, R, lamZ, dotProduct, Fin.sum_univ_three]⟩

theorem dom_nu : IsDominantWeight (posRootsC 3) (toQ nuZ) := by
  refine dominant _ fun i => ?_
  fin_cases i
  · exact ⟨0, by norm_num [corootPairing, toQ, rootQ, R, nuZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨0, by norm_num [corootPairing, toQ, rootQ, R, nuZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨0, by norm_num [corootPairing, toQ, rootQ, R, nuZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨6, by norm_num [corootPairing, toQ, rootQ, R, nuZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨6, by norm_num [corootPairing, toQ, rootQ, R, nuZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨6, by norm_num [corootPairing, toQ, rootQ, R, nuZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨3, by norm_num [corootPairing, toQ, rootQ, R, nuZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨3, by norm_num [corootPairing, toQ, rootQ, R, nuZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨3, by norm_num [corootPairing, toQ, rootQ, R, nuZ, dotProduct, Fin.sum_univ_three]⟩

theorem dom_mu : IsDominantWeight (posRootsC 3) (toQ muZ) := by
  refine dominant _ fun i => ?_
  fin_cases i
  · exact ⟨2, by norm_num [corootPairing, toQ, rootQ, R, muZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨4, by norm_num [corootPairing, toQ, rootQ, R, muZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨2, by norm_num [corootPairing, toQ, rootQ, R, muZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨8, by norm_num [corootPairing, toQ, rootQ, R, muZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨6, by norm_num [corootPairing, toQ, rootQ, R, muZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨4, by norm_num [corootPairing, toQ, rootQ, R, muZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨5, by norm_num [corootPairing, toQ, rootQ, R, muZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨3, by norm_num [corootPairing, toQ, rootQ, R, muZ, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨1, by norm_num [corootPairing, toQ, rootQ, R, muZ, dotProduct, Fin.sum_univ_three]⟩

/-- El argumento entero de la función de partición en la fórmula de Steinberg. -/
def Y (g h : SP) (t : ℕ) : Fin 3 → ℤ :=
  act g (t • lamZ + rhoZ) + act h (t • nuZ + rhoZ) - (t • muZ + 2 • rhoZ)

/-- La suma de Steinberg en enteros. -/
noncomputable def cZ (t : ℕ) : ℤ := ∑ g : SP, ∑ h : SP, sgn g * sgn h * (K ∅ (Y g h t) : ℤ)

theorem toQ_add (v w : Fin 3 → ℤ) : toQ (v + w) = toQ v + toQ w := by
  funext c; simp [toQ]
theorem toQ_sub (v w : Fin 3 → ℤ) : toQ (v - w) = toQ v - toQ w := by
  funext c; simp [toQ]
theorem toQ_nsmul (t : ℕ) (v : Fin 3 → ℤ) : toQ (t • v) = t • toQ v := by
  funext c; simp [toQ]
theorem toQ_two (v : Fin 3 → ℤ) : toQ (2 • v) = (2 : ℚ) • toQ v := by
  funext c; simp [toQ]

theorem tensorMult_eq (t : ℕ) :
    tensorMult (posRootsC 3) (t • toQ lamZ) (t • toQ nuZ) (t • toQ muZ) = (cZ t : ℚ) := by
  unfold tensorMult cZ
  rw [finsum_weyl]
  push_cast
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [finsum_weyl]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [rho_C3, show toQ ![3, 2, 1] = toQ rhoZ from rfl, det_toMat, det_toMat]
  have hv : toMat g *ᵥ (t • toQ lamZ + toQ rhoZ) + toMat h *ᵥ (t • toQ nuZ + toQ rhoZ) -
      (t • toQ muZ + (2 : ℚ) • toQ rhoZ) = toQ (Y g h t) := by
    rw [← toQ_nsmul, ← toQ_add, ← toQ_nsmul, ← toQ_add, toMat_mulVec, toMat_mulVec,
      ← toQ_nsmul, ← toQ_two, ← toQ_add, ← toQ_add, ← toQ_sub]
    rfl
  rw [hv, kostant_eq_K]

/-! ## Reindexación por clases laterales de los estabilizadores de `lam` y de `nu` -/

/-- Representantes minimales de `W / ⟨s_{α₁}⟩` (estabilizador de `lam`). -/
def uL : Fin 24 → SP :=
  ![(0, 0), (0, 2), (0, 4), (0, 6), (1, 0), (1, 2), (1, 4), (1, 6), (2, 1), (2, 3), (2, 5), (2, 7),
    (3, 1), (3, 3), (3, 5), (3, 7), (4, 0), (4, 1), (4, 4), (4, 5), (5, 2), (5, 3), (5, 6), (5, 7)]
/-- `uL i (α₁) = α_{mL i}`. -/
def mL : Fin 24 → Fin 9 :=
  ![0, 3, 0, 3, 1, 1, 4, 4, 3, 0, 3, 0, 4, 4, 1, 1, 2, 2, 5, 5, 5, 5, 2, 2]
/-- Representantes minimales de `W / S₃` (estabilizador de `nu`). -/
def uM : Fin 8 → SP := ![(0, 0), (0, 4), (1, 2), (1, 6), (4, 1), (4, 5), (5, 3), (5, 7)]
/-- `uM j (α₁) = α_{pM j}`, `uM j (α₂) = α_{qM j}`, `uM j (α₁ + α₂) = α_{rM j}`. -/
def pM : Fin 8 → Fin 9 := ![0, 0, 1, 4, 2, 5, 5, 2]
def qM : Fin 8 → Fin 9 := ![2, 5, 5, 2, 4, 1, 0, 0]
def rM : Fin 8 → Fin 9 := ![1, 4, 3, 3, 3, 3, 4, 1]

def gL (x : Fin 24 × Fin 2) : SP := comp (uL x.1) (if x.2 = 0 then (0, 0) else gen 0)
def gM (y : Fin 8 × Fin 6) : SP := comp (uM y.1) (y.2, 0)

theorem gL_bij : Function.Bijective gL := by decide +kernel
theorem gM_bij : Function.Bijective gM := by decide +kernel
theorem gL_lam : ∀ x, act (gL x) lamZ = act (uL x.1) lamZ := by decide +kernel
theorem gL_rho :
    ∀ x, act (gL x) rhoZ = act (uL x.1) rhoZ - (if x.2 = 0 then 0 else R (mL x.1)) := by
  decide +kernel
theorem gL_sgn : ∀ x, sgn (gL x) = sgn (uL x.1) * (if x.2 = 0 then 1 else -1) := by
  decide +kernel
theorem gM_nu : ∀ y, act (gM y) nuZ = act (uM y.1) nuZ := by decide +kernel
theorem gM_rho : ∀ y, act (gM y) rhoZ =
    act (uM y.1) rhoZ - (k1 y.2 • R (pM y.1) + k2 y.2 • R (qM y.1)) := by decide +kernel
theorem gM_sgn : ∀ y, sgn (gM y) = sgn (uM y.1) * psign y.2 := by decide +kernel
theorem pqr :
    ∀ j, R (rM j) = R (pM j) + R (qM j) ∧ qM j ≠ pM j ∧ rM j ≠ qM j ∧ rM j ≠ pM j := by
  decide +kernel

theorem act_add (g : SP) (v w : Fin 3 → ℤ) : act g (v + w) = act g v + act g w := by
  funext i; simp [act]; ring
theorem act_nsmul (g : SP) (t : ℕ) (v : Fin 3 → ℤ) : act g (t • v) = t • act g v := by
  funext i; simp [act]; ring

def Aij (i : Fin 24) (j : Fin 8) : Fin 3 → ℤ := act (uL i) lamZ + act (uM j) nuZ - muZ
def Bij (i : Fin 24) (j : Fin 8) : Fin 3 → ℤ := act (uL i) rhoZ + act (uM j) rhoZ - 2 • rhoZ
def Zs (j : Fin 8) : Finset (Fin 9) := insert (rM j) (insert (qM j) (insert (pM j) ∅))

/-- Contribución del par de clases `(uL i, uM j)`. -/
noncomputable def blk (i : Fin 24) (j : Fin 8) (t : ℕ) : ℤ :=
  sgn (uL i) * sgn (uM j) *
    ((K (Zs j) (t • Aij i j + Bij i j) : ℤ) - K (Zs j) (t • Aij i j + Bij i j - R (mL i)))

theorem Y_eq (x : Fin 24 × Fin 2) (y : Fin 8 × Fin 6) (t : ℕ) :
    Y (gL x) (gM y) t = (t • Aij x.1 y.1 + Bij x.1 y.1 - (if x.2 = 0 then 0 else R (mL x.1))) -
      (k1 y.2 • R (pM y.1) + k2 y.2 • R (qM y.1)) := by
  unfold Y Aij Bij
  rw [act_add, act_nsmul, act_add, act_nsmul, gL_lam, gL_rho, gM_nu, gM_rho]
  funext c
  split_ifs <;> simp <;> ring

theorem inner_S3 (a : ℤ) (j : Fin 8) (z : Fin 3 → ℤ) :
    ∑ c : Fin 6, a * (sgn (uM j) * psign c) *
        (K ∅ (z - (k1 c • R (pM j) + k2 c • R (qM j))) : ℤ) =
      a * sgn (uM j) * K (Zs j) z := by
  obtain ⟨hR, hqp, hrq, hrp⟩ := pqr j
  rw [Zs, ← K_S3 ∅ (pM j) (qM j) (rM j) (by simp) (by simp [hqp])
    (by simp [hrq, hrp]) hR z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem cZ_eq (t : ℕ) : cZ t = ∑ i : Fin 24, ∑ j : Fin 8, blk i j t := by
  have step1 : cZ t = ∑ x : Fin 24 × Fin 2, ∑ y : Fin 8 × Fin 6,
      sgn (gL x) * sgn (gM y) * (K ∅ (Y (gL x) (gM y) t) : ℤ) := by
    unfold cZ
    rw [← gL_bij.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← gM_bij.sum_comp]
  rw [step1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Fin.sum_univ_two]
  simp only [Y_eq, gL_sgn, gM_sgn, inner_S3]
  simp only [show ((1 : Fin 2) = 0) = False from by decide, ite_true, ite_false, sub_zero, blk]
  ring

/-! ## Solo seis pares de clases contribuyen -/

def fdot (f x : Fin 3 → ℤ) : ℤ := f 0 * x 0 + f 1 * x 1 + f 2 * x 2

/-- Funcionales `x₀`, `x₀ + x₁`, `x₀ + x₁ + x₂`, no negativos sobre las raíces positivas. -/
def fs : List (Fin 3 → ℤ) := [![1, 0, 0], ![1, 1, 0], ![1, 1, 1]]

/-- Certificado de anulación de un par de clases para todo `t ≥ 1`. -/
def bad (a b : Fin 3 → ℤ) : Bool :=
  fs.any fun f => decide (fdot f a ≤ 0) && decide (fdot f a + fdot f b < 0)

def Good6 : Finset (Fin 24 × Fin 8) := {(0, 0), (0, 1), (2, 0), (4, 0), (4, 1), (6, 0)}

theorem bad_out : ∀ p : Fin 24 × Fin 8, p ∉ Good6 → bad (Aij p.1 p.2) (Bij p.1 p.2) = true := by
  decide +kernel

theorem fs_nonneg : ∀ f ∈ fs, ∀ k : Fin 9, 0 ≤ fdot f (R k) := by decide

theorem sum_eq_fdot (f x : Fin 3 → ℤ) : ∑ c, f c * x c = fdot f x := by
  simp [fdot, Fin.sum_univ_three]

theorem blk_bad (i : Fin 24) (j : Fin 8) (t : ℕ) (ht : 1 ≤ t)
    (h : bad (Aij i j) (Bij i j) = true) : blk i j t = 0 := by
  unfold bad at h
  obtain ⟨f, hf, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, hab⟩ := h
  have hR : ∀ k, k ∉ Zs j → 0 ≤ ∑ c, f c * R k c := fun k _ => by
    rw [sum_eq_fdot]; exact fs_nonneg f hf k
  have lin1 : fdot f (t • Aij i j + Bij i j) = t * fdot f (Aij i j) + fdot f (Bij i j) := by
    simp [fdot]; ring
  have lin2 : fdot f (t • Aij i j + Bij i j - R (mL i)) =
      t * fdot f (Aij i j) + fdot f (Bij i j) - fdot f (R (mL i)) := by
    simp [fdot]; ring
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have key : (t : ℤ) * fdot f (Aij i j) + fdot f (Bij i j) < 0 := by nlinarith
  have h1 : K (Zs j) (t • Aij i j + Bij i j) = 0 :=
    K_eq_zero _ _ f hR (by rw [sum_eq_fdot, lin1]; exact key)
  have h2 : K (Zs j) (t • Aij i j + Bij i j - R (mL i)) = 0 :=
    K_eq_zero _ _ f hR (by rw [sum_eq_fdot, lin2]; have := fs_nonneg f hf (mL i); linarith)
  unfold blk
  rw [h1, h2]
  simp

theorem cZ_six (t : ℕ) (ht : 1 ≤ t) :
    cZ t = blk 0 0 t + blk 0 1 t + blk 2 0 t + blk 4 0 t + blk 4 1 t + blk 6 0 t := by
  have hsub : ∑ p ∈ Good6, blk p.1 p.2 t = ∑ p : Fin 24 × Fin 8, blk p.1 p.2 t := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    exact blk_bad p.1 p.2 t ht (bad_out p hp)
  rw [cZ_eq, ← Fintype.sum_prod_type', ← hsub, Good6]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-! ## Evaluación de los seis bloques en `t = 2s + 1` -/

theorem blk00 (s : ℕ) : blk 0 0 (2 * s + 1) =
    (K {0, 1, 2, 4} ![2 * (s : ℤ) + 1, 6 * s + 3, 8 * s + 4] : ℤ) -
      K {0, 1, 2, 5} ![2 * (s : ℤ), 6 * s + 4, 8 * s + 4] := by
  have hX : (2 * s + 1) • Aij 0 0 + Bij 0 0 = ![2 * (s : ℤ) + 1, 6 * s + 3, 8 * s + 4] := by
    rw [show Aij 0 0 = ![1, 3, 4] by decide +kernel, show Bij 0 0 = ![0, 0, 0] by decide +kernel]
    funext c; fin_cases c <;> simp <;> ring
  have hX' : ![2 * (s : ℤ) + 1, 6 * s + 3, 8 * s + 4] - R 0 =
      ![2 * (s : ℤ), 6 * s + 4, 8 * s + 4] := by
    funext c; fin_cases c <;> simp [R]; ring
  have hs : sgn (uL 0) * sgn (uM 0) = 1 := by decide
  unfold blk
  rw [hs, hX, show mL 0 = 0 from rfl, one_mul,
    K_DM (Zs 0) 0 4 5 (by decide) (by decide) (by decide), hX',
    show insert 4 (Zs 0) = {0, 1, 2, 4} by decide, show insert 5 (Zs 0) = {0, 1, 2, 5} by decide]

theorem blk01 (s : ℕ) : blk 0 1 (2 * s + 1) =
    -((K {0, 1, 4, 5} ![2 * (s : ℤ) + 1, 6 * s + 3, -4 * s - 4] : ℤ) -
      K {0, 2, 4, 5} ![2 * (s : ℤ), 6 * s + 4, -4 * s - 4]) := by
  have hX : (2 * s + 1) • Aij 0 1 + Bij 0 1 = ![2 * (s : ℤ) + 1, 6 * s + 3, -4 * s - 4] := by
    rw [show Aij 0 1 = ![1, 3, -2] by decide +kernel, show Bij 0 1 = ![0, 0, -2] by decide +kernel]
    funext c; fin_cases c <;> simp <;> ring
  have hX' : ![2 * (s : ℤ) + 1, 6 * s + 3, -4 * s - 4] - R 0 =
      ![2 * (s : ℤ), 6 * s + 4, -4 * s - 4] := by
    funext c; fin_cases c <;> simp [R]; ring
  have hs : sgn (uL 0) * sgn (uM 1) = -1 := by decide
  unfold blk
  rw [hs, hX, show mL 0 = 0 from rfl, neg_one_mul,
    K_DM (Zs 1) 0 1 2 (by decide) (by decide) (by decide), hX',
    show insert 1 (Zs 1) = {0, 1, 4, 5} by decide, show insert 2 (Zs 1) = {0, 2, 4, 5} by decide]

theorem blk20 (s : ℕ) : blk 2 0 (2 * s + 1) = 0 := by
  have hf : ∀ k, k ∉ Zs 0 → 0 ≤ ∑ c, (![0, 0, 1] : Fin 3 → ℤ) c * R k c := by decide +kernel
  have hA : Aij 2 0 = ![1, 3, 0] := by decide +kernel
  have hB : Bij 2 0 = ![0, 0, -2] := by decide +kernel
  have h1 : K (Zs 0) ((2 * s + 1) • Aij 2 0 + Bij 2 0) = 0 := by
    apply K_eq_zero _ _ _ hf
    rw [hA, hB]
    simp [Fin.sum_univ_three]
  have h2 : K (Zs 0) ((2 * s + 1) • Aij 2 0 + Bij 2 0 - R (mL 2)) = 0 := by
    apply K_eq_zero _ _ _ hf
    rw [hA, hB, show mL 2 = 0 from rfl]
    simp [Fin.sum_univ_three, R]
  unfold blk
  rw [h1, h2]
  simp

theorem blk40 (s : ℕ) : blk 4 0 (2 * s + 1) =
    -((K {0, 1, 2, 3} ![2 * (s : ℤ) + 1, 4 * s + 1, 10 * s + 6] : ℤ) -
      K {0, 1, 2, 5} ![2 * (s : ℤ), 4 * s + 1, 10 * s + 7]) := by
  have hX : (2 * s + 1) • Aij 4 0 + Bij 4 0 = ![2 * (s : ℤ) + 1, 4 * s + 1, 10 * s + 6] := by
    rw [show Aij 4 0 = ![1, 2, 5] by decide +kernel, show Bij 4 0 = ![0, -1, 1] by decide +kernel]
    funext c; fin_cases c <;> simp <;> ring
  have hX' : ![2 * (s : ℤ) + 1, 4 * s + 1, 10 * s + 6] - R 1 =
      ![2 * (s : ℤ), 4 * s + 1, 10 * s + 7] := by
    funext c; fin_cases c <;> simp [R]; ring
  have hs : sgn (uL 4) * sgn (uM 0) = -1 := by decide
  unfold blk
  rw [hs, hX, show mL 4 = 1 from rfl, neg_one_mul,
    K_DM (Zs 0) 1 3 5 (by decide) (by decide) (by decide), hX',
    show insert 3 (Zs 0) = {0, 1, 2, 3} by decide, show insert 5 (Zs 0) = {0, 1, 2, 5} by decide]

theorem blk41 (s : ℕ) : blk 4 1 (2 * s + 1) =
    (K {0, 1, 4, 5} ![2 * (s : ℤ) + 1, 4 * s + 1, -2 * s - 2] : ℤ) := by
  have hX : (2 * s + 1) • Aij 4 1 + Bij 4 1 = ![2 * (s : ℤ) + 1, 4 * s + 1, -2 * s - 2] := by
    rw [show Aij 4 1 = ![1, 2, -1] by decide +kernel,
      show Bij 4 1 = ![0, -1, -1] by decide +kernel]
    funext c; fin_cases c <;> simp <;> ring
  have hs : sgn (uL 4) * sgn (uM 1) = 1 := by decide
  have hsplit := K_split (Zs 1) 1 (by decide) ![2 * (s : ℤ) + 1, 4 * s + 1, -2 * s - 2]
  unfold blk
  rw [hs, hX, show mL 4 = 1 from rfl, one_mul, hsplit,
    show insert 1 (Zs 1) = {0, 1, 4, 5} by decide]
  ring

theorem blk60 (s : ℕ) : blk 6 0 (2 * s + 1) = 0 := by
  have hf : ∀ k, k ∉ Zs 0 → 0 ≤ ∑ c, (![0, 0, 1] : Fin 3 → ℤ) c * R k c := by decide +kernel
  have hA : Aij 6 0 = ![1, 2, -1] := by decide +kernel
  have hB : Bij 6 0 = ![0, -1, -3] := by decide +kernel
  have h1 : K (Zs 0) ((2 * s + 1) • Aij 6 0 + Bij 6 0) = 0 := by
    apply K_eq_zero _ _ _ hf
    rw [hA, hB]
    simp [Fin.sum_univ_three]
    linarith
  have h2 : K (Zs 0) ((2 * s + 1) • Aij 6 0 + Bij 6 0 - R (mL 6)) = 0 := by
    apply K_eq_zero _ _ _ hf
    rw [hA, hB, show mL 6 = 4 from rfl]
    simp [Fin.sum_univ_three, R]
    linarith
  unfold blk
  rw [h1, h2]
  simp

/-! ## Recuentos finales: funciones de partición con cinco raíces -/

theorem mem_Z_iff {n : Fin 9 → ℕ} {a b c d : Fin 9} :
    (∀ i ∈ ({a, b, c, d} : Finset (Fin 9)), n i = 0) ↔
      n a = 0 ∧ n b = 0 ∧ n c = 0 ∧ n d = 0 := by
  simp [forall_eq_or_imp]

/-- `B₅ = 0`: el funcional `2x₀ + x₂` es no negativo en las raíces disponibles. -/
theorem C2 (s : ℕ) : K {0, 2, 4, 5} ![2 * (s : ℤ), 6 * s + 4, -4 * s - 4] = 0 := by
  apply K_eq_zero _ _ ![2, 0, 1]
  · decide +kernel
  · simp [Fin.sum_univ_three]
    linarith

/-- `F₂ = A₅`: traslación por `(2s+2) α₂`. -/
theorem C1 (s : ℕ) : K {0, 1, 4, 5} ![2 * (s : ℤ) + 1, 4 * s + 1, -2 * s - 2] =
    K {0, 1, 4, 5} ![2 * (s : ℤ) + 1, 6 * s + 3, -4 * s - 4] := by
  unfold K
  apply Set.ncard_congr (fun n _ => ![n 0, n 1, n 2 + (2 * s + 2), n 3, n 4, n 5, n 6, n 7, n 8])
  · intro n hn
    rw [mem_sols, mem_Z_iff] at hn ⊢
    obtain ⟨⟨h0, h1, h4, h5⟩, e0, e1, e2⟩ := hn
    simp at e0 e1 e2
    simp
    omega
  · intro a b _ _ hab
    funext k
    have h := congrFun hab k
    fin_cases k <;> simp at h ⊢ <;> omega
  · intro m hm
    rw [mem_sols, mem_Z_iff] at hm
    obtain ⟨⟨h0, h1, h4, h5⟩, e0, e1, e2⟩ := hm
    simp at e0 e1 e2
    refine ⟨![m 0, m 1, m 2 - (2 * s + 2), m 3, m 4, m 5, m 6, m 7, m 8], ?_, ?_⟩
    · rw [mem_sols, mem_Z_iff]
      simp
      omega
    · funext k
      fin_cases k <;> simp
      omega

/-- `A₆ = A₃ + B₆`: se parte según `n₈ ≥ 2s+2` y cada parte se biyecta con un recuento. -/
theorem C3 (s : ℕ) : (K {0, 1, 2, 4} ![2 * (s : ℤ) + 1, 6 * s + 3, 8 * s + 4] : ℤ) =
    K {0, 1, 2, 3} ![2 * (s : ℤ) + 1, 4 * s + 1, 10 * s + 6] +
      K {0, 1, 2, 5} ![2 * (s : ℤ), 6 * s + 4, 8 * s + 4] := by
  unfold K
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    (sols {0, 1, 2, 4} ![2 * (s : ℤ) + 1, 6 * s + 3, 8 * s + 4]) {n | 2 * s + 2 ≤ n 8}
    (sols_finite _ _)
  have h1 : (sols {0, 1, 2, 4} ![2 * (s : ℤ) + 1, 6 * s + 3, 8 * s + 4] ∩
      {n | 2 * s + 2 ≤ n 8}).ncard =
      (sols {0, 1, 2, 3} ![2 * (s : ℤ) + 1, 4 * s + 1, 10 * s + 6]).ncard := by
    apply Set.ncard_congr
      (fun n _ => ![0, 0, 0, 0, n 3, n 5 + 1, n 6, n 8 - (2 * s + 2), n 7 + 2 * s + 1])
    · intro n hn
      obtain ⟨hn, hn8⟩ := hn
      simp only [Set.mem_ofPred_eq] at hn8
      rw [mem_sols, mem_Z_iff] at hn ⊢
      obtain ⟨⟨h0, h1, h2, h4⟩, e0, e1, e2⟩ := hn
      simp at e0 e1 e2
      simp
      omega
    · intro a b ha hb hab
      obtain ⟨ha, ha8⟩ := ha
      obtain ⟨hb, hb8⟩ := hb
      simp only [Set.mem_ofPred_eq] at ha8 hb8
      rw [mem_sols, mem_Z_iff] at ha hb
      obtain ⟨⟨a0, a1, a2, a4⟩, -, -, -⟩ := ha
      obtain ⟨⟨b0, b1, b2, b4⟩, -, -, -⟩ := hb
      have e3 := congrFun hab 4
      have e5 := congrFun hab 5
      have e6 := congrFun hab 6
      have e7 := congrFun hab 8
      have e8 := congrFun hab 7
      simp at e3 e5 e6 e7 e8
      funext k
      fin_cases k <;> simp <;> omega
    · intro m hm
      rw [mem_sols, mem_Z_iff] at hm
      obtain ⟨⟨h0, h1, h2, h3⟩, e0, e1, e2⟩ := hm
      simp at e0 e1 e2
      refine ⟨![0, 0, 0, m 4, 0, m 5 - 1, m 6, m 8 - (2 * s + 1), m 7 + 2 * s + 2], ⟨?_, ?_⟩, ?_⟩
      · rw [mem_sols, mem_Z_iff]
        simp
        omega
      · simp only [Set.mem_ofPred_eq]
        simp
      · funext k
        fin_cases k <;> simp <;> omega
  have h2 : (sols {0, 1, 2, 4} ![2 * (s : ℤ) + 1, 6 * s + 3, 8 * s + 4] \
      {n | 2 * s + 2 ≤ n 8}).ncard =
      (sols {0, 1, 2, 5} ![2 * (s : ℤ), 6 * s + 4, 8 * s + 4]).ncard := by
    apply Set.ncard_congr
      (fun n _ => ![0, 0, 0, n 3 - 1, n 5 - (4 * s + 2), 0, n 7, n 6 + 2 * s + 2, n 8 + 2 * s + 1])
    · intro n hn
      obtain ⟨hn, hn8⟩ := hn
      simp only [Set.mem_ofPred_eq, not_le] at hn8
      rw [mem_sols, mem_Z_iff] at hn ⊢
      obtain ⟨⟨h0, h1, h2, h4⟩, e0, e1, e2⟩ := hn
      simp at e0 e1 e2
      simp
      omega
    · intro a b ha hb hab
      obtain ⟨ha, ha8⟩ := ha
      obtain ⟨hb, hb8⟩ := hb
      simp only [Set.mem_ofPred_eq, not_le] at ha8 hb8
      rw [mem_sols, mem_Z_iff] at ha hb
      obtain ⟨⟨a0, a1, a2, a4⟩, a5, a6, a7⟩ := ha
      obtain ⟨⟨b0, b1, b2, b4⟩, b5, b6, b7⟩ := hb
      simp at a5 a6 a7 b5 b6 b7
      have e3 := congrFun hab 3
      have e4 := congrFun hab 4
      have e6 := congrFun hab 6
      have e7 := congrFun hab 7
      have e8 := congrFun hab 8
      simp at e3 e4 e6 e7 e8
      funext k
      fin_cases k <;> simp <;> omega
    · intro w hw
      rw [mem_sols, mem_Z_iff] at hw
      obtain ⟨⟨h0, h1, h2, h5⟩, e0, e1, e2⟩ := hw
      simp at e0 e1 e2
      refine ⟨![0, 0, 0, w 3 + 1, 0, w 4 + 4 * s + 2, w 7 - (2 * s + 2), w 6, w 8 - (2 * s + 1)],
        ⟨?_, ?_⟩, ?_⟩
      · rw [mem_sols, mem_Z_iff]
        simp
        omega
      · simp only [Set.mem_ofPred_eq, not_le]
        simp
        omega
      · funext k
        fin_cases k <;> simp <;> omega
  rw [← hsplit, h1, h2]
  push_cast
  ring

theorem B3_zero :
    K {0, 1, 2, 5} ![2 * ((0 : ℕ) : ℤ), 4 * ((0 : ℕ) : ℤ) + 1, 10 * ((0 : ℕ) : ℤ) + 7] = 0 := by
  unfold K
  rw [Set.ncard_eq_zero (sols_finite _ _)]
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hn
  rw [mem_sols, mem_Z_iff] at hn
  obtain ⟨⟨h0, h1, h2, h5⟩, e0, e1, e2⟩ := hn
  simp at e0 e1 e2
  omega

theorem B3_pos (s : ℕ) (hs : 1 ≤ s) :
    1 ≤ K {0, 1, 2, 5} ![2 * (s : ℤ), 4 * s + 1, 10 * s + 7] := by
  unfold K
  have hmem : (![0, 0, 0, 1, 1, 0, s - 1, 2 * s, 5 * s + 3] : Fin 9 → ℕ) ∈
      sols {0, 1, 2, 5} ![2 * (s : ℤ), 4 * s + 1, 10 * s + 7] := by
    rw [mem_sols, mem_Z_iff]
    simp
    omega
  exact (Set.ncard_pos (sols_finite _ _)).mpr ⟨_, hmem⟩

/-! ## La fórmula `c(2s+1) = B₃(s)` -/

theorem cZ_odd (s : ℕ) :
    cZ (2 * s + 1) = K {0, 1, 2, 5} ![2 * (s : ℤ), 4 * s + 1, 10 * s + 7] := by
  rw [cZ_six _ (by omega), blk00, blk01, blk20, blk40, blk41, blk60, C3, C1, C2]
  push_cast
  ring

theorem c_formula (t s : ℕ) (ht : t = 2 * s + 1) :
    tensorMult (posRootsC 3) (t • toQ lamZ) (t • toQ nuZ) (t • toQ muZ) =
      (K {0, 1, 2, 5} ![2 * (s : ℤ), 4 * s + 1, 10 * s + 7] : ℚ) := by
  subst ht
  rw [tensorMult_eq, cZ_odd]
  push_cast
  rfl

/-- Un polinomio con coeficientes no negativos que se anula en `1` es nulo. -/
theorem poly_eq_zero (P : Polynomial ℚ) (hP : ∀ k, 0 ≤ P.coeff k) (h1 : P.eval 1 = 0) :
    P = 0 := by
  rw [Polynomial.eval_eq_sum_range] at h1
  simp only [one_pow, mul_one] at h1
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hP i)).mp h1
  ext k
  rw [Polynomial.coeff_zero]
  by_cases hk : k < P.natDegree + 1
  · exact hz k (Finset.mem_range.mpr hk)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end Refut

open Refut in
theorem refutacion : ¬ Conjetura := by
  rintro ⟨-, -, hC, -⟩
  obtain ⟨p, hp, f, hf, hc⟩ :=
    hC 3 (by norm_num) (toQ lamZ) (toQ muZ) (toQ nuZ) dom_lam dom_mu dom_nu
  have h1 : tensorMult (posRootsC 3) (1 • toQ lamZ) (1 • toQ nuZ) (1 • toQ muZ) =
      (f (1 % p)).eval ((1 : ℕ) : ℚ) := hc 1 le_rfl
  have h2 : tensorMult (posRootsC 3) ((2 * p + 1) • toQ lamZ) ((2 * p + 1) • toQ nuZ)
      ((2 * p + 1) • toQ muZ) = (f ((2 * p + 1) % p)).eval ((2 * p + 1 : ℕ) : ℚ) :=
    hc (2 * p + 1) (by omega)
  -- `c(1) = 0`, luego el constituyente de la clase de `1` módulo `p` es nulo.
  rw [c_formula 1 0 rfl, B3_zero] at h1
  have hz : f (1 % p) = 0 := by
    apply poly_eq_zero _ (hf _)
    simpa using h1.symm
  -- Pero `c(2p+1) ≥ 1` y `2p + 1 ≡ 1 (mod p)`.
  rw [c_formula (2 * p + 1) p rfl] at h2
  have hmod : (2 * p + 1) % p = 1 % p := by
    rw [show 2 * p + 1 = 1 + p * 2 by ring, Nat.add_mul_mod_self_left]
  rw [hmod, hz, Polynomial.eval_zero] at h2
  have h3 := B3_pos p hp
  have h4 : (1 : ℚ) ≤ (K {0, 1, 2, 5} ![2 * (p : ℤ), 4 * p + 1, 10 * p + 7] : ℚ) := by
    exact_mod_cast h3
  linarith

end Conjeturas.Arxiv26104203801
