import Conjeturas.Arxiv26021262301.Enunciado

/-!
# Refutación de `conj:contain` (arXiv 2602.12623)

La conjetura falla para `a = 5`, `b = 3` (`n = 15`), en grado `4`: hay un `f ∈ I(Π_{(3^5)})` no
nulo de grado `≤ 4` (de hecho `4`) cuya componente de grado máximo `τ(f)` no está en
`gr I(Π_{(5^3)})`.

El caso `(a, b) = (5, 3)` y el grado `4` son los de
`casos/arxiv-2602-12623-01/contraejemplo.json`, pero el certificado que se formaliza aquí es otro,
más fácil de comprobar en el kernel, y la prueba es autocontenida (no usa ni comprueba los datos
del JSON). En lugar del polinomio simetrizado `h + g` se usa el polinomio `f` de un solo par
`{5,6}`: en los puntos de `Π_{(3^5)}`, `f` vale `24` veces el sumando de ese par en la fórmula
`(r - q) W + 2 q t (p - 3)` de `verificar.py`. En lugar de la medida invariante `mu` del JSON se
usa un funcional alternado con soporte en `128` puntos de `Π_{(5^3)}`.

**El polinomio.** Sean `A = {0,1,2,3,4}`, `x_{ii} = 1` y, para cada `j`, `c_j = ∑_{i ∈ A} x_{ij}`
(en el punto de una partición, `c_j` vale el número de elementos de `A` en el bloque de `j`). Con
`P = ∑_{j ∈ A} c_j` y `T = ∑_{j ∈ A} c_j²`,

  `f = x_{56} · [(c_5 - 1)(3(P - 7)(P - 9) - 4(T - 3P + 10)) + 4(T - 3P + 10)(P - 11)]`,

de grado `≤ 4` (`polF`). En el punto de una partición, si `n_k` es el número de elementos de `A`
en el bloque `k`, entonces `P = ∑ n_k²` y `T = ∑ n_k³`. (Si `p` y `t` son los números de pares y
de ternas de `A` contenidos en un bloque, `P = 5 + 2p`, `T = 5 + 6p + 6t`, y el corchete es
`12 [(c_5 - 1)((p-1)(p-2) - 2t) + 4t(p-3)]`.)

**`f` se anula en `Π_{(3^5)}`** (`valor_eq_zero`). Una partición en cinco bloques de tamaño tres
es un etiquetado `g : [15] → [5]` con fibras de tamaño tres (`punto_eq_ptEtq_of_forma`). Si
`g 5 ≠ g 6`, `x_{56} = 0`. Si no, `n_k ≤ 3`, `∑ n_k = 5` y `c_5 = n_{g 5} ≤ 1` (el bloque de `5` y
`6` solo tiene un elemento más), y el corchete se anula en los `4⁵ · 2` casos posibles
(`comprobacion`, con `decide`).

**`τ(f) ∉ gr I(Π_{(5^3)})`.** Si `G ∈ gr I`, para cada `D` hay un `F ∈ I` de grado `≤ D` cuya
parte de grado `D` es la de `G` (`buena_of_mem_gr`). Por tanto, si un funcional `μ` es combinación
de evaluaciones en puntos de `Z`, anula todos los monomios de grado `< d`, `f` tiene grado `≤ d` y
`μ f ≠ 0`, entonces `τ(f) ∉ gr I(Z)` (`no_mem_gr`). Aquí `d = 4` y `μ` es la suma alternada de las
evaluaciones en los `128` puntos de `Π_{(5^3)}` que se obtienen de la partición
`{0,1,2,5,6}, {3,4,7,8,9}, {10,…,14}` intercambiando `w ↔ w + 7` para `w` en un subconjunto de
`{0,…,6}`, con signo `(-1)^{|subconjunto|}` (`mu`). Un monomio de grado `≤ 3` toca a lo sumo seis
elementos, luego alguna de las siete trasposiciones disjuntas no toca ninguno; voltear ese bit
empareja los `128` sumandos con signos opuestos y la suma es cero (`suma_alternada_monomio`). Por
último `μ f = -432` (`suma_valor`, con `decide`).

Las cuatro comprobaciones finitas (`comprobacion`, `etq_fibras`, `voltear`, `suma_valor`) se hacen
con `decide +kernel`: las evalúa y las comprueba el kernel.
-/

namespace Conjeturas.Arxiv26021262301

open MvPolynomial Finset

/-! ### Estructura de `gr I` -/

section Gr

variable {σ : Type*}

/-- `Buena I G`: para cada grado `D` hay un `F ∈ I` cuyos coeficientes en grado `≥ D` son los de la
componente homogénea de grado `D` de `G` (es decir, `F` tiene grado `≤ D` y su parte de grado `D`
es la de `G`). -/
def Buena (I : Ideal (MvPolynomial σ ℂ)) (G : MvPolynomial σ ℂ) : Prop :=
  ∀ D : ℕ, ∃ F ∈ I, ∀ m : σ →₀ ℕ, D ≤ m.degree →
    F.coeff m = if m.degree = D then G.coeff m else 0

lemma buena_zero (I : Ideal (MvPolynomial σ ℂ)) : Buena I 0 := fun _ =>
  ⟨0, I.zero_mem, fun m _ => by simp⟩

lemma buena_add {I : Ideal (MvPolynomial σ ℂ)} {G₁ G₂ : MvPolynomial σ ℂ}
    (h₁ : Buena I G₁) (h₂ : Buena I G₂) : Buena I (G₁ + G₂) := by
  intro D
  obtain ⟨F₁, hF₁, h₁⟩ := h₁ D
  obtain ⟨F₂, hF₂, h₂⟩ := h₂ D
  refine ⟨F₁ + F₂, I.add_mem hF₁ hF₂, fun m hm => ?_⟩
  have e₁ : (F₁ + F₂).coeff m = F₁.coeff m + F₂.coeff m := by simp
  have e₂ : (G₁ + G₂).coeff m = G₁.coeff m + G₂.coeff m := by simp
  rw [e₁, e₂, h₁ m hm, h₂ m hm]
  split_ifs <;> simp

lemma buena_C_mul {I : Ideal (MvPolynomial σ ℂ)} {G : MvPolynomial σ ℂ} (a : ℂ)
    (h : Buena I G) : Buena I (C a * G) := by
  intro D
  obtain ⟨F, hF, h⟩ := h D
  refine ⟨C a * F, I.mul_mem_left _ hF, fun m hm => ?_⟩
  rw [coeff_C_mul, coeff_C_mul, h m hm]
  split_ifs <;> simp

/-- Quitar una unidad del exponente de una variable baja el grado en uno. -/
lemma grado_sub_single {i : σ} {m : σ →₀ ℕ} (hi : i ∈ m.support) :
    (m - Finsupp.single i 1).degree + 1 = m.degree := by
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [map_add, Finsupp.degree_single]

lemma buena_X_mul {I : Ideal (MvPolynomial σ ℂ)} {G : MvPolynomial σ ℂ} (i : σ)
    (h : Buena I G) : Buena I (X i * G) := by
  classical
  intro D
  cases D with
  | zero =>
    refine ⟨0, I.zero_mem, fun m _ => ?_⟩
    have e₀ : (0 : MvPolynomial σ ℂ).coeff m = 0 := by simp
    rw [e₀]
    split_ifs with hm
    · have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).1 hm
      rw [hm0, coeff_X_mul']
      simp
    · rfl
  | succ D =>
    obtain ⟨F, hF, h⟩ := h D
    refine ⟨X i * F, I.mul_mem_left _ hF, fun m hm => ?_⟩
    rw [coeff_X_mul', coeff_X_mul']
    by_cases hi : i ∈ m.support
    · rw [ite_eq_left hi, ite_eq_left hi]
      have hdeg := grado_sub_single hi
      rw [h _ (by omega)]
      have hiff : (m - Finsupp.single i 1).degree = D ↔ m.degree = D + 1 := by omega
      simp only [hiff]
    · rw [ite_eq_right hi, ite_eq_right hi]
      simp

lemma buena_mul {I : Ideal (MvPolynomial σ ℂ)} {G : MvPolynomial σ ℂ} (q : MvPolynomial σ ℂ)
    (h : Buena I G) : Buena I (q * G) := by
  induction q using MvPolynomial.induction_on generalizing G with
  | C a => exact buena_C_mul a h
  | add p q hp hq => rw [add_mul]; exact buena_add (hp h) (hq h)
  | mul_X p i hp => rw [mul_assoc]; exact hp (buena_X_mul i h)

/-- Los generadores de `gr I`: la componente de grado máximo de un `f ∈ I`. -/
lemma buena_generador {I : Ideal (MvPolynomial σ ℂ)} {f : MvPolynomial σ ℂ} (hf : f ∈ I) :
    Buena I (homogeneousComponent f.totalDegree f) := by
  intro D
  by_cases hD : D = f.totalDegree
  · subst hD
    refine ⟨f, hf, fun m hm => ?_⟩
    rw [coeff_homogeneousComponent]
    split_ifs with h
    · rfl
    · exact coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_ne hm (Ne.symm h))
  · refine ⟨0, I.zero_mem, fun m _ => ?_⟩
    have e₀ : (0 : MvPolynomial σ ℂ).coeff m = 0 := by simp
    rw [e₀, coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hD
    · rfl
    · rfl

/-- Todo elemento de `gr I` es, grado a grado, la forma de grado máximo de un elemento de `I`. -/
lemma buena_of_mem_gr {I : Ideal (MvPolynomial σ ℂ)} {G : MvPolynomial σ ℂ} (hG : G ∈ gr I) :
    Buena I G := by
  refine Submodule.span_induction (p := fun x _ => Buena I x) ?_ ?_ ?_ ?_ hG
  · rintro x ⟨f, hf, -, rfl⟩
    exact buena_generador hf
  · exact buena_zero I
  · intro x y _ _ hx hy
    exact buena_add hx hy
  · intro a x _ hx
    exact buena_mul a hx

/-- Criterio de no pertenencia a `gr I`: si `μ` es aditivo, se anula en `I` y en los polinomios de
grado `< d`, y `f` tiene grado `≤ d` con `μ f ≠ 0`, la componente de grado máximo de `f` no está
en `gr I`. -/
theorem no_mem_gr {I : Ideal (MvPolynomial σ ℂ)} (μ : MvPolynomial σ ℂ → ℂ) (d : ℕ)
    (hsub : ∀ p q, μ (p - q) = μ p - μ q) (hI : ∀ F ∈ I, μ F = 0)
    (hbajo : ∀ p : MvPolynomial σ ℂ, (∀ m ∈ p.support, m.degree < d) → μ p = 0)
    {f : MvPolynomial σ ℂ} (hdeg : f.totalDegree ≤ d) (hμ : μ f ≠ 0) :
    homogeneousComponent f.totalDegree f ∉ gr I := by
  intro h
  obtain ⟨F, hFI, hF⟩ := buena_of_mem_gr h f.totalDegree
  have h0 : μ (f - F) = 0 := by
    apply hbajo
    intro m hm
    by_contra hlt
    have hge : f.totalDegree ≤ m.degree := hdeg.trans (not_lt.1 hlt)
    apply mem_support_iff.1 hm
    have e₁ : (f - F).coeff m = f.coeff m - F.coeff m := by simp
    rw [e₁, hF m hge, coeff_homogeneousComponent]
    split_ifs with h1
    · exact sub_self _
    · rw [sub_zero]
      exact coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_ne hge (Ne.symm h1))
  rw [hsub, hI F hFI, sub_zero] at h0
  exact hμ h0

end Gr

/-! ### Cotas del grado total -/

section Grado

variable {σ : Type*} {p q : MvPolynomial σ ℂ} {a b : ℕ}

lemma td_mul (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) : (p * q).totalDegree ≤ a + b :=
  (totalDegree_mul p q).trans (Nat.add_le_add hp hq)

lemma td_add (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p + q).totalDegree ≤ a :=
  (totalDegree_add p q).trans (max_le hp hq)

lemma td_sub (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p - q).totalDegree ≤ a :=
  (totalDegree_sub p q).trans (max_le hp hq)

lemma td_C (c : ℂ) (a : ℕ) : (C c : MvPolynomial σ ℂ).totalDegree ≤ a := by
  rw [totalDegree_C]
  exact Nat.zero_le a

end Grado

/-! ### Puntos y etiquetados -/

/-- El punto `0/1` de un etiquetado `g` de `[15]`: `z_{\{i,j\}} = 1` si y solo si `i` y `j`
tienen la misma etiqueta. -/
noncomputable def ptEtq {K : Type*} [DecidableEq K] (g : Fin 15 → K) : Pares 15 → ℂ :=
  fun s => if ∀ i ∈ s.val, ∀ j ∈ s.val, g i = g j then 1 else 0

lemma ptEtq_congr {K : Type*} [DecidableEq K] {g g' : Fin 15 → K} (s : Pares 15)
    (h : ∀ v ∈ s.val, g v = g' v) : ptEtq g s = ptEtq g' s := by
  unfold ptEtq
  refine if_congr ?_ rfl rfl
  constructor
  · intro H i hi j hj
    rw [← h i hi, ← h j hj]
    exact H i hi j hj
  · intro H i hi j hj
    rw [h i hi, h j hj]
    exact H i hi j hj

/-- Todo punto de `Π_{(3^5)}` es el de un etiquetado `[15] → [5]` con fibras de tamaño tres. -/
lemma punto_eq_ptEtq_of_forma (π : Finpartition (univ : Finset (Fin 15)))
    (hπ : π.parts.val.map Finset.card = Multiset.replicate 5 3) :
    ∃ g : Fin 15 → Fin 5, (∀ k, (univ.filter fun i => g i = k).card = 3) ∧ punto π = ptEtq g := by
  have hcard : π.parts.card = 5 := by
    have h := congrArg Multiset.card hπ
    simpa using h
  have hsize : ∀ B ∈ π.parts, B.card = 3 := fun B hB =>
    Multiset.eq_of_mem_replicate (hπ ▸ Multiset.mem_map_of_mem Finset.card hB)
  let e : π.parts ≃ Fin 5 := π.parts.equivFinOfCardEq hcard
  let g : Fin 15 → Fin 5 := fun i => e ⟨π.part i, π.part_mem.2 (mem_univ i)⟩
  have hg : ∀ i j, g i = g j ↔ π.part i = π.part j := by
    intro i j
    simp only [g, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
  refine ⟨g, fun k => ?_, ?_⟩
  · have hk : (e.symm k).val ∈ π.parts := (e.symm k).property
    have hfib : (univ.filter fun i => g i = k) = (e.symm k).val := by
      ext i
      rw [mem_filter, ← π.part_eq_iff_mem hk]
      simp only [mem_univ, true_and, g]
      rw [← e.eq_symm_apply, Subtype.ext_iff]
    rw [hfib]
    exact hsize _ hk
  · funext s
    have hiff : (∃ B ∈ π.parts, s.val ⊆ B) ↔ ∀ i ∈ s.val, ∀ j ∈ s.val, g i = g j := by
      constructor
      · rintro ⟨B, hB, hsB⟩ i hi j hj
        rw [hg, π.part_eq_of_mem hB (hsB hi), π.part_eq_of_mem hB (hsB hj)]
      · intro H
        obtain ⟨i₀, hi₀⟩ : s.val.Nonempty := Finset.card_pos.1 (by rw [s.property]; norm_num)
        refine ⟨π.part i₀, π.part_mem.2 (mem_univ i₀), fun j hj => ?_⟩
        rw [← (hg j i₀).1 (H j hj i₀ hi₀)]
        exact π.mem_part (mem_univ j)
    exact if_congr hiff rfl rfl

/-- Todo etiquetado `[15] → [3]` con fibras de tamaño cinco da un punto de `Π_{(5^3)}`. -/
lemma ptEtq_mem_forma (g : Fin 15 → Fin 3) (hg : ∀ k, (univ.filter fun i => g i = k).card = 5) :
    ptEtq g ∈ puntosDeForma 15 (Multiset.replicate 3 5) := by
  let fib : Fin 3 → Finset (Fin 15) := fun k => univ.filter fun i => g i = k
  have hmem : ∀ i k, i ∈ fib k ↔ g i = k := fun i k => by simp [fib]
  have hne : ∀ k, (fib k).Nonempty := fun k => Finset.card_pos.1 (by rw [hg k]; norm_num)
  have hinj : Function.Injective fib := by
    intro k k' h
    obtain ⟨i, hi⟩ := hne k
    have hi' : i ∈ fib k' := h ▸ hi
    exact ((hmem i k).1 hi).symm.trans ((hmem i k').1 hi')
  let π : Finpartition (univ : Finset (Fin 15)) :=
    { parts := univ.image fib
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro B hB B' hB' hBB'
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hB
        obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hB'
        refine Finset.disjoint_left.2 fun i hi hi' => hBB' ?_
        rw [← (hmem i k).1 hi, ← (hmem i k').1 hi']
      sup_parts := by
        ext i
        simp only [mem_sup, mem_image, mem_univ, true_and, id, iff_true]
        exact ⟨fib (g i), ⟨g i, rfl⟩, (hmem i (g i)).2 rfl⟩
      bot_notMem := by
        intro h
        obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
        exact (hne k).ne_empty hk }
  refine ⟨π, ?_, ?_⟩
  · change (univ.image fib).val.map Finset.card = Multiset.replicate 3 5
    rw [Finset.image_val_of_injOn hinj.injOn, Multiset.map_map]
    have hconst : (Finset.card ∘ fib) = fun _ => 5 := funext hg
    rw [hconst, Multiset.map_const']
    rfl
  · funext s
    have hiff : (∃ B ∈ π.parts, s.val ⊆ B) ↔ ∀ i ∈ s.val, ∀ j ∈ s.val, g i = g j := by
      constructor
      · rintro ⟨B, hB, hsB⟩ i hi j hj
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hB
        rw [(hmem i k).1 (hsB hi), (hmem j k).1 (hsB hj)]
      · intro H
        obtain ⟨i₀, hi₀⟩ : s.val.Nonempty := Finset.card_pos.1 (by rw [s.property]; norm_num)
        exact ⟨fib (g i₀), Finset.mem_image.2 ⟨g i₀, mem_univ _, rfl⟩,
          fun j hj => (hmem j (g i₀)).2 (H j hj i₀ hi₀)⟩
    exact if_congr hiff rfl rfl

/-! ### El polinomio `f` -/

/-- La variable `x_{\{i,j\}}` (y `1` si `i = j`). -/
noncomputable def vx (i j : Fin 15) : MvPolynomial (Pares 15) ℂ :=
  if h : i = j then 1 else X ⟨{i, j}, Finset.card_pair h⟩

lemma eval_vx {K : Type*} [DecidableEq K] (g : Fin 15 → K) (i j : Fin 15) :
    eval (ptEtq g) (vx i j) = if g i = g j then 1 else 0 := by
  unfold vx
  by_cases h : i = j
  · rw [dite_eq_left h, h]
    simp
  · rw [dite_eq_right h, eval_X]
    refine if_congr ?_ rfl rfl
    constructor
    · intro H
      exact H i (by simp) j (by simp)
    · intro H a ha b hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [H]

/-- Los cinco elementos `A = {0,1,2,3,4}`. -/
def conjA : Finset (Fin 15) := {0, 1, 2, 3, 4}

/-- Número de elementos de `A` con etiqueta `k`. -/
def cuenta {K : Type*} [DecidableEq K] (g : Fin 15 → K) (k : K) : ℕ :=
  (conjA.filter fun a => g a = k).card

/-- `c_j = ∑_{i ∈ A} x_{ij}`: en un punto vale el número de elementos de `A` en el bloque de
`j`. -/
noncomputable def colP (j : Fin 15) : MvPolynomial (Pares 15) ℂ := ∑ i ∈ conjA, vx i j

/-- `P = ∑_{j ∈ A} c_j`. -/
noncomputable def polP2 : MvPolynomial (Pares 15) ℂ := ∑ j ∈ conjA, colP j

/-- `T = ∑_{j ∈ A} c_j²`. -/
noncomputable def polT3 : MvPolynomial (Pares 15) ℂ := ∑ j ∈ conjA, colP j ^ 2

/-- El polinomio `f`, de grado `≤ 4`, que se anula en `Π_{(3^5)}`. -/
noncomputable def polF : MvPolynomial (Pares 15) ℂ :=
  vx 5 6 * ((colP 5 - 1) *
      (C 3 * (polP2 - C 7) * (polP2 - C 9) - C 4 * (polT3 - C 3 * polP2 + C 10))
    + C 4 * (polT3 - C 3 * polP2 + C 10) * (polP2 - C 11))

/-- El corchete de `f` como función de los valores `a` de `P`, `b` de `T` y `l` de `c_5`. -/
def psi (a b l : ℤ) : ℤ :=
  (l - 1) * (3 * (a - 7) * (a - 9) - 4 * (b - 3 * a + 10)) + 4 * (b - 3 * a + 10) * (a - 11)

/-- Valor de `P` en el punto de un etiquetado. -/
def s2 {K : Type*} [DecidableEq K] (g : Fin 15 → K) : ℤ := ∑ j ∈ conjA, (cuenta g (g j) : ℤ)

/-- Valor de `T` en el punto de un etiquetado. -/
def s3 {K : Type*} [DecidableEq K] (g : Fin 15 → K) : ℤ :=
  ∑ j ∈ conjA, (cuenta g (g j) : ℤ) ^ 2

/-- Valor (entero) de `f` en el punto de un etiquetado. -/
def valor {K : Type*} [DecidableEq K] (g : Fin 15 → K) : ℤ :=
  (if g 5 = g 6 then 1 else 0) * psi (s2 g) (s3 g) (cuenta g (g 5))

lemma eval_colP {K : Type*} [DecidableEq K] (g : Fin 15 → K) (j : Fin 15) :
    eval (ptEtq g) (colP j) = (cuenta g (g j) : ℂ) := by
  simp only [colP, map_sum, eval_vx, cuenta]
  rw [Finset.sum_boole]

lemma eval_polF {K : Type*} [DecidableEq K] (g : Fin 15 → K) :
    eval (ptEtq g) polF = ((valor g : ℤ) : ℂ) := by
  simp only [polF, polP2, polT3, valor, psi, s2, s3, map_mul, map_add, map_sub, map_sum, map_pow,
    map_one, eval_C, eval_vx, eval_colP]
  push_cast
  split_ifs <;> ring

lemma totalDegree_vx (i j : Fin 15) : (vx i j).totalDegree ≤ 1 := by
  unfold vx
  split_ifs <;> simp

lemma totalDegree_colP (j : Fin 15) : (colP j).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun i _ => totalDegree_vx i j

lemma totalDegree_polP2 : polP2.totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => totalDegree_colP j

lemma totalDegree_polT3 : polT3.totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun j _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (totalDegree_colP j))

lemma totalDegree_polF : polF.totalDegree ≤ 4 := by
  have h3P : (C 3 * polP2).totalDegree ≤ 2 := td_mul (td_C 3 1) totalDegree_polP2
  have hQ : (polT3 - C 3 * polP2 + C 10).totalDegree ≤ 2 :=
    td_add (td_sub totalDegree_polT3 h3P) (td_C 10 2)
  have h4Q : (C 4 * (polT3 - C 3 * polP2 + C 10)).totalDegree ≤ 2 := td_mul (td_C 4 0) hQ
  have h7 : (polP2 - C 7).totalDegree ≤ 1 := td_sub totalDegree_polP2 (td_C 7 1)
  have h9 : (polP2 - C 9).totalDegree ≤ 1 := td_sub totalDegree_polP2 (td_C 9 1)
  have h11 : (polP2 - C 11).totalDegree ≤ 1 := td_sub totalDegree_polP2 (td_C 11 1)
  have h37 : (C 3 * (polP2 - C 7)).totalDegree ≤ 1 := td_mul (td_C 3 0) h7
  have h379 : (C 3 * (polP2 - C 7) * (polP2 - C 9)).totalDegree ≤ 2 := td_mul h37 h9
  have h1 : (colP 5 - 1).totalDegree ≤ 1 := td_sub (totalDegree_colP 5) (by simp)
  have hA : ((colP 5 - 1) * (C 3 * (polP2 - C 7) * (polP2 - C 9)
      - C 4 * (polT3 - C 3 * polP2 + C 10))).totalDegree ≤ 3 := td_mul h1 (td_sub h379 h4Q)
  have hB : (C 4 * (polT3 - C 3 * polP2 + C 10) * (polP2 - C 11)).totalDegree ≤ 3 :=
    td_mul h4Q h11
  unfold polF
  exact td_mul (totalDegree_vx 5 6) (td_add hA hB)

/-! ### `f` se anula en `Π_{(3^5)}` -/

/-- Una suma sobre `A` de una función de la etiqueta se agrupa por etiquetas. -/
lemma suma_fibras {K : Type*} [Fintype K] [DecidableEq K] (g : Fin 15 → K) (φ : K → ℤ) :
    ∑ j ∈ conjA, φ (g j) = ∑ k, (cuenta g k : ℤ) * φ k := by
  rw [← Finset.sum_fiberwise' conjA g φ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

/-- La comprobación finita: si cinco bloques contienen `n₀, …, n₄ ≤ 3` elementos de `A`
(`∑ nᵢ = 5`) y el bloque de `5` y `6` contiene `l ≤ 1`, el corchete de `f` se anula. -/
theorem comprobacion : ∀ n₀ n₁ n₂ n₃ n₄ : Fin 4,
    n₀.val + n₁.val + n₂.val + n₃.val + n₄.val = 5 →
    ∀ l : Fin 2, (l.val = n₀.val ∨ l.val = n₁.val ∨ l.val = n₂.val ∨ l.val = n₃.val
        ∨ l.val = n₄.val) →
      psi ((n₀.val : ℤ) * (n₀.val : ℤ) + (n₁.val : ℤ) * (n₁.val : ℤ) + (n₂.val : ℤ) * (n₂.val : ℤ)
          + (n₃.val : ℤ) * (n₃.val : ℤ) + (n₄.val : ℤ) * (n₄.val : ℤ))
        ((n₀.val : ℤ) * (n₀.val : ℤ) ^ 2 + (n₁.val : ℤ) * (n₁.val : ℤ) ^ 2
          + (n₂.val : ℤ) * (n₂.val : ℤ) ^ 2 + (n₃.val : ℤ) * (n₃.val : ℤ) ^ 2
          + (n₄.val : ℤ) * (n₄.val : ℤ) ^ 2) (l.val : ℤ) = 0 := by
  decide +kernel

/-- `f` vale cero en el punto de todo etiquetado `[15] → [5]` con fibras de tamaño tres. -/
lemma valor_eq_zero (g : Fin 15 → Fin 5) (hg : ∀ k, (univ.filter fun i => g i = k).card = 3) :
    valor g = 0 := by
  unfold valor
  by_cases h56 : g 5 = g 6
  swap
  · rw [ite_eq_right h56, zero_mul]
  rw [ite_eq_left h56, one_mul]
  have hs2 : s2 g = ∑ k, (cuenta g k : ℤ) * (cuenta g k : ℤ) :=
    suma_fibras g fun k => (cuenta g k : ℤ)
  have hs3 : s3 g = ∑ k, (cuenta g k : ℤ) * (cuenta g k : ℤ) ^ 2 :=
    suma_fibras g fun k => (cuenta g k : ℤ) ^ 2
  have hsum : ∑ k, cuenta g k = 5 :=
    (Finset.card_eq_sum_card_fiberwise (f := g) (s := conjA) (t := univ)
      (fun _ _ => Finset.mem_coe.2 (mem_univ _))).symm
  have hle : ∀ k, cuenta g k < 4 := by
    intro k
    have h := Finset.card_le_card
      (Finset.filter_subset_filter (fun a => g a = k) (subset_univ conjA))
    rw [hg k] at h
    exact Nat.lt_succ_of_le h
  -- el bloque de `5` y `6` contiene a lo sumo un elemento de `A`
  have hl : cuenta g (g 5) < 2 := by
    have hsub : (conjA.filter fun a => g a = g 5) ⊆
        ((univ.filter fun a => g a = g 5).erase 5).erase 6 := by
      intro a ha
      rw [mem_filter] at ha
      rw [mem_erase, mem_erase, mem_filter]
      refine ⟨?_, ?_, mem_univ _, ha.2⟩
      · rintro rfl
        exact absurd ha.1 (by decide)
      · rintro rfl
        exact absurd ha.1 (by decide)
    have h5 : (5 : Fin 15) ∈ univ.filter fun a => g a = g 5 := by simp
    have h6 : (6 : Fin 15) ∈ (univ.filter fun a => g a = g 5).erase 5 := by
      rw [mem_erase, mem_filter]
      exact ⟨by decide, mem_univ _, h56.symm⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem h6, Finset.card_erase_of_mem h5, hg] at h
    exact Nat.lt_succ_of_le h
  rw [Fin.sum_univ_five] at hs2 hs3 hsum
  rw [hs2, hs3]
  refine comprobacion ⟨_, hle 0⟩ ⟨_, hle 1⟩ ⟨_, hle 2⟩ ⟨_, hle 3⟩ ⟨_, hle 4⟩ hsum ⟨_, hl⟩ ?_
  change cuenta g (g 5) = cuenta g 0 ∨ cuenta g (g 5) = cuenta g 1 ∨ cuenta g (g 5) = cuenta g 2
    ∨ cuenta g (g 5) = cuenta g 3 ∨ cuenta g (g 5) = cuenta g 4
  have hk : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  rcases hk (g 5) with h | h | h | h | h <;> simp [h]

/-! ### Los `128` puntos de `Π_{(5^3)}` y el funcional alternado -/

/-- El etiquetado base: bloques `{0,1,2,5,6}`, `{3,4,7,8,9}` y `{10,…,14}`. -/
def g0 : Fin 15 → Fin 3 := ![0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2]

/-- El etiquetado base compuesto con la involución `w ↔ w + 7` (`0 ≤ w ≤ 6`; el `14` queda
fijo). -/
def g1 : Fin 15 → Fin 3 := ![1, 1, 1, 2, 2, 2, 2, 0, 0, 0, 1, 1, 0, 0, 2]

/-- `g1` es `g0` tras intercambiar `w ↔ w + 7` (`0 ≤ w ≤ 6`), y coinciden en `14`. Solo
documenta la definición de `g1`: la prueba no lo usa. -/
theorem g1_eq :
    (∀ v : Fin 15, v.val < 7 → g1 v = g0 (v + 7) ∧ g1 (v + 7) = g0 v) ∧ g1 14 = g0 14 := by
  decide

/-- El etiquetado de máscara `s`: el base tras intercambiar `w ↔ w + 7` para cada bit `w` de
`s` (el elemento `v` usa el bit `v mod 7`; para `v = 14` da igual, porque `g1 14 = g0 14`). -/
def etq (s : ℕ) (v : Fin 15) : Fin 3 := if s.testBit (v.val % 7) then g1 v else g0 v

/-- El signo `(-1)^{número de bits de s}` (bits `0, …, 6`). -/
def signo (s : ℕ) : ℤ := ∏ w ∈ range 7, if s.testBit w then -1 else 1

/-- Los `128` etiquetados tienen fibras de tamaño cinco. -/
theorem etq_fibras : ∀ s < 128, ∀ k : Fin 3, (univ.filter fun v => etq s v = k).card = 5 := by
  decide +kernel

/-- Voltear el bit `w` de la máscara es una involución sin puntos fijos de `{0, …, 127}` que
cambia el signo. -/
theorem voltear : ∀ w < 7, ∀ s < 128,
    s ^^^ 2 ^ w < 128 ∧ (s ^^^ 2 ^ w) ^^^ 2 ^ w = s ∧ s ^^^ 2 ^ w ≠ s ∧
      signo (s ^^^ 2 ^ w) = -signo s := by
  decide +kernel

/-- Voltear el bit `w` no cambia la etiqueta de los elementos fuera de `{w, w + 7}`. -/
lemma etq_xor {s w : ℕ} {v : Fin 15} (h : v.val % 7 ≠ w) : etq (s ^^^ 2 ^ w) v = etq s v := by
  unfold etq
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  simp [Ne.symm h]

/-- La suma alternada sobre los `128` puntos de un monomio de grado `≤ 3` es cero. -/
lemma suma_alternada_monomio (m : Pares 15 →₀ ℕ) (hm : m.degree < 4) :
    ∑ s ∈ range 128, (signo s : ℂ) * ∏ e ∈ m.support, ptEtq (etq s) e ^ m e = 0 := by
  classical
  -- clases módulo `7` de los elementos que toca el monomio
  let U : Finset ℕ := m.support.biUnion fun e => e.val.image fun v => v.val % 7
  have hsupp : m.support.card ≤ 3 := by
    have h1 : m.support.card ≤ m.degree := by
      rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun e he => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 he)
    omega
  have hU : U.card ≤ 6 :=
    calc U.card ≤ ∑ e ∈ m.support, (e.val.image fun v => v.val % 7).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ m.support, 2 :=
          Finset.sum_le_sum fun e _ => Finset.card_image_le.trans e.property.le
      _ = m.support.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 6 := by omega
  obtain ⟨w, hw7, hwU⟩ : ∃ w < 7, w ∉ U := by
    by_contra h
    have hsub : range 7 ⊆ U := fun w hw => by
      by_contra hwU
      exact h ⟨w, mem_range.1 hw, hwU⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  have hagree : ∀ s, ∀ e ∈ m.support, ptEtq (etq (s ^^^ 2 ^ w)) e = ptEtq (etq s) e := by
    intro s e he
    refine ptEtq_congr e fun v hv => etq_xor fun hvw => hwU ?_
    rw [← hvw]
    exact Finset.mem_biUnion.2 ⟨e, he, Finset.mem_image_of_mem _ hv⟩
  refine Finset.sum_involution (fun s _ => s ^^^ 2 ^ w) ?_ ?_ ?_ ?_
  · intro s hs
    have hprod : ∏ e ∈ m.support, ptEtq (etq (s ^^^ 2 ^ w)) e ^ m e =
        ∏ e ∈ m.support, ptEtq (etq s) e ^ m e :=
      Finset.prod_congr rfl fun e he => by rw [hagree s e he]
    rw [(voltear w hw7 s (mem_range.1 hs)).2.2.2, hprod]
    push_cast
    ring
  · intro s hs _
    exact (voltear w hw7 s (mem_range.1 hs)).2.2.1
  · intro s hs
    exact mem_range.2 (voltear w hw7 s (mem_range.1 hs)).1
  · intro s hs
    exact (voltear w hw7 s (mem_range.1 hs)).2.1

/-- El funcional alternado: suma con signo de las evaluaciones en los `128` puntos. -/
noncomputable def mu (p : MvPolynomial (Pares 15) ℂ) : ℂ :=
  ∑ s ∈ range 128, (signo s : ℂ) * eval (ptEtq (etq s)) p

lemma mu_sub (p q : MvPolynomial (Pares 15) ℂ) : mu (p - q) = mu p - mu q := by
  simp only [mu, map_sub, mul_sub, Finset.sum_sub_distrib]

/-- `mu` anula los polinomios de grado `≤ 3`. -/
lemma mu_bajo (p : MvPolynomial (Pares 15) ℂ) (hp : ∀ m ∈ p.support, m.degree < 4) :
    mu p = 0 := by
  simp only [mu, eval_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := suma_alternada_monomio m (hp m hm)
  calc ∑ s ∈ range 128, (signo s : ℂ) * (p.coeff m * ∏ e ∈ m.support, ptEtq (etq s) e ^ m e)
      = p.coeff m * ∑ s ∈ range 128, (signo s : ℂ) * ∏ e ∈ m.support, ptEtq (etq s) e ^ m e := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = 0 := by rw [h, mul_zero]

/-- `mu` anula `I(Π_{(5^3)})`: los `128` puntos están en `Π_{(5^3)}`. -/
lemma mu_ideal (F : MvPolynomial (Pares 15) ℂ)
    (hF : F ∈ vanishingIdeal ℂ (puntosDeForma 15 (Multiset.replicate 3 5))) : mu F = 0 := by
  refine Finset.sum_eq_zero fun s hs => ?_
  have h : eval (ptEtq (etq s)) F = 0 :=
    (mem_vanishingIdeal_iff.1 hF) _ (ptEtq_mem_forma _ (etq_fibras s (mem_range.1 hs)))
  rw [h, mul_zero]

/-- La suma alternada de los valores de `f` en los `128` puntos. -/
theorem suma_valor : ∑ s ∈ range 128, signo s * valor (etq s) = -432 := by
  decide +kernel

lemma mu_polF : mu polF = -432 := by
  have h : mu polF = ((∑ s ∈ range 128, signo s * valor (etq s) : ℤ) : ℂ) := by
    simp only [mu, eval_polF]
    push_cast
    rfl
  rw [h, suma_valor]
  norm_num

/-! ### Refutación -/

/-- **`conj:contain` es falsa** para `a = 5`, `b = 3`: `f ∈ I(Π_{(3^5)})` es no nulo y su
componente de grado máximo no está en `gr I(Π_{(5^3)})`. -/
theorem refutacion : ¬ Conjetura := by
  intro hconj
  have hle : gr (vanishingIdeal ℂ (puntosDeForma 15 (Multiset.replicate 5 3))) ≤
      gr (vanishingIdeal ℂ (puntosDeForma 15 (Multiset.replicate 3 5))) :=
    hconj 5 3 (by norm_num) (by norm_num)
  have hfX : polF ∈ vanishingIdeal ℂ (puntosDeForma 15 (Multiset.replicate 5 3)) := by
    rw [mem_vanishingIdeal_iff]
    rintro x ⟨π, hπ, rfl⟩
    obtain ⟨g, hg, hpt⟩ := punto_eq_ptEtq_of_forma π hπ
    rw [hpt]
    change eval (ptEtq g) polF = 0
    rw [eval_polF, valor_eq_zero g hg, Int.cast_zero]
  have hμ : mu polF ≠ 0 := by
    rw [mu_polF]
    norm_num
  have hf0 : polF ≠ 0 := by
    intro h
    apply hμ
    rw [h]
    simp [mu]
  have hmem : homogeneousComponent polF.totalDegree polF ∈
      gr (vanishingIdeal ℂ (puntosDeForma 15 (Multiset.replicate 5 3))) :=
    Ideal.subset_span ⟨polF, hfX, hf0, rfl⟩
  exact no_mem_gr mu 4 mu_sub mu_ideal mu_bajo totalDegree_polF hμ (hle hmem)

end Conjeturas.Arxiv26021262301
