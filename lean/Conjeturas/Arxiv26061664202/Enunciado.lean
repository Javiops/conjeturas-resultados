import Mathlib

namespace Conjeturas.Arxiv26061664202

/-- Representante en `ℝ^{n+1}` de un punto `x = (x₁, …, xₙ) ∈ ℝ^n`: el vector
`(0, x₁, …, xₙ)`. Corresponde a la identificación de `ℝ^n` con el toro proyectivo
tropical `ℝ^{n+1}/ℝ𝟏` mediante `x ↦ [(0, x₁, …, xₙ)]`, es decir, se fija `x₀ := 0`
(la coordenada `0` de `Fin (n + 1)` es `x₀`, y la coordenada `i.succ` es `x_{i+1}`). -/
def levantar {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons 0 x

/-- Norma tropical en `ℝ^n`:
`‖x‖_tr = max_{0 ≤ i ≤ n} x_i − min_{0 ≤ i ≤ n} x_i` con `x₀ := 0`
(equivalentemente `max {|x_i| (1 ≤ i ≤ n), |x_i − x_j| (1 ≤ i < j ≤ n)}`).
El máximo y el mínimo se toman sobre el conjunto finito y no vacío de índices
`Fin (n + 1)` con `Finset.sup'` y `Finset.inf'`. -/
noncomputable def normaTropical {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (levantar x) -
    Finset.univ.inf' Finset.univ_nonempty (levantar x)

/-- Un conjunto `S ⊆ ℝ^n` es equilátero (para la norma tropical) si existe `d > 0` tal que
`‖p − q‖_tr = d` para todo par de puntos distintos `p, q ∈ S`.
Se admite cualquier conjunto (también infinito); los conjuntos con a lo sumo un punto son
equiláteros de forma vacua, lo que no afecta al máximo. -/
def EsEquilatero {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → normaTropical (p - q) = d

/-- **Conjetura (arXiv 2606.16642, `conj:edim`).** Enunciado original:

> The tropical equilateral dimension of $\Rn$ is
> $$\eqdim{\Rn} = \binom{n+1}{\lfloor (n+1)/2 \rfloor}.$$

Formalización:
* `ℝ^n` es `Fin n → ℝ`, identificado con el toro proyectivo tropical `ℝ^{n+1}/ℝ𝟏`
  vía `x ↦ [(0, x)]` (ver `levantar`); la distancia tropical entre `p` y `q` es
  `normaTropical (p - q)`, es decir `max_i (p_i − q_i) − min_i (p_i − q_i)` con
  `p₀ = q₀ = 0`.
* La dimensión equilátera tropical `e_tr(ℝ^n)` es el máximo cardinal de un conjunto
  equilátero. Se expresa con `IsGreatest` sobre el conjunto de cardinales
  `Set.encard S ∈ ℕ∞` de los conjuntos equiláteros `S` (un conjunto infinito tendría
  cardinal `⊤`): el valor `C(n+1, ⌊(n+1)/2⌋)` se alcanza y acota a todos los demás.
* `⌊(n+1)/2⌋` es la división entera de `ℕ`, `(n + 1) / 2`, y el binomial es `Nat.choose`.
* Se cuantifica sobre todo `n ≥ 1`. -/
def Conjetura : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    IsGreatest {k : ℕ∞ | ∃ S : Set (Fin n → ℝ), EsEquilatero S ∧ S.encard = k}
      ((Nat.choose (n + 1) ((n + 1) / 2) : ℕ) : ℕ∞)

end Conjeturas.Arxiv26061664202
