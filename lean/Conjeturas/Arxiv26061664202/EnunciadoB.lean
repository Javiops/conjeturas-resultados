import Mathlib

namespace Conjeturas.Arxiv26061664202.B

/-- Norma tropical en `ℝⁿ`.

Se identifica `ℝⁿ` con el toro proyectivo tropical `ℝ^{n+1}/ℝ𝟏` mediante
`(x₁,…,xₙ) ↦ [(0,x₁,…,xₙ)]`; la norma tropical es
`‖x‖_tr = max_{0≤i≤n} xᵢ - min_{0≤i≤n} xᵢ` con `x₀ := 0`.
Aquí `Matrix.vecCons 0 x : Fin (n+1) → ℝ` es exactamente el vector `(0, x₁, …, xₙ)`
(índice `0 ↦ 0`, índice `i.succ ↦ x i`), y `Finset.univ.sup'` / `Finset.univ.inf'`
son su máximo y su mínimo (el conjunto de índices `Fin (n+1)` nunca es vacío). -/
noncomputable def normaTropical {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Matrix.vecCons (0 : ℝ) x) -
    Finset.univ.inf' Finset.univ_nonempty (Matrix.vecCons (0 : ℝ) x)

/-- Un conjunto `S ⊆ ℝⁿ` (finito o no) es equilátero para la norma tropical si existe
`d > 0` tal que `‖p - q‖_tr = d` para todos `p, q ∈ S` distintos. -/
def EsEquilatero {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → normaTropical (p - q) = d

/-- **Conjetura (dimensión equilátera tropical).** Enunciado original:

> The tropical equilateral dimension of `ℝⁿ` is
> `e_tr(ℝⁿ) = binom(n+1, ⌊(n+1)/2⌋)`.

donde `e_tr(ℝⁿ)` es el cardinal máximo de un conjunto equilátero en `(ℝⁿ, ‖·‖_tr)`.

Formalización:
* `ℝⁿ` es `Fin n → ℝ`, identificado con el toro proyectivo tropical `ℝ^{n+1}/ℝ𝟏`
  vía `x ↦ [(0, x)]`; la distancia tropical entre `p` y `q` es
  `normaTropical (p - q) = max(0, p - q) - min(0, p - q)` (máximo y mínimo de las
  coordenadas de `(0, p - q) ∈ ℝ^{n+1}`), que es la distancia
  `max_i (u_i - v_i) - min_i (u_i - v_i)` entre las clases `u = [(0,p)]`, `v = [(0,q)]`.
* "conjunto equilátero" es `EsEquilatero` (sobre subconjuntos arbitrarios de `ℝⁿ`).
* "cardinal máximo" se expresa con `IsGreatest` sobre el conjunto de los cardinales
  `S.encard ∈ ℕ∞` de los conjuntos equiláteros `S`: existe un conjunto equilátero con
  exactamente `binom(n+1, ⌊(n+1)/2⌋)` puntos, y todo conjunto equilátero (incluso uno
  infinito, que tendría `encard = ⊤`) tiene a lo sumo esa cantidad de puntos.
* `⌊(n+1)/2⌋` es la división natural `(n + 1) / 2`, que en `ℕ` es la parte entera.
* Se cuantifica sobre todo `n ≥ 1` (para `n = 0` ambos lados valdrían `1`). -/
def Conjetura : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    IsGreatest {k : ℕ∞ | ∃ S : Set (Fin n → ℝ), EsEquilatero S ∧ S.encard = k}
      (Nat.choose (n + 1) ((n + 1) / 2) : ℕ∞)

end Conjeturas.Arxiv26061664202.B
