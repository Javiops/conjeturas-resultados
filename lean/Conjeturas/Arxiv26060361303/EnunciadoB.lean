import Mathlib

namespace Conjeturas.Arxiv26060361303.B

/-- Familia `(a,b)`-town (mod `k`). El conjunto base `[n] = {1, …, n}` se modela como `Fin n`
(el enunciado es invariante por renombrar los puntos). Una familia `𝓕` de subconjuntos de `[n]`
dos a dos distintos es un `Finset (Finset (Fin n))` (un `Finset` no tiene repeticiones). Es
`(a,b)`-town (mod `k`) si `|F| ≡ a (mod k)` para todo `F ∈ 𝓕` y `|F ∩ F'| ≡ b (mod k)` para
todos `F, F' ∈ 𝓕` distintos. -/
def EsFamiliaTown (k a b : ℕ) {n : ℕ} (𝓕 : Finset (Finset (Fin n))) : Prop :=
  (∀ F ∈ 𝓕, F.card ≡ a [MOD k]) ∧
    ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, F ≠ F' → (F ∩ F').card ≡ b [MOD k]

/-- `m_{k,n}(a,b)`: el tamaño máximo de una familia `(a,b)`-town (mod `k`) de subconjuntos de
`[n]`. El conjunto de tamaños alcanzables es no vacío (la familia vacía es town, por vacuidad) y
está acotado superiormente por `2 ^ n` (número de subconjuntos de `Fin n`), así que el `sSup` en
`ℕ` es un máximo genuino y no el valor basura `0`. (Equivalentemente, es el número de clique del
grafo cuyos vértices son los subconjuntos de `[n]` de tamaño `≡ a (mod k)`, adyacentes cuando su
intersección tiene tamaño `≡ b (mod k)`.) -/
noncomputable def mTown (k n a b : ℕ) : ℕ :=
  sSup {s : ℕ | ∃ 𝓕 : Finset (Finset (Fin n)), EsFamiliaTown k a b 𝓕 ∧ 𝓕.card = s}

/-- **Conjetura (Zou, 2026), arXiv:2606.03613.** Enunciado original:

  "If $n\geq k+a$, then $m_{k,n}(a,a)$ is even."

con las hipótesis generales del artículo: `k ≥ 2`, `n ≥ k` y `0 ≤ a ≤ k - 1` enteros.

Formalización: para todos los naturales `k, n, a` con `2 ≤ k`, `k ≤ n`, `a ≤ k - 1` (como
`2 ≤ k`, la resta natural `k - 1` es exacta; la cota `0 ≤ a` es automática en `ℕ`) y
`k + a ≤ n`, el número `mTown k n a a = m_{k,n}(a,a)` es par. -/
def Conjetura : Prop :=
  ∀ k n a : ℕ, 2 ≤ k → k ≤ n → a ≤ k - 1 → k + a ≤ n → Even (mTown k n a a)

end Conjeturas.Arxiv26060361303.B
