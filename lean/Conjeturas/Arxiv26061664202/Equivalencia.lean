import Conjeturas.Arxiv26061664202.Enunciado
import Conjeturas.Arxiv26061664202.EnunciadoB

/-!
# Equivalencia de las dos formalizaciones de la dimensión equilátera tropical

Los dos enunciados coinciden por definición. La única diferencia está en cómo se escribe el
vector `(0, x₁, …, xₙ)`: `Enunciado.lean` usa `levantar x = Fin.cons 0 x` y `EnunciadoB.lean`
usa `Matrix.vecCons 0 x`, que en Mathlib está definido como `Fin.cons 0 x` (`levantar_eq`).
Por tanto las normas tropicales (`normaTropical_eq`) y los conjuntos equiláteros
(`esEquilatero_iff`) son los mismos. En ambos casos el binomial se convierte a `ℕ∞` con el
mismo `Nat.cast`, así que `equivalencia` es `Iff.rfl`.
-/

namespace Conjeturas.Arxiv26061664202

/-- `levantar x` y `Matrix.vecCons 0 x` son el mismo vector `(0, x₁, …, xₙ)`. -/
theorem levantar_eq {n : ℕ} (x : Fin n → ℝ) : levantar x = Matrix.vecCons (0 : ℝ) x := rfl

/-- Las dos normas tropicales coinciden. -/
theorem normaTropical_eq {n : ℕ} (x : Fin n → ℝ) : normaTropical x = B.normaTropical x := rfl

/-- Las dos nociones de conjunto equilátero son la misma proposición. -/
theorem esEquilatero_iff {n : ℕ} (S : Set (Fin n → ℝ)) : EsEquilatero S ↔ B.EsEquilatero S :=
  Iff.rfl

theorem equivalencia : Conjetura ↔ B.Conjetura := Iff.rfl

end Conjeturas.Arxiv26061664202
