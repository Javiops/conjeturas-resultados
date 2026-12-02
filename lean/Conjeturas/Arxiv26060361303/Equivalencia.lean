import Conjeturas.Arxiv26060361303.Enunciado
import Conjeturas.Arxiv26060361303.EnunciadoB

/-!
# Equivalencia de las dos formalizaciones de la conjetura de Zou (arXiv 2606.03613)

`IsTownFamily` y `B.EsFamiliaTown` tienen literalmente el mismo cuerpo, así que `maxTown` y
`B.mTown` son definicionalmente iguales (`maxTown_eq_mTown`). La única diferencia entre los dos
enunciados es cómo se escribe la cota `a ≤ k - 1` del artículo: `a < k` en `Conjetura` y
`a ≤ k - 1` (resta natural) en `B.Conjetura`. Ambas son equivalentes porque `2 ≤ k` (basta
`1 ≤ k`, que hace exacta la resta `k - 1`).
-/

namespace Conjeturas.Arxiv26060361303

/-- Las dos nociones de familia `(a,b)`-town (mod `k`) coinciden. -/
theorem isTownFamily_iff_esFamiliaTown (k a b : ℕ) {n : ℕ} (𝓕 : Finset (Finset (Fin n))) :
    IsTownFamily k a b 𝓕 ↔ B.EsFamiliaTown k a b 𝓕 := Iff.rfl

/-- Las dos definiciones de `m_{k,n}(a,b)` coinciden. -/
theorem maxTown_eq_mTown (k n a b : ℕ) : maxTown k n a b = B.mTown k n a b := rfl

theorem equivalencia : Conjetura ↔ B.Conjetura := by
  constructor
  · intro h k n a hk hkn ha hkan
    rw [← maxTown_eq_mTown]
    exact h k n a hk hkn (by omega) hkan
  · intro h k n a hk hkn ha hkan
    rw [maxTown_eq_mTown]
    exact h k n a hk hkn (by omega) hkan

end Conjeturas.Arxiv26060361303
