import Conjeturas.Arxiv26061109402.Enunciado
import Conjeturas.Arxiv26061109402.EnunciadoB

/-!
# Equivalencia de las dos formalizaciones de la conjetura de Blachar–Pajot–Salez

Las definiciones de `Δ`, `Γ`, `Γ₂`, `CD(κ,n)` y `CD(κ,∞)` de `Enunciado.lean` y de
`EnunciadoB.lean` son término a término las mismas (solo cambian los nombres), así que las
condiciones de curvatura coinciden por definición (`cdInfinito_iff`, `cd_iff`).

La única diferencia entre los enunciados es la hipótesis `0 < d`, presente solo en
`B.Conjetura`. Para `d = 0` la conclusión de `Conjetura` se sigue de la hipótesis sin usar nada
del grafo: con `x / 0 = 0`, la condición `CD(0, 0)` es literalmente `CD(0, ∞)`
(`cd_cero_of_cdInfinito`).
-/

namespace Conjeturas.Arxiv26061109402

section Curvatura

variable {V : Type} (G : SimpleGraph V) [G.LocallyFinite]

/-- Las dos versiones de `CD(κ, ∞)` son la misma proposición. -/
theorem cdInfinito_iff (κ : ℝ) : CDInfinito G κ ↔ B.CDInfty G κ := Iff.rfl

/-- Las dos versiones de `CD(κ, n)` son la misma proposición. -/
theorem cd_iff (κ n : ℝ) : CD G κ n ↔ B.CD G κ n := Iff.rfl

/-- Con `x / 0 = 0`, `CD(κ, 0)` se sigue de `CD(κ, ∞)`. -/
theorem cd_cero_of_cdInfinito {κ : ℝ} (h : CDInfinito G κ) : CD G κ 0 := by
  intro o f
  simpa using h o f

end Curvatura

theorem equivalencia : Conjetura ↔ B.Conjetura := by
  constructor
  · intro h V G _ d _ hreg hcd
    exact (cd_iff G 0 d).1 (h V G d hreg ((cdInfinito_iff G 0).2 hcd))
  · intro h V G _ d hreg hcd
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa using cd_cero_of_cdInfinito G hcd
    · exact (cd_iff G 0 d).2 (h V G d hd hreg ((cdInfinito_iff G 0).1 hcd))

end Conjeturas.Arxiv26061109402
