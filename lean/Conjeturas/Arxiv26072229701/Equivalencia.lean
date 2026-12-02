import Conjeturas.Arxiv26072229701.Enunciado
import Conjeturas.Arxiv26072229701.EnunciadoB

namespace Conjeturas.Arxiv26072229701

/-! The two formalizations coincide definition by definition, up to renaming:
`direcciones` ↔ `B.direcciones`, `TieneDistMin` ↔ `B.TieneDistanciaMinima`,
`perforar` ↔ `B.pinchar`, `EsExtension` ↔ `B.EsExtension`. The only syntactic difference is in
part (i), where `B` writes `puntosDe p W ⊆ direcciones p T` with
`puntosDe p W = {x | x.submodule ≤ W}`, which unfolds to `∀ P, P.submodule ≤ W → P ∈ …`. -/

theorem direcciones_eq (p : ℕ) [Fact p.Prime] (T : Finset (Fin 4 → ZMod p)) :
    direcciones p T = B.direcciones p T :=
  rfl

theorem tieneDistMin_iff {m : ℕ} {A : Type*} (C : Set (Fin m → A)) (d : ℕ) :
    TieneDistMin C d ↔ B.TieneDistanciaMinima C d :=
  Iff.rfl

theorem perforar_eq {n : ℕ} {A : Type*} (x : Fin (n + 1) → A) :
    perforar x = B.pinchar x :=
  rfl

theorem esExtension_iff {n : ℕ} {A : Type*} (C : Set (Fin n → A)) (d : ℕ)
    (C' : Set (Fin (n + 1) → A)) :
    EsExtension C d C' ↔ B.EsExtension C d C' :=
  Iff.rfl

theorem parteI_iff (p : ℕ) [Fact p.Prime] : ParteI p ↔ B.ParteI p := by
  unfold ParteI B.ParteI
  refine forall_congr' fun T => imp_congr_right fun _ => exists_congr fun W => and_congr_right
    fun _ => ?_
  simp only [B.puntosDe, Set.subset_def, Set.mem_ofPred_eq, direcciones_eq]

theorem parteII_iff (p : ℕ) [Fact p.Prime] : ParteII p ↔ B.ParteII p := by
  unfold ParteII B.ParteII
  simp only [tieneDistMin_iff, esExtension_iff]

theorem equivalencia : Conjetura ↔ B.Conjetura := by
  unfold Conjetura B.Conjetura
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  rw [parteI_iff, parteII_iff]

end Conjeturas.Arxiv26072229701
