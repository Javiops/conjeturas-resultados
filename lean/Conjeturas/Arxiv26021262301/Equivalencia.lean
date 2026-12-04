import Conjeturas.Arxiv26021262301.Enunciado
import Conjeturas.Arxiv26021262301.EnunciadoB

namespace Conjeturas.Arxiv26021262301

/-- Los índices `Pares n` y `B.Par n` son el mismo tipo (ambos son abreviaturas del mismo
subtipo de `Finset (Fin n)`), y los dos puntos `z(π)` coinciden definicionalmente. -/
theorem punto_eq {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    punto π = B.punto π := rfl

/-- Los dos conjuntos `Π_λ` coinciden: uno es la imagen por `punto` de las particiones de forma
`forma` y el otro es el conjunto de los `z` de la forma `punto π` con `π` de forma `forma`. -/
theorem puntosDeForma_eq (n : ℕ) (forma : Multiset ℕ) :
    puntosDeForma n forma = B.puntosForma n forma := by
  ext z
  constructor
  · rintro ⟨π, hπ, rfl⟩
    exact ⟨π, hπ, punto_eq π⟩
  · rintro ⟨π, hπ, rfl⟩
    exact ⟨π, hπ, punto_eq π⟩

/-- Los dos `gr` coinciden definicionalmente (`B.tau f` es por definición
`MvPolynomial.homogeneousComponent f.totalDegree f`). -/
theorem gr_eq {σ : Type*} (I : Ideal (MvPolynomial σ ℂ)) : gr I = B.gr I := rfl

/-- Las dos formalizaciones son equivalentes: los objetos coinciden y la hipótesis adicional
`0 < a` de `B.Conjetura` se sigue de `0 < b` y `b ≤ a`. -/
theorem equivalencia : Conjetura ↔ B.Conjetura := by
  constructor
  · intro h a b _ hb hab
    have key := h a b hb hab
    rw [puntosDeForma_eq, puntosDeForma_eq, gr_eq, gr_eq] at key
    exact key
  · intro h a b hb hab
    have key := h a b (lt_of_lt_of_le hb hab) hb hab
    rw [puntosDeForma_eq, puntosDeForma_eq, gr_eq, gr_eq]
    exact key

end Conjeturas.Arxiv26021262301
