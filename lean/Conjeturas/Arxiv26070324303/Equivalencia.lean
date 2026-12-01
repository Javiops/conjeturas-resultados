import Conjeturas.Arxiv26070324303.Enunciado
import Conjeturas.Arxiv26070324303.EnunciadoB

/-!
# Equivalencia de las dos formalizaciones de arXiv 2607.03243 (`conj:spanning.good.cycle`)

Las dos formalizaciones solo difieren en cómo se expresa que un vértice `v` de la copia
`f : G.Copy K_N` es de cambio de color:
* `EsVerticeCambioColor`: hay vecinos `a`, `b` de `v` en `G` con
  `c {f v, f a} ≠ c {f v, f b}`;
* `B.IsColourChangeVertex`: hay aristas `e₁`, `e₂` de `G` que contienen a `v` con
  `c (f e₁) ≠ c (f e₂)`.

Las aristas de `G` que contienen a `v` son exactamente las `s(v, a)` con `G.Adj v a`, y la imagen
de `s(v, a)` por `f.mapEdgeSet` es `s(f v, f a)` (por definición de `Sym2.map`). Así que las dos
nociones coinciden, los conjuntos de `N` buenos coinciden, y `numeroRamseyCambios G q k` y
`B.colourChangeRamsey q k G` son el mismo número. El resto de ambos enunciados (coloraciones,
copias, `sInf`, `cycleGraph n`, cuantificadores `1 ≤ k`, `3 ≤ n`) es idéntico.
-/

namespace Conjeturas.Arxiv26070324303

lemma esVerticeCambioColor_iff {V : Type*} {G : SimpleGraph V} {N q : ℕ}
    (c : ColoracionAristas N q) (f : G.Copy (⊤ : SimpleGraph (Fin N))) (v : V) :
    EsVerticeCambioColor c f v ↔ B.IsColourChangeVertex c f v := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨⟨s(v, a), G.mem_edgeSet.mpr ha⟩, ⟨s(v, b), G.mem_edgeSet.mpr hb⟩,
      Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, h⟩
  · rintro ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩, h₁, h₂, h⟩
    change v ∈ e₁ at h₁
    change v ∈ e₂ at h₂
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp h₁
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp h₂
    exact ⟨a, b, G.mem_edgeSet.mp he₁, G.mem_edgeSet.mp he₂, h⟩

lemma numeroRamseyCambios_eq {V : Type*} [Finite V] (G : SimpleGraph V) (q k : ℕ) :
    numeroRamseyCambios G q k = B.colourChangeRamsey q k G := by
  unfold numeroRamseyCambios B.colourChangeRamsey PropiedadRamsey
  congr 1
  ext N
  refine forall_congr' fun c => exists_congr fun f => ?_
  rw [show {v : V | EsVerticeCambioColor c f v} = {v : V | B.IsColourChangeVertex c f v} from
    Set.ext fun v => esVerticeCambioColor_iff c f v]

theorem equivalencia : Conjetura ↔ B.Conjetura := by
  unfold Conjetura B.Conjetura
  simp only [numeroRamseyCambios_eq]

end Conjeturas.Arxiv26070324303
