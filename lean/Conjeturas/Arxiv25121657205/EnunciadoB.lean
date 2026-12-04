import Mathlib

namespace Conjeturas.Arxiv25121657205.B

open Polynomial

noncomputable section

/-! ### Polítopos simétricos de aristas y polinomio `h^*` -/

/-- Inclusión `ℤⁿ → ℝⁿ`. -/
def toR {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ := fun k => (z k : ℝ)

/-- El vector reticular `e_u - e_v ∈ ℤⁿ`. -/
def eDiff {n : ℕ} (u v : Fin n) : Fin n → ℤ := Pi.single u 1 - Pi.single v 1

/-- Polítopo simétrico de aristas `P_H = conv{±(e_u - e_v) : uv ∈ E(H)} ⊆ ℝⁿ`
(ambos signos aparecen porque `H.Adj` es simétrica). -/
def symEdgePolytope {n : ℕ} (H : SimpleGraph (Fin n)) : Set (Fin n → ℝ) :=
  convexHull ℝ {x | ∃ u v, H.Adj u v ∧ x = toR (eDiff u v)}

/-- `|mP ∩ ℤⁿ|`. -/
def ehrhartCount {n : ℕ} (P : Set (Fin n → ℝ)) (m : ℕ) : ℕ :=
  Set.ncard {z : Fin n → ℤ | ∃ x ∈ P, toR z = (m : ℝ) • x}

/-- `h^*_P(t) = (1-t)^n · Σ_{m ≥ 0} |mP ∩ ℤⁿ| t^m` (serie formal), es decir,
`Σ_{m ≥ 0} |mP ∩ ℤⁿ| t^m = h^*_P(t) / (1-t)^n`. -/
def hStar {n : ℕ} (P : Set (Fin n → ℝ)) : PowerSeries ℤ :=
  (1 - PowerSeries.X) ^ n * PowerSeries.mk (fun m => (ehrhartCount P m : ℤ))

/-! ### Grafos 2-conexos -/

/-- `G` es 2-conexo (por vértices): tiene al menos 3 vértices, es conexo y sigue siéndolo
al quitar cualquier vértice. -/
def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected

/-! ### Facetas visibles, triangulaciones unimodulares, alturas -/

/-- Unión de las facetas del polítopo `P` visibles desde `p`. Una faceta es una cara expuesta
`F = {x ∈ P | ⟪a, x⟫ = b}` (con `⟪a, x⟫ ≤ b` en todo `P`) de dimensión `dim P - 1`; es
visible desde `p` si `p` está estrictamente más allá del hiperplano soporte: `⟪a, p⟫ > b`. -/
def visibleRegion {n : ℕ} (P : Set (Fin n → ℝ)) (p : Fin n → ℝ) : Set (Fin n → ℝ) :=
  ⋃₀ {F | ∃ (a : Fin n → ℝ) (b : ℝ), (∀ x ∈ P, a ⬝ᵥ x ≤ b) ∧ F = {x | x ∈ P ∧ a ⬝ᵥ x = b} ∧
      Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ P) ∧
      b < a ⬝ᵥ p}

/-- `Γ` es el conjunto de símplices maximales (dados por sus conjuntos de vértices, puntos
de `ℤⁿ`) de una triangulación unimodular, pura de dimensión `d`, del conjunto `R`:
* cada `S ∈ Γ` es un `d`-símplice reticular (`d + 1` vértices afínmente independientes);
* cada `S ∈ Γ` es unimodular: todo punto reticular de `aff(S)` es combinación afín entera
  de los vértices de `S` (i.e. los vectores `s - s₀` son base de `ℤⁿ ∩ lin(S - s₀)`);
* los símplices se cortan en caras comunes: `conv S ∩ conv T = conv (S ∩ T)`;
* la unión de los símplices es `R`. -/
def IsUnimodularTriangulation {n : ℕ} (d : ℕ) (R : Set (Fin n → ℝ))
    (Γ : Finset (Finset (Fin n → ℤ))) : Prop :=
  (∀ S ∈ Γ, S.card = d + 1 ∧ AffineIndependent ℝ (fun s : S => toR (s : Fin n → ℤ))) ∧
  (∀ S ∈ Γ, ∀ z : Fin n → ℤ, toR z ∈ affineSpan ℝ (toR '' (S : Set (Fin n → ℤ))) →
      ∃ c : (Fin n → ℤ) → ℤ, ∑ s ∈ S, c s = 1 ∧ ∑ s ∈ S, c s • s = z) ∧
  (∀ S ∈ Γ, ∀ T ∈ Γ,
      convexHull ℝ (toR '' (S : Set (Fin n → ℤ))) ∩ convexHull ℝ (toR '' (T : Set (Fin n → ℤ)))
        = convexHull ℝ (toR '' ((S ∩ T : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)))) ∧
  (⋃ S ∈ Γ, convexHull ℝ (toR '' (S : Set (Fin n → ℤ)))) = R

/-- Distancia reticular del punto reticular `p` a `aff(S)`: el menor valor positivo de
`⟪f, p⟫ - ⟪f, s⟫` con `f ∈ ℤⁿ` constante sobre `S` (todos esos valores forman `dℤ`, con `d`
la distancia reticular). -/
def latticeDist {n : ℕ} (p : Fin n → ℤ) (S : Finset (Fin n → ℤ)) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ f : Fin n → ℤ, ∀ s ∈ S, f ⬝ᵥ (p - s) = (d : ℤ)}

/-- Polinomio `h` del complejo simplicial generado por los símplices `𝓕` (las caras son los
subconjuntos de elementos de `𝓕`, incluido `∅` si `𝓕 ≠ ∅`), con `N = d + 1`:
`h(t) = Σ_{caras T} t^{|T|} (1-t)^{N-|T|} = Σ_i f_{i-1} t^i (1-t)^{N-i}`.
Si `𝓕 = ∅` (complejo vacío) da `0`. -/
def hPoly {n : ℕ} (N : ℕ) (𝓕 : Finset (Finset (Fin n → ℤ))) : ℤ[X] :=
  ∑ T ∈ 𝓕.biUnion Finset.powerset, X ^ T.card * (1 - X) ^ (N - T.card)

/-- Para una altura `h = h_s`:
`q_s(t) = (h_{Γ_s}(t) - h_{Γ_{s-1}}(t)) · Σ_{r=0}^{h_s-1} t^r`, donde `Γ_s` está generado por
los símplices maximales de altura `≥ h_s` y `Γ_{s-1}` por los de altura `> h_s`
(i.e. `≥ h_{s-1}`; para `s = 1` no hay ninguno y se obtiene `h_{Γ_0} = 0`). -/
def qPoly {n : ℕ} (p : Fin n → ℤ) (Γ : Finset (Finset (Fin n → ℤ))) (h : ℕ) : ℤ[X] :=
  (hPoly (n - 1) (Γ.filter (fun S => h ≤ latticeDist p S)) -
      hPoly (n - 1) (Γ.filter (fun S => h < latticeDist p S))) *
    ∑ r ∈ Finset.range h, X ^ r

/-- **Conjetura** (arXiv 2512.16572). Enunciado original:
"Let `G` be a 2-connected graph, let `ij` be any edge of `G`. Then
`h^*_{P_G}(t) - h^*_{P_{G∖ij}}(t) = 2t Σ_{s=1}^{k} ((h_{Γ_s}(t) - h_{Γ_{s-1}}(t)) Σ_{r=0}^{h_s-1} t^r)`,
where we set `h_{Γ_0}(t) := 0`. Moreover, for every `s = 1, …, k` the polynomial
`(h_{Γ_s}(t) - h_{Γ_{s-1}}(t)) Σ_{r=0}^{h_s-1} t^r` is palindromic, with nonnegative
coefficients and with the same center as the left hand side."

Formalización:
* `G : SimpleGraph (Fin n)`, `n ≥ 3`, 2-conexo (`IsTwoConnected`); `ij` es una arista
  (`G.Adj i j`), `G ∖ ij = G.deleteEdges {s(i, j)}` y `e_{ij} = eDiff i j = e_i - e_j`.
* `P_H = symEdgePolytope H ⊆ ℝⁿ`; `h^*_{P_H}` es `hStar (P_H)`, la serie
  `(1-t)^n Σ_m |mP_H ∩ ℤⁿ| t^m`; la igualdad (a) se enuncia en `ℤ[[t]]`.
* `Γ` recorre TODAS las triangulaciones unimodulares del subcomplejo de `∂P_{G∖ij}` formado
  por las facetas visibles desde `e_{ij}`, representadas por sus símplices maximales
  (`(n-2)`-símplices); su soporte es `visibleRegion P_{G∖ij} e_{ij}`.
* `h_σ = latticeDist e_{ij} σ` (distancia reticular de `e_{ij}` a `aff σ`); el conjunto de
  alturas `{h_1 > ⋯ > h_k}` es `Γ.image (latticeDist e_{ij})`, y la suma sobre `s = 1..k`
  se escribe como suma sobre ese conjunto (`h = h_s`); `qPoly e_{ij} Γ h_s = q_s`.
* `h_Δ(t) = Σ_{i=0}^{n-1} f_{i-1}(Δ) t^i (1-t)^{n-1-i}` (`hPoly (n-1)`).
* "Mismo centro que el lado izquierdo": el lado izquierdo cumple `p(t) = t^{n-1} p(1/t)`
  (centro `(n-1)/2`); como el sumando correspondiente de la derecha es `t·q_s(t)` (el factor
  `t` desplaza el centro en 1, y la lectura literal para `q_s` contradice (a), p.ej. con
  `G = K₃`), se exige `q_s(t) = t^{n-3} q_s(1/t)`, i.e. `coeff_m q_s = coeff_{n-3-m} q_s`
  para `m ≤ n-3` y `coeff_m q_s = 0` para `m > n-3`. -/
def Conjetura : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (i j : Fin n) (Γ : Finset (Finset (Fin n → ℤ))),
    3 ≤ n → IsTwoConnected G → G.Adj i j →
    IsUnimodularTriangulation (n - 2)
      (visibleRegion (symEdgePolytope (G.deleteEdges {s(i, j)})) (toR (eDiff i j))) Γ →
    (hStar (symEdgePolytope G) - hStar (symEdgePolytope (G.deleteEdges {s(i, j)})) =
        ((2 * X * ∑ h ∈ Γ.image (latticeDist (eDiff i j)), qPoly (eDiff i j) Γ h : ℤ[X]) :
          PowerSeries ℤ)) ∧
    ∀ h ∈ Γ.image (latticeDist (eDiff i j)),
      (∀ m, 0 ≤ (qPoly (eDiff i j) Γ h).coeff m) ∧
      ∀ m, (qPoly (eDiff i j) Γ h).coeff m =
        if m ≤ n - 3 then (qPoly (eDiff i j) Γ h).coeff (n - 3 - m) else 0

end

end Conjeturas.Arxiv25121657205.B
