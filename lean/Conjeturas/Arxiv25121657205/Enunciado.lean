import Mathlib

namespace Conjeturas.Arxiv25121657205

/-- El vector `e_u - e_v ∈ ℝⁿ`. -/
noncomputable def vecArista {n : ℕ} (u v : Fin n) : Fin n → ℝ :=
  Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)

/-- Politopo simétrico de aristas `P_H = conv{±(e_u - e_v) : uv ∈ E(H)} ⊂ ℝⁿ`.
Como `H.Adj` es simétrica, tomar `e_u - e_v` para todo par adyacente ordenado `(u, v)`
produce exactamente los puntos `±(e_u - e_v)`. -/
noncomputable def politopoSimetrico {n : ℕ} (H : SimpleGraph (Fin n)) : Set (Fin n → ℝ) :=
  convexHull ℝ {x | ∃ u v, H.Adj u v ∧ x = vecArista u v}

/-- Inclusión `ℤⁿ ↪ ℝⁿ`. -/
def aReal {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ := fun k => (z k : ℝ)

/-- `x ∈ ℝⁿ` es un punto del retículo `ℤⁿ`. -/
def EsEntero {n : ℕ} (x : Fin n → ℝ) : Prop := ∀ k, ∃ z : ℤ, x k = z

/-- Número de puntos reticulares `|mS ∩ ℤⁿ|` de la dilatación `mS = {m • x : x ∈ S}`. -/
noncomputable def ehrhart {n : ℕ} (S : Set (Fin n → ℝ)) (m : ℕ) : ℕ :=
  Set.ncard {z : Fin n → ℤ | ∃ x ∈ S, aReal z = (m : ℝ) • x}

/-- `h^*_{P_H}(t)`, definido por `∑_{m ≥ 0} |mP_H ∩ ℤⁿ| t^m = h^*_{P_H}(t) / (1 - t)^n`,
es decir, como la serie formal `(1 - t)^n · ∑_{m ≥ 0} |mP_H ∩ ℤⁿ| t^m`
(que es un polinomio por el teorema de Ehrhart; no se usa ese hecho en la definición). -/
noncomputable def hEstrella {n : ℕ} (H : SimpleGraph (Fin n)) : PowerSeries ℤ :=
  (1 - PowerSeries.X) ^ n * PowerSeries.mk (fun m => (ehrhart (politopoSimetrico H) m : ℤ))

/-- Unión de las facetas del politopo `P ⊂ ℝⁿ` visibles desde el punto `p`.
Una faceta es `F = {y ∈ P : ⟨a, y⟩ = b}` con `⟨a, y⟩ ≤ b` en todo `P` (hiperplano soporte) y
`dim F = dim P - 1` (dimensiones de las envolventes afines, vía `vectorSpan`); es visible desde
`p` si `p` está estrictamente más allá del hiperplano soporte: `⟨a, p⟩ > b`. -/
noncomputable def unionVisibles {n : ℕ} (P : Set (Fin n → ℝ)) (p : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∃ (a : Fin n → ℝ) (b : ℝ), (∀ y ∈ P, ∑ k, a k * y k ≤ b) ∧
      Module.finrank ℝ (vectorSpan ℝ {y ∈ P | ∑ k, a k * y k = b}) + 1 =
        Module.finrank ℝ (vectorSpan ℝ P) ∧
      b < ∑ k, a k * p k ∧
      x ∈ P ∧ ∑ k, a k * x k = b}

/-- Símplice reticular unimodular (con conjunto de vértices `s`): sus vértices están en `ℤⁿ` y,
para un vértice `v₀ ∈ s`, los vectores `v - v₀` (`v ∈ s`) generan sobre `ℤ` todos los puntos
de `ℤⁿ` de su `ℝ`-envolvente lineal (volumen normalizado `1` en su envolvente afín). -/
def EsUnimodular {n : ℕ} (s : Finset (Fin n → ℝ)) : Prop :=
  (∀ v ∈ s, EsEntero v) ∧
  ∀ v₀ ∈ s, ∀ x : Fin n → ℝ, EsEntero x →
    x ∈ Submodule.span ℝ ((· - v₀) '' (s : Set (Fin n → ℝ))) →
    x ∈ Submodule.span ℤ ((· - v₀) '' (s : Set (Fin n → ℝ)))

/-- `Γ` (complejo simplicial geométrico de Mathlib) es una triangulación unimodular del
conjunto `X`: tiene un número finito de caras, todas ellas símplices reticulares unimodulares,
y su soporte `|Γ|` es exactamente `X`. -/
def EsTriangulacionUnimodular {n : ℕ} (Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) : Prop :=
  Γ.faces.Finite ∧ (∀ s ∈ Γ.faces, EsUnimodular s) ∧ Γ.space = X

/-- `h` es la distancia reticular de `e_i - e_j` a la envolvente afín de `σ`, medida en el
retículo `Λ = ℤⁿ ∩ {∑ₖ xₖ = 0}` del espacio afín de los politopos simétricos de aristas:
`aff σ = {x : ⟨f, x⟩ = c}` con `f ∈ ℤⁿ`, `c ∈ ℤ` y `⟨f, ·⟩` primitiva sobre `Λ` (toma el valor
`1` en algún `z ∈ Λ`); entonces la distancia es `|⟨f, e_i - e_j⟩ - c| = |f i - f j - c|`
(independiente de la elección de `(f, c)` cuando `σ` es un `(n-2)`-símplice de `{∑ₖ xₖ = 0}`). -/
def EsAltura {n : ℕ} (i j : Fin n) (σ : Finset (Fin n → ℝ)) (h : ℕ) : Prop :=
  ∃ (f : Fin n → ℤ) (c : ℤ), (∀ v ∈ σ, ∑ k, (f k : ℝ) * v k = (c : ℝ)) ∧
    (∃ z : Fin n → ℤ, ∑ k, z k = 0 ∧ ∑ k, f k * z k = 1) ∧
    h = (f i - f j - c).natAbs

/-- `h`-polinomio `∑_{i=0}^{d} f_{i-1} t^i (1 - t)^{d-i}` de una familia finita de caras `S`
(que incluye la cara vacía, de modo que `f_{-1} = 1` si `S` es no vacía y el polinomio es `0`
si `S = ∅`); `f_{i-1}` es el número de caras con `i` vértices. -/
noncomputable def hPolinomio {E : Type*} (d : ℕ) (S : Set (Finset E)) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (d + 1),
    (({τ ∈ S | τ.card = i}.ncard : ℕ) : Polynomial ℤ) * Polynomial.X ^ i *
      (1 - Polynomial.X) ^ (d - i)

/-- **Conjetura** (arXiv:2512.16572, `cong: formula for difference`).

```latex
Let $G$ be a $2$-connected graph, let $ij$ be any edge of $G$. Then
\begin{equation}
  h^*_{P_G}(t) - h^*_{P_{G \sm ij}}(t) =
  2t \sum_{s=1}^{k}\Bigl(\Bigl( h_{\Gamma_s}(t) - h_{\Gamma_{s -1}}(t)\Bigr)
     \sum_{r=0}^{h_s -1} t^r \Bigr),
\end{equation}
where we set $h_{\Gamma_0}(t):=0$.
Moreover, for every $s=1,\dots,k$ the polynomial
$\Bigl( h_{\Gamma_s}(t) - h_{\Gamma_{s -1}}(t)\Bigr) \sum_{r=0}^{h_s -1} t^r$ is palindromic,
with nonnegative coefficients and with the same center as the left hand side.
```

Formalización:
* `G : SimpleGraph (Fin n)` con `n ≥ 3`, conexo y tal que `G - v` (subgrafo inducido en
  `{w | w ≠ v}`) es conexo para todo `v`: `2`-conexo por vértices.
* `ij` arista: `G.Adj i j`; `G ∖ ij = G.deleteEdges {s(i, j)}`; `e_{ij} = e_i - e_j`.
* `h^*` como serie formal `(1 - t)^n ∑_m |mP ∩ ℤⁿ| t^m` (ver `hEstrella`); la igualdad (a)
  se enuncia en `ℤ⟦t⟧`, con el lado derecho (un polinomio) visto como serie.
* `Γ` es cualquier triangulación unimodular (complejo simplicial geométrico finito de Mathlib
  con símplices reticulares unimodulares) cuyo soporte es la unión de las facetas de
  `P_{G ∖ ij}` visibles desde `e_{ij}` (ver `unionVisibles`).
* `h_σ` (para `σ` faceta de `Γ`) es la distancia reticular de `e_{ij}` a `aff σ` (`EsAltura`);
  `alturas = {h_1 > ⋯ > h_k}` es el conjunto de esos valores.
* Para una altura `h = h_s`, `Γ_s` es el subcomplejo generado por las facetas con `h_σ ≥ h` y
  `Γ_{s-1}` el generado por las facetas con `h_σ > h` (que es `Γ_{s-1}` porque no hay alturas
  estrictamente entre `h_s` y `h_{s-1}`; para `s = 1` es el complejo vacío, con `h`-polinomio
  `0 = h_{Γ_0}`). `h_Δ(t) = ∑_{i=0}^{n-1} f_{i-1}(Δ) t^i (1 - t)^{n-1-i}`.
* `q h_s = (h_{Γ_s} - h_{Γ_{s-1}}) · ∑_{r=0}^{h_s - 1} t^r`; la suma `∑_{s=1}^{k}` es la suma
  (finita) sobre el conjunto `alturas`.
* (b): coeficientes `≥ 0` y palíndromo. El «mismo centro que el lado izquierdo» (centro
  `(n-1)/2`) se interpreta para el sumando `t · q_s(t)` tal como aparece en (a) (la lectura
  literal para `q_s` contradice (a)), es decir `q_s(t) = t^{n-3} q_s(1/t)`:
  `coeff_k = coeff_{n-3-k}` para `k ≤ n - 3` y `coeff_k = 0` para `k > n - 3`. -/
def Conjetura : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → G.Connected →
    (∀ v : Fin n, (G.induce {w | w ≠ v}).Connected) →
    ∀ i j : Fin n, G.Adj i j →
    ∀ Γ : Geometry.SimplicialComplex ℝ (Fin n → ℝ),
      EsTriangulacionUnimodular Γ
        (unionVisibles (politopoSimetrico (G.deleteEdges {s(i, j)})) (vecArista i j)) →
      let alturas : Set ℕ := {h | ∃ σ ∈ Γ.facets, EsAltura i j σ h}
      -- `h`-polinomio del subcomplejo de `Γ` generado por las facetas `σ` con `c h_σ`
      let hΓ : (ℕ → Prop) → Polynomial ℤ := fun c =>
        hPolinomio (n - 1) {τ | ∃ σ ∈ Γ.facets, (∃ h, c h ∧ EsAltura i j σ h) ∧ τ ⊆ σ}
      let q : ℕ → Polynomial ℤ := fun h =>
        (hΓ (fun h' => h ≤ h') - hΓ (fun h' => h < h')) *
          ∑ r ∈ Finset.range h, Polynomial.X ^ r
      (hEstrella G - hEstrella (G.deleteEdges {s(i, j)}) =
          ((2 * Polynomial.X * ∑ᶠ h ∈ alturas, q h : Polynomial ℤ) : PowerSeries ℤ)) ∧
      ∀ h ∈ alturas, (∀ k, 0 ≤ (q h).coeff k) ∧
        ∀ k, (q h).coeff k = if k ≤ n - 3 then (q h).coeff (n - 3 - k) else 0

end Conjeturas.Arxiv25121657205
