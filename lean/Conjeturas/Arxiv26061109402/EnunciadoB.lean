import Mathlib

namespace Conjeturas.Arxiv26061109402.B

section Definiciones

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- Laplaciano no normalizado de un grafo localmente finito:
`Δf(x) = ∑_{y ∼ x} (f(y) - f(x))`. -/
noncomputable def laplacian (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x, (f y - f x)

/-- Operador "carré du champ": `Γ₁(f,g) = ½ (Δ(fg) - f Δg - g Δf)`. -/
noncomputable def gamma1 (f g : V → ℝ) (x : V) : ℝ :=
  (laplacian G (f * g) x - f x * laplacian G g x - g x * laplacian G f x) / 2

/-- Operador iterado: `Γ₂(f,g) = ½ (Δ Γ₁(f,g) - Γ₁(f, Δg) - Γ₁(g, Δf))`. -/
noncomputable def gamma2 (f g : V → ℝ) (x : V) : ℝ :=
  (laplacian G (gamma1 G f g) x - gamma1 G f (laplacian G g) x
    - gamma1 G g (laplacian G f) x) / 2

/-- Condición de curvatura-dimensión `CD(κ, n)` con `n` real finito (`n > 0` en el artículo):
para todo vértice `o` y toda `f : V → ℝ`, `Γ₂(f,f)(o) ≥ κ Γ₁(f,f)(o) + (Δf(o))² / n`. -/
def CD (κ n : ℝ) : Prop :=
  ∀ (o : V) (f : V → ℝ),
    κ * gamma1 G f f o + (laplacian G f o) ^ 2 / n ≤ gamma2 G f f o

/-- Condición `CD(κ, ∞)` (el término `(Δf(o))² / n` desaparece cuando `n = ∞`):
para todo vértice `o` y toda `f : V → ℝ`, `Γ₂(f,f)(o) ≥ κ Γ₁(f,f)(o)`. -/
def CDInfty (κ : ℝ) : Prop :=
  ∀ (o : V) (f : V → ℝ), κ * gamma1 G f f o ≤ gamma2 G f f o

end Definiciones

/-- **Conjetura (Blachar–Pajot–Salez).** Enunciado original del artículo:

> Any $d-$regular graph satisfying $\CD(0,\infty)$ satisfies $\CD(0,d)$.

Formalización de cada noción:
* *Grafo*: `G : SimpleGraph V` (simple, no dirigido, sin lazos) sobre un tipo arbitrario
  `V : Type`, posiblemente infinito y no necesariamente conexo, con una instancia
  `[G.LocallyFinite]` (todo vecindario es finito). Esto no restringe nada: la noción de grado,
  y por tanto la de grafo `d`-regular, ya presupone vecindarios finitos.
* *`d`-regular*: `G.IsRegularOfDegree d` de Mathlib, es decir `∀ v, G.degree v = d`, con
  `d : ℕ`. Se pide `0 < d` porque en el artículo `CD(κ, n)` sólo está definido para
  `n ∈ (0, ∞]`. (Para `d = 0` el enunciado sería trivial de todos modos: con la convención
  `x / 0 = 0` de Lean, `CD G 0 0` coincide con `CDInfty G 0`.)
* *`Δ`, `Γ₁`, `Γ₂`*: `laplacian`, `gamma1`, `gamma2`, transcritos literalmente
  (laplaciano no normalizado `Δf(x) = ∑_{y∼x} (f(y) - f(x))`, con los factores `½`).
  Para un grafo regular y `κ = 0` la normalización y el signo del laplaciano son irrelevantes:
  si `Δ' = c Δ` con `c ≠ 0` constante (p. ej. `c = 1/d`, laplaciano normalizado), entonces
  `Γ₂' = c² Γ₂` y `(Δ'f)² = c² (Δf)²`, de modo que `CD(0, ∞)` y `CD(0, d)` no cambian.
* *`CD(0, ∞)`*: `CDInfty G 0`, i.e. `Γ₂(f,f)(o) ≥ 0` para todo vértice `o` y toda
  `f : V → ℝ`.
* *`CD(0, d)`*: `CD G 0 d`, i.e. `Γ₂(f,f)(o) ≥ (Δf(o))² / d` para todo vértice `o` y toda
  `f : V → ℝ` (división en `ℝ`).
* Como en el original, el enunciado es global: la hipótesis `CD(0, ∞)` se exige en todos los
  vértices y la conclusión `CD(0, d)` se afirma en todos los vértices (no se formaliza la
  versión puntual "`CD(0, ∞)` en `o` ⇒ `CD(0, d)` en `o`", que a priori es más fuerte). -/
def Conjetura : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ),
    0 < d → G.IsRegularOfDegree d → CDInfty G 0 → CD G 0 (d : ℝ)

end Conjeturas.Arxiv26061109402.B
