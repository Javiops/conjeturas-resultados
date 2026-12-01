import Mathlib

namespace Conjeturas.Arxiv26061109402

/-!
Curvatura de Bakry–Émery en grafos, con las convenciones del artículo:
* `Δf(x) = ∑_{y ∼ x} (f(y) - f(x))` (laplaciano no normalizado);
* `Γ(f,g) = ½ (Δ(fg) - f Δg - g Δf)`;
* `Γ₂(f,g) = ½ (Δ Γ(f,g) - Γ(f, Δg) - Γ(g, Δf))`;
* `G` satisface `CD(κ,n)` (`κ ∈ ℝ`, `n ∈ (0,∞]`) si para todo vértice `o` y toda `f : V → ℝ`
  se tiene `Γ₂(f,f)(o) ≥ κ Γ(f,f)(o) + (Δf(o))² / n`, con el convenio `1/∞ = 0`.
-/

section Curvatura

variable {V : Type} (G : SimpleGraph V) [G.LocallyFinite]

/-- Laplaciano no normalizado: `Δf(x) = ∑_{y ∼ x} (f(y) - f(x))`. -/
noncomputable def laplaciano (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x, (f y - f x)

/-- Operador "carré du champ": `Γ(f,g) = ½ (Δ(fg) - f Δg - g Δf)`. -/
noncomputable def gamma1 (f g : V → ℝ) (x : V) : ℝ :=
  (laplaciano G (f * g) x - f x * laplaciano G g x - g x * laplaciano G f x) / 2

/-- Operador iterado: `Γ₂(f,g) = ½ (Δ Γ(f,g) - Γ(f, Δg) - Γ(g, Δf))`. -/
noncomputable def gamma2 (f g : V → ℝ) (x : V) : ℝ :=
  (laplaciano G (gamma1 G f g) x - gamma1 G f (laplaciano G g) x
    - gamma1 G g (laplaciano G f) x) / 2

/-- `G` satisface `CD(κ, n)` con dimensión finita `n`:
`Γ₂(f,f)(o) ≥ κ Γ(f,f)(o) + (Δf(o))² / n` para todo vértice `o` y toda `f : V → ℝ`. -/
def CD (κ n : ℝ) : Prop :=
  ∀ (o : V) (f : V → ℝ),
    κ * gamma1 G f f o + (laplaciano G f o) ^ 2 / n ≤ gamma2 G f f o

/-- `G` satisface `CD(κ, ∞)`: `Γ₂(f,f)(o) ≥ κ Γ(f,f)(o)` para todo vértice `o` y toda
`f : V → ℝ` (el término `(Δf(o))² / n` es `0` cuando `n = ∞`). -/
def CDInfinito (κ : ℝ) : Prop :=
  ∀ (o : V) (f : V → ℝ), κ * gamma1 G f f o ≤ gamma2 G f f o

end Curvatura

/-- Conjetura (Blachar–Pajot–Salez). Enunciado original:
"Any $d-$regular graph satisfying $\CD(0,\infty)$ satisfies $\CD(0,d)$."

Formalización:
* grafo: `G : SimpleGraph V` (simple y no dirigido) sobre un tipo arbitrario `V`
  (posiblemente infinito; no se exige conexidad), localmente finito (`[G.LocallyFinite]`,
  necesario en Mathlib para hablar de grados; todo grafo `d`-regular lo es);
* `d`-regular: `G.IsRegularOfDegree d`, es decir, todo vértice tiene exactamente `d` vecinos;
* `Δ`, `Γ`, `Γ₂`: `laplaciano`, `gamma1`, `gamma2` (laplaciano no normalizado; para `κ = 0`
  la condición `CD(0,n)` es invariante al multiplicar `Δ` por una constante positiva, así que
  en grafos `d`-regulares, `d ≥ 1`, coincide con la del laplaciano normalizado `Δ/d`);
* `CD(0,∞)`: `CDInfinito G 0`, es decir, `Γ₂(f,f)(o) ≥ 0` en todo vértice `o` y para toda `f`;
* `CD(0,d)`: `CD G 0 d`, es decir, `Γ₂(f,f)(o) ≥ (Δf(o))² / d` en todo vértice `o` y para
  toda `f`, con `d` convertido a `ℝ` (división real);
* `f` recorre todas las funciones `V → ℝ`; como `Δf(o)`, `Γ(f,f)(o)` y `Γ₂(f,f)(o)` sólo
  dependen de los valores de `f` en la bola `B₂(o)` (sumas finitas), restringirse a funciones
  de soporte finito o acotadas daría la misma condición;
* hipótesis y conclusión son globales, como en el original: `CD(0,∞)` en todos los vértices
  implica `CD(0,d)` en todos los vértices (no la versión puntual, a priori más fuerte,
  «`CD(0,∞)` en `o` ⇒ `CD(0,d)` en `o`», que es la «formulación local» de la reformulación);
* `V : Type` (universo 0), el convenio habitual.
Si `d = 0` el grafo no tiene aristas, `Δ`, `Γ` y `Γ₂` son idénticamente nulos y el enunciado
es trivialmente cierto (con `x / 0 = 0` de Lean); el artículo sólo considera `n ∈ (0,∞]`. -/
def Conjetura : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ),
    G.IsRegularOfDegree d → CDInfinito G 0 → CD G 0 (d : ℝ)

end Conjeturas.Arxiv26061109402
