import Mathlib

namespace Conjeturas.Arxiv26040371801.B

/-- `f` define un arreglo central `𝒜 = {H_i = ker (f i) : i < n}` de `n` hiperplanos distintos de
`ℝ^m`: cada `f i` es una forma lineal no nula (así `H_i` es un hiperplano lineal) y los núcleos son
distintos dos a dos (así `#𝒜 = n`). -/
def EsArreglo {m n : ℕ} (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) : Prop :=
  (∀ i, f i ≠ 0) ∧ Function.Injective fun i => LinearMap.ker (f i)

/-- Rango `r` de `𝒜`: codimensión de la intersección de todos los hiperplanos, es decir,
`dim (ℝ^m / ⋂_i H_i)`. -/
noncomputable def rango {m n : ℕ} (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) : ℕ :=
  Module.finrank ℝ ((Fin m → ℝ) ⧸ (⨅ i, LinearMap.ker (f i)))

/-- Cámaras de `𝒜` (componentes conexas de `ℝ^m ∖ ⋃ 𝒜`), codificadas por sus vectores de signos:
`σ ∈ {+,-}^n` es una cámara si es el vector de signos de algún punto `x` del complemento
(`f i x ≠ 0` para todo `i`). Las componentes conexas del complemento son exactamente las celdas de
signo no vacías `{x | ∀ i, sign (f i x) = σ i}`, abiertas y convexas (los topes de `𝒜`). -/
abbrev Camara {m n : ℕ} (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) : Type :=
  {σ : Fin n → SignType // ∃ x : Fin m → ℝ, ∀ i, f i x ≠ 0 ∧ σ i = SignType.sign (f i x)}

/-- `d(C, D)`: número de hiperplanos de `𝒜` que separan las cámaras `C` y `D` (`H_i` separa `C` y
`D` si y solo si sus signos `i`-ésimos difieren). Es la métrica del grafo de topes `𝒯(𝒜)`. -/
def separacion {m n : ℕ} {f : Fin n → Module.Dual ℝ (Fin m → ℝ)} (C D : Camara f) : ℕ :=
  (Finset.univ.filter fun i => C.1 i ≠ D.1 i).card

/-- Grafo de topes `𝒯(𝒜)`: sus vértices son las cámaras, y dos cámaras son adyacentes si las separa
exactamente un hiperplano. (La relación ya es simétrica e irreflexiva; `SimpleGraph.fromRel` solo
evita tener que demostrarlo aquí.) -/
def grafoTopes {m n : ℕ} (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) : SimpleGraph (Camara f) :=
  SimpleGraph.fromRel fun C D => separacion C D = 1

/-- Un grafo es transitivo en vértices si su grupo de automorfismos actúa transitivamente sobre
los vértices. -/
def VerticeTransitivo {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

open Classical in
/-- Magnitud `Mag(𝒜, q) = ∑_{C,D} (Z⁻¹)_{C,D} ∈ ℚ(q)`, con `Z = (q^{d(C,D)})_{C,D}` (invertible
sobre `ℚ(q)`, pues `det Z` es un polinomio con término constante `1`). -/
noncomputable def magnitud {m n : ℕ} (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) : RatFunc ℚ :=
  ∑ C : Camara f, ∑ D : Camara f,
    (Matrix.of fun C' D' : Camara f => (RatFunc.X : RatFunc ℚ) ^ separacion C' D')⁻¹ C D

/-- `χ_ℓ(𝒜)`: coeficiente de `q^ℓ` en el desarrollo en serie de potencias de `Mag(𝒜, q)` en
`q = 0`, es decir, `Mag(𝒜, q) = ∑_{ℓ ≥ 0} χ_ℓ(𝒜) q^ℓ`. Por el teorema de Hepworth–Willerton es la
característica de Euler `∑_k (-1)^k rank MH_{k,ℓ}(𝒜)` de la homología de magnitud de `𝒯(𝒜)`. -/
noncomputable def caracteristica {m n : ℕ} (f : Fin n → Module.Dual ℝ (Fin m → ℝ)) (ℓ : ℕ) : ℚ :=
  ((magnitud f : RatFunc ℚ) : LaurentSeries ℚ).coeff (ℓ : ℤ)

/-- **Conjetura de Koizumi–Liu, partes (1)–(3)** (arXiv:2604.03718, `\label{conjectures}`).

Enunciado original:

> Let `𝒜` be an arrangement of rank `r` and `n = #𝒜`. Let `Mag(𝒜, q) = P(q)/Q(q)` be the reduced
> form. Then
> 1. Suppose `r ≥ 3` is odd. Then `𝒯(𝒜)` is not vertex-transitive if and only if `Φ_{2n}(q)`
>    divides `Q(q)`.
> 2. Suppose `r ≥ 4` is even. Then `𝒯(𝒜)` is not vertex-transitive if and only if `Φ_n(q)`
>    divides `Q(q)`.
> 3. `(-1)^ℓ χ_ℓ(𝒜) ≥ 0` for sufficiently large `ℓ`.
> 4. `MH_{k,ℓ}(𝒜)` is determined by `L(𝒜)`.
> 5. `MH_{k,ℓ}(𝒜)` is torsion-free.
> 6. `MH°_{k,ℓ}(𝒜) ≅ MH_{k-r,ℓ-n}(𝒜)` if `k ≥ r` and `ℓ ≥ n`, and `MH°_{k,ℓ}(𝒜) = 0` otherwise.

Las partes 4–6 (sobre la homología de magnitud, ya demostradas) no se formalizan aquí.

Formalización:
* Un arreglo `𝒜` de `n` hiperplanos distintos de `ℝ^m`, central (hiperplanos lineales), es una
  familia `f : Fin n → Module.Dual ℝ (Fin m → ℝ)` con `EsArreglo f`; `H_i = ker (f i)` y `n = #𝒜`.
  Se cuantifica sobre todo `m`, `n` y `f`: no se exige que `𝒜` sea esencial ni irreducible.
* `r = rango f` es la codimensión de `⋂_i H_i`.
* Las cámaras son los vectores de signos realizables (`Camara f`), `separacion C D = d(C, D)` es el
  número de hiperplanos que separan `C` y `D`, y `grafoTopes f = 𝒯(𝒜)`.
* `magnitud f = Mag(𝒜, q) ∈ ℚ(q)` y `Q = (magnitud f).denom` es el denominador de su forma
  reducida (mónico y coprimo con el numerador). `Φ_k = Polynomial.cyclotomic k ℚ`; como `Φ_k` es
  mónico, dividir a `Q` en `ℚ[q]` equivale a dividir en `ℤ[q]` al denominador de la forma reducida
  con coeficientes enteros.
* `χ_ℓ(𝒜) = caracteristica f ℓ`, y «para `ℓ` suficientemente grande» es `∃ L, ∀ ℓ ≥ L`.

Nota. El enunciado se formaliza tal como está escrito, para todo arreglo central, así que incluye
los arreglos reducibles (productos). Leída así, (2) parece fallar en productos con un factor no
transitivo: para el arreglo `x₁ = 0, x₂ = 0, x₃ = 0, x₁ + x₂ + x₃ = 0, x₄ = 0` de `ℝ⁴`
(`r = 4`, `n = 5`) el grafo de topes tiene vértices de grados 4 y 5 y
`Mag = 4(7 - 10q + 7q²)/((1 + q)³(1 + q⁴))`, cuyo denominador no es divisible por `Φ_5`
(comprobado con aritmética racional exacta, no demostrado en Lean); lo mismo le ocurre a (1) al
añadir además el hiperplano `x₅ = 0` en `ℝ⁵` (`r = 5`, `n = 6`, `Φ_12`). -/
def Conjetura : Prop :=
  ∀ (m n : ℕ) (f : Fin n → Module.Dual ℝ (Fin m → ℝ)), EsArreglo f →
    (3 ≤ rango f → Odd (rango f) →
      (¬ VerticeTransitivo (grafoTopes f) ↔
        Polynomial.cyclotomic (2 * n) ℚ ∣ (magnitud f).denom)) ∧
    (4 ≤ rango f → Even (rango f) →
      (¬ VerticeTransitivo (grafoTopes f) ↔
        Polynomial.cyclotomic n ℚ ∣ (magnitud f).denom)) ∧
    (∃ L : ℕ, ∀ ℓ : ℕ, L ≤ ℓ → 0 ≤ (-1 : ℚ) ^ ℓ * caracteristica f ℓ)

end Conjeturas.Arxiv26040371801.B
