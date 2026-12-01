import Mathlib

namespace Conjeturas.Arxiv26104203801.B

open Matrix

/-!
## Sistemas de raíces clásicos en coordenadas estándar

Realización habitual (Bourbaki, *Groupes et algèbres de Lie*, cap. VI, planchas I–IV;
Humphreys, §12.1): el tipo `Aₙ` vive en `ℚ^{n+1}` y los tipos `Bₙ, Cₙ, Dₙ` en `ℚ^n`, con el
producto escalar usual (que es invariante por el grupo de Weyl en los cuatro casos).
-/

/-- El vector `εᵢ` de la base canónica de `ℚ^m`. -/
def ε {m : ℕ} (i : Fin m) : Fin m → ℚ := Pi.single i 1

/-- Raíces positivas de `Aₙ` (en `ℚ^{n+1}`): `εᵢ - εⱼ` con `i < j`. -/
def posRootsA (n : ℕ) : Finset (Fin (n + 1) → ℚ) :=
  ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun p => p.1 < p.2).image
    fun p => ε p.1 - ε p.2

/-- Raíces positivas de `Dₙ` (en `ℚ^n`): `εᵢ - εⱼ` y `εᵢ + εⱼ` con `i < j`. -/
def posRootsD (n : ℕ) : Finset (Fin n → ℚ) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).biUnion
    fun p => {ε p.1 - ε p.2, ε p.1 + ε p.2}

/-- Raíces positivas de `Bₙ`: las de `Dₙ` junto con las raíces cortas `εᵢ`. -/
def posRootsB (n : ℕ) : Finset (Fin n → ℚ) :=
  posRootsD n ∪ Finset.univ.image fun i => ε i

/-- Raíces positivas de `Cₙ`: las de `Dₙ` junto con las raíces largas `2εᵢ`. -/
def posRootsC (n : ℕ) : Finset (Fin n → ℚ) :=
  posRootsD n ∪ Finset.univ.image fun i => (2 : ℚ) • ε i

/-!
## Pesos, grupo de Weyl y multiplicidades para el sistema de raíces positivas `Φ ⊆ ℚ^m`
-/

variable {m : ℕ}

/-- `⟨x, α^∨⟩ = 2 (x·α) / (α·α)`. -/
def corootPairing (x α : Fin m → ℚ) : ℚ := 2 * (x ⬝ᵥ α) / (α ⬝ᵥ α)

/-- `λ` es un peso dominante (entero): está en el `ℚ`-subespacio generado por las raíces (el
dual de la subálgebra de Cartan; sólo importa en el tipo `A`, donde es el hiperplano
`∑ xᵢ = 0`) y `⟨λ, α^∨⟩ ∈ ℕ` para toda raíz positiva `α`. -/
def IsDominantWeight (Φ : Finset (Fin m → ℚ)) (lam : Fin m → ℚ) : Prop :=
  lam ∈ Submodule.span ℚ (Φ : Set (Fin m → ℚ)) ∧ ∀ α ∈ Φ, ∃ k : ℕ, corootPairing lam α = k

/-- Matriz de la reflexión `s_α(x) = x - ⟨x, α^∨⟩ α`. -/
def reflectionMatrix (α : Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  1 - (2 / (α ⬝ᵥ α)) • vecMulVec α α

/-- El grupo de Weyl `W`, generado por las reflexiones `s_α` (`α ∈ Φ`). Como los generadores
son involuciones, el submonoide generado coincide con el subgrupo generado; es finito (permutaciones
de coordenadas en el tipo `A`, permutaciones con signo en `B, C` y con un número par de cambios
de signo en `D`), así que las sumas `∑ᶠ w ∈ W` de abajo son sumas finitas genuinas. -/
def weylGroup (Φ : Finset (Fin m → ℚ)) : Submonoid (Matrix (Fin m) (Fin m) ℚ) :=
  Submonoid.closure (reflectionMatrix '' (Φ : Set (Fin m → ℚ)))

/-- `ρ`, la semisuma de las raíces positivas. -/
def rho (Φ : Finset (Fin m → ℚ)) : Fin m → ℚ := (1 / 2 : ℚ) • ∑ α ∈ Φ, α

/-- Función de partición de Kostant: número de maneras de escribir `γ = ∑_{α ∈ Φ} f(α) α`
con `f(α) ∈ ℕ`. -/
noncomputable def kostantPartition (Φ : Finset (Fin m → ℚ)) (γ : Fin m → ℚ) : ℕ :=
  Nat.card {f : Φ → ℕ // ∑ α, f α • (α : Fin m → ℚ) = γ}

/-- Fórmula de multiplicidades de Kostant: dimensión del espacio de peso `β` de `V_λ`,
`∑_{w ∈ W} det(w) · P(w(λ + ρ) - (β + ρ))` (`det(w) = (-1)^{ℓ(w)}`). -/
noncomputable def weightMultiplicity (Φ : Finset (Fin m → ℚ)) (lam β : Fin m → ℚ) : ℚ :=
  ∑ᶠ w ∈ weylGroup Φ, w.det * kostantPartition Φ (w *ᵥ (lam + rho Φ) - (β + rho Φ))

/-- `c_{λ,ν}^{μ}`: multiplicidad de `V_μ` en `V_λ ⊗ V_ν` (para `μ` dominante), por la fórmula
de Racah–Speiser / Brauer–Klimyk `∑_{w ∈ W} det(w) · dim V_λ(μ + ρ - w(ν + ρ))`. -/
noncomputable def tensorMultiplicity (Φ : Finset (Fin m → ℚ)) (lam nu mu : Fin m → ℚ) : ℚ :=
  ∑ᶠ w ∈ weylGroup Φ, w.det * weightMultiplicity Φ lam (mu + rho Φ - w *ᵥ (nu + rho Φ))

/-- Para el sistema de raíces `Φ`: para todos `λ, μ, ν` dominantes, la función
`t ↦ c_{tλ,tν}^{tμ}` (`t ≥ 1`) es un cuasipolinomio —hay un periodo `p ≥ 1` y constituyentes
`f_i ∈ ℚ[X]` con `c_{tλ,tν}^{tμ} = f_{t mod p}(t)`— cuyos coeficientes son todos `≥ 0`.
Se excluye `t = 0` (allí `c = 1` siempre, lo que rompería la cuasipolinomialidad cuando el
politopo BZ es vacío y `c_{tλ,tν}^{tμ} = 0` para todo `t ≥ 1`). -/
def EhrhartPositive (Φ : Finset (Fin m → ℚ)) : Prop :=
  ∀ lam mu nu : Fin m → ℚ,
    IsDominantWeight Φ lam → IsDominantWeight Φ mu → IsDominantWeight Φ nu →
    ∃ p : ℕ, 0 < p ∧ ∃ f : ℕ → Polynomial ℚ,
      (∀ t : ℕ, 1 ≤ t →
        tensorMultiplicity Φ ((t : ℚ) • lam) ((t : ℚ) • nu) ((t : ℚ) • mu) =
          (f (t % p)).eval (t : ℚ)) ∧
      ∀ i k, 0 ≤ (f i).coeff k

/-- **Conjetura (King–Tollu–Toumazet en tipo `A`; De Loera–McAllister en tipos `B, C, D`).**

Enunciado original (arXiv 2610.42038, `conj: ehrhart positivity`):

> Let `𝔤` be of type `Aₙ`, `Bₙ`, `Cₙ`, or `Dₙ`, and let `λ, μ, ν` be dominant weights of `𝔤`.
> Then all coefficients of the quasipolynomial `t ↦ c_{tλ,tν}^{tμ}` are nonnegative.

Formalización:
* `𝔤` de tipo `Aₙ` (`n ≥ 1`), `Bₙ` (`n ≥ 2`), `Cₙ` (`n ≥ 3`), `Dₙ` (`n ≥ 4`) (la lista sin
  repeticiones de la clasificación; `C₂ ≅ B₂`, `D₃ ≅ A₃`) se codifica por su sistema de raíces
  positivas en coordenadas estándar (`posRootsA`, …, `posRootsD`).
* Pesos dominantes: `IsDominantWeight` (pesos enteros dominantes, incluidos los de espín).
* `c_{λ,ν}^{μ}` (multiplicidad de `V_μ` en `V_λ ⊗ V_ν`): `tensorMultiplicity Φ λ ν μ`, calculada
  con las fórmulas clásicas de Kostant y de Racah–Speiser (consecuencias de la fórmula de
  caracteres de Weyl), ya que Mathlib no tiene la teoría de módulos de peso máximo.
* "Todos los coeficientes del cuasipolinomio son `≥ 0`": existe un periodo `p ≥ 1` y polinomios
  constituyentes `f_i ∈ ℚ[X]` con `c_{tλ,tν}^{tμ} = f_{t mod p}(t)` para todo `t ≥ 1`, y todos
  los coeficientes de todos los `f_i` son `≥ 0` (`EhrhartPositive`). Como los constituyentes
  están determinados por la función (cada uno coincide con ella en infinitos `t`), esto equivale
  a la no negatividad de los coeficientes del cuasipolinomio de periodo mínimo. -/
def Conjetura : Prop :=
  (∀ n, 1 ≤ n → EhrhartPositive (posRootsA n)) ∧
  (∀ n, 2 ≤ n → EhrhartPositive (posRootsB n)) ∧
  (∀ n, 3 ≤ n → EhrhartPositive (posRootsC n)) ∧
  (∀ n, 4 ≤ n → EhrhartPositive (posRootsD n))

end Conjeturas.Arxiv26104203801.B
