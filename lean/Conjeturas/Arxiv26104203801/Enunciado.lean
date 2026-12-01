import Mathlib

namespace Conjeturas.Arxiv26104203801

open Matrix

/-! Mathlib no dispone de la teoría de módulos de peso máximo de las álgebras de Lie
semisimples. Por eso la multiplicidad tensorial `c^μ_{λ,ν}` se define mediante la fórmula
clásica de Steinberg, a partir del sistema de raíces (grupo de Weyl, `ρ` y función de partición
de Kostant). Los sistemas de raíces clásicos se dan en las coordenadas estándar `ε_i` de
Bourbaki (Planchas I–IV), que son las de la subálgebra de Cartan diagonal de
`𝔰𝔩_{n+1}`, `𝔰𝔬_{2n+1}`, `𝔰𝔭_{2n}` y `𝔰𝔬_{2n}`. -/

/-- El vector `ε i` de la base canónica de `ℚ^m`. -/
def eps {m : ℕ} (i : Fin m) : Fin m → ℚ := Pi.single i 1

/-- Los pares de índices `(i, j)` con `i < j`. -/
def pairsLt (m : ℕ) : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 < p.2)

/-- Raíces positivas de tipo `A_n` (`𝔰𝔩_{n+1}(ℂ)`), en `ℚ^{n+1}`: `ε_i - ε_j` con `i < j`.
El espacio de pesos es el hiperplano `∑ x_i = 0` que generan. -/
def posRootsA (n : ℕ) : Finset (Fin (n + 1) → ℚ) :=
  (pairsLt (n + 1)).image (fun p => eps p.1 - eps p.2)

/-- Raíces positivas de tipo `D_n` (`𝔰𝔬_{2n}(ℂ)`), en `ℚ^n`: `ε_i - ε_j` y `ε_i + ε_j`
con `i < j`. -/
def posRootsD (n : ℕ) : Finset (Fin n → ℚ) :=
  (pairsLt n).image (fun p => eps p.1 - eps p.2) ∪ (pairsLt n).image (fun p => eps p.1 + eps p.2)

/-- Raíces positivas de tipo `B_n` (`𝔰𝔬_{2n+1}(ℂ)`): las de `D_n` y las raíces cortas `ε_i`. -/
def posRootsB (n : ℕ) : Finset (Fin n → ℚ) :=
  posRootsD n ∪ Finset.univ.image (fun i => eps i)

/-- Raíces positivas de tipo `C_n` (`𝔰𝔭_{2n}(ℂ)`): las de `D_n` y las raíces largas `2 ε_i`. -/
def posRootsC (n : ℕ) : Finset (Fin n → ℚ) :=
  posRootsD n ∪ Finset.univ.image (fun i => (2 : ℚ) • eps i)

variable {m : ℕ}

/-- `⟨x, α^∨⟩ = 2 (x, α) / (α, α)`, con el producto escalar estándar de `ℚ^m`. -/
def corootPairing (x α : Fin m → ℚ) : ℚ := 2 * (x ⬝ᵥ α) / (α ⬝ᵥ α)

/-- `λ` es un peso entero dominante para el sistema de raíces positivas `Φ`: `λ` está en el
`ℚ`-espacio generado por las raíces (es decir, en `𝔥^*`) y `⟨λ, α^∨⟩ ∈ ℕ` para toda raíz
positiva `α` (equivale a pedirlo solo para las raíces simples). Incluye los pesos semienteros
(espinoriales) de los tipos `B` y `D`. -/
def IsDominantWeight (Φ : Finset (Fin m → ℚ)) (lam : Fin m → ℚ) : Prop :=
  lam ∈ Submodule.span ℚ (Φ : Set (Fin m → ℚ)) ∧ ∀ α ∈ Φ, ∃ k : ℕ, corootPairing lam α = k

/-- Matriz de la reflexión `s_α : x ↦ x - ⟨x, α^∨⟩ α`. -/
def reflection (α : Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  1 - (2 / (α ⬝ᵥ α)) • vecMulVec α α

/-- El grupo de Weyl `W`: generado por las reflexiones `s_α`, `α ∈ Φ`. Se toma el submonoide
generado; como las reflexiones son involuciones, coincide con el subgrupo generado. Es finito. -/
def weylGroup (Φ : Finset (Fin m → ℚ)) : Submonoid (Matrix (Fin m) (Fin m) ℚ) :=
  Submonoid.closure (reflection '' (Φ : Set (Fin m → ℚ)))

/-- `ρ`, la semisuma de las raíces positivas. -/
def rho (Φ : Finset (Fin m → ℚ)) : Fin m → ℚ := (1 / 2 : ℚ) • ∑ α ∈ Φ, α

/-- La función de partición de Kostant `𝒫(γ)`: número de maneras de escribir `γ` como
combinación lineal de las raíces positivas con coeficientes en `ℕ`. -/
noncomputable def kostant (Φ : Finset (Fin m → ℚ)) (γ : Fin m → ℚ) : ℕ :=
  Nat.card {k : Φ → ℕ // ∑ α, k α • (α : Fin m → ℚ) = γ}

/-- La multiplicidad `c^μ_{λ,ν}` del módulo irreducible `V_μ` en `V_λ ⊗ V_ν` (`λ, μ, ν`
dominantes), dada por la fórmula de Steinberg (Humphreys, *Introduction to Lie Algebras and
Representation Theory*, §24.4):
`c^μ_{λ,ν} = ∑_{w, w' ∈ W} det(w) det(w') 𝒫(w(λ+ρ) + w'(ν+ρ) - (μ+2ρ))`. -/
noncomputable def tensorMult (Φ : Finset (Fin m → ℚ)) (lam nu mu : Fin m → ℚ) : ℚ :=
  ∑ᶠ w ∈ weylGroup Φ, ∑ᶠ w' ∈ weylGroup Φ,
    w.det * w'.det *
      (kostant Φ (w *ᵥ (lam + rho Φ) + w' *ᵥ (nu + rho Φ) - (mu + (2 : ℚ) • rho Φ)) : ℚ)

/-- La función `c : ℕ → ℚ` coincide, para `t ≥ 1`, con un cuasipolinomio cuyos polinomios
constituyentes tienen todos los coeficientes `≥ 0`: hay un periodo `p ≥ 1` y polinomios
`f i ∈ ℚ[X]` con coeficientes no negativos tales que `c t = f (t mod p) (t)` para todo `t ≥ 1`. -/
def IsQuasiPolyNonnegCoeffs (c : ℕ → ℚ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ f : ℕ → Polynomial ℚ, (∀ i k, 0 ≤ (f i).coeff k) ∧
    ∀ t : ℕ, 1 ≤ t → c t = (f (t % p)).eval (t : ℚ)

/-- La conjetura para el álgebra de Lie simple con raíces positivas `Φ`: para todos los pesos
dominantes `λ, μ, ν`, el cuasipolinomio `t ↦ c^{tμ}_{tλ,tν}` tiene coeficientes `≥ 0`. -/
def EhrhartPositivity (Φ : Finset (Fin m → ℚ)) : Prop :=
  ∀ lam mu nu : Fin m → ℚ, IsDominantWeight Φ lam → IsDominantWeight Φ mu →
    IsDominantWeight Φ nu →
    IsQuasiPolyNonnegCoeffs (fun t => tensorMult Φ (t • lam) (t • nu) (t • mu))

/-- **Conjetura (positividad de Ehrhart: King–Tollu–Toumazet en tipo `A`, extendida por
De Loera–McAllister a los tipos `B`, `C`, `D`).**

Enunciado original:
"Let $\g$ be of type $\An$, $\Bn$, $\Cn$, or $\Dn$, and let $\lambda, \mu, \nu$ be dominant
weights of $\g$. Then all coefficients of the quasipolynomial
$t \mapsto c_{t \lambda, t\nu}^{t\mu}$ are nonnegative."

Formalización:
* `𝔤` de tipo `A_n`, `B_n`, `C_n`, `D_n` se codifica por su sistema de raíces positivas en las
  coordenadas estándar `ε_i`: `posRootsA n` (`𝔰𝔩_{n+1}`), `posRootsB n` (`𝔰𝔬_{2n+1}`),
  `posRootsC n` (`𝔰𝔭_{2n}`), `posRootsD n` (`𝔰𝔬_{2n}`). Se toman todos los `n` para los que el
  álgebra es simple: `n ≥ 1` en los tipos `A`, `B`, `C` y `n ≥ 3` en el tipo `D` (los casos
  `B_1 ≅ C_1 ≅ A_1`, `C_2 ≅ B_2` y `D_3 ≅ A_3` son redundantes pero inocuos).
* "Pesos dominantes" = pesos enteros dominantes (`IsDominantWeight`).
* `c^μ_{λ,ν}` = multiplicidad de `V_μ` en `V_λ ⊗ V_ν`, calculada con la fórmula de Steinberg
  (`tensorMult Φ λ ν μ`).
* "Todos los coeficientes del cuasipolinomio `t ↦ c^{tμ}_{tλ,tν}` (`t ≥ 1`) son `≥ 0`" se
  formaliza con `IsQuasiPolyNonnegCoeffs`: existen un periodo `p ≥ 1` y constituyentes con
  coeficientes no negativos. Equivale a la no negatividad de los coeficientes de los
  constituyentes del cuasipolinomio de periodo mínimo (los constituyentes de cualquier periodo
  son los del periodo mínimo), es decir, de las funciones coeficiente periódicas. -/
def Conjetura : Prop :=
  (∀ n : ℕ, 1 ≤ n → EhrhartPositivity (posRootsA n)) ∧
  (∀ n : ℕ, 1 ≤ n → EhrhartPositivity (posRootsB n)) ∧
  (∀ n : ℕ, 1 ≤ n → EhrhartPositivity (posRootsC n)) ∧
  (∀ n : ℕ, 3 ≤ n → EhrhartPositivity (posRootsD n))

end Conjeturas.Arxiv26104203801
