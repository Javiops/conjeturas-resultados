import Mathlib

namespace Conjeturas.Arxiv26021262301.B

/-- El conjunto de índices `\binom{[n]}{2}`: los subconjuntos de dos elementos de `[n] = Fin n`.
Indexa las variables `x_{\{i,j\}}`, `1 ≤ i < j ≤ n`. -/
abbrev Par (n : ℕ) : Type := {s : Finset (Fin n) // s.card = 2}

/-- El punto `z(π) ∈ ℂ^{\binom{[n]}{2}}` de una partición (no ordenada) `π` de `[n]`:
`z_{\{i,j\}} = 1` si `i, j` están en un mismo bloque de `π` (es decir, si `{i,j}` está contenido
en algún bloque de `π`) y `z_{\{i,j\}} = 0` en caso contrario. -/
def punto {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) : Par n → ℂ :=
  fun s => if ∃ B ∈ π.parts, (s : Finset (Fin n)) ⊆ B then 1 else 0

/-- `Π_λ`: el conjunto de los puntos `z(π)`, con `π` recorriendo las particiones de `[n]` cuyo
multiconjunto de tamaños de bloque es `forma` (el multiconjunto de las partes de `λ`). -/
def puntosForma (n : ℕ) (forma : Multiset ℕ) : Set (Par n → ℂ) :=
  {z | ∃ π : Finpartition (Finset.univ : Finset (Fin n)),
    π.parts.val.map Finset.card = forma ∧ z = punto π}

/-- `τ(f)`: la componente homogénea de grado máximo de `f`. -/
noncomputable def tau {σ : Type*} (f : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  MvPolynomial.homogeneousComponent f.totalDegree f

/-- `gr I`: el ideal generado por las componentes de grado máximo `τ(f)` de los `f ∈ I` no
nulos. -/
noncomputable def gr {σ : Type*} (I : Ideal (MvPolynomial σ ℂ)) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span {g | ∃ f ∈ I, f ≠ 0 ∧ g = tau f}

/-- **Conjetura** (arXiv:2602.12623, `conj:contain`). Enunciado original:

> For positive integers `a ≥ b`, we have that
> `\gr\II(\Pi_{(b^a)}) \subseteq \gr\II(\Pi_{(a^b)})`.

Aquí `n = ab`, `ℂ[𝐱] = ℂ[x_{\{i,j\}} : 1 ≤ i < j ≤ n]`, `Π_λ` es el conjunto de los puntos `z(π)`
(`z_{\{i,j\}} = 1` si `i, j` están en un mismo bloque de `π`, y `0` si no) con `π` recorriendo
las particiones no ordenadas de `[n]` cuyos tamaños de bloque son las partes de `λ`, `𝐈(Z)` es el
ideal de los polinomios que se anulan en `Z`, y `gr 𝐈(Z)` es el ideal generado por las
componentes homogéneas de grado máximo `τ(f)` de los `f ∈ 𝐈(Z)` no nulos. La forma `(b^a)`
significa `a` bloques de tamaño `b`.

Formalización de cada noción (con `n = a * b`):

* `[n]` es `Fin (a * b)`; las variables `x_{\{i,j\}}` (`1 ≤ i < j ≤ n`) están indexadas por
  `Par n` (subconjuntos de dos elementos de `[n]`), el anillo `ℂ[𝐱]` es
  `MvPolynomial (Par n) ℂ` y un punto de `ℂ^{\binom{[n]}{2}}` es una función `Par n → ℂ`.
* Una partición no ordenada de `[n]` es un `Finpartition (Finset.univ : Finset (Fin n))`, y
  `punto π` es el punto `z(π)`.
* `Π_λ` es `puntosForma n forma`, donde `forma` es el multiconjunto de las partes de `λ`.
  Así `Π_{(b^a)}` (`a` bloques de tamaño `b`) es
  `puntosForma (a * b) (Multiset.replicate a b)` y `Π_{(a^b)}` (`b` bloques de tamaño `a`) es
  `puntosForma (a * b) (Multiset.replicate b a)`; ambos viven en el mismo espacio
  `Par (a * b) → ℂ`.
* `𝐈(Z)` es `MvPolynomial.vanishingIdeal ℂ Z`, el ideal de los polinomios que se anulan en `Z`.
* `gr 𝐈(Z)` es `gr (MvPolynomial.vanishingIdeal ℂ Z)`: el ideal generado por las componentes
  homogéneas de grado máximo `τ(f) = tau f` de los `f ∈ 𝐈(Z)` no nulos.
* La contención de ideales `⊆` es `≤` en `Ideal (MvPolynomial (Par (a * b)) ℂ)`.
* «Enteros positivos `a ≥ b`» se traduce en las hipótesis `0 < a`, `0 < b`, `b ≤ a`. Con ellas
  existen particiones de `[ab]` de ambas formas, así que los dos conjuntos de puntos son no
  vacíos. En los casos extremos el enunciado es cierto y no vacuo: si `a = b` los dos lados
  coinciden; si `b = 1` ambos lados son el ideal generado por las variables (y si además `a = 1`
  no hay variables y ambos lados son `⊥`). -/
def Conjetura : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → b ≤ a →
    gr (MvPolynomial.vanishingIdeal ℂ (puntosForma (a * b) (Multiset.replicate a b))) ≤
      gr (MvPolynomial.vanishingIdeal ℂ (puntosForma (a * b) (Multiset.replicate b a)))

end Conjeturas.Arxiv26021262301.B
