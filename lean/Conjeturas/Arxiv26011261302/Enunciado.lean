import Mathlib

namespace Conjeturas.Arxiv26011261302

/-- Una familia `𝒜` de elementos de un grupo `G` es *`p`-singular* si `σ * π⁻¹` es un elemento
`p`-singular (su orden es divisible por `p`) para cualesquiera `σ, π ∈ 𝒜` distintos.
Equivalentemente, `𝒜` es un conjunto independiente del grafo de Cayley
`Γ_{p'}(G) = Cay(G, {g ≠ 1 : g es p-regular})`. Solo se usa con `G` finito, donde `orderOf`
es el orden habitual (positivo) de un elemento. -/
def EsFamiliaPSingular {G : Type*} [Group G] (p : ℕ) (𝒜 : Finset G) : Prop :=
  ∀ σ ∈ 𝒜, ∀ π ∈ 𝒜, σ ≠ π → p ∣ orderOf (σ * π⁻¹)

/-- Una familia es *extremal* si es `p`-singular y tiene cardinal máximo entre todas las
familias `p`-singulares de `G`. -/
def EsExtremal {G : Type*} [Group G] (p : ℕ) (𝒜 : Finset G) : Prop :=
  EsFamiliaPSingular p 𝒜 ∧ ∀ ℬ : Finset G, EsFamiliaPSingular p ℬ → ℬ.card ≤ 𝒜.card

/-- `𝒜` es un *doble trasladado* `g P h` (con `g, h ∈ G`) de un `p`-subgrupo de Sylow `P` de `G`.
Con `g = h = 1` se obtienen los propios `p`-subgrupos de Sylow. -/
def EsDobleTrasladadoDeSylow {G : Type*} [Group G] (p : ℕ) (𝒜 : Finset G) : Prop :=
  ∃ (P : Sylow p G) (g h : G), (𝒜 : Set G) = (fun x => g * x * h) '' (P : Set G)

/-- **Conjetura (Lindzey, arXiv:2601.12613).** Enunciado original:

> Let `p ∈ ℕ` be a prime and `q` be a power of `p`. Then the Sylow `p`-subgroups and their
> double-translates are the extremal `p`-singular families of `GL_{n,q}` for all `n ≥ 2`.

Formalización de cada noción:

* `p` primo: `[Fact p.Prime]`; `q = p ^ a` con `1 ≤ a`; el cuerpo `𝔽_q` es `GaloisField p a`
  (que tiene `p ^ a` elementos cuando `a ≠ 0`) y `GL_{n,q} = GL_n(𝔽_q)` es
  `GL (Fin n) (GaloisField p a)`, con la hipótesis `2 ≤ n`.
* Elemento `p`-singular: su orden es divisible por `p` (`p ∣ orderOf g`); en `GL_n(𝔽_q)` equivale
  a no ser semisimple.
* Familia `p`-singular (`EsFamiliaPSingular`): `σ π⁻¹` es `p`-singular para cualesquiera
  `σ ≠ π` de la familia.
* Familia extremal (`EsExtremal`): familia `p`-singular de cardinal máximo.
* Sylow `p`-subgrupos y sus dobles trasladados (`EsDobleTrasladadoDeSylow`): los conjuntos
  `g P h` con `P : Sylow p G` y `g, h ∈ G`.

La conjetura afirma que las familias extremales son exactamente esos conjuntos: una familia es
`p`-singular de cardinal máximo si y solo si es un doble trasladado de un `p`-subgrupo de Sylow.
En particular (implicación `←`) el cardinal máximo de una familia `p`-singular es el orden de un
`p`-subgrupo de Sylow, `q ^ (n.choose 2)`. -/
def Conjetura : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a n : ℕ), 1 ≤ a → 2 ≤ n →
    ∀ 𝒜 : Finset (GL (Fin n) (GaloisField p a)),
      EsExtremal p 𝒜 ↔ EsDobleTrasladadoDeSylow p 𝒜

end Conjeturas.Arxiv26011261302
