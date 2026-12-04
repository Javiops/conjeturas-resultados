import Mathlib

namespace Conjeturas.Arxiv26011261302.B

/-- Una familia finita `F` de elementos de un grupo `G` es `p`-singular si `σ * π⁻¹` es un
elemento `p`-singular (su orden es divisible por `p`) para cualesquiera `σ, π ∈ F` distintos.
Equivale a que `F` sea un conjunto independiente del grafo de Cayley `Γ_{p'}(G)` generado por
los elementos `p`-regulares distintos de `1`. -/
def FamiliaPSingular {G : Type*} [Group G] (p : ℕ) (F : Finset G) : Prop :=
  (F : Set G).Pairwise fun σ π => p ∣ orderOf (σ * π⁻¹)

/-- Una familia `p`-singular es extremal si tiene cardinal máximo entre todas las familias
`p`-singulares de `G`. -/
def FamiliaExtremal {G : Type*} [Group G] (p : ℕ) (F : Finset G) : Prop :=
  FamiliaPSingular p F ∧ ∀ F' : Finset G, FamiliaPSingular p F' → F'.card ≤ F.card

/-- `F` es un doble trasladado `g P h` (con `g, h ∈ G`) de un `p`-subgrupo de Sylow `P` de `G`.
Con `g = h = 1` se obtiene el propio `P`. -/
def DobleTrasladadoDeSylow {G : Type*} [Group G] (p : ℕ) (F : Finset G) : Prop :=
  ∃ (P : Sylow p G) (g h : G), (F : Set G) = (fun x => g * x * h) '' (P : Set G)

/-- **Conjetura (Lindzey, arXiv:2601.12613).** Enunciado original:

> Let $p \in \mathbb{N}$ be a prime and $q$ be a power of $p$. Then the Sylow $p$-subgroups and
> their double-translates are the extremal $p$-singular families of $\mathrm{GL}_{n,q}$ for all
> $n \geq 2$.

Formalización de cada noción:

* `p` primo y `q = p ^ a` con `a ≥ 1`: hipótesis `p.Prime` y `1 ≤ a`.
* `GL_{n,q} = GL_n(𝔽_q)` con `n ≥ 2`: `Matrix.GeneralLinearGroup (Fin n) K`, donde `K` es un
  cuerpo finito cualquiera con `Fintype.card K = p ^ a` (todos son isomorfos a `𝔽_q`), y `2 ≤ n`.
* Elemento `p`-singular: su orden es divisible por `p`, es decir, `p ∣ orderOf g`.
* Familia `p`-singular: `FamiliaPSingular p F`, es decir, `σ * π⁻¹` es `p`-singular para todo
  par de elementos distintos `σ, π` de `F` (un `Finset` de `GL_n(K)`). El extracto del artículo
  no da esta definición de forma explícita: es la inferida de su contexto.
* Familia extremal: `FamiliaExtremal p F`, familia `p`-singular de cardinal máximo.
* Subgrupos de Sylow y sus dobles trasladados: `DobleTrasladadoDeSylow p F`, es decir,
  `F = g P h` para ciertos `P : Sylow p G` y `g, h ∈ G`.

La conjetura afirma que las familias extremales son exactamente los dobles trasladados de los
`p`-subgrupos de Sylow. La dirección `←` dice que el cardinal máximo de una familia `p`-singular
es el orden de un `p`-subgrupo de Sylow de `GL_n(𝔽_q)` (que es `q ^ (n choose 2)`); la dirección
`→` es la unicidad.

Advertencia (argumento hecho a mano, no formalizado): con esta definición de familia
`p`-singular la dirección `→` falla si `q ≥ 3`. Si `P` es un `p`-subgrupo de Sylow, `u ∈ P` con
`u ≠ 1` y `z ≠ 1` es una matriz escalar, entonces `(P \ {u}) ∪ {z * u}` es una familia
`p`-singular con tantos elementos como `P` que no es de la forma `g P' h`: o bien es extremal,
o bien el máximo supera el orden de `P` y entonces ninguna familia extremal es de esa forma. -/
def Conjetura : Prop :=
  ∀ (p a n : ℕ) (K : Type) [Field K] [Fintype K],
    p.Prime → 1 ≤ a → Fintype.card K = p ^ a → 2 ≤ n →
      ∀ F : Finset (Matrix.GeneralLinearGroup (Fin n) K),
        FamiliaExtremal p F ↔ DobleTrasladadoDeSylow p F

end Conjeturas.Arxiv26011261302.B
