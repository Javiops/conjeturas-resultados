import Mathlib

namespace Conjeturas.Arxiv26040371801

open Polynomial

/-- The rank of `A`: the codimension of the intersection of all the hyperplanes of `A`. -/
noncomputable def rango {m : ℕ} (A : Finset (Submodule ℝ (Fin m → ℝ))) : ℕ :=
  Module.finrank ℝ ((Fin m → ℝ) ⧸ (⨅ H ∈ A, H))

/-- The complement `ℝ^m ∖ ⋃ A` of the union of the hyperplanes of `A`. -/
def complemento {m : ℕ} (A : Finset (Submodule ℝ (Fin m → ℝ))) : Set (Fin m → ℝ) :=
  (⋃ H ∈ A, (H : Set (Fin m → ℝ)))ᶜ

/-- `Ch(A)`: the chambers of `A`, i.e. the connected components of `ℝ^m ∖ ⋃ A`. -/
abbrev Camara {m : ℕ} (A : Finset (Submodule ℝ (Fin m → ℝ))) : Type :=
  ConnectedComponents ↥(complemento A)

/-- The hyperplane `H` separates the chambers `C` and `D`: the points of `C` and the points of
`D` lie strictly on opposite sides of `H`. (A chamber is connected and does not meet the
hyperplanes of `A`, so all its points lie on the same side of each of them.) -/
def Separa {m : ℕ} {A : Finset (Submodule ℝ (Fin m → ℝ))} (H : Submodule ℝ (Fin m → ℝ))
    (C D : Camara A) : Prop :=
  ∀ x y : ↥(complemento A), ConnectedComponents.mk x = C → ConnectedComponents.mk y = D →
    H.toAffineSubspace.SOppSide (x : Fin m → ℝ) (y : Fin m → ℝ)

open Classical in
/-- `d(C, D)`: the number of hyperplanes of `A` separating the chambers `C` and `D`. -/
noncomputable def distancia {m : ℕ} {A : Finset (Submodule ℝ (Fin m → ℝ))}
    (C D : Camara A) : ℕ :=
  (A.filter fun H => Separa H C D).card

/-- The tope graph `T(A)`: its vertices are the chambers of `A`, and two chambers are adjacent
when exactly one hyperplane of `A` separates them. -/
def grafoTopes {m : ℕ} (A : Finset (Submodule ℝ (Fin m → ℝ))) : SimpleGraph (Camara A) :=
  SimpleGraph.fromRel fun C D => distancia C D = 1

/-- A graph is vertex-transitive when its automorphism group acts transitively on its vertices. -/
def EsVerticeTransitivo {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v w : V, ∃ φ : G ≃g G, φ v = w

open Classical in
/-- `Mag(A, q) ∈ ℚ(q)`: the sum of all the entries of `Z⁻¹`, where `Z = (q ^ d(C, D))_{C, D}`. -/
noncomputable def magnitud {m : ℕ} (A : Finset (Submodule ℝ (Fin m → ℝ)))
    [Fintype (Camara A)] : RatFunc ℚ :=
  ∑ C : Camara A, ∑ D : Camara A,
    (Matrix.of fun C D : Camara A => (RatFunc.X : RatFunc ℚ) ^ distancia C D)⁻¹ C D

/-- `χ_ℓ(A)`: the coefficient of `q ^ ℓ` in the expansion of `Mag(A, q)` as a power series. -/
noncomputable def chi {m : ℕ} (A : Finset (Submodule ℝ (Fin m → ℝ))) [Fintype (Camara A)]
    (ℓ : ℕ) : ℚ :=
  ((magnitud A : RatFunc ℚ) : LaurentSeries ℚ).coeff (ℓ : ℤ)

/-- **Koizumi–Liu conjecture on the magnitude of the tope graph of a hyperplane arrangement,
items (1)–(3)** (arXiv:2604.03718).

Original statement:

> Let `𝒜` be an arrangement of rank `r` and `n = #𝒜`. Let `Mag(𝒜, q) = P(q)/Q(q)` be the
> reduced form. Then
> 1. Suppose `r ≥ 3` is odd. Then `𝒯(𝒜)` is not vertex-transitive if and only if `Φ_{2n}(q)`
>    divides `Q(q)`.
> 2. Suppose `r ≥ 4` is even. Then `𝒯(𝒜)` is not vertex-transitive if and only if `Φ_n(q)`
>    divides `Q(q)`.
> 3. `(-1)^ℓ χ_ℓ(𝒜) ≥ 0` for sufficiently large `ℓ`.

(Items 4–6 of the original list, on the magnitude homology groups `MH_{k,ℓ}(𝒜)`, have already
been resolved and are not part of this statement.)

How each notion is formalized:

* *Arrangement*: a finite set `A` of distinct linear hyperplanes of `ℝ^m` (a central
  arrangement, the setting in which the rank is the codimension of the intersection of all the
  hyperplanes), i.e. `A : Finset (Submodule ℝ (Fin m → ℝ))` all of whose elements have
  dimension `m - 1` (`Module.finrank ℝ H + 1 = m`). `n = #𝒜` is `A.card` and the rank `r` is
  `rango A`.
* *Chambers*: `Camara A` is the type of connected components of `ℝ^m ∖ ⋃ A`. An arrangement
  has finitely many chambers (at most `2 ^ n`), so the instance argument `[Fintype (Camara A)]`
  is not a restriction: it only names the enumeration of the chambers that is needed to index
  sums and matrices (and `Fintype` is a subsingleton).
* *Metric and tope graph*: `distancia C D` is `d(C, D)`, the number of hyperplanes of `A` that
  separate `C` and `D`, i.e. that have `C` and `D` strictly on opposite sides (`Separa`).
  `grafoTopes A` is `𝒯(𝒜)`: `C` and `D` are adjacent when `d(C, D) = 1`, and `d` is the graph
  metric of `𝒯(𝒜)`. `EsVerticeTransitivo G` says that the automorphisms of `G` act
  transitively on its vertices.
* *Magnitude*: `magnitud A` is `Mag(𝒜, q) = ∑_{C, D} (Z⁻¹)_{C, D} ∈ ℚ(q)`, where
  `Z = (q ^ d(C, D))_{C, D}`, which is invertible over `ℚ(q) = RatFunc ℚ` because it is the
  identity matrix at `q = 0`.
* *Reduced form*: `Q` is `(magnitud A).denom`, the denominator of the reduced fraction over
  `ℚ`, normalized to be monic. The denominator of any reduced form `P / Q` with coprime
  `P, Q ∈ ℤ[q]` differs from it by a nonzero constant factor, so both are divisible by the
  same cyclotomic polynomials `Φ_k = Polynomial.cyclotomic k ℚ`.
* *`χ_ℓ`*: `chi A ℓ` is the coefficient of `q ^ ℓ` in the expansion of `Mag(𝒜, q)` as a power
  series in `q`, that is `Mag(𝒜, q) = ∑_{ℓ ≥ 0} χ_ℓ(𝒜) q ^ ℓ`; by the result of Hepworth and
  Willerton it is the Euler characteristic `∑_k (-1)^k rank MH_{k,ℓ}(𝒜)` of the magnitude
  homology of the graph `𝒯(𝒜)`. "For sufficiently large `ℓ`" is `∃ L, ∀ ℓ ≥ L`.

Remark. The statement is formalized as written, for every arrangement. As written, item 2
fails for the reducible arrangement `{x₁ = 0, x₂ = 0, x₃ = 0, x₁ + x₂ + x₃ = 0, x₄ = 0}` of
`ℝ⁴` (`r = 4`, `n = 5`): its tope graph is not regular, and `Φ₅` does not divide `det Z`, which
is a multiple of `Q`. Item 1 fails in the same way after adding a sixth hyperplane `x₅ = 0` in
`ℝ⁵` (`r = 5`, `n = 6`, with `Φ₁₂` in place of `Φ₅`). This was checked by exact computation on
sign vectors and is not formalized here. So the source may implicitly assume that `𝒜` is
irreducible; no such hypothesis appears in the quoted statement and none is assumed here. -/
def Conjetura : Prop :=
  ∀ (m : ℕ) (A : Finset (Submodule ℝ (Fin m → ℝ))),
    (∀ H ∈ A, Module.finrank ℝ H + 1 = m) →
    ∀ [Fintype (Camara A)],
      (3 ≤ rango A → Odd (rango A) →
        (¬ EsVerticeTransitivo (grafoTopes A) ↔
          cyclotomic (2 * A.card) ℚ ∣ (magnitud A).denom)) ∧
      (4 ≤ rango A → Even (rango A) →
        (¬ EsVerticeTransitivo (grafoTopes A) ↔
          cyclotomic A.card ℚ ∣ (magnitud A).denom)) ∧
      ∃ L : ℕ, ∀ ℓ : ℕ, L ≤ ℓ → 0 ≤ (-1 : ℚ) ^ ℓ * chi A ℓ

end Conjeturas.Arxiv26040371801
