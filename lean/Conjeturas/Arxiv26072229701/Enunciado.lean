import Mathlib

namespace Conjeturas.Arxiv26072229701

open scoped LinearAlgebra.Projectivization

/-- Directions determined by `T ⊆ AG(4,p) = GF(p)^4`: the points `[t - t']` of
`PG(3,p) = ℙ(GF(p)^4)` with `t, t' ∈ T`, `t ≠ t'`. -/
def direcciones (p : ℕ) [Fact p.Prime] (T : Finset (Fin 4 → ZMod p)) :
    Set (ℙ (ZMod p) (Fin 4 → ZMod p)) :=
  {P | ∃ t ∈ T, ∃ t' ∈ T, ∃ h : t - t' ≠ 0, Projectivization.mk (ZMod p) (t - t') h = P}

/-- Part (i) for the prime `p`: every set `T` of `p^2` points of `AG(4,p)` determines all
points of some line of `PG(3,p)`. A line of `PG(3,p)` is a `2`-dimensional subspace `W` of
`GF(p)^4`; its points are the `P` whose underlying `1`-dimensional subspace lies in `W`. -/
def ParteI (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ T : Finset (Fin 4 → ZMod p), T.card = p ^ 2 →
    ∃ W : Submodule (ZMod p) (Fin 4 → ZMod p), Module.finrank (ZMod p) W = 2 ∧
      ∀ P : ℙ (ZMod p) (Fin 4 → ZMod p), P.submodule ≤ W → P ∈ direcciones p T

open Classical in
/-- The code `C` (a set of words of length `m` over the alphabet `A`) has minimum Hamming
distance exactly `d`. -/
def TieneDistMin {m : ℕ} {A : Type*} (C : Set (Fin m → A)) (d : ℕ) : Prop :=
  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = d

/-- Puncturing a word of length `n + 1` at the new (last) coordinate. -/
def perforar {n : ℕ} {A : Type*} (x : Fin (n + 1) → A) : Fin n → A :=
  fun i => x i.castSucc

/-- `C'` is an extension of the code `C` of length `n` and minimum distance `d`: a code of
length `n + 1` over the same alphabet, with the same number of words, minimum distance
`d + 1`, whose puncturing at the new coordinate is `C`. -/
def EsExtension {n : ℕ} {A : Type*} (C : Set (Fin n → A)) (d : ℕ)
    (C' : Set (Fin (n + 1) → A)) : Prop :=
  C'.ncard = C.ncard ∧ TieneDistMin C' (d + 1) ∧ perforar '' C' = C

/-- Part (ii) for the prime `p`: every extendable additive `(n,2,d)_{p^2/p}`-code (a
`GF(p)`-subspace of `GF(p^2)^n` of `GF(p)`-dimension `4`, minimum distance `d`) admits an
additive (`GF(p)`-linear) extension. -/
def ParteII (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n d : ℕ) (C : Submodule (ZMod p) (Fin n → GaloisField p 2)),
    Module.finrank (ZMod p) C = 4 →
    TieneDistMin (C : Set (Fin n → GaloisField p 2)) d →
    (∃ C' : Set (Fin (n + 1) → GaloisField p 2),
      EsExtension (C : Set (Fin n → GaloisField p 2)) d C') →
    ∃ C' : Submodule (ZMod p) (Fin (n + 1) → GaloisField p 2),
      EsExtension (C : Set (Fin n → GaloisField p 2)) d (C' : Set (Fin (n + 1) → GaloisField p 2))

/-- Conjecture (arXiv 2607.22297, `conj:m2`):

> Let $p$ be a prime.
> (i) Every set of $p^{2}$ points of $\mathrm{AG}(4,p)$ determines all points of some line
>     of $\mathrm{PG}(3,p)$.
> (ii) Consequently, every extendable additive $(n,2,d)_{p^2/p}$-code admits an additive
>     extension.

Formalization.
* `p` ranges over all primes (`[Fact p.Prime]`); `GF(p) = ZMod p`, `GF(p^2) = GaloisField p 2`.
* (i): `AG(4,p)` is `Fin 4 → ZMod p` and its hyperplane at infinity is
  `PG(3,p) = ℙ (ZMod p) (Fin 4 → ZMod p)`. A set of `p^2` points is a `Finset` of card `p ^ 2`.
  `T` determines the direction `[t - t']` for all `t ≠ t'` in `T` (`direcciones`). A line of
  `PG(3,p)` is a `2`-dimensional `ZMod p`-subspace `W`; its points are the `P` with
  `P.submodule ≤ W`. The claim: some line has all its points in `direcciones p T`.
* (ii): an additive `(n,2,d)_{p^2/p}`-code is a `ZMod p`-submodule `C` of
  `Fin n → GaloisField p 2` with `finrank = 4` (i.e. `p^4` words) and minimum Hamming distance
  exactly `d` (`TieneDistMin`). An extension of `C` is a set `C'` of words of length `n + 1`
  over `GaloisField p 2` with as many words as `C`, minimum distance `d + 1`, and whose image
  under deletion of the last coordinate is `C` (`EsExtension`). `C` is extendable if some
  extension exists; an additive extension is an extension that is a `ZMod p`-submodule.
* The conjecture is the conjunction of (i) and (ii) for every prime `p`. -/
def Conjetura : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ParteI p ∧ ParteII p

end Conjeturas.Arxiv26072229701
