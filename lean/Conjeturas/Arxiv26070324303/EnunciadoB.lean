import Mathlib

namespace Conjeturas.Arxiv26070324303.B

open SimpleGraph

/-- A `q`-edge-colouring of the complete graph `K_N` (vertex set `Fin N`): an arbitrary map from
the edge set of `K_N` to the set of colours `Fin q` (not every colour has to be used). -/
abbrev EdgeColouring (N q : ℕ) : Type :=
  (⊤ : SimpleGraph (Fin N)).edgeSet → Fin q

/-- Let `f : G.Copy K_N` be a copy of `G` in `K_N` (in Mathlib a `Copy` is an injective graph
homomorphism, i.e. an isomorphism of `G` onto a not necessarily induced subgraph of `K_N`), and
let `c` be an edge-colouring of `K_N`. The vertex `v` of `G` (that is, the vertex `f v` of the
copy) is a *colour-change vertex* of the copy if the edges of the copy incident to it do not all
have the same colour, i.e. there are two edges `e₁, e₂` of `G` containing `v` whose images
`f.mapEdgeSet eᵢ` in `K_N` receive different colours. -/
def IsColourChangeVertex {V : Type*} {G : SimpleGraph V} {N q : ℕ} (c : EdgeColouring N q)
    (f : G.Copy (⊤ : SimpleGraph (Fin N))) (v : V) : Prop :=
  ∃ e₁ e₂ : G.edgeSet, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) ∧
    c (f.mapEdgeSet e₁) ≠ c (f.mapEdgeSet e₂)

/-- `R_q^k(G)`: the least `N` such that every `q`-edge-colouring of `K_N` contains a copy of `G`
with at most `k` colour-change vertices. (In `ℕ`, `sInf ∅ = 0`; this never matters below, since
the conjecture asserts the value `n ≥ 3 > 0`, so `R = n` is equivalent to `n` being the least
element of the set.) -/
noncomputable def colourChangeRamsey (q k : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {N : ℕ | ∀ c : EdgeColouring N q, ∃ f : G.Copy (⊤ : SimpleGraph (Fin N)),
    {v : V | IsColourChangeVertex c f v}.ncard ≤ k}

/-- **Conjecture (Allen–Böttcher–Clemens–Hamann–Skokan–Taraz).**
Original statement: "For all $k,n \in \mathbb{N}$, we have $R_k^{k}(C_n) = n$."
Here, for a subgraph `G ⊆ K_N` of an edge-coloured `K_N`, a vertex `v ∈ V(G)` is a
colour-change vertex of `G` if the edges of `G` at `v` do not all have the same colour, and
`R_q^k(G)` is the least `N` such that every `q`-edge-colouring of `K_N` contains a copy of `G`
with at most `k` colour-change vertices.

Formalization:
* `q`-edge-colourings of `K_N`: `EdgeColouring N q`, arbitrary maps
  `(⊤ : SimpleGraph (Fin N)).edgeSet → Fin q`.
* copies of `G` in `K_N`: Mathlib's `G.Copy ⊤` (injective homomorphisms `G →g K_N`).
* colour-change vertices: `IsColourChangeVertex`; their number is the `Set.ncard` of the set of
  colour-change vertices.
* `R_q^k(G)`: `colourChangeRamsey q k G`, the `sInf` ("least") of the set of good `N`.
* `C_n`: Mathlib's `cycleGraph n` on `Fin n` (`i ~ j ↔ i - j = 1 ∨ j - i = 1` in `Fin n`).
* quantifiers: `k` ranges over the positive integers (`1 ≤ k`: `k` is also the number of colours,
  `ℕ = {1, 2, …}`) and `n` over `n ≥ 3`, so that the cycle `C_n` is defined.
* The statement is formalized literally, for *all* `k ≥ 1` and `n ≥ 3`, with no "for `n`
  sufficiently large" hypothesis, because the paper does not state one. Read literally it is
  false: for `k = 3`, `n = 4`, colour the three perfect matchings of `K_4` with three different
  colours; every Hamilton cycle of `K_4` then alternates between two colours, so it has
  `4 > 3` colour-change vertices. -/
def Conjetura : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 3 ≤ n → colourChangeRamsey k k (cycleGraph n) = n

end Conjeturas.Arxiv26070324303.B
