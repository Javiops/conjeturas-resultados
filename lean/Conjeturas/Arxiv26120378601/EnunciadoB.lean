import Mathlib

/-!
# arXiv:2612.03786, Conjecture 4.2 (second, independent formalization)

T. Maki, *Extremal elements of the family of subtraction sets with common
P-positions in subtraction games* (December 2026), Section 4,
`\label{conj: necessary-of-minimum-element}`.

Original text:

> If $S$ is minimum in $\mathscr{S}(W)$, the following holds:
> $(S - M)\cap W=\{\vec{0}\}$. Here, $M=(W-W)^c$.

It is the converse of Theorem 3.1 ("$S$ is minimum in $\mathscr{S}(W)$ when
$(S-M)\cap W=\{\vec{0}\}$").

Setting of the paper (Section 1): "We fix $n \in \mathbb{N} = \{1, 2, \ldots\}$ and let
$\mathcal{X}=(\mathbb{N}_0)^n$ be the set of all positions. For
$S \subset \mathcal{X} \smallsetminus \{\vec{0}\}$, we denote by $G(S)$ the normal-play
subtraction game determined by $S$. Namely, $G(S)$ is the game where the set of successor
positions of $x\in\mathcal{X}$ is given by $x-S$, and the last player to move wins."
The paper writes `⊂` for "subset of, possibly equal".
-/

namespace Conjeturas.Arxiv26120378601.B

/-- The position set $\mathcal{X} = (\mathbb{N}_0)^n$: vectors of `n` natural numbers
(`ℕ` contains `0` in Lean). Addition and `0` are coordinatewise (Mathlib's `Pi` instances). -/
abbrev Position (n : ℕ) : Type := Fin n → ℕ

/-- The paper's set difference, which is **not** truncated subtraction:
"$U-V\coloneqq \{x\in\mathcal{X}\mid \exists u\in U, \exists v\in V, x=u-v\}$".
Here `u - v` is computed in $\mathbb{Z}^n$ and only results lying in $\mathcal{X}$ count,
so `x ∈ U - V` iff `x + v = u` for some `u ∈ U`, `v ∈ V`. We do not use Mathlib's
pointwise `U - V` on `ℕ`-vectors, because it would truncate negative coordinates to `0`. -/
def setSub {n : ℕ} (U V : Set (Position n)) : Set (Position n) :=
  {x | ∃ u ∈ U, ∃ v ∈ V, x + v = u}

/-- One move of $G(S)$: "the set of successor positions of $x$ is given by $x-S$", that is
(with `setSub` above) `y` is a successor of `x` iff `y = x - s` in $\mathcal{X}$ for some
`s ∈ S`, i.e. `y + s = x`. -/
def IsMove {n : ℕ} (S : Set (Position n)) (x y : Position n) : Prop :=
  ∃ s ∈ S, y + s = x

mutual
/-- `IsPPos S x`: `x` is a $\mathcal{P}$-position of $G(S)$. Paper (Section 2): "positions are
referred to as $\mathcal{P}$-positions if they are winning for the previous player, and
$\mathcal{N}$-positions if they are winning for the next player", with normal play ("the last
player to move wins").

We define the two classes together as the least solution of the usual rules: `x` is a
P-position when every move from `x` leads to an N-position (in particular when there is no
move), and `x` is an N-position when some move from `x` leads to a P-position. Being an
inductive predicate, a proof is a finite winning strategy, so this is exactly "winning for the
previous player" in normal play. When `0 ∉ S` every play is finite (the coordinate sum drops),
so every position is P or N; `SanityB.lean` proves this and the characterization (i), (ii) of
the paper's Remark in Section 2. -/
inductive IsPPos {n : ℕ} (S : Set (Position n)) : Position n → Prop
  | intro (x : Position n) : (∀ y, IsMove S x y → IsNPos S y) → IsPPos S x

/-- `IsNPos S x`: `x` is an $\mathcal{N}$-position of $G(S)$ (winning for the next player):
some move from `x` leads to a $\mathcal{P}$-position. -/
inductive IsNPos {n : ℕ} (S : Set (Position n)) : Position n → Prop
  | intro (x y : Position n) : IsMove S x y → IsPPos S y → IsNPos S x
end

/-- $\mathcal{P}(S)$, the set of $\mathcal{P}$-positions of $G(S)$. -/
def PPositions {n : ℕ} (S : Set (Position n)) : Set (Position n) :=
  {x | IsPPos S x}

/-- The family
"$\mathscr{S}(W)\coloneqq\{S\subset\mathcal{X}\smallsetminus\{\vec{0}\}\mid\mathcal{P}(S)=W\}$":
the subtraction sets avoiding $\vec 0$ (possibly infinite, possibly empty) whose set of
P-positions is exactly `W`. -/
def subtractionSets {n : ℕ} (W : Set (Position n)) : Set (Set (Position n)) :=
  {S | S ⊆ {0}ᶜ ∧ PPositions S = W}

/-- "$M=(W-W)^c$", complement taken in $\mathcal{X}$, with the paper's difference `setSub`.
By Theorem 2.2 of the paper it is the maximum of $\mathscr{S}(W)$ when that family is non-empty. -/
def maxSet {n : ℕ} (W : Set (Position n)) : Set (Position n) :=
  (setSub W W)ᶜ

/-- The conjecture read word for word: for every dimension `n ≥ 1`, every `W ⊆ 𝒳` and every
`S` that is minimum in $\mathscr{S}(W)$ (Mathlib's `IsLeast` for the order `⊆` on sets:
`S ∈ 𝒮(W)` and `S ⊆ T` for all `T ∈ 𝒮(W)`), we have `(S - M) ∩ W = {0}`.

This literal reading is **false** for a trivial reason, proved in `SanityB.lean`
(`statementLiteral_false`): for `S = ∅` every position is a P-position, so `W = 𝒳`,
$\mathscr{S}(\mathcal{X}) = \{\emptyset\}$ and `∅` is its minimum, but `(∅ - M) ∩ W = ∅`.
We keep it only to record the issue; `statement` below is the intended conjecture. -/
def statementLiteral : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ W S : Set (Position n),
    IsLeast (subtractionSets W) S → setSub S (maxSet W) ∩ W = {0}

/-- **Conjecture 4.2 of arXiv:2612.03786** (Maki). "If $S$ is minimum in $\mathscr{S}(W)$,
the following holds: $(S - M)\cap W=\{\vec{0}\}$. Here, $M=(W-W)^c$."

Modelling choices:
* positions are `Fin n → ℕ` for each `n ≥ 1` (the paper fixes $n \in \{1, 2, \ldots\}$);
* `W`, `S` are arbitrary sets of positions, possibly infinite; "S is minimum in 𝒮(W)" is
  `IsLeast (subtractionSets W) S`, which contains `S ⊆ 𝒳 ∖ {0}` and `𝒫(S) = W`;
* `S - M` is the paper's difference (`setSub`), not truncated subtraction;
* the one added hypothesis is `S.Nonempty`. Without it the statement fails for `S = ∅`
  (see `statementLiteral`), a degenerate case (`W = 𝒳`, the game with no move) that the paper
  does not discuss; all its examples have `S ≠ ∅`. For nonempty `S`
  the inclusion `{0} ⊆ (S - M) ∩ W` always holds (`S ⊆ M` by Theorem 2.2, so `s - s = 0` lies
  in `S - M`, and `0 ∈ 𝒫(S)`), so the content is `(S - M) ∩ W ⊆ {0}`. Equivalently one may drop
  `S.Nonempty` and write `⊆ {0}`. -/
def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ W S : Set (Position n),
    IsLeast (subtractionSets W) S → S.Nonempty → setSub S (maxSet W) ∩ W = {0}

/-- The second formalization under the name used in this repository. -/
def Conjetura : Prop := statement

end Conjeturas.Arxiv26120378601.B
