import Mathlib

/-!
# arXiv:2612.03786, Conjecture 4.2 (minimum subtraction sets)

Source: T. Maki, "Extremal elements of the family of subtraction sets with common
P-positions in subtraction games", arXiv:2612.03786 (December 2026), Section 4
(`\label{conj: necessary-of-minimum-element}`). The definitions are in Section 1 and Section 2.

The arXiv text is under the arXiv non-exclusive license, so the definitions below are close
paraphrases with pointers to the paper. Only the conjecture and the one-line definition of
`𝒮(W)` are quoted.

## Setting (Sections 1 and 2, paraphrased)

* Fix `n ≥ 1`. The positions are `X = (ℕ₀)^n`.
* For `U, V ⊆ X`, the set `U - V` is the set of all `x ∈ X` with `x = u - v` for some `u ∈ U`,
  `v ∈ V`. Only differences that lie in `X` (all coordinates `≥ 0`) are kept.
* For `S ⊆ X ∖ {0}` (finite or infinite), `G(S)` is the subtraction game where the moves from
  `x` go to the positions `x - s` with `s ∈ S` and `x - s ∈ X`. It is played under the normal
  play rule (the player who cannot move loses). `P(S)` is its set of P-positions.
* `𝒮(W) = {S ⊆ X ∖ {0} : P(S) = W}` for `W ⊆ X`.
* `S` is minimum in `𝒮(W)` when `S ∈ 𝒮(W)` and `S ⊆ S₁` for every `S₁ ∈ 𝒮(W)`.
* `M = (W - W)^c = X ∖ (W - W)`.

## Modelling choices

* Positions: `X = Fin n → ℕ`. Subsets of `X` are `Set (Fin n → ℕ)`. The order on `X` is
  Mathlib's pointwise order, and `x - y` is pointwise truncated subtraction.
* `setSub U V = {x | ∃ u ∈ U, ∃ v ∈ V, u = x + v}`. For `x, u, v ∈ X`, the integer vector
  identity `x = u - v` is the same as `u = x + v`, so this is exactly the paper's `U - V`
  (only differences that lie in `X`).
* P-positions (`PPos S`) are defined by well-founded recursion on the pointwise strict order
  `<` of `Fin n → ℕ` (well-founded by Mathlib's instance `Pi.wellFoundedLT`):
  `x ∈ PPos S` iff for every `y < x` with `x - y ∈ S`, `y ∉ PPos S`.
  This is the usual recursive description of the P-positions of a finite-depth impartial
  game in normal play: a position is a P-position iff every move from it goes to an
  N-position (in particular, a position with no move is a P-position).
  It describes the moves of `G(S)` exactly when `0 ∉ S`: if `s ∈ S`, `s ≠ 0` and `s ≤ x`
  (that is, `x - s ∈ X`), then `y = x - s` satisfies `y < x` and `x - y = s`; and if `y < x`
  and `s = x - y ∈ S`, then `s ≤ x` and `x - s = y`. A move `s = 0` is never counted, which
  does not matter because `𝒮(W)` only contains sets with `0 ∉ S`.
  Every move lowers the position strictly in the pointwise order, so the game always ends and
  this recursion is well defined, also for infinite `S`.
* `SW W` is `𝒮(W)`: the sets `S` with `0 ∉ S` (that is, `S ⊆ X ∖ {0}`) and `PPos S = W`.
* `IsMinimum W S`: `S ∈ SW W` and `S ⊆ S₁` for all `S₁ ∈ SW W`.
* `M W = (setSub W W)ᶜ`, the complement taken in `X`.
* `statement` quantifies over every `n ≥ 1`, every `W ⊆ X` and every nonempty `S ⊆ X`; the
  hypothesis `IsMinimum W S` already gives `0 ∉ S` and `PPos S = W`. The hypothesis that `S` is
  nonempty is added because the word-for-word reading fails for `S = ∅` for a trivial reason;
  see the docstring of `statement`.
-/

namespace Conjeturas.Arxiv26120378601

/-- The paper's `U - V` for `U, V ⊆ X = (ℕ₀)^n`: all `x ∈ X` with `x = u - v` for some
`u ∈ U` and `v ∈ V`. The identity `x = u - v` is written as `u = x + v`, so only differences
that lie in `X` are kept. -/
def setSub {n : ℕ} (U V : Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  {x | ∃ u ∈ U, ∃ v ∈ V, u = x + v}

/-- The P-positions of the subtraction game `G(S)` on `X = (ℕ₀)^n`, by well-founded recursion
on the pointwise order: `x` is a P-position iff no move from `x` goes to a P-position. A move
from `x` goes to a position `y < x` with `x - y ∈ S` (see the module docstring for why these
are exactly the moves `x ↦ x - s`, `s ∈ S`, when `0 ∉ S`). -/
def PPos {n : ℕ} (S : Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  {x | (wellFounded_lt (α := Fin n → ℕ)).fix (C := fun _ => Prop)
    (fun x rec => ∀ y (h : y < x), x - y ∈ S → ¬ rec y h) x}

/-- `𝒮(W)`: the subtraction sets `S ⊆ X ∖ {0}` whose set of P-positions is `W`. -/
def SW {n : ℕ} (W : Set (Fin n → ℕ)) : Set (Set (Fin n → ℕ)) :=
  {S | (0 : Fin n → ℕ) ∉ S ∧ PPos S = W}

/-- `S` is the minimum element of `𝒮(W)`. -/
def IsMinimum {n : ℕ} (W S : Set (Fin n → ℕ)) : Prop :=
  S ∈ SW W ∧ ∀ S₁ ∈ SW W, S ⊆ S₁

/-- `M = (W - W)^c`, the complement taken in `X = (ℕ₀)^n`. -/
def M {n : ℕ} (W : Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  (setSub W W)ᶜ

/-- **Conjecture 4.2 of arXiv:2612.03786.** Quoted from the paper (Section 4):
"If $S$ is minimum in $\mathscr{S}(W)$, the following holds:
$(S - M)\cap W=\{\vec{0}\}$. Here, $M=(W-W)^c$."

Formal version: for every `n ≥ 1`, every `W ⊆ (ℕ₀)^n` and every `S`, if `S` is the minimum
element of `𝒮(W)` and `S` is nonempty, then `(S - M) ∩ W = {0}` with `M = (W - W)^c`. See the
module docstring for the model of the game and of the set operations.

Why `S` is assumed to be nonempty. The paper defines
"$\mathscr{S}(W)\coloneqq\{S\subset\mathcal{X}\smallsetminus\{\vec{0}\}\mid\mathcal{P}(S)=W\}$",
so `S = ∅` is allowed. Read word for word, the conjecture is false for `S = ∅`, for a trivial
reason. The game `G(∅)` has no move, so every position is a P-position and `P(∅) = X`. Take
`W = X`. A set `S ⊆ X ∖ {0}` with `P(S) = X` must be empty: for `s ∈ S`, the move `s` goes from
the P-position `s` to the P-position `0`. So `𝒮(X) = {∅}`, and `∅` is its minimum. But
`∅ - M = ∅`, so `(∅ - M) ∩ W = ∅ ≠ {0}`. The paper does not discuss this case. The intended
content is about nonempty subtraction sets: for a nonempty `S ∈ 𝒮(W)` the inclusion
`{0} ⊆ (S - M) ∩ W` always holds (`M` is the maximum of `𝒮(W)` by Section 2 of the paper, so
`S ⊆ M` and `0 = s - s ∈ S - M`; and `0 ∈ P(S) = W`). So the real question is whether
`(S - M) ∩ W ⊆ {0}`, and `statement` adds the hypothesis `S.Nonempty`.

The literal statement (without `S.Nonempty`) is false by the example above. The counterexample
in `Solution.lean` (`n = 1`, `S = {2, 3}`, `W = {x : x mod 5 ∈ {0, 1}}`) has `S` nonempty, so
it refutes this reading. It also refutes the weaker form with `⊆ {0}` in place of `= {0}`,
because `1 ∈ (S - M) ∩ W` there. -/
def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ W S : Set (Fin n → ℕ),
    IsMinimum W S → S.Nonempty → setSub S (M W) ∩ W = {0}

/-- The conjecture under the name used in this repository. -/
def Conjetura : Prop := statement

end Conjeturas.Arxiv26120378601
