import Mathlib

namespace Conjeturas.Arxiv26110274901

open MvPolynomial

/-- The ring `R_N = ℂ[x_1, y_1, …, x_N, y_N]`: the variable `Sum.inl i` is `x_i` and the
variable `Sum.inr i` is `y_i`. -/
abbrev R (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) ℂ

/-- Bigrading weight: `x_i` has bidegree `(1,0)` and `y_i` has bidegree `(0,1)`. -/
def biweight (N : ℕ) : Fin N ⊕ Fin N → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

/-- A polynomial is bihomogeneous if it is homogeneous for the `(x-degree, y-degree)` grading. -/
def IsBihomogeneous {N : ℕ} (f : R N) : Prop :=
  ∃ d : ℕ × ℕ, IsWeightedHomogeneous (biweight N) f d

/-- Garsia–Haiman determinant `Δ_λ = det [x_i^{p_j} y_i^{q_j}]`, for a Young diagram `μ`
with `N` cells. Mathlib's `YoungDiagram` cells are pairs `(row, column)`; the paper's cell
`(p, q)` (column `p`, row `q`) is the Mathlib cell `(q, p)`, so the `x`-exponent is the
column `c.2` and the `y`-exponent is the row `c.1`. The cells are ordered by an arbitrary
(fixed) bijection `Fin N ≃ μ.cells`. -/
noncomputable def ghDet (N : ℕ) (μ : YoungDiagram) (h : μ.cells.card = N) : R N :=
  Matrix.det (fun i j : Fin N =>
    let c := (μ.cells.equivFin.symm (Fin.cast h.symm j)).1
    X (Sum.inl i) ^ c.2 * X (Sum.inr i) ^ c.1)

/-- The Garsia–Haiman module: the `ℂ`-span of all iterated partial derivatives of `Δ_λ`
(a list of variables encodes the sequence of partial derivatives applied; since partial
derivatives commute, these are exactly the `∂_x^a ∂_y^b Δ_λ`). -/
noncomputable def GH (N : ℕ) (μ : YoungDiagram) (h : μ.cells.card = N) : Submodule ℂ (R N) :=
  Submodule.span ℂ
    {f | ∃ l : List (Fin N ⊕ Fin N), f = l.foldr (fun v g => pderiv v g) (ghDet N μ h)}

/-- Conjecture (common basis for Garsia–Haiman modules).

Informal statement (paper): "For every `N` there is a basis of `ℂ[x_1,y_1,…,x_N,y_N]`,
consisting of bihomogeneous polynomials, such that every Garsia–Haiman module
`GH^𝔖_λ`, `λ ⊢ N`, is spanned by a subset of this basis."

Formalization: for every `N`, there is a `ℂ`-basis `B` (indexed by some type `ι`) of
`MvPolynomial (Fin N ⊕ Fin N) ℂ`, all of whose elements are bihomogeneous, such that for
every partition `λ ⊢ N` (encoded as a Young diagram `μ` with `N` cells), `GH_λ` equals
the span of those basis vectors that lie in `GH_λ` (i.e. `GH_λ` is spanned by `B ∩ GH_λ`,
which is the same as being spanned by some subset of `B`). -/
def Conjetura : Prop :=
  ∀ N : ℕ, ∃ (ι : Type) (B : Module.Basis ι ℂ (R N)),
    (∀ i, IsBihomogeneous (B i)) ∧
    ∀ (μ : YoungDiagram) (h : μ.cells.card = N),
      GH N μ h = Submodule.span ℂ (B '' {i | B i ∈ GH N μ h})

end Conjeturas.Arxiv26110274901
