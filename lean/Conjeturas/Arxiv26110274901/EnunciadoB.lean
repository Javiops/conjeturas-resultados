import Mathlib

namespace Conjeturas.Arxiv26110274901.B

open MvPolynomial

/-- The ring `R_N = ℂ[x_1, y_1, …, x_N, y_N]`: the variable `Sum.inl i` is `x_i`,
the variable `Sum.inr i` is `y_i`. -/
abbrev R (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) ℂ

/-- Bigrading weight: `x_i` has bidegree `(1,0)`, `y_i` has bidegree `(0,1)`. -/
def bideg (N : ℕ) : Fin N ⊕ Fin N → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

/-- Garsia–Haiman determinant for an ordering `c : Fin N → ℕ × ℕ` of the cells of a
Young diagram.  Mathlib's `YoungDiagram` cell `(r, s)` is in row `r`, column `s`; the
paper's cell `(p, q)` has column `p` and row `q`, so `p = s`, `q = r`.
Entry `(i, j)` is `x_i ^ p_j * y_i ^ q_j`. -/
noncomputable def ghDet (N : ℕ) (c : Fin N → ℕ × ℕ) : R N :=
  Matrix.det (Matrix.of fun i j : Fin N =>
    (X (Sum.inl i) : R N) ^ (c j).2 * (X (Sum.inr i) : R N) ^ (c j).1)

/-- The Garsia–Haiman module: the `ℂ`-span of all iterated partial derivatives
`∂_x^a ∂_y^b Δ` (including `Δ` itself, the empty composition). -/
noncomputable def ghModule (N : ℕ) (c : Fin N → ℕ × ℕ) : Submodule ℂ (R N) :=
  Submodule.span ℂ
    {f | ∃ D ∈ Submonoid.closure
            (Set.range fun v : Fin N ⊕ Fin N =>
              ((pderiv v : Derivation ℂ (R N) (R N)).toLinearMap : Module.End ℂ (R N))),
          f = D (ghDet N c)}

/-- **Conjecture** (common basis for Garsia–Haiman modules).

"For every `N` there is a basis of `ℂ[x_1,y_1,…,x_N,y_N]`, consisting of bihomogeneous
polynomials, such that every Garsia–Haiman module `GH^𝔖_λ`, `λ ⊢ N`, is spanned by a
subset of this basis."

Formalization:
* partitions `λ ⊢ N` are Mathlib `YoungDiagram`s with `N` cells; an ordering of the cells
  is an injective `c : Fin N → ℕ × ℕ` whose range is exactly the set of cells
  (we quantify over all orderings; the module does not depend on it);
* bihomogeneous = weighted homogeneous for the weight `bideg` with values in `ℕ × ℕ`;
* the basis is a Mathlib `Basis ι ℂ (R N)`, and "spanned by a subset" means
  `GH_λ = span (B '' S)` for some `S ⊆ ι`. -/
def Conjetura : Prop :=
  ∀ N : ℕ, ∃ (ι : Type) (B : Module.Basis ι ℂ (R N)),
    (∀ i, ∃ d : ℕ × ℕ, IsWeightedHomogeneous (bideg N) (B i) d) ∧
    ∀ (μ : YoungDiagram) (c : Fin N → ℕ × ℕ),
      Function.Injective c → (∀ x, x ∈ μ.cells ↔ ∃ j, c j = x) →
        ∃ S : Set ι, ghModule N c = Submodule.span ℂ (B '' S)

end Conjeturas.Arxiv26110274901.B
