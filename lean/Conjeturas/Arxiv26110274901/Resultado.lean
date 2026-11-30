import Conjeturas.Arxiv26110274901.Enunciado

/-!
# Refutation of the common-basis conjecture for Garsia–Haiman modules (N = 6)

Let `X = GH_(3,3)`, `Y = GH_(2,2,2)`, `Z = GH_(4,1,1)` (subspaces of `ℂ[x_1,y_1,…,x_6,y_6]`).
If a basis `B` adapted to all three existed, then `X ⊓ (Y ⊔ Z) ≤ (X ⊓ Y) ⊔ (X ⊓ Z)`
(`distrib_of_basis`). We exhibit an explicit `v = ∂^{lX} Δ_X ∈ X ∩ (Y + Z)` and a linear
functional `F_β(f) = (β(∂) f)(0)` with
* `F_β` vanishing on `Y` (because `β(∂) Δ_Y = 0`),
* `F_β = F_δ + F_γ` with `F_δ` vanishing on `X` and `F_γ` vanishing on `Z`,
* `F_β(v) ≠ 0`,
so `v ∉ (X ⊓ Y) ⊔ (X ⊓ Z)`, a contradiction.

The polynomial identities behind these facts (`β(∂)Δ_Y = 0`, `δ(∂)Δ_X = 0`, `γ(∂)Δ_Z = 0`,
the expression of `6 v` as an element of `Y + Z`, and `F_β(∂^{lX}Δ_X) = 4`) are verified by
evaluating a list-based polynomial arithmetic in the kernel (`decide +kernel`); the
determinants `Δ_λ` are computed by Laplace expansion, and every list operation is proved to
agree with the corresponding operation of `MvPolynomial`.
-/

namespace Conjeturas.Arxiv26110274901

open MvPolynomial

namespace Refut

/-! ## Computable polynomials -/

abbrev V6 := Fin 6 ⊕ Fin 6
/-- Exponent vector: position `i` is the exponent of `x_i`, position `6 + i` that of `y_i`. -/
abbrev Exp := List ℕ
abbrev Poly := List (Exp × ℤ)

def idx : V6 → ℕ := Sum.elim (fun i => (i : ℕ)) (fun i => 6 + (i : ℕ))

def addExp : Exp → Exp → Exp
  | [], f => f
  | a :: e, [] => a :: e
  | a :: e, b :: f => (a + b) :: addExp e f

def mulP (p q : Poly) : Poly := p.flatMap fun t => q.map fun s => (addExp t.1 s.1, t.2 * s.2)
def negP (p : Poly) : Poly := p.map fun t => (t.1, -t.2)
def smulP (c : ℤ) (p : Poly) : Poly := p.map fun t => (t.1, c * t.2)

def decAt : ℕ → Exp → Exp
  | _, [] => []
  | 0, a :: e => (a - 1) :: e
  | k+1, a :: e => a :: decAt k e

def derivP (v : V6) (p : Poly) : Poly :=
  (p.map fun t => (decAt (idx v) t.1, t.2 * ((t.1.getD (idx v) 0 : ℕ) : ℤ))).filter
    fun t => t.2 ≠ 0

def derivsP (l : List V6) (p : Poly) : Poly := l.foldr derivP p

/-- A differential operator `Σ c ∂^l` is a list of pairs `(l, c)`. -/
def opRep (g : List (List V6 × ℤ)) (p : Poly) : Poly :=
  g.flatMap fun t => smulP t.2 (derivsP t.1 p)

def negG (g : List (List V6 × ℤ)) : List (List V6 × ℤ) := g.map fun t => (t.1, -t.2)

def ltE : Exp → Exp → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: e, b :: f => a < b || (a = b && ltE e f)

def mergeP : ℕ → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _+1, [], q => q
  | _+1, s :: p, [] => s :: p
  | n+1, s :: p, t :: q =>
    if s.1 = t.1 then (s.1, s.2 + t.2) :: mergeP n p q
    else if ltE s.1 t.1 then s :: mergeP n p (t :: q)
    else t :: mergeP n (s :: p) q

def mergePairs : List Poly → List Poly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => mergeP (p.length + q.length) p q :: mergePairs rest

def mergeAll : ℕ → List Poly → Poly
  | _, [] => []
  | _, [p] => p
  | 0, p :: q :: l => (p :: q :: l).flatten
  | k+1, p :: q :: l => mergeAll k (mergePairs (p :: q :: l))

def sortP (p : Poly) : Poly := mergeAll 32 (p.map fun t => [t])

def isZeroP (p : Poly) : Bool := (sortP p).all fun t => t.2 = 0

def finList : (n : ℕ) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (finList n).map Fin.succ

/-- Laplace expansion along the first row. -/
def detRep : (n : ℕ) → (Fin n → Fin n → Poly) → Poly
  | 0, _ => [([], 1)]
  | n+1, A => (finList (n+1)).flatMap fun (j : Fin (n+1)) =>
      smulP ((-1) ^ (j : ℕ)) (mulP (A 0 j) (detRep n (fun i k => A i.succ (j.succAbove k))))

/-- exponent vector of `x_i^a y_i^b` -/
def entExp (i : Fin 6) (a b : ℕ) : Exp :=
  (List.range 12).map fun k => if k = (i : ℕ) then a else if k = 6 + (i : ℕ) then b else 0

def matRep (c : Fin 6 → ℕ × ℕ) : Fin 6 → Fin 6 → Poly :=
  fun i j => [(entExp i (c j).2 (c j).1, 1)]

/-! ## The certificate -/

/-- Cells (Mathlib convention `(row, column)`) of `(3,3)`, `(2,2,2)`, `(4,1,1)`. -/
def cX : Fin 6 → ℕ × ℕ := ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)]
def cY : Fin 6 → ℕ × ℕ := ![(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)]
def cZ : Fin 6 → ℕ × ℕ := ![(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)]

def DX : Poly := detRep 6 (matRep cX)
def DY : Poly := detRep 6 (matRep cY)
def DZ : Poly := detRep 6 (matRep cZ)

open Sum in
/-- `β = Σ_{i≤3} x_i y_4² − (x_4 + x_5)(y_4 y_5 + y_5²)`: annihilates `Δ_(2,2,2)`. -/
def gB : List (List V6 × ℤ) :=
  [([inl 0, inr 4, inr 4], 1), ([inl 1, inr 4, inr 4], 1), ([inl 2, inr 4, inr 4], 1),
   ([inl 3, inr 4, inr 4], 1), ([inl 4, inr 4, inr 5], -1), ([inl 4, inr 5, inr 5], -1),
   ([inl 5, inr 4, inr 5], -1), ([inl 5, inr 5, inr 5], -1)]

open Sum in
/-- `δ = −Σ_{i≠j ≤ 3} x_i y_j²`: annihilates `Δ_(3,3)`; `β − δ` annihilates `Δ_(4,1,1)`. -/
def gD : List (List V6 × ℤ) :=
  [([inl 0, inr 1, inr 1], -1), ([inl 0, inr 2, inr 2], -1), ([inl 0, inr 3, inr 3], -1),
   ([inl 1, inr 0, inr 0], -1), ([inl 1, inr 2, inr 2], -1), ([inl 1, inr 3, inr 3], -1),
   ([inl 2, inr 0, inr 0], -1), ([inl 2, inr 1, inr 1], -1), ([inl 2, inr 3, inr 3], -1),
   ([inl 3, inr 0, inr 0], -1), ([inl 3, inr 1, inr 1], -1), ([inl 3, inr 2, inr 2], -1)]

open Sum in
/-- `v = ∂_{x_1} ∂_{x_3}² ∂_{x_4}² ∂_{y_0} Δ_(3,3)`. -/
def lX : List V6 := [inl 1, inl 3, inl 3, inl 4, inl 4, inr 0]

open Sum in
def lZ : List V6 := [inl 0, inl 0, inl 0, inl 3, inl 4, inr 1]

open Sum in
/-- `6 v + ∂^{lZ} Δ_(4,1,1) = gY(∂) Δ_(2,2,2)`. -/
def gY : List (List V6 × ℤ) :=
  [([inl 0, inl 5, inr 0, inr 0, inr 1, inr 2], -6),
   ([inl 2, inl 5, inr 1, inr 1, inr 2, inr 2], -6),
   ([inl 1, inl 2, inr 2, inr 2, inr 5, inr 5], -6),
   ([inl 0, inl 4, inr 2, inr 2, inr 4, inr 5], -6),
   ([inl 2, inl 3, inr 2, inr 2, inr 3, inr 5], 6),
   ([inl 4, inl 5, inr 2, inr 2, inr 4, inr 5], -6),
   ([inl 0, inl 3, inr 1, inr 3, inr 4, inr 5], -6),
   ([inl 1, inl 5, inr 0, inr 0, inr 1, inr 2], -6),
   ([inl 1, inl 5, inr 0, inr 0, inr 3, inr 5], 6),
   ([inl 3, inl 5, inr 1, inr 3, inr 5, inr 5], -6),
   ([inl 3, inl 4, inr 0, inr 0, inr 1, inr 1], 6),
   ([inl 4, inl 5, inr 1, inr 4, inr 4, inr 5], 6),
   ([inl 3, inl 5, inr 0, inr 0, inr 4, inr 5], -6)]

set_option maxRecDepth 100000 in
theorem chk1 : isZeroP (opRep gD DX) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk2 : isZeroP (opRep gB DY) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk3 : isZeroP (opRep (gB ++ negG gD) DZ) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk4 :
    isZeroP (smulP 6 (derivsP lX DX) ++ derivsP lZ DZ ++ negP (opRep gY DY)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chk5 : isZeroP (opRep gB (derivsP lX DX) ++ [(List.replicate 12 0, -4)]) = true := by
  decide +kernel

/-! ## Semantics -/

noncomputable def monF (e : Exp) : V6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => e.getD (idx v) 0)

lemma monF_apply (e : Exp) (v : V6) : monF e v = e.getD (idx v) 0 := by
  simp [monF]

noncomputable def den (p : Poly) : R 6 := (p.map fun t => monomial (monF t.1) (t.2 : ℂ)).sum

@[simp] lemma den_nil : den [] = 0 := by simp [den]

@[simp] lemma den_cons (t : Exp × ℤ) (p : Poly) :
    den (t :: p) = monomial (monF t.1) (t.2 : ℂ) + den p := by simp [den]

@[simp] lemma den_append (p q : Poly) : den (p ++ q) = den p + den q := by
  simp [den]

lemma den_flatMap {α : Type} (l : List α) (f : α → Poly) :
    den (l.flatMap f) = (l.map fun a => den (f a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma den_smulP (c : ℤ) (p : Poly) : den (smulP c p) = (c : ℂ) • den p := by
  induction p with
  | nil => simp [smulP]
  | cons t p ih =>
    simp only [smulP, List.map_cons, den_cons] at ih ⊢
    rw [ih, smul_add, smul_monomial, smul_eq_mul]
    push_cast
    rfl

lemma den_negP (p : Poly) : den (negP p) = - den p := by
  induction p with
  | nil => simp [negP]
  | cons t p ih =>
    simp only [negP, List.map_cons, den_cons] at ih ⊢
    rw [ih, neg_add]
    push_cast
    rw [map_neg]

lemma getD_addExp (e f : Exp) (k : ℕ) :
    (addExp e f).getD k 0 = e.getD k 0 + f.getD k 0 := by
  induction e generalizing f k with
  | nil => simp [addExp]
  | cons a e ih =>
    cases f with
    | nil => simp [addExp]
    | cons b f =>
      cases k with
      | zero => simp [addExp]
      | succ k => simp only [addExp, List.getD_cons_succ, ih]

lemma monF_addExp (e f : Exp) : monF (addExp e f) = monF e + monF f := by
  ext v
  rw [Finsupp.add_apply, monF_apply, monF_apply, monF_apply, getD_addExp]

lemma den_map_mul (t : Exp × ℤ) (q : Poly) :
    den (q.map fun s => (addExp t.1 s.1, t.2 * s.2)) =
      monomial (monF t.1) (t.2 : ℂ) * den q := by
  induction q with
  | nil => simp
  | cons s q ih =>
    simp only [List.map_cons, den_cons, ih, mul_add, monomial_mul_monomial, monF_addExp]
    push_cast
    rfl

lemma den_mulP (p q : Poly) : den (mulP p q) = den p * den q := by
  induction p with
  | nil => simp [mulP]
  | cons t p ih =>
    simp only [mulP, List.flatMap_cons, den_append, den_cons] at ih ⊢
    rw [ih, den_map_mul, add_mul]

lemma getD_decAt (k : ℕ) (e : Exp) (j : ℕ) :
    (decAt k e).getD j 0 = if j = k then e.getD k 0 - 1 else e.getD j 0 := by
  induction e generalizing k j with
  | nil => simp [decAt]
  | cons a e ih =>
    cases k with
    | zero =>
      cases j with
      | zero => simp [decAt]
      | succ j => simp [decAt]
    | succ k =>
      cases j with
      | zero => simp [decAt]
      | succ j => simp only [decAt, List.getD_cons_succ, ih, Nat.add_right_cancel_iff]

lemma idx_inj {v w : V6} (h : idx v = idx w) : v = w := by
  rcases v with v | v <;> rcases w with w | w <;> simp [idx] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (Fin.ext h)

lemma monF_decAt (e : Exp) (v : V6) :
    monF e - Finsupp.single v 1 = monF (decAt (idx v) e) := by
  ext w
  rw [Finsupp.tsub_apply, monF_apply, monF_apply, getD_decAt, Finsupp.single_apply]
  by_cases hw : w = v
  · subst hw; simp
  · have : idx w ≠ idx v := fun h => hw (idx_inj h)
    simp [Ne.symm hw, this]

lemma pderiv_term (v : V6) (e : Exp) (c : ℤ) :
    pderiv v (monomial (monF e) (c : ℂ)) =
      monomial (monF (decAt (idx v) e)) (((c * ((e.getD (idx v) 0 : ℕ) : ℤ)) : ℤ) : ℂ) := by
  rw [pderiv_monomial, monF_decAt, monF_apply]
  push_cast
  rfl

lemma den_filter (p : Poly) : den (p.filter fun t => t.2 ≠ 0) = den p := by
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.filter_cons]
    split_ifs with h
    · rw [den_cons, den_cons, ih]
    · have h0 : t.2 = 0 := by simpa using h
      rw [den_cons, ih, h0]
      simp

lemma den_derivP (v : V6) (p : Poly) : den (derivP v p) = pderiv v (den p) := by
  unfold derivP
  rw [den_filter]
  induction p with
  | nil => simp
  | cons t p ih =>
    simp only [List.map_cons, den_cons, ih, map_add, pderiv_term]

lemma den_derivsP (l : List V6) (p : Poly) :
    den (derivsP l p) = l.foldr (fun v g => pderiv v g) (den p) := by
  induction l with
  | nil => simp [derivsP]
  | cons v l ih =>
    simp only [derivsP, List.foldr_cons] at ih ⊢
    rw [den_derivP, ih]

/-! ### Differential operators as linear maps -/

noncomputable def derivL (l : List V6) : R 6 →ₗ[ℂ] R 6 :=
  l.foldr (fun v D => (pderiv v).toLinearMap ∘ₗ D) LinearMap.id

lemma derivL_apply (l : List V6) (h : R 6) :
    derivL l h = l.foldr (fun v g => pderiv v g) h := by
  induction l with
  | nil => simp [derivL]
  | cons v l ih =>
    simp only [derivL, List.foldr_cons] at ih ⊢
    rw [LinearMap.comp_apply, ih]
    rfl

noncomputable def opL (g : List (List V6 × ℤ)) : R 6 →ₗ[ℂ] R 6 :=
  (g.map fun t => (t.2 : ℂ) • derivL t.1).sum

@[simp] lemma opL_nil : opL [] = 0 := by simp [opL]

@[simp] lemma opL_cons (t : List V6 × ℤ) (g : List (List V6 × ℤ)) :
    opL (t :: g) = (t.2 : ℂ) • derivL t.1 + opL g := by simp [opL]

lemma opL_append (g g' : List (List V6 × ℤ)) : opL (g ++ g') = opL g + opL g' := by
  simp [opL]

lemma opL_negG (g : List (List V6 × ℤ)) : opL (negG g) = - opL g := by
  induction g with
  | nil => simp [negG]
  | cons t g ih =>
    simp only [negG, List.map_cons, opL_cons] at ih ⊢
    rw [ih, neg_add]
    congr 1
    refine LinearMap.ext fun x => ?_
    simp

lemma den_opRep (g : List (List V6 × ℤ)) (p : Poly) : den (opRep g p) = opL g (den p) := by
  induction g with
  | nil => simp [opRep]
  | cons t g ih =>
    simp only [opRep, List.flatMap_cons, den_append] at ih ⊢
    rw [ih, den_smulP, den_derivsP, opL_cons, LinearMap.add_apply, LinearMap.smul_apply,
      derivL_apply]

lemma pderiv_derivL (v : V6) (l : List V6) (h : R 6) :
    pderiv v (derivL l h) = derivL l (pderiv v h) := by
  induction l with
  | nil => simp [derivL]
  | cons w l ih =>
    rw [derivL_apply, derivL_apply] at *
    simp only [List.foldr_cons]
    rw [pderiv_comm, ih]

lemma derivL_comm (l l' : List V6) (h : R 6) :
    derivL l (derivL l' h) = derivL l' (derivL l h) := by
  induction l with
  | nil => simp [derivL]
  | cons v l ih =>
    have e1 : ∀ x, derivL (v :: l) x = pderiv v (derivL l x) := by
      intro x; rw [derivL_apply, derivL_apply]; rfl
    rw [e1, e1, ih, pderiv_derivL]

lemma opL_derivL (g : List (List V6 × ℤ)) (l : List V6) (h : R 6) :
    opL g (derivL l h) = derivL l (opL g h) := by
  induction g with
  | nil => simp
  | cons t g ih =>
    simp only [opL_cons, LinearMap.add_apply, LinearMap.smul_apply, ih, map_add, map_smul,
      derivL_comm]

/-- The functional `f ↦ (g(∂) f)(0)`. -/
noncomputable def Fl (g : List (List V6 × ℤ)) : R 6 →ₗ[ℂ] ℂ := lcoeff ℂ 0 ∘ₗ opL g

lemma Fl_append_negG (g g' : List (List V6 × ℤ)) (f : R 6) :
    Fl (g ++ negG g') f = Fl g f - Fl g' f := by
  simp [Fl, opL_append, opL_negG, sub_eq_add_neg]

/-- A functional `Fl g` vanishes on the span of all derivatives of `Δ` if `g(∂) Δ = 0`. -/
lemma Fl_vanish (g : List (List V6 × ℤ)) (Δ : R 6) (hΔ : opL g Δ = 0) :
    ∀ w ∈ Submodule.span ℂ {f | ∃ l : List V6, f = l.foldr (fun v g => pderiv v g) Δ},
      Fl g w = 0 := by
  intro w hw
  have : Submodule.span ℂ {f | ∃ l : List V6, f = l.foldr (fun v g => pderiv v g) Δ} ≤
      LinearMap.ker (Fl g) := by
    rw [Submodule.span_le]
    rintro f ⟨l, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rw [← derivL_apply]
    simp [Fl, opL_derivL, hΔ]
  exact this hw

/-! ### Normalisation -/

lemma den_mergeP (n : ℕ) (p q : Poly) : den (mergeP n p q) = den p + den q := by
  induction n generalizing p q with
  | zero => simp [mergeP]
  | succ n ih =>
    cases p with
    | nil => simp [mergeP]
    | cons s p =>
      cases q with
      | nil => simp [mergeP]
      | cons t q =>
        simp only [mergeP]
        split_ifs with h1 h2
        · rw [den_cons, ih, den_cons, den_cons, h1]
          push_cast
          rw [map_add]
          abel
        · simp only [den_cons, ih]
          abel
        · simp only [den_cons, ih]
          abel

lemma den_mergePairs (l : List Poly) :
    ((mergePairs l).map den).sum = (l.map den).sum := by
  induction l using mergePairs.induct with
  | case1 => simp [mergePairs]
  | case2 p => simp [mergePairs]
  | case3 p q rest ih =>
    simp only [mergePairs, List.map_cons, List.sum_cons, den_mergeP, ih]
    abel

lemma den_flatten (l : List Poly) : den l.flatten = (l.map den).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih]

lemma den_mergeAll (k : ℕ) (l : List Poly) : den (mergeAll k l) = (l.map den).sum := by
  induction k generalizing l with
  | zero =>
    match l with
    | [] => simp [mergeAll]
    | [p] => simp [mergeAll]
    | p :: q :: l => rw [mergeAll, den_flatten]
  | succ k ih =>
    match l with
    | [] => simp [mergeAll]
    | [p] => simp [mergeAll]
    | p :: q :: l => rw [mergeAll, ih, den_mergePairs]

lemma den_sortP (p : Poly) : den (sortP p) = den p := by
  rw [sortP, den_mergeAll, List.map_map]
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons, List.sum_cons, ih, Function.comp_apply, den_cons, den_cons, den_nil,
      add_zero]

lemma den_eq_zero_of_isZeroP (p : Poly) (h : isZeroP p = true) : den p = 0 := by
  rw [← den_sortP]
  unfold isZeroP at h
  rw [List.all_eq_true] at h
  generalize sortP p = q at h ⊢
  induction q with
  | nil => simp
  | cons t q ih =>
    have ht : t.2 = 0 := by simpa using h t (by simp)
    rw [den_cons, ht, ih (fun x hx => h x (by simp [hx]))]
    simp

/-! ### Determinants -/

lemma sum_finList {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) :
    ((finList n).map f).sum = ∑ j, f j := by
  induction n with
  | zero => simp [finList]
  | succ n ih =>
    rw [finList, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    rw [← ih (fun j => f j.succ)]
    rfl

lemma getD_replicate_zero (n k : ℕ) : (List.replicate n 0).getD k 0 = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [List.replicate_succ, List.getD_cons_succ, ih]

lemma monF_nil : monF [] = 0 := by
  ext v; simp [monF_apply]

lemma den_detRep (n : ℕ) (A : Fin n → Fin n → Poly) :
    den (detRep n A) = Matrix.det (Matrix.of fun i j => den (A i j)) := by
  induction n with
  | zero =>
    rw [detRep, den_cons, den_nil, monF_nil, Matrix.det_fin_zero, add_zero, monomial_zero']
    simp
  | succ n ih =>
    rw [detRep, den_flatMap, sum_finList, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [den_smulP, den_mulP, ih, Matrix.of_apply, MvPolynomial.smul_eq_C_mul]
    have hsub : (Matrix.of fun i j => den (A i j)).submatrix Fin.succ j.succAbove =
        Matrix.of (fun i k => den (A i.succ (j.succAbove k))) := rfl
    rw [hsub]
    push_cast
    simp only [map_pow, map_neg, map_one]
    ring

lemma getD_entExp (i : Fin 6) (a b k : ℕ) :
    (entExp i a b).getD k 0 = if k = (i : ℕ) then a else if k = 6 + (i : ℕ) then b else 0 := by
  unfold entExp
  by_cases hk : k < 12
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    simp
  · rw [List.getD_eq_default]
    · have h1 : k ≠ (i : ℕ) := by omega
      have h2 : k ≠ 6 + (i : ℕ) := by omega
      simp [h1, h2]
    · simp; omega

lemma monF_entExp (i : Fin 6) (a b : ℕ) :
    monF (entExp i a b) = Finsupp.single (Sum.inl i) a + Finsupp.single (Sum.inr i) b := by
  ext v
  rw [monF_apply, getD_entExp, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  rcases v with v | v
  · have h2 : (v : ℕ) ≠ 6 + (i : ℕ) := by omega
    by_cases h : v = i
    · subst h; simp [idx]
    · have h' : (v : ℕ) ≠ (i : ℕ) := fun e => h (Fin.ext e)
      simp [idx, h', h2, Ne.symm h]
  · have h1 : 6 + (v : ℕ) ≠ (i : ℕ) := by omega
    by_cases h : v = i
    · subst h; simp [idx]
    · have h' : 6 + (v : ℕ) ≠ 6 + (i : ℕ) := fun e => h (Fin.ext (by omega))
      have h'' : (v : ℕ) ≠ (i : ℕ) := fun e => h (Fin.ext e)
      simp [idx, h'', h1, Ne.symm h]

/-- The Garsia–Haiman determinant for a fixed ordering `c` of the cells. -/
noncomputable def detC (c : Fin 6 → ℕ × ℕ) : R 6 :=
  Matrix.det (Matrix.of fun i j : Fin 6 =>
    (X (Sum.inl i) : R 6) ^ (c j).2 * X (Sum.inr i) ^ (c j).1)

lemma den_detRep_matRep (c : Fin 6 → ℕ × ℕ) : den (detRep 6 (matRep c)) = detC c := by
  rw [den_detRep, detC]
  congr 1
  ext i j
  simp only [Matrix.of_apply, matRep, den_cons, den_nil, add_zero, monF_entExp, Int.cast_one]
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

/-! ### Independence of the ordering of the cells -/

lemma exists_perm {N : ℕ} (c c' : Fin N → ℕ × ℕ) (hc : Function.Injective c)
    (hc' : Function.Injective c') (hr : Set.range c = Set.range c') :
    ∃ σ : Equiv.Perm (Fin N), ∀ j, c' j = c (σ j) := by
  have hrx : ∀ x, x ∈ Set.range c' ↔ x ∈ Set.range c := fun x => by rw [hr]
  let e : Fin N ≃ Fin N :=
    ((Equiv.ofInjective c' hc').trans (Equiv.subtypeEquivRight hrx)).trans
      (Equiv.ofInjective c hc).symm
  refine ⟨e, fun j => ?_⟩
  have := (Equiv.ofInjective c hc).apply_symm_apply
    ((Equiv.subtypeEquivRight hrx) ((Equiv.ofInjective c' hc') j))
  have h2 := congrArg Subtype.val this
  simp only [Equiv.ofInjective_apply, Equiv.subtypeEquivRight_apply_coe] at h2
  exact h2.symm

lemma ghDet_eq_smul (μ : YoungDiagram) (h : μ.cells.card = 6) (c : Fin 6 → ℕ × ℕ)
    (hc : Function.Injective c) (hr : ∀ x, x ∈ μ.cells ↔ ∃ j, c j = x) :
    ∃ s : ℂ, s ≠ 0 ∧ ghDet 6 μ h = s • detC c := by
  let c0 : Fin 6 → ℕ × ℕ := fun j => (μ.cells.equivFin.symm (Fin.cast h.symm j)).1
  have hc0 : Function.Injective c0 := by
    intro a b hab
    have := Subtype.val_injective hab
    have := μ.cells.equivFin.symm.injective this
    exact Fin.cast_injective _ this
  have hr0 : Set.range c = Set.range c0 := by
    ext x
    rw [Set.mem_range, Set.mem_range, ← hr]
    constructor
    · intro hx
      refine ⟨Fin.cast h (μ.cells.equivFin ⟨x, hx⟩), ?_⟩
      simp [c0]
    · rintro ⟨j, rfl⟩
      exact (μ.cells.equivFin.symm (Fin.cast h.symm j)).2
  obtain ⟨σ, hσ⟩ := exists_perm c c0 hc hc0 hr0
  refine ⟨((Equiv.Perm.sign σ : ℤ) : ℂ), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  · have e1 : ghDet 6 μ h = Matrix.det ((Matrix.of fun i j : Fin 6 =>
        (X (Sum.inl i) : R 6) ^ (c j).2 * X (Sum.inr i) ^ (c j).1).submatrix id σ) := by
      unfold ghDet
      congr 1
      ext i j
      simp only [Matrix.submatrix_apply, id, Matrix.of_apply]
      rw [← hσ j]
    rw [e1, Matrix.det_permute', MvPolynomial.smul_eq_C_mul, detC]
    congr 1

/-! ### Membership in `GH` -/

lemma derivL_mem_GH (μ : YoungDiagram) (h : μ.cells.card = 6) (l : List V6) :
    derivL l (ghDet 6 μ h) ∈ GH 6 μ h :=
  Submodule.subset_span ⟨l, derivL_apply l _⟩

lemma opL_mem_GH (μ : YoungDiagram) (h : μ.cells.card = 6) (g : List (List V6 × ℤ)) :
    opL g (ghDet 6 μ h) ∈ GH 6 μ h := by
  induction g with
  | nil => simp
  | cons t g ih =>
    rw [opL_cons, LinearMap.add_apply, LinearMap.smul_apply]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (derivL_mem_GH μ h t.1)) ih

/-! ### Distributivity forced by an adapted basis -/

lemma distrib_of_basis {ι : Type} (B : Module.Basis ι ℂ (R 6)) (X Y Z : Submodule ℂ (R 6))
    (hX : X = Submodule.span ℂ (B '' {i | B i ∈ X}))
    (hY : Y = Submodule.span ℂ (B '' {i | B i ∈ Y}))
    (hZ : Z = Submodule.span ℂ (B '' {i | B i ∈ Z})) :
    X ⊓ (Y ⊔ Z) ≤ (X ⊓ Y) ⊔ (X ⊓ Z) := by
  rintro v ⟨hvX, hvYZ⟩
  have h1 : ↑(B.repr v).support ⊆ {i | B i ∈ X} := by
    rw [hX] at hvX
    exact B.mem_span_image.mp hvX
  have hYZ : Y ⊔ Z = Submodule.span ℂ (B '' ({i | B i ∈ Y} ∪ {i | B i ∈ Z})) := by
    rw [Set.image_union, Submodule.span_union, ← hY, ← hZ]
  have h2 : ↑(B.repr v).support ⊆ {i | B i ∈ Y} ∪ {i | B i ∈ Z} := by
    rw [hYZ] at hvYZ
    exact B.mem_span_image.mp hvYZ
  have h3 : v ∈ Submodule.span ℂ
      (B '' (({i | B i ∈ X} ∩ {i | B i ∈ Y}) ∪ ({i | B i ∈ X} ∩ {i | B i ∈ Z}))) := by
    rw [B.mem_span_image, ← Set.inter_union_distrib_left]
    exact Set.subset_inter h1 h2
  rw [Set.image_union, Submodule.span_union] at h3
  have h4 : Submodule.span ℂ (B '' ({i | B i ∈ X} ∩ {i | B i ∈ Y})) ≤ X ⊓ Y := by
    rw [Submodule.span_le]
    rintro _ ⟨i, ⟨hiX, hiY⟩, rfl⟩
    exact ⟨hiX, hiY⟩
  have h5 : Submodule.span ℂ (B '' ({i | B i ∈ X} ∩ {i | B i ∈ Z})) ≤ X ⊓ Z := by
    rw [Submodule.span_le]
    rintro _ ⟨i, ⟨hiX, hiZ⟩, rfl⟩
    exact ⟨hiX, hiZ⟩
  exact sup_le_sup h4 h5 h3

/-! ### The three Young diagrams -/

def μX : YoungDiagram where
  cells := {(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)}
  isLowerSet := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩ ha
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq] at ha ⊢
    simp only at h1 h2
    omega

def μY : YoungDiagram where
  cells := {(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)}
  isLowerSet := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩ ha
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq] at ha ⊢
    simp only at h1 h2
    omega

def μZ : YoungDiagram where
  cells := {(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)}
  isLowerSet := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩ ha
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq] at ha ⊢
    simp only at h1 h2
    omega

lemma hX : μX.cells.card = 6 := by decide
lemma hY : μY.cells.card = 6 := by decide
lemma hZ : μZ.cells.card = 6 := by decide

lemma hcX : Function.Injective cX := by decide
lemma hcY : Function.Injective cY := by decide
lemma hcZ : Function.Injective cZ := by decide

lemma hrX : ∀ x, x ∈ μX.cells ↔ ∃ j, cX j = x := by
  intro x
  constructor
  · intro hx
    simp only [μX, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  · rintro ⟨j, rfl⟩
    fin_cases j <;> decide

lemma hrY : ∀ x, x ∈ μY.cells ↔ ∃ j, cY j = x := by
  intro x
  constructor
  · intro hx
    simp only [μY, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  · rintro ⟨j, rfl⟩
    fin_cases j <;> decide

lemma hrZ : ∀ x, x ∈ μZ.cells ↔ ∃ j, cZ j = x := by
  intro x
  constructor
  · intro hx
    simp only [μZ, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  · rintro ⟨j, rfl⟩
    fin_cases j <;> decide

end Refut

open Refut in
theorem refutacion : ¬ Conjetura := by
  intro hC
  obtain ⟨ι, B, -, hB⟩ := hC 6
  obtain ⟨sX, hsX, eX⟩ := ghDet_eq_smul μX hX cX hcX hrX
  obtain ⟨sY, hsY, eY⟩ := ghDet_eq_smul μY hY cY hcY hrY
  obtain ⟨sZ, hsZ, eZ⟩ := ghDet_eq_smul μZ hZ cZ hcZ hrZ
  have dX : den DX = detC cX := den_detRep_matRep cX
  have dY : den DY = detC cY := den_detRep_matRep cY
  have dZ : den DZ = detC cZ := den_detRep_matRep cZ
  -- the three annihilation identities
  have aX : opL gD (detC cX) = 0 := by
    rw [← dX, ← den_opRep]; exact den_eq_zero_of_isZeroP _ chk1
  have aY : opL gB (detC cY) = 0 := by
    rw [← dY, ← den_opRep]; exact den_eq_zero_of_isZeroP _ chk2
  have aZ : opL (gB ++ negG gD) (detC cZ) = 0 := by
    rw [← dZ, ← den_opRep]; exact den_eq_zero_of_isZeroP _ chk3
  have kX : ∀ w ∈ GH 6 μX hX, Fl gD w = 0 :=
    Fl_vanish gD _ (by rw [eX, map_smul, aX, smul_zero])
  have kY : ∀ w ∈ GH 6 μY hY, Fl gB w = 0 :=
    Fl_vanish gB _ (by rw [eY, map_smul, aY, smul_zero])
  have kZ : ∀ w ∈ GH 6 μZ hZ, Fl (gB ++ negG gD) w = 0 :=
    Fl_vanish (gB ++ negG gD) _ (by rw [eZ, map_smul, aZ, smul_zero])
  -- the element `v`
  set v := derivL lX (ghDet 6 μX hX) with hv
  have hvX : v ∈ GH 6 μX hX := derivL_mem_GH μX hX lX
  have id4 : (6 : ℂ) • derivL lX (detC cX) + derivL lZ (detC cZ) - opL gY (detC cY) = 0 := by
    have := den_eq_zero_of_isZeroP _ chk4
    rw [den_append, den_append, den_smulP, den_negP, den_opRep, den_derivsP, den_derivsP,
      dX, dY, dZ, ← derivL_apply, ← derivL_apply] at this
    rw [← this, sub_eq_add_neg]
    push_cast
    rfl
  have hvYZ : v ∈ GH 6 μY hY ⊔ GH 6 μZ hZ := by
    have hyY : opL gY (detC cY) ∈ GH 6 μY hY := by
      have : detC cY = sY⁻¹ • ghDet 6 μY hY := by rw [eY, smul_smul, inv_mul_cancel₀ hsY, one_smul]
      rw [this, map_smul]
      exact Submodule.smul_mem _ _ (opL_mem_GH μY hY gY)
    have hzZ : derivL lZ (detC cZ) ∈ GH 6 μZ hZ := by
      have : detC cZ = sZ⁻¹ • ghDet 6 μZ hZ := by rw [eZ, smul_smul, inv_mul_cancel₀ hsZ, one_smul]
      rw [this, map_smul]
      exact Submodule.smul_mem _ _ (derivL_mem_GH μZ hZ lZ)
    have e : v = (sX / 6) • (opL gY (detC cY) - derivL lZ (detC cZ)) := by
      have h6 : derivL lX (detC cX) = (1 / 6 : ℂ) • (opL gY (detC cY) - derivL lZ (detC cZ)) := by
        have : (6 : ℂ) • derivL lX (detC cX) = opL gY (detC cY) - derivL lZ (detC cZ) := by
          rw [← sub_eq_zero, ← id4]; abel
        rw [← this, smul_smul]; norm_num
      rw [hv, eX, map_smul, h6, smul_smul]
      congr 1
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hyY)
      (Submodule.mem_sup_right hzZ))
  have hFv : Fl gB v = sX * 4 := by
    have := den_eq_zero_of_isZeroP _ chk5
    rw [den_append, den_opRep, den_derivsP, dX, ← derivL_apply, den_cons, den_nil,
      add_zero] at this
    have hm : monF (List.replicate 12 0) = 0 := by
      ext w; rw [monF_apply, getD_replicate_zero]; rfl
    dsimp only at this
    rw [hm] at this
    have e2 : opL gB (derivL lX (detC cX)) = monomial 0 (4 : ℂ) := by
      rw [eq_neg_of_add_eq_zero_left this, ← map_neg]
      norm_num
    rw [hv, eX, map_smul, Fl, LinearMap.comp_apply, map_smul, e2]
    simp [lcoeff]
  -- distributivity forced by the basis
  have hdist := distrib_of_basis B (GH 6 μX hX) (GH 6 μY hY) (GH 6 μZ hZ)
    (hB μX hX) (hB μY hY) (hB μZ hZ)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hdist ⟨hvX, hvYZ⟩)
  have h0 : Fl gB v = 0 := by
    rw [← hab, map_add, kY a ha.2]
    have : Fl gB b = Fl gD b + Fl (gB ++ negG gD) b := by
      rw [Fl_append_negG]; ring
    rw [this, kX b hb.1, kZ b hb.2]
    simp
  rw [hFv] at h0
  exact absurd h0 (mul_ne_zero hsX (by norm_num))

end Conjeturas.Arxiv26110274901
