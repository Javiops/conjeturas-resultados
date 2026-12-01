import Conjeturas.Arxiv26090382701.Enunciado

/-!
# Refutación de `conj:Sylv_iff_lin_pres`

Contraejemplo: el matroide simple de rango 3 sobre `Fin 15` cuyas rectas son los 35 bloques de
un sistema triple de Steiner STS(15). Es de Sylvester y `GMA(M)` es cuadrática, pero
`β_{2,4}(S/I_M) ≠ 0`: no está linealmente presentada (sobre `ℚ`).
-/

namespace Conjeturas.Arxiv26090382701

open MvPolynomial

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace STS15

/-! ## Datos combinatorios -/

/-- Tercer punto de la recta por `a` y `b` (`tpTab a a = a`). -/
def tpTab : List (List ℕ) :=
  [[0, 9, 8, 7, 11, 6, 5, 3, 2, 1, 14, 4, 13, 12, 10],
   [9, 1, 14, 6, 12, 11, 3, 8, 7, 0, 13, 5, 4, 10, 2],
   [8, 14, 2, 5, 10, 3, 11, 12, 0, 13, 4, 6, 7, 9, 1],
   [7, 6, 5, 3, 13, 2, 1, 0, 14, 11, 12, 9, 10, 4, 8],
   [11, 12, 10, 13, 4, 14, 7, 6, 9, 8, 2, 0, 1, 3, 5],
   [6, 11, 3, 2, 14, 5, 0, 13, 12, 10, 9, 1, 8, 7, 4],
   [5, 3, 11, 1, 7, 0, 6, 4, 10, 12, 8, 2, 9, 14, 13],
   [3, 8, 12, 0, 6, 13, 4, 7, 1, 14, 11, 10, 2, 5, 9],
   [2, 7, 0, 14, 9, 12, 10, 1, 8, 4, 6, 13, 5, 11, 3],
   [1, 0, 13, 11, 8, 10, 12, 14, 4, 9, 5, 3, 6, 2, 7],
   [14, 13, 4, 12, 2, 9, 8, 11, 6, 5, 10, 7, 3, 1, 0],
   [4, 5, 6, 9, 0, 1, 2, 10, 13, 3, 7, 11, 14, 8, 12],
   [13, 4, 7, 10, 1, 8, 9, 2, 5, 6, 3, 14, 12, 0, 11],
   [12, 10, 9, 4, 3, 7, 14, 5, 11, 2, 1, 8, 0, 13, 6],
   [10, 2, 1, 8, 5, 4, 13, 9, 3, 7, 0, 12, 11, 6, 14]]

/-- Índice (en `blk`) de la recta por `a` y `b`. -/
def lnTab : List (List ℕ) :=
  [[0, 0, 1, 2, 3, 4, 4, 2, 1, 0, 5, 3, 6, 6, 5],
   [0, 0, 7, 8, 9, 10, 8, 11, 11, 0, 12, 10, 9, 12, 7],
   [1, 7, 0, 13, 14, 13, 15, 16, 1, 17, 14, 15, 16, 17, 7],
   [2, 8, 13, 0, 18, 13, 8, 2, 19, 20, 21, 20, 21, 18, 19],
   [3, 9, 14, 18, 0, 22, 23, 23, 24, 24, 14, 3, 9, 18, 22],
   [4, 10, 13, 13, 22, 0, 4, 25, 26, 27, 27, 10, 26, 25, 22],
   [4, 8, 15, 8, 23, 4, 0, 23, 28, 29, 28, 15, 29, 30, 30],
   [2, 11, 16, 2, 23, 25, 23, 0, 11, 31, 32, 32, 16, 25, 31],
   [1, 11, 1, 19, 24, 26, 28, 11, 0, 24, 28, 33, 26, 33, 19],
   [0, 0, 17, 20, 24, 27, 29, 31, 24, 0, 27, 20, 29, 17, 31],
   [5, 12, 14, 21, 14, 27, 28, 32, 28, 27, 0, 32, 21, 12, 5],
   [3, 10, 15, 20, 3, 10, 15, 32, 33, 20, 32, 0, 34, 33, 34],
   [6, 9, 16, 21, 9, 26, 29, 16, 26, 29, 21, 34, 0, 6, 34],
   [6, 12, 17, 18, 18, 25, 30, 25, 33, 17, 12, 33, 6, 0, 30],
   [5, 7, 7, 19, 22, 22, 30, 31, 19, 31, 5, 34, 34, 30, 0]]

/-- Los 35 bloques del STS(15). -/
def blk : List (ℕ × ℕ × ℕ) :=
  [(0,1,9),(0,2,8),(0,3,7),(0,4,11),(0,5,6),(0,10,14),(0,12,13),(1,2,14),(1,3,6),(1,4,12),
   (1,5,11),(1,7,8),(1,10,13),(2,3,5),(2,4,10),(2,6,11),(2,7,12),(2,9,13),(3,4,13),(3,8,14),
   (3,9,11),(3,10,12),(4,5,14),(4,6,7),(4,8,9),(5,7,13),(5,8,12),(5,9,10),(6,8,10),(6,9,12),
   (6,13,14),(7,9,14),(7,10,11),(8,11,13),(11,12,14)]

def tp (a b : Fin 15) : Fin 15 :=
  ⟨(tpTab.getD a.val []).getD b.val 0 % 15, Nat.mod_lt _ (by decide)⟩

def lineIdx (a b : Fin 15) : Fin 35 :=
  ⟨(lnTab.getD a.val []).getD b.val 0 % 35, Nat.mod_lt _ (by decide)⟩

def lp (L : Fin 35) : Fin 15 := ⟨(blk.getD L.val (0, 0, 0)).1 % 15, Nat.mod_lt _ (by decide)⟩
def lq (L : Fin 35) : Fin 15 := ⟨(blk.getD L.val (0, 0, 0)).2.1 % 15, Nat.mod_lt _ (by decide)⟩
def lr (L : Fin 35) : Fin 15 := ⟨(blk.getD L.val (0, 0, 0)).2.2 % 15, Nat.mod_lt _ (by decide)⟩

/-- La recta `L` como conjunto de 3 puntos. -/
def lineSet (L : Fin 35) : Set (Fin 15) := {lp L, lq L, lr L}

/-! Hechos finitos, comprobados por el kernel. -/

theorem tp_ne_left : ∀ a b : Fin 15, a ≠ b → tp a b ≠ a := by decide +kernel
theorem tp_ne_right : ∀ a b : Fin 15, a ≠ b → tp a b ≠ b := by decide +kernel
theorem tp_comm : ∀ a b : Fin 15, tp a b = tp b a := by decide +kernel
theorem tp_tp : ∀ a b : Fin 15, a ≠ b → tp a (tp a b) = b := by decide +kernel
theorem line_mem : ∀ a b x : Fin 15, a ≠ b →
    ((x = lp (lineIdx a b) ∨ x = lq (lineIdx a b) ∨ x = lr (lineIdx a b)) ↔
      (x = a ∨ x = b ∨ x = tp a b)) := by decide +kernel
theorem line_inj : ∀ L L' : Fin 35, (lp L = lp L' ∨ lp L = lq L' ∨ lp L = lr L') →
    (lq L = lp L' ∨ lq L = lq L' ∨ lq L = lr L') → L = L' := by decide +kernel
theorem lp_ne_lq : ∀ L : Fin 35, lp L ≠ lq L := by decide +kernel
theorem lr_eq : ∀ L : Fin 35, lr L = tp (lp L) (lq L) := by decide +kernel
theorem lineIdx_lp_lq : ∀ L : Fin 35, lineIdx (lp L) (lq L) = L := by decide +kernel
theorem lineIdx_tp : ∀ a b : Fin 15, a ≠ b → lineIdx (tp a b) b = lineIdx a b := by decide +kernel
theorem lineIdx_comm : ∀ a b : Fin 15, lineIdx a b = lineIdx b a := by decide +kernel
theorem line_ne_univ : ∀ L : Fin 35, ∃ x, x ≠ lp L ∧ x ≠ lq L ∧ x ≠ lr L := by decide +kernel

theorem lineSet_eq {a b : Fin 15} (hab : a ≠ b) : lineSet (lineIdx a b) = {a, b, tp a b} := by
  ext x
  simpa [lineSet] using line_mem a b x hab

theorem lineSet_inj {L L' : Fin 35} (h : lineSet L = lineSet L') : L = L' := by
  have h1 : lp L ∈ lineSet L' := h ▸ (by simp [lineSet])
  have h2 : lq L ∈ lineSet L' := h ▸ (by simp [lineSet])
  simp only [lineSet, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  exact line_inj L L' h1 h2

theorem lineSet_ne_univ (L : Fin 35) : lineSet L ≠ Set.univ := by
  obtain ⟨x, h1, h2, h3⟩ := line_ne_univ L
  intro h
  have : x ∈ lineSet L := h ▸ Set.mem_univ x
  simp only [lineSet, Set.mem_insert_iff, Set.mem_singleton_iff] at this
  tauto

theorem lineSet_ne_singleton (L : Fin 35) (a : Fin 15) : lineSet L ≠ {a} := by
  intro h
  have h1 : lp L ∈ ({a} : Set (Fin 15)) := h ▸ (by simp [lineSet])
  have h2 : lq L ∈ ({a} : Set (Fin 15)) := h ▸ (by simp [lineSet])
  simp only [Set.mem_singleton_iff] at h1 h2
  exact lp_ne_lq L (h1.trans h2.symm)

theorem lineSet_ne_empty (L : Fin 35) : lineSet L ≠ ∅ := by
  intro h
  have : lp L ∈ lineSet L := by simp [lineSet]
  rw [h] at this
  exact this

/-! ## El matroide de rango 3 asociado al STS(15) -/

/-- Independientes: a lo sumo 3 elementos y ninguna terna colineal. -/
def Ind (I : Set (Fin 15)) : Prop := I.ncard ≤ 3 ∧ ∀ a ∈ I, ∀ b ∈ I, a ≠ b → tp a b ∉ I

theorem ind_empty : Ind ∅ := ⟨by simp, by simp⟩

theorem ind_subset {I J : Set (Fin 15)} (hJ : Ind J) (hIJ : I ⊆ J) : Ind I :=
  ⟨(Set.ncard_le_ncard hIJ).trans hJ.1,
    fun a ha b hb hab hc => hJ.2 a (hIJ ha) b (hIJ hb) hab (hIJ hc)⟩

theorem ind_insert {I : Set (Fin 15)} {e : Fin 15} (hI : Ind I) (h2 : I.ncard ≤ 2) (he : e ∉ I)
    (hf : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → tp a b ≠ e) : Ind (insert e I) := by
  refine ⟨?_, ?_⟩
  · rw [Set.ncard_insert_of_notMem he]; omega
  · intro a ha b hb hab hmem
    rw [Set.mem_insert_iff] at ha hb hmem
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hab (ha.trans hb.symm)
    · subst ha
      rcases hmem with h | h
      · exact tp_ne_left a b hab h
      · have hne : b ≠ tp a b := fun h' => tp_ne_right a b hab h'.symm
        exact hf b hb (tp a b) h hne (by rw [tp_comm a b, tp_tp b a (Ne.symm hab)])
    · subst hb
      rcases hmem with h | h
      · exact tp_ne_right a b hab h
      · have hne : a ≠ tp a b := fun h' => tp_ne_left a b hab h'.symm
        exact hf a ha (tp a b) h hne (by rw [tp_tp a b hab])
    · rcases hmem with h | h
      · exact hf a ha b hb hab h
      · exact hI.2 a ha b hb hab h

theorem ind_of_ncard_le_two {I : Set (Fin 15)} (h : I.ncard ≤ 2) : Ind I := by
  refine ⟨by omega, ?_⟩
  intro a ha b hb hab hc
  have h3 : ({a, b, tp a b} : Set (Fin 15)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨a, b, tp a b, hab, (tp_ne_left a b hab).symm,
      (tp_ne_right a b hab).symm, rfl⟩
  have : ({a, b, tp a b} : Set (Fin 15)).ncard ≤ I.ncard := Set.ncard_le_ncard (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  omega

theorem ind_aug {I J : Set (Fin 15)} (hI : Ind I) (hJ : Ind J) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ Ind (insert e I) := by
  have h2 : I.ncard ≤ 2 := by have := hJ.1; omega
  rcases Nat.lt_or_ge I.ncard 2 with h1 | h1
  · obtain ⟨e, heJ, heI⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    refine ⟨e, heJ, heI, ind_insert hI h2 heI ?_⟩
    intro a ha b hb hab
    exact absurd ((Set.ncard_le_one).1 (by omega) a ha b hb) hab
  · have hI2 : I.ncard = 2 := by omega
    obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.1 hI2
    by_contra hcon
    push Not at hcon
    have hsub : J ⊆ {x, y, tp x y} := by
      intro e he
      by_cases heI : e ∈ ({x, y} : Set (Fin 15))
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heI ⊢
        tauto
      · by_cases het : e = tp x y
        · simp [het]
        · exfalso
          apply hcon e he heI
          apply ind_insert hI h2 heI
          intro a ha b hb hab
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact fun h => het h.symm
          · rw [tp_comm]; exact fun h => het h.symm
          · exact absurd rfl hab
    have h3 : ({x, y, tp x y} : Set (Fin 15)).ncard = 3 :=
      Set.ncard_eq_three.2 ⟨x, y, tp x y, hxy, (tp_ne_left x y hxy).symm,
        (tp_ne_right x y hxy).symm, rfl⟩
    have hJeq : J = {x, y, tp x y} :=
      Set.eq_of_subset_of_ncard_le hsub (by have := hJ.1; omega)
    exact hJ.2 x (by rw [hJeq]; simp) y (by rw [hJeq]; simp) hxy (by rw [hJeq]; simp)

/-- El matroide `M` (conjunto base `Fin 15`). -/
noncomputable def M : Matroid (Fin 15) :=
  (IndepMatroid.ofFinite Set.finite_univ Ind ind_empty (fun _ _ hJ hIJ => ind_subset hJ hIJ)
    (fun _ _ hI hJ hlt => ind_aug hI hJ hlt) (fun _ _ => Set.subset_univ _)).matroid

theorem M_indep {I : Set (Fin 15)} : M.Indep I ↔ Ind I := by simp [M]

theorem M_E : M.E = Set.univ := by simp [M]

theorem mem_cl {I : Set (Fin 15)} (hI : Ind I) (x : Fin 15) :
    x ∈ M.closure I ↔ (Ind (insert x I) → x ∈ I) := by
  rw [Matroid.Indep.mem_closure_iff' (M_indep.2 hI), M_indep, M_E]
  simp

theorem cl_empty : M.closure ∅ = ∅ := by
  ext x
  rw [mem_cl ind_empty]
  simp only [Set.mem_empty_iff_false, imp_false, iff_false, not_not]
  exact ind_of_ncard_le_two ((Set.ncard_insert_le _ _).trans (by simp))

theorem cl_single (e : Fin 15) : M.closure {e} = {e} := by
  ext x
  rw [mem_cl (ind_of_ncard_le_two (by simp))]
  constructor
  · intro h
    exact h (ind_of_ncard_le_two ((Set.ncard_insert_le _ _).trans (by simp)))
  · intro h _
    exact h

theorem cl_pair {a b : Fin 15} (hab : a ≠ b) : M.closure {a, b} = {a, b, tp a b} := by
  have hI : Ind {a, b} := ind_of_ncard_le_two (Set.ncard_pair hab).le
  ext x
  rw [mem_cl hI]
  constructor
  · intro h
    by_cases hx : x ∈ ({a, b} : Set (Fin 15))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · by_cases hxt : x = tp a b
      · simp [hxt]
      · exfalso
        apply hx
        apply h
        apply ind_insert hI (Set.ncard_pair hab).le hx
        intro a' ha' b' hb' hne
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact absurd rfl hne
        · exact fun h => hxt h.symm
        · rw [tp_comm]; exact fun h => hxt h.symm
        · exact absurd rfl hne
  · intro hx hind
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · simp
    · exfalso
      exact hind.2 a (by simp) b (by simp) hab (by simp)

theorem cl_pair' {a b : Fin 15} (hab : a ≠ b) : M.closure {a, b} = lineSet (lineIdx a b) := by
  rw [cl_pair hab, lineSet_eq hab]

theorem cl_line {L : Fin 35} {e : Fin 15} (he : e ∉ lineSet L) :
    M.closure (insert e (lineSet L)) = Set.univ := by
  have hpq := lp_ne_lq L
  have hep : e ≠ lp L := fun h => he (by simp [lineSet, h])
  have heq : e ≠ lq L := fun h => he (by simp [lineSet, h])
  have her : e ≠ tp (lp L) (lq L) := fun h => he (by simp [lineSet, lr_eq, h])
  have hI2 : Ind {lp L, lq L} := ind_of_ncard_le_two (Set.ncard_pair hpq).le
  have heI : e ∉ ({lp L, lq L} : Set (Fin 15)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hI3 : Ind (insert e {lp L, lq L}) := by
    apply ind_insert hI2 (Set.ncard_pair hpq).le heI
    intro a' ha' b' hb' hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb'
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hne
    · exact fun h => her h.symm
    · rw [tp_comm]; exact fun h => her h.symm
    · exact absurd rfl hne
  have hcard : (insert e ({lp L, lq L} : Set (Fin 15))).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨e, lp L, lq L, hep, heq, hpq, rfl⟩
  have huniv : M.closure (insert e {lp L, lq L}) = Set.univ := by
    ext x
    rw [mem_cl hI3]
    simp only [Set.mem_univ, iff_true]
    intro hx
    by_contra hxn
    have := hx.1
    rw [Set.ncard_insert_of_notMem hxn, hcard] at this
    omega
  apply Set.eq_univ_of_univ_subset
  rw [← huniv]
  apply M.closure_subset_closure
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (by simp [lineSet])
  · exact Set.mem_insert_of_mem _ (by simp [lineSet])

/-! ## Árbol de movimientos entre ternas no colineales

`trTab[a][b][c] = 6 * d + m`: `d` es la profundidad de la terna ordenada `(a,b,c)` en un árbol
BFS con raíz `(0,1,3)` y `m` el movimiento que la acerca a la raíz. -/

def trTab : List (List (List ℕ)) :=
[[[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 22, 0, 26, 16, 11, 10, 17, 0, 30, 18, 24, 32, 24],
  [0, 26, 0, 21, 32, 27, 34, 20, 0, 32, 39, 33, 29, 34, 32],
  [0, 21, 29, 0, 28, 22, 15, 0, 26, 28, 36, 21, 38, 35, 33],
  [0, 34, 34, 20, 0, 26, 27, 21, 27, 26, 32, 0, 34, 29, 35],
  [0, 20, 23, 14, 26, 0, 0, 20, 28, 26, 35, 29, 34, 29, 35],
  [0, 17, 24, 9, 23, 0, 0, 16, 32, 22, 41, 28, 27, 30, 39],
  [0, 27, 28, 0, 29, 26, 20, 0, 21, 32, 35, 26, 35, 33, 27],
  [0, 23, 0, 19, 27, 32, 37, 15, 0, 28, 34, 31, 30, 38, 29],
  [0, 0, 26, 8, 22, 20, 14, 14, 20, 0, 29, 17, 23, 28, 23],
  [0, 38, 32, 31, 41, 27, 34, 26, 41, 33, 0, 33, 41, 39, 0],
  [0, 29, 33, 15, 0, 21, 25, 22, 32, 23, 29, 0, 41, 30, 34],
  [0, 31, 33, 32, 33, 28, 21, 27, 33, 29, 41, 40, 0, 0, 36],
  [0, 40, 33, 27, 33, 35, 26, 27, 40, 32, 40, 40, 0, 0, 35],
  [0, 35, 27, 28, 33, 32, 33, 21, 31, 29, 0, 40, 44, 41, 0]],
 [[0, 0, 40, 18, 30, 34, 24, 26, 30, 0, 38, 26, 32, 36, 32],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [33, 0, 0, 32, 43, 39, 33, 31, 40, 36, 46, 41, 36, 39, 0],
  [36, 0, 38, 0, 38, 34, 0, 32, 36, 35, 45, 27, 36, 47, 33],
  [39, 0, 42, 31, 0, 37, 32, 33, 33, 31, 44, 33, 0, 41, 45],
  [38, 0, 30, 25, 36, 0, 30, 42, 43, 30, 39, 0, 45, 43, 40],
  [31, 0, 30, 0, 30, 36, 0, 24, 34, 25, 41, 30, 35, 36, 40],
  [31, 0, 36, 24, 39, 45, 30, 0, 0, 39, 38, 43, 44, 42, 32],
  [24, 0, 30, 18, 30, 46, 28, 0, 0, 34, 30, 36, 40, 40, 24],
  [0, 0, 30, 12, 24, 24, 22, 18, 28, 0, 30, 18, 24, 30, 24],
  [45, 0, 43, 39, 53, 33, 33, 46, 39, 41, 0, 40, 47, 0, 39],
  [34, 0, 30, 21, 36, 0, 24, 51, 43, 29, 45, 0, 43, 45, 40],
  [40, 0, 42, 31, 0, 46, 27, 37, 38, 35, 41, 38, 0, 46, 47],
  [45, 0, 39, 37, 43, 38, 39, 42, 42, 37, 0, 42, 39, 0, 47],
  [40, 0, 0, 27, 45, 44, 34, 27, 35, 35, 46, 42, 42, 41, 0]],
 [[0, 32, 0, 25, 38, 33, 41, 26, 0, 41, 42, 42, 32, 37, 37],
  [28, 0, 0, 27, 39, 34, 25, 24, 19, 35, 45, 34, 31, 40, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [30, 33, 0, 0, 45, 0, 24, 33, 33, 41, 42, 34, 40, 44, 41],
  [40, 47, 0, 44, 0, 45, 37, 37, 31, 39, 0, 46, 37, 43, 42],
  [38, 38, 0, 0, 42, 0, 31, 30, 31, 36, 42, 30, 33, 36, 43],
  [35, 29, 0, 19, 30, 28, 0, 41, 40, 30, 40, 0, 39, 41, 34],
  [31, 35, 0, 31, 39, 37, 36, 0, 25, 45, 44, 42, 0, 42, 39],
  [0, 24, 0, 24, 30, 34, 43, 18, 0, 30, 40, 36, 28, 40, 30],
  [31, 40, 0, 33, 35, 40, 41, 40, 25, 0, 40, 31, 30, 0, 31],
  [39, 52, 0, 37, 0, 46, 36, 36, 38, 45, 0, 46, 37, 43, 47],
  [36, 32, 0, 26, 38, 32, 0, 36, 39, 35, 37, 0, 46, 40, 38],
  [40, 38, 0, 38, 30, 41, 36, 0, 32, 37, 40, 36, 0, 42, 47],
  [40, 47, 0, 38, 38, 42, 39, 39, 32, 0, 36, 41, 36, 0, 36],
  [32, 0, 0, 30, 44, 38, 32, 30, 26, 36, 41, 38, 40, 41, 0]],
 [[0, 38, 31, 0, 35, 38, 30, 0, 32, 34, 45, 25, 47, 37, 40],
  [19, 0, 31, 0, 32, 24, 0, 13, 23, 29, 40, 19, 30, 37, 28],
  [31, 40, 0, 0, 46, 0, 30, 25, 39, 37, 40, 32, 35, 38, 31],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [34, 37, 43, 0, 0, 44, 35, 25, 37, 37, 45, 31, 39, 0, 44],
  [34, 35, 0, 0, 37, 0, 38, 25, 36, 34, 41, 25, 38, 35, 38],
  [25, 0, 25, 0, 29, 35, 0, 19, 26, 31, 31, 25, 38, 34, 31],
  [0, 33, 30, 0, 33, 30, 24, 0, 27, 39, 39, 32, 39, 41, 31],
  [28, 29, 35, 0, 39, 40, 31, 19, 0, 38, 41, 37, 46, 39, 0],
  [28, 31, 38, 0, 30, 36, 25, 19, 31, 0, 38, 0, 35, 37, 29],
  [40, 42, 43, 0, 44, 47, 36, 33, 33, 37, 0, 31, 0, 43, 40],
  [31, 40, 33, 0, 41, 30, 32, 26, 40, 0, 35, 0, 36, 31, 32],
  [40, 40, 41, 0, 39, 42, 31, 31, 38, 41, 0, 31, 0, 45, 39],
  [37, 42, 43, 0, 0, 39, 38, 31, 46, 45, 43, 36, 47, 0, 37],
  [31, 32, 38, 0, 44, 43, 40, 25, 0, 35, 41, 40, 46, 37, 0]],
 [[0, 38, 41, 26, 0, 32, 31, 30, 31, 30, 38, 0, 37, 32, 38],
  [34, 0, 47, 27, 0, 35, 19, 25, 25, 31, 36, 25, 0, 34, 37],
  [39, 48, 0, 37, 0, 37, 39, 38, 37, 45, 0, 37, 47, 39, 45],
  [34, 35, 45, 0, 0, 36, 25, 34, 40, 35, 47, 25, 40, 0, 39],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [33, 39, 41, 31, 0, 0, 41, 31, 39, 46, 45, 33, 47, 38, 0],
  [24, 24, 41, 18, 0, 30, 0, 0, 30, 41, 41, 31, 34, 28, 35],
  [35, 32, 45, 26, 0, 36, 0, 0, 31, 40, 39, 31, 38, 32, 38],
  [32, 30, 41, 32, 0, 40, 25, 24, 0, 0, 35, 26, 36, 35, 30],
  [28, 35, 41, 27, 0, 47, 33, 30, 0, 0, 38, 19, 31, 34, 38],
  [43, 43, 0, 39, 0, 37, 31, 33, 39, 46, 0, 41, 45, 39, 46],
  [0, 30, 36, 18, 0, 24, 34, 24, 35, 24, 30, 0, 41, 28, 34],
  [38, 0, 41, 32, 0, 41, 26, 34, 32, 35, 41, 32, 0, 38, 39],
  [38, 38, 47, 0, 0, 47, 32, 37, 39, 38, 43, 33, 44, 0, 39],
  [38, 47, 37, 37, 0, 0, 41, 39, 37, 46, 45, 38, 47, 33, 0]],
 [[0, 26, 26, 20, 32, 0, 0, 29, 35, 35, 38, 31, 36, 32, 40],
  [22, 0, 28, 18, 38, 0, 13, 39, 37, 29, 31, 0, 37, 41, 35],
  [32, 32, 0, 0, 43, 0, 27, 30, 41, 42, 43, 33, 36, 40, 41],
  [28, 29, 0, 0, 45, 0, 19, 33, 36, 39, 37, 31, 39, 40, 42],
  [33, 43, 38, 39, 0, 0, 35, 27, 39, 45, 47, 41, 37, 34, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 18, 22, 12, 24, 0, 0, 18, 39, 24, 34, 29, 35, 28, 35],
  [35, 46, 34, 27, 33, 0, 25, 0, 37, 46, 37, 39, 41, 0, 39],
  [38, 36, 33, 31, 44, 0, 33, 30, 0, 38, 41, 43, 0, 40, 37],
  [27, 34, 40, 35, 41, 0, 19, 41, 34, 0, 0, 25, 29, 47, 30],
  [34, 36, 40, 30, 47, 0, 26, 36, 35, 0, 0, 30, 32, 46, 41],
  [26, 0, 29, 24, 35, 0, 20, 45, 43, 30, 40, 0, 44, 44, 40],
  [34, 47, 38, 36, 36, 0, 25, 36, 0, 33, 31, 43, 0, 41, 46],
  [39, 47, 38, 30, 41, 0, 32, 0, 44, 46, 37, 44, 42, 0, 41],
  [38, 39, 33, 39, 0, 0, 37, 32, 47, 37, 43, 42, 44, 33, 0]],
 [[0, 33, 32, 24, 36, 0, 0, 32, 36, 40, 43, 40, 31, 41, 45],
  [25, 0, 31, 0, 28, 19, 0, 18, 24, 30, 31, 29, 25, 40, 30],
  [37, 34, 0, 27, 36, 35, 0, 38, 45, 38, 44, 0, 47, 42, 37],
  [35, 0, 33, 0, 31, 25, 0, 26, 32, 37, 41, 30, 31, 39, 41],
  [30, 34, 42, 24, 0, 31, 0, 0, 38, 40, 43, 36, 31, 30, 41],
  [0, 28, 24, 18, 34, 0, 0, 24, 30, 30, 39, 30, 38, 30, 36],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [40, 41, 46, 31, 0, 31, 0, 0, 33, 42, 40, 36, 38, 41, 42],
  [47, 34, 39, 25, 31, 37, 0, 27, 0, 41, 0, 47, 37, 40, 35],
  [35, 28, 34, 19, 36, 25, 0, 37, 37, 0, 35, 29, 0, 36, 47],
  [37, 36, 43, 32, 40, 31, 0, 32, 0, 41, 0, 41, 39, 44, 36],
  [34, 34, 0, 25, 41, 25, 0, 31, 46, 35, 41, 0, 37, 45, 42],
  [37, 30, 38, 26, 31, 32, 0, 40, 41, 0, 30, 30, 0, 47, 37],
  [46, 40, 39, 33, 41, 39, 0, 33, 46, 47, 37, 44, 37, 0, 0],
  [46, 37, 37, 31, 39, 39, 0, 38, 39, 42, 44, 39, 47, 0, 0]],
 [[0, 33, 33, 0, 32, 35, 26, 0, 36, 27, 38, 30, 37, 37, 34],
  [16, 0, 34, 7, 22, 37, 17, 0, 0, 23, 30, 38, 29, 36, 25],
  [27, 41, 0, 25, 32, 35, 40, 0, 35, 40, 41, 38, 0, 40, 31],
  [0, 27, 33, 0, 28, 24, 21, 0, 33, 32, 34, 27, 40, 35, 27],
  [26, 26, 40, 20, 0, 34, 0, 0, 32, 33, 40, 35, 33, 29, 37],
  [27, 41, 29, 19, 36, 0, 33, 0, 41, 41, 33, 31, 34, 0, 46],
  [22, 23, 37, 13, 0, 29, 0, 0, 28, 38, 33, 38, 36, 31, 36],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [20, 0, 29, 14, 26, 41, 20, 0, 0, 28, 29, 34, 32, 41, 23],
  [21, 29, 39, 13, 33, 35, 40, 0, 34, 0, 28, 23, 37, 40, 0],
  [33, 37, 40, 26, 34, 39, 27, 0, 35, 32, 0, 0, 35, 45, 37],
  [28, 45, 41, 19, 35, 36, 32, 0, 38, 29, 0, 0, 39, 46, 34],
  [32, 35, 0, 33, 27, 37, 31, 0, 36, 41, 40, 33, 0, 41, 38],
  [34, 44, 32, 27, 33, 0, 36, 0, 47, 41, 38, 39, 41, 0, 37],
  [28, 32, 36, 21, 38, 39, 44, 0, 29, 0, 35, 26, 35, 37, 0]],
 [[0, 36, 0, 27, 31, 37, 46, 35, 0, 33, 41, 39, 38, 46, 34],
  [18, 0, 25, 12, 24, 40, 18, 0, 0, 24, 28, 40, 30, 35, 22],
  [0, 35, 0, 24, 36, 35, 36, 24, 0, 36, 45, 36, 30, 36, 27],
  [33, 35, 33, 0, 47, 41, 27, 38, 0, 39, 34, 33, 39, 40, 0],
  [32, 31, 37, 32, 0, 40, 33, 32, 0, 0, 40, 30, 30, 41, 36],
  [34, 43, 25, 33, 38, 0, 36, 38, 0, 46, 42, 42, 0, 36, 40],
  [40, 25, 31, 21, 41, 47, 0, 31, 0, 36, 0, 41, 39, 35, 28],
  [29, 0, 34, 20, 35, 47, 26, 0, 0, 32, 32, 41, 39, 38, 26],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [27, 35, 34, 25, 0, 40, 31, 25, 0, 0, 40, 24, 31, 34, 33],
  [41, 32, 37, 26, 45, 36, 0, 36, 0, 44, 0, 45, 35, 41, 32],
  [39, 44, 37, 30, 40, 42, 46, 47, 0, 31, 38, 0, 47, 0, 37],
  [36, 40, 32, 33, 33, 0, 30, 33, 0, 41, 40, 47, 0, 44, 40],
  [44, 39, 37, 39, 42, 43, 41, 46, 0, 38, 33, 0, 45, 0, 33],
  [40, 40, 31, 0, 45, 44, 32, 31, 0, 36, 38, 38, 44, 39, 0]],
 [[0, 0, 35, 14, 29, 29, 20, 23, 26, 0, 32, 20, 26, 35, 26],
  [0, 0, 29, 6, 29, 23, 12, 12, 18, 0, 28, 16, 22, 35, 22],
  [40, 31, 0, 34, 40, 41, 35, 31, 33, 0, 38, 27, 38, 0, 27],
  [33, 29, 39, 0, 36, 32, 21, 27, 39, 0, 33, 0, 28, 45, 34],
  [35, 33, 46, 34, 0, 41, 35, 26, 0, 0, 45, 27, 27, 41, 32],
  [33, 25, 35, 25, 43, 0, 27, 36, 41, 0, 0, 21, 34, 40, 38],
  [28, 23, 29, 15, 41, 35, 0, 33, 37, 0, 30, 22, 0, 34, 39],
  [29, 34, 38, 21, 34, 40, 37, 0, 27, 0, 35, 28, 42, 47, 0],
  [31, 29, 39, 33, 0, 41, 30, 21, 0, 0, 36, 32, 32, 36, 28],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [36, 32, 38, 27, 47, 0, 30, 35, 36, 0, 0, 26, 35, 41, 33],
  [37, 35, 33, 0, 33, 27, 26, 32, 37, 0, 34, 0, 32, 36, 41],
  [32, 26, 32, 20, 35, 34, 0, 38, 37, 0, 29, 26, 0, 39, 35],
  [41, 38, 0, 37, 45, 37, 40, 40, 36, 0, 33, 32, 33, 0, 32],
  [32, 41, 33, 24, 38, 44, 47, 0, 30, 0, 36, 33, 39, 40, 0]],
 [[0, 45, 38, 38, 43, 31, 41, 31, 43, 40, 0, 38, 44, 43, 0],
  [40, 0, 41, 35, 43, 25, 25, 39, 34, 34, 0, 33, 36, 0, 31],
  [42, 45, 0, 37, 0, 45, 45, 38, 42, 45, 0, 43, 37, 42, 39],
  [46, 39, 47, 0, 42, 37, 31, 40, 37, 36, 0, 31, 0, 46, 37],
  [39, 50, 0, 37, 0, 43, 41, 31, 39, 45, 0, 37, 42, 43, 37],
  [41, 35, 36, 30, 41, 0, 32, 34, 38, 0, 0, 24, 36, 40, 32],
  [40, 35, 36, 24, 37, 39, 0, 38, 0, 31, 0, 43, 34, 40, 30],
  [40, 44, 47, 30, 36, 39, 31, 0, 37, 41, 0, 0, 38, 45, 31],
  [37, 41, 43, 30, 37, 45, 0, 30, 0, 38, 0, 40, 38, 43, 31],
  [31, 36, 44, 33, 41, 0, 24, 34, 34, 0, 0, 25, 30, 37, 25],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [30, 41, 42, 24, 36, 31, 36, 0, 45, 30, 0, 0, 34, 46, 38],
  [42, 43, 43, 0, 37, 37, 33, 36, 40, 41, 0, 37, 0, 51, 44],
  [44, 0, 47, 37, 47, 32, 32, 41, 38, 38, 0, 38, 46, 0, 37],
  [0, 36, 30, 30, 40, 38, 36, 24, 41, 30, 0, 31, 40, 43, 0]],
 [[0, 35, 37, 19, 0, 36, 33, 29, 38, 27, 34, 0, 46, 38, 41],
  [24, 0, 28, 13, 31, 0, 23, 44, 46, 22, 37, 0, 41, 37, 35],
  [38, 32, 0, 27, 32, 35, 0, 38, 46, 32, 41, 0, 37, 41, 41],
  [37, 33, 33, 0, 31, 38, 24, 33, 38, 0, 41, 0, 30, 39, 40],
  [0, 40, 36, 24, 0, 30, 35, 24, 30, 32, 34, 0, 36, 30, 36],
  [35, 0, 29, 20, 31, 0, 26, 40, 48, 26, 35, 0, 44, 47, 41],
  [34, 25, 0, 19, 25, 34, 0, 33, 45, 28, 40, 0, 35, 37, 36],
  [35, 51, 45, 25, 33, 42, 41, 0, 44, 34, 0, 0, 42, 43, 36],
  [40, 43, 46, 38, 31, 42, 39, 37, 0, 41, 31, 0, 42, 0, 44],
  [31, 40, 40, 0, 25, 31, 30, 24, 35, 0, 31, 0, 38, 40, 30],
  [36, 43, 40, 31, 38, 37, 30, 0, 36, 33, 0, 0, 39, 45, 45],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [43, 47, 38, 25, 37, 44, 36, 36, 44, 33, 35, 0, 0, 45, 0],
  [43, 47, 47, 33, 41, 43, 43, 43, 0, 40, 38, 0, 46, 0, 36],
  [45, 39, 33, 32, 37, 39, 37, 33, 41, 37, 40, 0, 0, 46, 0]],
 [[0, 41, 40, 41, 37, 35, 25, 31, 40, 33, 46, 47, 0, 0, 43],
  [35, 0, 40, 29, 0, 40, 19, 33, 30, 28, 34, 30, 0, 40, 37],
  [30, 46, 0, 30, 36, 37, 39, 0, 38, 43, 40, 33, 0, 39, 36],
  [45, 33, 37, 0, 40, 42, 25, 37, 43, 34, 0, 41, 0, 39, 42],
  [38, 0, 40, 32, 0, 44, 26, 35, 41, 32, 38, 36, 0, 31, 44],
  [41, 38, 31, 36, 42, 0, 31, 32, 0, 40, 38, 39, 0, 31, 46],
  [30, 24, 30, 18, 34, 39, 0, 39, 35, 0, 28, 24, 0, 38, 34],
  [36, 39, 0, 36, 41, 40, 33, 0, 30, 40, 47, 37, 0, 37, 46],
  [39, 35, 31, 36, 40, 0, 39, 25, 0, 39, 33, 44, 0, 38, 47],
  [39, 32, 41, 24, 31, 30, 0, 42, 37, 0, 32, 32, 0, 31, 37],
  [42, 38, 43, 0, 44, 39, 32, 36, 41, 38, 0, 36, 0, 47, 46],
  [46, 37, 41, 31, 45, 36, 31, 43, 36, 39, 37, 0, 0, 37, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 45, 36, 30, 41, 38, 30, 30, 45, 38, 39, 43, 0, 0, 36],
  [49, 47, 36, 37, 42, 42, 38, 36, 42, 47, 43, 0, 0, 44, 0]],
 [[0, 44, 37, 31, 39, 36, 32, 31, 47, 36, 43, 43, 0, 0, 38],
  [40, 0, 31, 31, 41, 30, 30, 40, 36, 40, 0, 41, 31, 0, 36],
  [38, 41, 0, 33, 40, 39, 38, 36, 38, 0, 42, 30, 31, 0, 30],
  [36, 39, 41, 0, 0, 31, 30, 40, 40, 39, 46, 30, 42, 0, 40],
  [36, 45, 45, 0, 0, 38, 39, 31, 39, 42, 53, 38, 39, 0, 44],
  [30, 37, 30, 24, 34, 0, 39, 0, 46, 40, 36, 36, 40, 0, 41],
  [40, 35, 31, 25, 35, 34, 0, 25, 36, 41, 40, 36, 31, 0, 0],
  [36, 44, 36, 32, 41, 0, 30, 0, 45, 45, 42, 42, 39, 0, 40],
  [43, 46, 44, 32, 38, 39, 47, 37, 0, 37, 36, 0, 37, 0, 41],
  [34, 41, 0, 31, 36, 37, 33, 39, 30, 0, 37, 31, 25, 0, 40],
  [44, 0, 38, 38, 45, 36, 36, 43, 44, 45, 0, 44, 38, 0, 46],
  [41, 45, 40, 25, 34, 39, 47, 46, 0, 35, 42, 0, 46, 0, 39],
  [0, 36, 40, 37, 36, 30, 24, 30, 41, 30, 46, 41, 0, 0, 34],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [44, 38, 37, 32, 40, 38, 0, 32, 41, 41, 44, 42, 38, 0, 0]],
 [[0, 37, 42, 35, 37, 36, 37, 25, 37, 34, 0, 44, 44, 44, 0],
  [33, 0, 0, 19, 42, 39, 29, 19, 29, 28, 41, 36, 38, 34, 0],
  [39, 0, 0, 26, 40, 35, 32, 26, 34, 32, 44, 40, 35, 41, 0],
  [38, 38, 36, 0, 47, 39, 30, 31, 0, 41, 36, 33, 37, 40, 0],
  [36, 48, 42, 37, 0, 0, 36, 30, 33, 40, 37, 44, 43, 37, 0],
  [36, 47, 41, 33, 0, 0, 44, 36, 38, 43, 37, 36, 46, 37, 0],
  [43, 35, 37, 25, 31, 37, 0, 30, 34, 40, 41, 31, 36, 0, 0],
  [30, 39, 43, 26, 36, 42, 37, 0, 32, 0, 39, 30, 39, 45, 0],
  [30, 30, 36, 0, 39, 44, 36, 25, 0, 31, 40, 38, 46, 44, 0],
  [24, 30, 37, 18, 35, 39, 37, 0, 28, 0, 34, 24, 34, 42, 0],
  [0, 47, 36, 31, 40, 30, 36, 32, 37, 41, 0, 36, 41, 39, 0],
  [40, 41, 37, 27, 37, 31, 36, 38, 34, 31, 31, 0, 0, 41, 0],
  [44, 43, 41, 30, 43, 38, 31, 33, 38, 41, 38, 0, 0, 40, 0],
  [48, 38, 46, 32, 38, 47, 0, 36, 39, 39, 42, 38, 46, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]

def tr (a b c : Fin 15) : ℕ := ((trTab.getD a.val []).getD b.val []).getD c.val 0

/-- Terna ordenada no colineal. -/
abbrev noncol (a b c : Fin 15) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c ≠ tp a b

/-- Los seis movimientos: se sustituye una coordenada `x` por `tp x y`, con `y` otra coordenada. -/
def stepT (a b c : Fin 15) (m : ℕ) : Fin 15 × Fin 15 × Fin 15 :=
  match m with
  | 0 => (tp a b, b, c)
  | 1 => (tp a c, b, c)
  | 2 => (a, tp b a, c)
  | 3 => (a, tp b c, c)
  | 4 => (a, b, tp c a)
  | _ => (a, b, tp c b)

theorem tree_ok : ∀ a b c : Fin 15, noncol a b c →
    (tr a b c / 6 = 0 → a = 0 ∧ b = 1 ∧ c = 3) ∧
    (tr a b c / 6 ≠ 0 → noncol (stepT a b c (tr a b c % 6)).1 (stepT a b c (tr a b c % 6)).2.1
        (stepT a b c (tr a b c % 6)).2.2 ∧
      tr (stepT a b c (tr a b c % 6)).1 (stepT a b c (tr a b c % 6)).2.1
        (stepT a b c (tr a b c % 6)).2.2 / 6 < tr a b c / 6) := by decide +kernel

theorem noncol_line : ∀ (L : Fin 35) (e : Fin 15), e ≠ lp L → e ≠ lq L → e ≠ lr L →
    noncol e (lp L) (lq L) := by decide +kernel

theorem root_cases : ∀ e : Fin 15, noncol e 1 3 ∨ e = 1 ∨ e = 3 ∨ e = 6 := by decide +kernel

theorem noncol_603 : noncol 6 0 3 := by decide +kernel

/-! ## El ideal `I_M` -/

section Ideal

open Classical

/-- Imagen de un monomio `x^s` en `GMA(M)`: `some F` si va a `y_F`, `none` si va a `0`. -/
noncomputable def iota (s : Fin 15 →₀ ℕ) : Option (Set (Fin 15)) :=
  if (∀ e, s e ≤ 1) ∧ M.Indep (↑s.support : Set (Fin 15)) then some (M.closure ↑s.support)
  else none

theorem iota_eq_some {s : Fin 15 →₀ ℕ} {F : Set (Fin 15)} :
    iota s = some F ↔
      ((∀ e, s e ≤ 1) ∧ M.Indep (↑s.support : Set (Fin 15)) ∧ M.closure ↑s.support = F) := by
  unfold iota
  split_ifs with h
  · simp [h]
  · constructor
    · intro h'; cases h'
    · intro h'; exact absurd ⟨h'.1, h'.2.1⟩ h

/-- Multiplicación por `x_e` en `GMA(M)`, al nivel de las imágenes de monomios. -/
noncomputable def fstep (e : Fin 15) (o : Option (Set (Fin 15))) : Option (Set (Fin 15)) :=
  o.bind fun G => if e ∈ G then none else some (M.closure (insert e G))

theorem supp_add_single (s : Fin 15 →₀ ℕ) (e : Fin 15) :
    (↑(s + Finsupp.single e 1).support : Set (Fin 15)) = insert e ↑s.support := by
  ext x
  by_cases h : x = e
  · subst h; simp
  · simp [h]

theorem iota_add (s : Fin 15 →₀ ℕ) (e : Fin 15) :
    iota (s + Finsupp.single e 1) = fstep e (iota s) := by
  have hsupp := supp_add_single s e
  have hval : ∀ x, (s + Finsupp.single e 1 : Fin 15 →₀ ℕ) x = s x + if x = e then 1 else 0 := by
    intro x; simp [Finsupp.single_apply, eq_comm]
  have hE : ∀ X : Set (Fin 15), X ⊆ M.E := fun X => by rw [M_E]; exact Set.subset_univ _
  by_cases hsq : ∀ x, s x ≤ 1
  · by_cases hind : M.Indep (↑s.support : Set (Fin 15))
    · have h1 : iota s = some (M.closure ↑s.support) := by rw [iota, if_pos ⟨hsq, hind⟩]
      rw [h1]
      simp only [fstep, Option.bind_some]
      by_cases hecl : e ∈ M.closure ↑s.support
      · rw [if_pos hecl, iota, if_neg]
        rintro ⟨hsq', hind'⟩
        by_cases heI : e ∈ (↑s.support : Set (Fin 15))
        · have h2 := hsq' e
          rw [hval, if_pos rfl] at h2
          simp only [Finset.mem_coe, Finsupp.mem_support_iff] at heI
          omega
        · rw [hsupp] at hind'
          rcases (hind.insert_indep_iff).1 hind' with h | h
          · exact h.2 hecl
          · exact heI h
      · rw [if_neg hecl]
        have heI : e ∉ (↑s.support : Set (Fin 15)) :=
          fun h => hecl (M.subset_closure _ (hE _) h)
        have hse : s e = 0 := by simpa using heI
        rw [iota, if_pos, hsupp, Matroid.closure_insert_closure_eq_closure_insert]
        refine ⟨fun x => ?_, ?_⟩
        · rw [hval]
          split_ifs with h
          · subst h; omega
          · simpa using hsq x
        · rw [hsupp]
          exact (hind.insert_indep_iff).2 (Or.inl ⟨by rw [M_E]; trivial, hecl⟩)
    · have h1 : iota s = none := by rw [iota, if_neg (fun h => hind h.2)]
      rw [h1]
      simp only [fstep, Option.bind_none]
      rw [iota, if_neg]
      rintro ⟨_, hind'⟩
      rw [hsupp] at hind'
      exact hind (hind'.subset (Set.subset_insert _ _))
  · have h1 : iota s = none := by rw [iota, if_neg (fun h => hsq h.1)]
    rw [h1]
    simp only [fstep, Option.bind_none]
    rw [iota, if_neg]
    rintro ⟨hsq', _⟩
    apply hsq
    intro x
    have := hsq' x
    rw [hval] at this
    omega

theorem iota_zero : iota 0 = some ∅ := by
  rw [iota, if_pos]
  · simp [cl_empty]
  · refine ⟨fun x => by simp, ?_⟩
    simpa [M_indep] using ind_empty

theorem fstep_none (e : Fin 15) : fstep e none = none := rfl

theorem fstep_empty (e : Fin 15) : fstep e (some ∅) = some {e} := by
  simp [fstep, cl_single]

theorem fstep_point_same (a : Fin 15) : fstep a (some {a}) = none := by
  simp [fstep]

theorem fstep_point {e a : Fin 15} (h : e ≠ a) :
    fstep e (some {a}) = some (lineSet (lineIdx a e)) := by
  simp only [fstep, Option.bind_some, Set.mem_singleton_iff, h, if_false]
  rw [cl_pair' h, lineIdx_comm]

theorem fstep_line_mem {e : Fin 15} {L : Fin 35} (h : e ∈ lineSet L) :
    fstep e (some (lineSet L)) = none := by
  simp [fstep, h]

theorem fstep_line {e : Fin 15} {L : Fin 35} (h : e ∉ lineSet L) :
    fstep e (some (lineSet L)) = some Set.univ := by
  simp only [fstep, Option.bind_some, h, if_false]
  rw [cl_line h]

theorem fstep_univ (e : Fin 15) : fstep e (some Set.univ) = none := by
  simp [fstep]

theorem iota_single (a : Fin 15) : iota (Finsupp.single a 1) = some {a} := by
  rw [← zero_add (Finsupp.single a 1), iota_add, iota_zero, fstep_empty]

theorem iota_pair {a b : Fin 15} (h : a ≠ b) :
    iota (Finsupp.single a 1 + Finsupp.single b 1) = some (lineSet (lineIdx a b)) := by
  rw [iota_add, iota_single, fstep_point (Ne.symm h)]

theorem iota_sq (a : Fin 15) : iota (Finsupp.single a 1 + Finsupp.single a 1) = none := by
  rw [iota_add, iota_single, fstep_point_same]

/-- Coeficiente de `y_F` en la imagen de `p`. -/
noncomputable def cL (F : Set (Fin 15)) (p : MvPolynomial (Fin 15) ℚ) : ℚ :=
  ∑ s ∈ p.support, if iota s = some F then p.coeff s else 0

theorem cL_eq_of_subset (F : Set (Fin 15)) {p : MvPolynomial (Fin 15) ℚ}
    {T : Finset (Fin 15 →₀ ℕ)} (h : p.support ⊆ T) :
    cL F p = ∑ s ∈ T, if iota s = some F then p.coeff s else 0 := by
  unfold cL
  apply Finset.sum_subset h
  intro s _ hs
  rw [MvPolynomial.notMem_support_iff.1 hs]
  simp

theorem cL_add (F : Set (Fin 15)) (p q : MvPolynomial (Fin 15) ℚ) :
    cL F (p + q) = cL F p + cL F q := by
  rw [cL_eq_of_subset F (support_add (p := p) (q := q)),
    cL_eq_of_subset F (Finset.subset_union_left (s₁ := p.support) (s₂ := q.support)),
    cL_eq_of_subset F (Finset.subset_union_right (s₁ := p.support) (s₂ := q.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [MvPolynomial.coeff_add]

theorem cL_smul (F : Set (Fin 15)) (c : ℚ) (p : MvPolynomial (Fin 15) ℚ) :
    cL F (c • p) = c * cL F p := by
  rw [cL_eq_of_subset F (support_smul (a := c) (f := p)), cL_eq_of_subset F (subset_refl p.support),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [MvPolynomial.coeff_smul]

/-- `cL F` como aplicación lineal. -/
noncomputable def cLm (F : Set (Fin 15)) : MvPolynomial (Fin 15) ℚ →ₗ[ℚ] ℚ where
  toFun := cL F
  map_add' := cL_add F
  map_smul' := cL_smul F

theorem cLm_apply (F : Set (Fin 15)) (p : MvPolynomial (Fin 15) ℚ) : cLm F p = cL F p := rfl

theorem cL_monomial (F : Set (Fin 15)) (s : Fin 15 →₀ ℕ) (c : ℚ) :
    cL F (monomial s c) = if iota s = some F then c else 0 := by
  rw [cL_eq_of_subset F (support_monomial_subset), Finset.sum_singleton, coeff_monomial, if_pos rfl]

/-- Agrupación por flats: si todos los `cL F p` se anulan, cualquier suma ponderada por la imagen
de los monomios se anula. -/
theorem sum_iota_eq_zero {p : MvPolynomial (Fin 15) ℚ} (hp : ∀ F, cL F p = 0)
    {A : Type*} [AddCommGroup A] [Module ℚ A] (N : Option (Set (Fin 15)) → A) (hN : N none = 0) :
    ∑ s ∈ p.support, p.coeff s • N (iota s) = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := p.support.image iota) (g := iota)
    (fun s hs => Finset.mem_image_of_mem _ hs)]
  apply Finset.sum_eq_zero
  intro o _
  have h1 : ∀ s ∈ p.support.filter (fun s => iota s = o),
      p.coeff s • N (iota s) = p.coeff s • N o := by
    intro s hs; rw [(Finset.mem_filter.1 hs).2]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_smul]
  cases o with
  | none => rw [hN, smul_zero]
  | some F =>
    have h2 : ∑ s ∈ p.support with iota s = some F, p.coeff s = cL F p := by
      rw [cL, Finset.sum_filter]
    rw [h2, hp F, zero_smul]

theorem X_mul_eq_sum (e : Fin 15) (p : MvPolynomial (Fin 15) ℚ) :
    X e * p = ∑ s ∈ p.support, monomial (s + Finsupp.single e 1) (p.coeff s) := by
  conv_lhs => rw [p.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [monomial_add_single, pow_one, mul_comm]

theorem cL_X_mul (F : Set (Fin 15)) (e : Fin 15) {p : MvPolynomial (Fin 15) ℚ}
    (hp : ∀ G, cL G p = 0) : cL F (X e * p) = 0 := by
  let g : Option (Set (Fin 15)) → ℚ := fun o => if fstep e o = some F then 1 else 0
  have hg : g none = 0 := by simp [g, fstep_none]
  have h1 : ∀ s ∈ p.support, cLm F (monomial (s + Finsupp.single e 1) (p.coeff s)) =
      p.coeff s • g (iota s) := by
    intro s _
    rw [cLm_apply, cL_monomial, iota_add]
    show _ = p.coeff s • (if fstep e (iota s) = some F then (1 : ℚ) else 0)
    split_ifs <;> simp
  have h2 := sum_iota_eq_zero hp g hg
  rw [← Finset.sum_congr rfl h1, ← map_sum, ← X_mul_eq_sum] at h2
  exact h2

/-- El ideal `I_M`. -/
noncomputable def IM : Ideal (MvPolynomial (Fin 15) ℚ) where
  carrier := {p | ∀ F, cL F p = 0}
  add_mem' {p q} hp hq F := by
    rw [cL_add, hp F, hq F, add_zero]
  zero_mem' F := by simp [cL]
  smul_mem' c {p} hp := by
    simp only [smul_eq_mul, Set.mem_setOf_eq]
    induction c using MvPolynomial.induction_on with
    | C a => intro F; rw [C_mul', cL_smul, hp F, mul_zero]
    | add f g hf hg => intro F; rw [add_mul, cL_add, hf F, hg F, add_zero]
    | mul_X f n hf => intro F; rw [mul_comm f, mul_assoc, cL_X_mul F n hf]

theorem mem_IM {p : MvPolynomial (Fin 15) ℚ} : p ∈ IM ↔ ∀ F, cL F p = 0 := Iff.rfl

theorem sum_filter_eq (p : MvPolynomial (Fin 15) ℚ) (F : Set (Fin 15))
    (P : (Fin 15 →₀ ℕ) → Prop) {_ : DecidablePred P} (h : ∀ s, P s ↔ iota s = some F) :
    ∑ s ∈ p.support with P s, p.coeff s = cL F p := by
  rw [Finset.sum_filter]
  unfold cL
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h' : iota s = some F
  · rw [if_pos ((h s).2 h'), if_pos h']
  · rw [if_neg (fun h'' => h' ((h s).1 h'')), if_neg h']

theorem mem_idealGMA {p : MvPolynomial (Fin 15) ℚ} : p ∈ idealGMA ℚ M ↔ p ∈ IM := by
  refine Iff.trans ?_ mem_IM.symm
  refine forall_congr' fun F => ?_
  exact iff_of_eq (congrArg (· = (0 : ℚ)) (sum_filter_eq p F _ fun s => iota_eq_some.symm))

end Ideal

/-! ## `GMA(M)` es cuadrática -/

section Quad

open Classical

theorem lineSet_inj_iff {L L' : Fin 35} : lineSet L = lineSet L' ↔ L = L' :=
  ⟨lineSet_inj, fun h => h ▸ rfl⟩

/-- Ideal generado por las cuádricas de `I_M`. -/
noncomputable def J : Ideal (MvPolynomial (Fin 15) ℚ) :=
  Ideal.span {q | q ∈ idealGMA ℚ M ∧ q.IsHomogeneous 2}

theorem mem_J_of {q : MvPolynomial (Fin 15) ℚ} (h1 : q ∈ IM) (h2 : q.IsHomogeneous 2) : q ∈ J :=
  Ideal.subset_span ⟨mem_idealGMA.2 h1, h2⟩

theorem XX (a b : Fin 15) :
    (X a * X b : MvPolynomial (Fin 15) ℚ) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [monomial_add_single, pow_one]; rfl

theorem isHom_XX (a b : Fin 15) : (X a * X b : MvPolynomial (Fin 15) ℚ).IsHomogeneous 2 :=
  (isHomogeneous_X ℚ a).mul (isHomogeneous_X ℚ b)

theorem cL_XX (F : Set (Fin 15)) (a b : Fin 15) :
    cL F (X a * X b) =
      if iota (Finsupp.single a 1 + Finsupp.single b 1) = some F then 1 else 0 := by
  rw [XX, cL_monomial]

theorem sq_IM (a : Fin 15) : X a * X a ∈ IM := fun F => by
  rw [cL_XX, iota_sq]; simp

theorem binom_IM {a b c d : Fin 15} (hab : a ≠ b) (hcd : c ≠ d)
    (h : lineIdx a b = lineIdx c d) : X a * X b - X c * X d ∈ IM := fun F => by
  rw [← cLm_apply, map_sub, cLm_apply, cLm_apply, cL_XX, cL_XX, iota_pair hab, iota_pair hcd, h,
    sub_self]

theorem sq_mem (a : Fin 15) : X a * X a ∈ J := mem_J_of (sq_IM a) (isHom_XX a a)

theorem binom_mem {a b c d : Fin 15} (hab : a ≠ b) (hcd : c ≠ d)
    (h : lineIdx a b = lineIdx c d) : X a * X b - X c * X d ∈ J :=
  mem_J_of (binom_IM hab hcd h) ((isHom_XX a b).sub (isHom_XX c d))

theorem binom_tp {x y : Fin 15} (h : x ≠ y) : X x * X y - X (tp x y) * X y ∈ J :=
  binom_mem h (tp_ne_right x y h) (lineIdx_tp x y h).symm

/-- Representante del flat total `E`. -/
noncomputable def root : MvPolynomial (Fin 15) ℚ := X 0 * X 1 * X 3

theorem move_mem (a b c : Fin 15) (h : noncol a b c) (m : ℕ) :
    X a * X b * X c - X (stepT a b c m).1 * X (stepT a b c m).2.1 * X (stepT a b c m).2.2 ∈ J := by
  obtain ⟨hab, hac, hbc, _⟩ := h
  match m with
  | 0 =>
    show X a * X b * X c - X (tp a b) * X b * X c ∈ J
    have := J.mul_mem_left (X c) (binom_tp hab)
    convert this using 1; ring
  | 1 =>
    show X a * X b * X c - X (tp a c) * X b * X c ∈ J
    have := J.mul_mem_left (X b) (binom_tp hac)
    convert this using 1; ring
  | 2 =>
    show X a * X b * X c - X a * X (tp b a) * X c ∈ J
    have := J.mul_mem_left (X c) (binom_tp (Ne.symm hab))
    convert this using 1; ring
  | 3 =>
    show X a * X b * X c - X a * X (tp b c) * X c ∈ J
    have := J.mul_mem_left (X a) (binom_tp hbc)
    convert this using 1; ring
  | 4 =>
    show X a * X b * X c - X a * X b * X (tp c a) ∈ J
    have := J.mul_mem_left (X b) (binom_tp (Ne.symm hac))
    convert this using 1; ring
  | _ + 5 =>
    show X a * X b * X c - X a * X b * X (tp c b) ∈ J
    have := J.mul_mem_left (X a) (binom_tp (Ne.symm hbc))
    convert this using 1; ring

theorem tree_mem : ∀ d : ℕ, ∀ a b c : Fin 15, tr a b c / 6 = d → noncol a b c →
    X a * X b * X c - root ∈ J := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b c hd hnc
    obtain ⟨h0, h1⟩ := tree_ok a b c hnc
    by_cases hz : tr a b c / 6 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h0 hz
      simp [root]
    · obtain ⟨hnc', hlt⟩ := h1 hz
      have h2 := ih _ (by omega) _ _ _ rfl hnc'
      have h3 := J.add_mem (move_mem a b c hnc (tr a b c % 6)) h2
      rwa [sub_add_sub_cancel] at h3

theorem X_mul_root (e : Fin 15) : X e * root ∈ J := by
  rcases root_cases e with h | rfl | rfl | rfl
  · have := J.add_mem (J.mul_mem_left (X 0) (tree_mem _ e 1 3 rfl h))
      (J.mul_mem_left (X 1 * X 3) (sq_mem 0))
    convert this using 1; simp only [root]; ring
  · have := J.mul_mem_left (X 0 * X 3) (sq_mem 1)
    convert this using 1; simp only [root]; ring
  · have := J.mul_mem_left (X 0 * X 1) (sq_mem 3)
    convert this using 1; simp only [root]; ring
  · have := J.add_mem (J.mul_mem_left (X 1) (tree_mem _ 6 0 3 rfl noncol_603))
      (J.mul_mem_left (X 0 * X 3) (sq_mem 1))
    convert this using 1; simp only [root]; ring

theorem line_mul_mem {e : Fin 15} {L : Fin 35} (h : e ∈ lineSet L) :
    X e * (X (lp L) * X (lq L)) ∈ J := by
  have hpq := lp_ne_lq L
  simp only [lineSet, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl
  · have := J.mul_mem_left (X (lq L)) (sq_mem (lp L))
    convert this using 1; ring
  · have := J.mul_mem_left (X (lp L)) (sq_mem (lq L))
    convert this using 1; ring
  · have hb : X (lr L) * X (lp L) - X (lq L) * X (lp L) ∈ J := by
      apply binom_mem (by rw [lr_eq]; exact tp_ne_left _ _ hpq) (Ne.symm hpq)
      rw [lr_eq, tp_comm, lineIdx_tp _ _ (Ne.symm hpq)]
    have := J.add_mem (J.mul_mem_left (X (lq L)) hb) (J.mul_mem_left (X (lp L)) (sq_mem (lq L)))
    convert this using 1; ring

/-- Forma normal: representante monomial de cada flat. -/
noncomputable def N : Option (Set (Fin 15)) → MvPolynomial (Fin 15) ℚ
  | none => 0
  | some G => if G = ∅ then 1 else if G = Set.univ then root else
      (∑ a : Fin 15, if G = {a} then X a else 0) +
        ∑ L : Fin 35, if G = lineSet L then X (lp L) * X (lq L) else 0

theorem N_empty : N (some ∅) = 1 := by simp [N]

theorem N_univ : N (some Set.univ) = root := by simp [N]

theorem N_point (a : Fin 15) : N (some {a}) = X a := by
  have h1 : ({a} : Set (Fin 15)) ≠ Set.univ := by
    intro h
    have : (if a = 0 then (1 : Fin 15) else 0) ∈ ({a} : Set (Fin 15)) := h ▸ Set.mem_univ _
    rw [Set.mem_singleton_iff] at this
    split_ifs at this with h' <;> simp_all
  have h2 : ∀ L : Fin 35, ¬ (({a} : Set (Fin 15)) = lineSet L) :=
    fun L h => lineSet_ne_singleton L a h.symm
  simp [N, h1, h2]

theorem N_line (L : Fin 35) : N (some (lineSet L)) = X (lp L) * X (lq L) := by
  have h2 : ∀ a : Fin 15, ¬ (lineSet L = {a}) := fun a => lineSet_ne_singleton L a
  simp [N, lineSet_ne_empty, lineSet_ne_univ, h2, lineSet_inj_iff]

/-- Valores posibles de `ι`: `none` o un flat (vacío, punto, recta o `E`). -/
def Good : Option (Set (Fin 15)) → Prop
  | none => True
  | some G => G = ∅ ∨ (∃ a, G = {a}) ∨ (∃ L, G = lineSet L) ∨ G = Set.univ

theorem claimB (o : Option (Set (Fin 15))) (ho : Good o) (e : Fin 15) :
    Good (fstep e o) ∧ X e * N o - N (fstep e o) ∈ J := by
  cases o with
  | none => exact ⟨trivial, by simp [fstep_none, N]⟩
  | some G =>
    rcases ho with rfl | ⟨a, rfl⟩ | ⟨L, rfl⟩ | rfl
    · rw [fstep_empty, N_empty, N_point]
      exact ⟨Or.inr (Or.inl ⟨e, rfl⟩), by simp⟩
    · by_cases hea : e = a
      · subst hea
        rw [fstep_point_same, N_point]
        exact ⟨trivial, by simpa [N] using sq_mem e⟩
      · rw [fstep_point hea, N_point, N_line]
        refine ⟨Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), ?_⟩
        apply binom_mem hea (lp_ne_lq _)
        rw [lineIdx_lp_lq, lineIdx_comm]
    · by_cases heL : e ∈ lineSet L
      · rw [fstep_line_mem heL, N_line]
        exact ⟨trivial, by simpa [N] using line_mul_mem heL⟩
      · rw [fstep_line heL, N_line, N_univ]
        refine ⟨Or.inr (Or.inr (Or.inr rfl)), ?_⟩
        have hnc : noncol e (lp L) (lq L) :=
          noncol_line L e (fun h => heL (by simp [lineSet, h]))
            (fun h => heL (by simp [lineSet, h])) (fun h => heL (by simp [lineSet, h]))
        have := tree_mem _ _ _ _ rfl hnc
        simpa [mul_assoc] using this
    · rw [fstep_univ, N_univ]
      exact ⟨trivial, by simpa [N] using X_mul_root e⟩

theorem claimA : ∀ n : ℕ, ∀ s : Fin 15 →₀ ℕ, s.degree = n →
    Good (iota s) ∧ monomial s (1 : ℚ) - N (iota s) ∈ J := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [Finsupp.degree_eq_zero_iff] at hs
    subst hs
    rw [iota_zero, N_empty]
    exact ⟨Or.inl rfl, by simp⟩
  | succ n ih =>
    intro s hs
    obtain ⟨e, he⟩ : ∃ e, s e ≠ 0 := by
      by_contra h
      push Not at h
      have : s = 0 := Finsupp.ext h
      subst this
      simp at hs
    have hle : Finsupp.single e 1 ≤ s := Finsupp.single_le_iff.2 (by omega)
    obtain ⟨t, rfl⟩ : ∃ t, s = t + Finsupp.single e 1 :=
      ⟨s - Finsupp.single e 1, (tsub_add_cancel_of_le hle).symm⟩
    have ht : t.degree = n := by
      rw [map_add, Finsupp.degree_single] at hs
      omega
    obtain ⟨hg, hmem⟩ := ih t ht
    obtain ⟨hg', hmem'⟩ := claimB _ hg e
    rw [iota_add]
    refine ⟨hg', ?_⟩
    have h1 : monomial (t + Finsupp.single e 1) (1 : ℚ) - N (fstep e (iota t)) =
        X e * (monomial t 1 - N (iota t)) + (X e * N (iota t) - N (fstep e (iota t))) := by
      rw [monomial_add_single, pow_one]; ring
    rw [h1]
    exact J.add_mem (J.mul_mem_left _ hmem) hmem'

theorem IM_le_J {p : MvPolynomial (Fin 15) ℚ} (hp : p ∈ IM) : p ∈ J := by
  have h0 := sum_iota_eq_zero hp N rfl
  have h1 : p = ∑ s ∈ p.support, p.coeff s • (monomial s (1 : ℚ) - N (iota s)) +
      ∑ s ∈ p.support, p.coeff s • N (iota s) := by
    rw [← Finset.sum_add_distrib]
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← smul_add, sub_add_cancel, smul_monomial, smul_eq_mul, mul_one]
  rw [h0, add_zero] at h1
  rw [h1]
  exact J.sum_mem fun s _ => J.smul_of_tower_mem _ (claimA _ s rfl).2

theorem quad : EsCuadratica ℚ M := by
  unfold EsCuadratica
  apply Set.Subset.antisymm
  · intro p hp
    have hle : Ideal.span {q | q ∈ idealGMA ℚ M ∧ q.IsHomogeneous 2} ≤ IM :=
      Ideal.span_le.2 fun q hq => mem_idealGMA.1 hq.1
    exact mem_idealGMA.2 (hle hp)
  · intro p hp
    exact IM_le_J (mem_idealGMA.1 hp)

end Quad

/-! ## Certificado de `β_{2,4} ≠ 0`

`Phi x y L` es el cociclo `φ(e_x ∧ e_y ⊗ y_L)` (antisimétrico en `x, y`), soportado en los 7 puntos
`{1,5,7,8,10,11,13}` y en las 6 rectas `{1,5,11}, {1,7,8}, {1,10,13}, {5,7,13}, {7,10,11},
{8,11,13}`. -/

def i7 : List ℕ := [7, 0, 7, 7, 7, 1, 7, 2, 3, 7, 4, 5, 7, 6, 7]

def i6 : List ℕ := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 1, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  3, 6, 6, 6, 6, 6, 6, 4, 5, 6]

def tab7 : List (List (List ℤ)) :=
 [[[0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 1, 1], [1, 0, 1, -1, -1, 0], [1, 0, 1, 1, 1, 0],
   [1, 1, 0, 1, 0, 1], [0, 1, 1, 0, -1, -1], [1, 1, 0, -1, 0, -1]],
  [[0, -1, -1, 0, -1, -1], [0, 0, 0, 0, 0, 0], [0, -1, -1, 0, -1, -1], [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0], [0, -1, -1, 0, -1, -1], [0, -1, -1, 0, -1, -1]],
  [[-1, 0, -1, 1, 1, 0], [0, 1, 1, 0, 1, 1], [0, 0, 0, 0, 0, 0], [1, 0, 1, 1, 1, 0],
   [1, 1, 0, 1, 0, 1], [-1, 1, 0, 1, 0, -1], [0, 1, -1, 0, 1, -1]],
  [[-1, 0, -1, -1, -1, 0], [0, 0, 0, 0, 0, 0], [-1, 0, -1, -1, -1, 0], [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0], [-1, 0, -1, -1, -1, 0], [-1, 0, -1, -1, -1, 0]],
  [[-1, -1, 0, -1, 0, -1], [0, 0, 0, 0, 0, 0], [-1, -1, 0, -1, 0, -1], [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0], [-1, -1, 0, -1, 0, -1], [-1, -1, 0, -1, 0, -1]],
  [[0, -1, -1, 0, 1, 1], [0, 1, 1, 0, 1, 1], [1, -1, 0, -1, 0, 1], [1, 0, 1, 1, 1, 0],
   [1, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0], [1, 0, -1, -1, 1, 0]],
  [[-1, -1, 0, 1, 0, 1], [0, 1, 1, 0, 1, 1], [0, -1, 1, 0, -1, 1], [1, 0, 1, 1, 1, 0],
   [1, 1, 0, 1, 0, 1], [-1, 0, 1, 1, -1, 0], [0, 0, 0, 0, 0, 0]]]

def Phi (x y : Fin 15) (L : Fin 35) : ℤ :=
  ((tab7.getD (i7.getD x.val 7) []).getD (i7.getD y.val 7) []).getD (i6.getD L.val 6) 0

/-- `φ(e_x ∧ e_y ⊗ π(x_p x_q))`. -/
def pl (x y p q : Fin 15) : ℤ := if p = q then 0 else Phi x y (lineIdx p q)

/-- `ψ_e(x_a x_b x_c)` (valor entero). -/
def Tt (e a b c : Fin 15) : ℤ := pl a e b c + pl b e a c + pl c e a b

/-- Condición de cociclo, consecuencia de `φ ∘ d₃ = 0`; comprobada en los `15⁴` casos. -/
theorem coc : ∀ e f a b : Fin 15, Tt e f a b - Tt f e a b = -4 * pl e f a b := by decide +kernel

theorem val8 :
    (Tt 5 8 1 7 - Tt 5 8 8 7 + (Tt 8 5 1 7 - Tt 8 5 8 7)) + (Tt 5 7 8 8 + Tt 7 5 8 8) +
      (-Tt 0 2 1 1 + -Tt 2 0 1 1) + (Tt 1 1 0 2 - Tt 1 1 8 2 + (Tt 1 1 0 2 - Tt 1 1 8 2)) +
      (Tt 1 2 1 8 - Tt 1 2 7 8 + (Tt 2 1 1 8 - Tt 2 1 7 8)) +
      (Tt 1 8 2 7 - Tt 1 8 12 7 + (Tt 8 1 2 7 - Tt 8 1 12 7)) +
      (Tt 1 7 12 8 - Tt 1 7 5 8 + (Tt 7 1 12 8 - Tt 7 1 5 8)) = 8 := by decide +kernel

/-! ## `GMA(M)` no está linealmente presentada -/

section NoLP

open Classical

/-- `ψ_e(P) = Σ_i Σ_L φ(e_i ∧ e_e ⊗ y_L) · c_L(∂_i P)` (sólo ve la parte de grado 3 de `P`). -/
noncomputable def psiL (e : Fin 15) : MvPolynomial (Fin 15) ℚ →ₗ[ℚ] ℚ :=
  ∑ i : Fin 15, ∑ L : Fin 35, (Phi i e L : ℚ) •
    ((cLm (lineSet L)).comp ((homogeneousComponent 2).comp (pderiv i).toLinearMap))

theorem psi_apply (e : Fin 15) (P : MvPolynomial (Fin 15) ℚ) :
    psiL e P = ∑ i : Fin 15, ∑ L : Fin 35,
      (Phi i e L : ℚ) * cL (lineSet L) (homogeneousComponent 2 (pderiv i P)) := by
  simp [psiL, cLm_apply]

theorem psi_hom {P : MvPolynomial (Fin 15) ℚ} {n : ℕ} (hP : P.IsHomogeneous n) (hn : n ≠ 3)
    (e : Fin 15) : psiL e P = 0 := by
  rw [psi_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun L _ => ?_
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (hP.pderiv (i := i))),
    if_neg (by omega), ← cLm_apply, map_zero, mul_zero]

theorem pderiv_XXX (i a b c : Fin 15) :
    pderiv i (X a * X b * X c : MvPolynomial (Fin 15) ℚ) =
      (if a = i then X b * X c else 0) + (if b = i then X a * X c else 0) +
        (if c = i then X a * X b else 0) := by
  simp only [pderiv_mul, pderiv_X, Pi.single_apply]
  split_ifs <;> ring

theorem sumL (x e p q : Fin 15) :
    ∑ L : Fin 35, (Phi x e L : ℚ) * cL (lineSet L) (X p * X q) = (pl x e p q : ℚ) := by
  simp only [cL_XX]
  by_cases hpq : p = q
  · subst hpq; simp [iota_sq, pl]
  · rw [iota_pair hpq]
    simp [lineSet_inj_iff, pl, hpq]

theorem sumL_ite (x e p q : Fin 15) (P : Prop) [Decidable P] :
    ∑ L : Fin 35, (Phi x e L : ℚ) * cL (lineSet L) (if P then X p * X q else 0) =
      if P then (pl x e p q : ℚ) else 0 := by
  split_ifs
  · exact sumL x e p q
  · simp [← cLm_apply]

theorem psi_X3 (e a b c : Fin 15) : psiL e (X a * X b * X c) = (Tt e a b c : ℚ) := by
  rw [psi_apply]
  have hh : ∀ i, homogeneousComponent 2 (pderiv i (X a * X b * X c : MvPolynomial (Fin 15) ℚ)) =
      pderiv i (X a * X b * X c) := fun i =>
    homogeneousComponent_eq_self ((isHom_XX a b).mul (isHomogeneous_X ℚ c)).pderiv
  simp only [hh]
  simp only [pderiv_XXX, cL_add, mul_add, Finset.sum_add_distrib, sumL_ite]
  simp [Finset.sum_ite_eq, Tt]

/-- `κ_{ef}(y_L) = -4 φ(e_e ∧ e_f ⊗ y_L)`. -/
noncomputable def kap (e f : Fin 15) : Option (Set (Fin 15)) → ℚ
  | none => 0
  | some G => -4 * ∑ L : Fin 35, if G = lineSet L then (Phi e f L : ℚ) else 0

theorem deg_two {s : Fin 15 →₀ ℕ} (hs : s.degree = 2) :
    ∃ a b, s = Finsupp.single a 1 + Finsupp.single b 1 := by
  obtain ⟨e, he⟩ : ∃ e, s e ≠ 0 := by
    by_contra h
    push Not at h
    have : s = 0 := Finsupp.ext h
    subst this
    simp at hs
  have hle : Finsupp.single e 1 ≤ s := Finsupp.single_le_iff.2 (by omega)
  obtain ⟨t, rfl⟩ : ∃ t, s = t + Finsupp.single e 1 :=
    ⟨s - Finsupp.single e 1, (tsub_add_cancel_of_le hle).symm⟩
  have ht : t.degree = 1 := by
    rw [map_add, Finsupp.degree_single] at hs
    omega
  have : t ∈ Set.range (fun a : Fin 15 => Finsupp.single a 1) := by
    rw [Finsupp.range_single_one]; exact ht
  obtain ⟨b, rfl⟩ := this
  exact ⟨b, e, rfl⟩

theorem psi_mono (e f : Fin 15) {s : Fin 15 →₀ ℕ} (hs : s.degree = 2) :
    psiL e (X f * monomial s 1) - psiL f (X e * monomial s 1) = kap e f (iota s) := by
  obtain ⟨a, b, rfl⟩ := deg_two hs
  rw [← XX, ← mul_assoc, ← mul_assoc, psi_X3, psi_X3]
  have hc := coc e f a b
  by_cases hab : a = b
  · subst hab
    rw [iota_sq]
    have h0 : pl e f a a = 0 := by simp [pl]
    rw [h0, mul_zero, sub_eq_zero] at hc
    simp [kap, hc]
  · rw [iota_pair hab]
    have h0 : pl e f a b = Phi e f (lineIdx a b) := by simp [pl, hab]
    rw [h0] at hc
    simp only [kap, lineSet_inj_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact_mod_cast hc

/-- Condición de cociclo sobre `(I_M)₂`. -/
theorem psi_cocycle {Q : MvPolynomial (Fin 15) ℚ} (hQ : Q ∈ IM) (hQ2 : Q.IsHomogeneous 2)
    (e f : Fin 15) : psiL e (X f * Q) = psiL f (X e * Q) := by
  rw [← sub_eq_zero, ← sum_iota_eq_zero hQ (kap e f) rfl]
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum, Finset.mul_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : s.degree = 2 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 hs) (hQ2.coeff_eq_zero h)
  rw [← psi_mono e f hdeg, smul_sub, ← map_smul, ← map_smul, ← mul_smul_comm, ← mul_smul_comm,
    smul_monomial, smul_eq_mul, mul_one]

variable {m : ℕ}

/-- Funcional sobre `S^m` que se anula sobre las combinaciones de sicigias lineales. -/
noncomputable def W (q a : Fin m → MvPolynomial (Fin 15) ℚ) : ℚ :=
  ∑ i, ∑ e : Fin 15, psiL e (pderiv e (a i) * q i)

theorem W_add (q a b : Fin m → MvPolynomial (Fin 15) ℚ) : W q (a + b) = W q a + W q b := by
  simp only [W, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem W_zero (q : Fin m → MvPolynomial (Fin 15) ℚ) : W q 0 = 0 := by
  simp [W]

theorem W_smul (q b : Fin m → MvPolynomial (Fin 15) ℚ) (c : MvPolynomial (Fin 15) ℚ) :
    W q (c • b) = ∑ e : Fin 15, psiL e (pderiv e c * ∑ i, b i * q i) +
      ∑ e : Fin 15, psiL e (c * ∑ i, pderiv e (b i) * q i) := by
  have h : ∀ i (e : Fin 15), psiL e (pderiv e ((c • b) i) * q i) =
      psiL e (pderiv e c * (b i * q i)) + psiL e (c * (pderiv e (b i) * q i)) := by
    intro i e
    rw [Pi.smul_apply, smul_eq_mul, pderiv_mul, ← map_add]
    congr 1; ring
  have e1 : ∑ i, ∑ e : Fin 15, psiL e (pderiv e c * (b i * q i)) =
      ∑ e : Fin 15, psiL e (pderiv e c * ∑ i, b i * q i) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, map_sum]
  have e2 : ∑ i, ∑ e : Fin 15, psiL e (c * (pderiv e (b i) * q i)) =
      ∑ e : Fin 15, psiL e (c * ∑ i, pderiv e (b i) * q i) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, map_sum]
  simp only [W, h, Finset.sum_add_distrib, e1, e2]

theorem W_lin_aux (r : Fin 15 → MvPolynomial (Fin 15) ℚ) (hrI : ∀ e, r e ∈ IM)
    (hrH : ∀ e, (r e).IsHomogeneous 2) (hsum : ∑ e, X e * r e = 0) (c : MvPolynomial (Fin 15) ℚ) :
    ∑ e, psiL e (c * r e) = 0 := by
  induction c using MvPolynomial.induction_on' with
  | monomial u a =>
    by_cases hu : u.degree = 1
    · have : u ∈ Set.range (fun f : Fin 15 => Finsupp.single f 1) := by
        rw [Finsupp.range_single_one]; exact hu
      obtain ⟨f, rfl⟩ := this
      have hm : monomial (Finsupp.single f 1) a = a • (X f : MvPolynomial (Fin 15) ℚ) := by
        rw [X, smul_monomial, smul_eq_mul, mul_one]
      have h1 : ∀ e, psiL e (monomial (Finsupp.single f 1) a * r e) = a * psiL f (X e * r e) := by
        intro e
        rw [hm, smul_mul_assoc, map_smul, psi_cocycle (hrI e) (hrH e) e f, smul_eq_mul]
      rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.mul_sum, ← map_sum, hsum, map_zero,
        mul_zero]
    · exact Finset.sum_eq_zero fun e _ =>
        psi_hom ((isHomogeneous_monomial a rfl).mul (hrH e)) (by omega) e
  | add p1 p2 h1 h2 =>
    simp only [add_mul, map_add, Finset.sum_add_distrib, h1, h2, add_zero]

theorem W_lin (q : Fin m → MvPolynomial (Fin 15) ℚ) (hq : ∀ i, q i ∈ IM ∧ (q i).IsHomogeneous 2)
    {b : Fin m → MvPolynomial (Fin 15) ℚ} (hb0 : ∑ i, b i * q i = 0)
    (hb1 : ∀ i, (b i).IsHomogeneous 1) (c : MvPolynomial (Fin 15) ℚ) : W q (c • b) = 0 := by
  rw [W_smul, hb0]
  simp only [mul_zero, map_zero, Finset.sum_const_zero, zero_add]
  have hrI : ∀ e : Fin 15, ∑ i, pderiv e (b i) * q i ∈ IM :=
    fun e => IM.sum_mem fun i _ => IM.mul_mem_left _ (hq i).1
  have hrH : ∀ e : Fin 15, (∑ i, pderiv e (b i) * q i).IsHomogeneous 2 := fun e =>
    IsHomogeneous.sum _ _ _ fun i _ => by simpa using ((hb1 i).pderiv (i := e)).mul (hq i).2
  have hsum : ∑ e : Fin 15, X e * ∑ i, pderiv e (b i) * q i = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [← hb0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hb1 i).sum_X_mul_pderiv, one_smul]
  exact W_lin_aux (fun e => ∑ i, pderiv e (b i) * q i) hrI hrH hsum c

theorem W_span (q : Fin m → MvPolynomial (Fin 15) ℚ) (hq : ∀ i, q i ∈ IM ∧ (q i).IsHomogeneous 2)
    {a : Fin m → MvPolynomial (Fin 15) ℚ}
    (ha : a ∈ Submodule.span (MvPolynomial (Fin 15) ℚ)
      {b : Fin m → MvPolynomial (Fin 15) ℚ | ∑ i, b i * q i = 0 ∧ ∀ i, (b i).IsHomogeneous 1}) :
    W q a = 0 := by
  have key : ∀ c : MvPolynomial (Fin 15) ℚ, W q (c • a) = 0 := by
    induction ha using Submodule.span_induction with
    | mem x hx => exact W_lin q hq hx.1 hx.2
    | zero => intro c; rw [smul_zero, W_zero]
    | add x y _ _ hx hy => intro c; rw [smul_add, W_add, hx c, hy c, add_zero]
    | smul d x _ hx => intro c; rw [smul_smul, hx]
  simpa using key 1

/-- `x_e x_l · v(τ)`, con `v(τ)_i = τ_i`. -/
noncomputable def vec (τ : Fin m → ℚ) : Fin m → MvPolynomial (Fin 15) ℚ := fun i => C (τ i)

noncomputable def term (e l : Fin 15) (τ : Fin m → ℚ) : Fin m → MvPolynomial (Fin 15) ℚ :=
  (X e : MvPolynomial (Fin 15) ℚ) • (X l : MvPolynomial (Fin 15) ℚ) • vec τ

theorem sum_C_mul (q : Fin m → MvPolynomial (Fin 15) ℚ) (τ : Fin m → ℚ) :
    ∑ i, C (τ i) * q i = ∑ i, τ i • q i := by
  simp only [C_mul']

theorem term_syz (q : Fin m → MvPolynomial (Fin 15) ℚ) (e l : Fin 15) (τ : Fin m → ℚ) :
    ∑ i, term e l τ i * q i = X e * X l * ∑ i, τ i • q i := by
  rw [← sum_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [term, vec, Pi.smul_apply, smul_eq_mul]
  ring

theorem term_W (q : Fin m → MvPolynomial (Fin 15) ℚ) (e l : Fin 15) (τ : Fin m → ℚ) :
    W q (term e l τ) = psiL e (X l * ∑ i, τ i • q i) + psiL l (X e * ∑ i, τ i • q i) := by
  rw [term, W_smul]
  have h1 : ∑ i, ((X l : MvPolynomial (Fin 15) ℚ) • vec τ) i * q i = X l * ∑ i, τ i • q i := by
    rw [← sum_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [vec, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ g : Fin 15, ∑ i, pderiv g (((X l : MvPolynomial (Fin 15) ℚ) • vec τ) i) * q i =
      if l = g then ∑ i, τ i • q i else 0 := by
    intro g
    simp only [vec, Pi.smul_apply, smul_eq_mul, pderiv_mul, pderiv_X, pderiv_C, mul_zero, add_zero,
      Pi.single_apply]
    split_ifs
    · simp [sum_C_mul]
    · simp
  have h3 : ∀ g : Fin 15, psiL g (pderiv g (X e) * (X l * ∑ i, τ i • q i)) =
      if e = g then psiL g (X l * ∑ i, τ i • q i) else 0 := by
    intro g
    rw [pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have h4 : ∀ g : Fin 15, psiL g (X e * if l = g then ∑ i, τ i • q i else 0) =
      if l = g then psiL g (X e * ∑ i, τ i • q i) else 0 := by
    intro g
    split_ifs <;> simp
  rw [h1]
  simp only [h2, h3, h4, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem psi_b (e l a b c d : Fin 15) :
    psiL e (X l * (X a * X b - X c * X d)) = ((Tt e l a b - Tt e l c d : ℤ) : ℚ) := by
  rw [mul_sub, ← mul_assoc, ← mul_assoc, map_sub, psi_X3, psi_X3]
  push_cast; ring

theorem psi_s (e l a : Fin 15) : psiL e (X l * (X a * X a)) = ((Tt e l a a : ℤ) : ℚ) := by
  rw [← mul_assoc, psi_X3]

theorem psi_ns (e l a : Fin 15) : psiL e (X l * -(X a * X a)) = ((-Tt e l a a : ℤ) : ℚ) := by
  rw [mul_neg, map_neg, ← mul_assoc, psi_X3]
  push_cast; ring

theorem notLP : ¬ EsLinealmentePresentada ℚ M := by
  rintro ⟨_, m, q, hq, _, hspan, hsyz⟩
  have hq' : ∀ i, q i ∈ IM ∧ (q i).IsHomogeneous 2 :=
    fun i => ⟨mem_idealGMA.1 (hq i).1, (hq i).2⟩
  have hV : ∀ r : MvPolynomial (Fin 15) ℚ, r ∈ IM → r.IsHomogeneous 2 →
      ∃ τ : Fin m → ℚ, ∑ i, τ i • q i = r := fun r h1 h2 =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hspan r (mem_idealGMA.2 h1) h2)
  have hB : ∀ a b c d : Fin 15, a ≠ b → c ≠ d → lineIdx a b = lineIdx c d →
      ∃ τ : Fin m → ℚ, ∑ i, τ i • q i = X a * X b - X c * X d := fun a b c d hab hcd h =>
    hV _ (binom_IM hab hcd h) ((isHom_XX a b).sub (isHom_XX c d))
  obtain ⟨τ1, h1⟩ := hB 1 7 8 7 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ2, h2⟩ := hV (X 8 * X 8) (sq_IM 8) (isHom_XX _ _)
  obtain ⟨τ3, h3⟩ := hV (-(X 1 * X 1)) (IM.neg_mem (sq_IM 1)) (isHom_XX _ _).neg
  obtain ⟨τ4, h4⟩ := hB 0 2 8 2 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ5, h5⟩ := hB 1 8 7 8 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ6, h6⟩ := hB 2 7 12 7 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ7, h7⟩ := hB 12 8 5 8 (by decide) (by decide) (by decide +kernel)
  let A : Fin m → MvPolynomial (Fin 15) ℚ := term 5 8 τ1 + term 5 7 τ2 + term 0 2 τ3 +
    term 1 1 τ4 + term 1 2 τ5 + term 1 8 τ6 + term 1 7 τ7
  have hsyzA : ∑ i, A i * q i = 0 := by
    simp only [A, Pi.add_apply, add_mul, Finset.sum_add_distrib, term_syz, h1, h2, h3, h4, h5,
      h6, h7]
    ring
  have hW0 : W q A = 0 := W_span q hq' (hsyz A hsyzA)
  have hW8 : W q A = ((8 : ℤ) : ℚ) := by
    simp only [A, W_add, term_W, h1, h2, h3, h4, h5, h6, h7, psi_b, psi_s, psi_ns]
    rw [← val8]
    push_cast
    ring
  rw [hW0] at hW8
  norm_num at hW8

end NoLP

/-! ## Las hipótesis restantes -/

theorem simple (e f : Fin 15) : M.Indep {e, f} :=
  M_indep.2 (ind_of_ncard_le_two ((Set.ncard_insert_le _ _).trans (by simp)))

theorem sylv : EsSylvester M := by
  intro e f hef
  have h3 : ({e, f, tp e f} : Set (Fin 15)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨e, f, tp e f, hef, (tp_ne_left e f hef).symm,
      (tp_ne_right e f hef).symm, rfl⟩
  refine ⟨{e, f, tp e f}, ?_, h3, by simp, by simp⟩
  rw [Matroid.isCircuit_iff_forall_ssubset]
  refine ⟨?_, ?_⟩
  · rw [Matroid.dep_iff, M_indep, M_E]
    exact ⟨fun h => h.2 e (by simp) f (by simp) hef (by simp), Set.subset_univ _⟩
  · intro I hI
    rw [M_indep]
    apply ind_of_ncard_le_two
    have := Set.ncard_lt_ncard hI
    omega

end STS15

theorem refutacion : ¬ Conjetura := by
  intro h
  have h1 := h (Fin 15) STS15.M STS15.M_E STS15.simple (by simp) ℚ STS15.quad
  exact STS15.notLP (h1.2 STS15.sylv)

end Conjeturas.Arxiv26090382701
