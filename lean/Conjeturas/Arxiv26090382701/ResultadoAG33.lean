import Conjeturas.Arxiv26090382701.Enunciado

/-!
# Refutación de `conj:Sylv_iff_lin_pres` con `AG(3,3)`

Contraejemplo: el matroide `M = AG(3,3)` de rango 4 sobre `Fin 27`, los 27 puntos del espacio afín
`𝔽₃³` (el punto `(x₀,x₁,x₂)` se codifica como `x₀ + 3 x₁ + 9 x₂`). Independientes: a lo sumo 4
puntos, sin ternas colineales (`{a, b, -(a+b)}`) ni cuaternas coplanarias. Es simple y de Sylvester
(toda recta tiene 3 puntos) y `GMA(M)` es cuadrática, pero `β_{2,4}(S/I_M) ≠ 0` sobre `ℚ`: no está
linealmente presentada.

* Cuadraticidad: forma normal monomial de cada flat. Las ternas no colineales de un plano se
  conectan con la terna raíz del plano mediante un árbol BFS de movimientos escrito en coordenadas
  afines locales (`trLTab`, válido simultáneamente para los 39 planos), y los pares
  (plano, punto exterior) con la raíz `x₁ · x₀ x₃ x₉` mediante otro árbol (`qTab`).
* No presentación lineal: un cociclo entero `φ` de `Λ²V ⊗ GMA(M)₂` (complejo de Koszul en grado
  interno 4), invariante por traslaciones, con valores en `{-1,0,1}` (tabla `TRow`), y la sicigia
  cuadrática asociada al ciclo "prisma" `Σ_j (e_{a_j} - e_{a_{j+1}}) ∧ e_{b_j} ⊗ y_L` sobre las tres
  rectas paralelas no coplanarias `{0,1,2}`, `{3,4,5}`, `{9,10,11}`. El funcional `W` construido
  con `φ` se anula sobre el `S`-submódulo generado por las sicigias lineales y vale `24` en esa
  sicigia.

Todas las comprobaciones finitas se hacen con `decide +kernel` sobre funciones booleanas en `ℕ`; la
condición de cociclo se reduce, por invariancia por traslaciones, a `27³` casos.
-/

namespace Conjeturas.Arxiv26090382701

open MvPolynomial

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace AG33

/-! ## Comprobaciones finitas evaluadas por el kernel -/

/-- `allB n f = true` si y sólo si `f k = true` para todo `k < n`. -/
def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allB n f

theorem allB_spec : ∀ {n : ℕ} {f : ℕ → Bool}, allB n f = true → ∀ k < n, f k = true
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, f, h, k, hk => by
    simp only [allB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact allB_spec h.2 k hk
    · exact h.1

/-- `anyB n f = true` si y sólo si `f k = true` para algún `k < n`. -/
def anyB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f n || anyB n f

theorem anyB_spec : ∀ {n : ℕ} {f : ℕ → Bool}, anyB n f = true → ∃ k < n, f k = true
  | 0, _, h => by simp [anyB] at h
  | n + 1, f, h => by
    simp only [anyB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, h⟩
    · obtain ⟨k, hk, h'⟩ := anyB_spec h
      exact ⟨k, Nat.lt_succ_of_lt hk, h'⟩

theorem chk2 {n m : ℕ} {f : ℕ → ℕ → Bool} (h : allB n (fun a => allB m (f a)) = true)
    {a b : ℕ} (ha : a < n) (hb : b < m) : f a b = true :=
  allB_spec (allB_spec h a ha) b hb

theorem chk3 {n m l : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (h : allB n (fun a => allB m (fun b => allB l (f a b))) = true)
    {a b c : ℕ} (ha : a < n) (hb : b < m) (hc : c < l) : f a b c = true :=
  allB_spec (allB_spec (allB_spec h a ha) b hb) c hc

theorem chk4 {n m l r : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Bool}
    (h : allB n (fun a => allB m (fun b => allB l (fun c => allB r (f a b c)))) = true)
    {a b c d : ℕ} (ha : a < n) (hb : b < m) (hc : c < l) (hd : d < r) : f a b c d = true :=
  allB_spec (allB_spec (allB_spec (allB_spec h a ha) b hb) c hc) d hd

/-! ## Puntos de `AG(3,3)`: `p = x₀ + 3 x₁ + 9 x₂ ∈ {0,…,26}` codifica `(x₀,x₁,x₂) ∈ 𝔽₃³` -/

def mk3 (x y z : ℕ) : ℕ := x % 3 + 3 * (y % 3) + 9 * (z % 3)

theorem mk3_lt (x y z : ℕ) : mk3 x y z < 27 := by unfold mk3; omega

def vaddN (p q : ℕ) : ℕ := mk3 (p % 3 + q % 3) (p / 3 % 3 + q / 3 % 3) (p / 9 % 3 + q / 9 % 3)
def vnegN (p : ℕ) : ℕ := mk3 (2 * (p % 3)) (2 * (p / 3 % 3)) (2 * (p / 9 % 3))
def vsubN (p q : ℕ) : ℕ := vaddN p (vnegN q)
/-- Tercer punto de la recta por `a` y `b`: `-(a+b)`. -/
def tpN (a b : ℕ) : ℕ := vnegN (vaddN a b)

theorem vaddN_lt (p q : ℕ) : vaddN p q < 27 := mk3_lt _ _ _
theorem vsubN_lt (p q : ℕ) : vsubN p q < 27 := mk3_lt _ _ _
theorem tpN_lt (a b : ℕ) : tpN a b < 27 := mk3_lt _ _ _

def tp (a b : Fin 27) : Fin 27 := ⟨tpN a b, tpN_lt _ _⟩

/-! ### Planos: normales normalizadas y nivel -/

def dirTab : List ℕ := [1, 3, 4, 7, 9, 10, 12, 13, 16, 19, 21, 22, 25]
def dIdxTab : List ℕ :=
  [0, 0, 0, 1, 2, 3, 1, 3, 2, 4, 5, 9, 6, 7, 12, 10, 8, 11, 4, 9, 5, 10, 11, 8, 6, 12, 7]

def dotN (f x : ℕ) : ℕ :=
  (f % 3 * (x % 3) + f / 3 % 3 * (x / 3 % 3) + f / 9 % 3 * (x / 9 % 3)) % 3

def crossN (u v : ℕ) : ℕ :=
  mk3 (u / 3 % 3 * (v / 9 % 3) + 2 * (u / 9 % 3) * (v / 3 % 3))
      (u / 9 % 3 * (v % 3) + 2 * (u % 3) * (v / 9 % 3))
      (u % 3 * (v / 3 % 3) + 2 * (u / 3 % 3) * (v % 3))

/-- Índice `3 n + c` del plano por `a, b, c` (no colineales): normal `dirTab[n]`, nivel `c`. -/
def planeN (a b c : ℕ) : ℕ :=
  3 * dIdxTab.getD (crossN (vsubN b a) (vsubN c a)) 0 +
    dotN (dirTab.getD (dIdxTab.getD (crossN (vsubN b a) (vsubN c a)) 0) 0) a

def onPlaneN (P x : ℕ) : Bool := dotN (dirTab.getD (P / 3) 0) x == P % 3

def planeIdx (a b c : Fin 27) : Fin 39 := ⟨planeN a b c % 39, Nat.mod_lt _ (by decide)⟩

def onPlane (P : Fin 39) (x : Fin 27) : Prop := onPlaneN P x = true

instance (P : Fin 39) (x : Fin 27) : Decidable (onPlane P x) :=
  inferInstanceAs (Decidable (onPlaneN P x = true))

/-- Puntos de cada plano en coordenadas afines locales `i = s + 3 t ↦ o + s u + t v`. -/
def ptTab : List (List ℕ) :=
 [[0, 3, 6, 9, 12, 15, 18, 21, 24],
  [1, 4, 7, 10, 13, 16, 19, 22, 25],
  [2, 5, 8, 11, 14, 17, 20, 23, 26],
  [0, 1, 2, 9, 10, 11, 18, 19, 20],
  [3, 4, 5, 12, 13, 14, 21, 22, 23],
  [6, 7, 8, 15, 16, 17, 24, 25, 26],
  [0, 5, 7, 9, 14, 16, 18, 23, 25],
  [1, 3, 8, 10, 12, 17, 19, 21, 26],
  [2, 4, 6, 11, 13, 15, 20, 22, 24],
  [0, 4, 8, 9, 13, 17, 18, 22, 26],
  [1, 5, 6, 10, 14, 15, 19, 23, 24],
  [2, 3, 7, 11, 12, 16, 20, 21, 25],
  [0, 1, 2, 3, 4, 5, 6, 7, 8],
  [9, 10, 11, 12, 13, 14, 15, 16, 17],
  [18, 19, 20, 21, 22, 23, 24, 25, 26],
  [0, 3, 6, 11, 14, 17, 19, 22, 25],
  [1, 4, 7, 9, 12, 15, 20, 23, 26],
  [2, 5, 8, 10, 13, 16, 18, 21, 24],
  [0, 1, 2, 15, 16, 17, 21, 22, 23],
  [3, 4, 5, 9, 10, 11, 24, 25, 26],
  [6, 7, 8, 12, 13, 14, 18, 19, 20],
  [0, 5, 7, 11, 13, 15, 19, 21, 26],
  [1, 3, 8, 9, 14, 16, 20, 22, 24],
  [2, 4, 6, 10, 12, 17, 18, 23, 25],
  [0, 4, 8, 11, 12, 16, 19, 23, 24],
  [1, 5, 6, 9, 13, 17, 20, 21, 25],
  [2, 3, 7, 10, 14, 15, 18, 22, 26],
  [0, 3, 6, 10, 13, 16, 20, 23, 26],
  [1, 4, 7, 11, 14, 17, 18, 21, 24],
  [2, 5, 8, 9, 12, 15, 19, 22, 25],
  [0, 1, 2, 12, 13, 14, 24, 25, 26],
  [3, 4, 5, 15, 16, 17, 18, 19, 20],
  [6, 7, 8, 9, 10, 11, 21, 22, 23],
  [0, 5, 7, 10, 12, 17, 20, 22, 24],
  [1, 3, 8, 11, 13, 15, 18, 23, 25],
  [2, 4, 6, 9, 14, 16, 19, 21, 26],
  [0, 4, 8, 10, 14, 15, 20, 21, 25],
  [1, 5, 6, 11, 12, 16, 18, 22, 26],
  [2, 3, 7, 9, 13, 17, 19, 23, 24]]

def ptN (P i : ℕ) : ℕ := (ptTab.getD P []).getD i 0 % 27

def pt (P : Fin 39) (i : ℕ) : Fin 27 := ⟨ptN P i, Nat.mod_lt _ (by decide)⟩

/-- Tercer punto en coordenadas locales. -/
def tpLN (i j : ℕ) : ℕ := (2 * (i % 3 + j % 3)) % 3 + 3 * ((2 * (i / 3 % 3 + j / 3 % 3)) % 3)

theorem tpLN_lt (i j : ℕ) : tpLN i j < 9 := by unfold tpLN; omega

def noncolLN (i j k : ℕ) : Bool := i != j && i != k && j != k && k != tpLN i j

def noncolN (a b c : ℕ) : Bool := a != b && a != c && b != c && c != tpN a b

/-! ### Rectas -/

/-- Índice de la recta por `a` y `b` (rectas ordenadas lexicográficamente). -/
def lnTab : List (List ℕ) :=
 [[0, 0, 0, 1, 2, 3, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 4, 6, 5, 10, 12, 11, 7, 9, 8],
  [0, 0, 0, 13, 14, 15, 15, 14, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 18, 17, 16, 24, 23, 22, 21,
   20, 19],
  [0, 0, 0, 25, 26, 27, 26, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 29, 28, 30, 35, 34, 36, 32,
   31, 33],
  [1, 13, 25, 0, 37, 37, 1, 25, 13, 38, 39, 40, 41, 42, 43, 44, 45, 46, 44, 46, 45, 41, 43, 42, 38,
   40, 39],
  [2, 14, 26, 37, 0, 37, 26, 14, 2, 47, 48, 49, 50, 51, 52, 53, 54, 55, 55, 54, 53, 52, 51, 50, 49,
   48, 47],
  [3, 15, 27, 37, 37, 0, 15, 3, 27, 56, 57, 58, 59, 60, 61, 62, 63, 64, 63, 62, 64, 60, 59, 61, 57,
   56, 58],
  [1, 15, 26, 1, 26, 15, 0, 65, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 69, 71, 70, 66, 68, 67, 72,
   74, 73],
  [3, 14, 25, 25, 14, 3, 65, 0, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 80, 79, 78, 77, 76, 75, 83,
   82, 81],
  [2, 13, 27, 13, 2, 27, 65, 65, 0, 84, 85, 86, 87, 88, 89, 90, 91, 92, 88, 87, 89, 85, 84, 86, 91,
   90, 92],
  [4, 16, 28, 38, 47, 56, 66, 75, 84, 0, 93, 93, 94, 95, 96, 94, 96, 95, 4, 28, 16, 66, 84, 75, 38,
   56, 47],
  [5, 17, 29, 39, 48, 57, 67, 76, 85, 93, 0, 93, 97, 98, 99, 99, 98, 97, 29, 17, 5, 85, 76, 67, 57,
   48, 39],
  [6, 18, 30, 40, 49, 58, 68, 77, 86, 93, 93, 0, 100, 101, 102, 101, 100, 102, 18, 6, 30, 77, 68,
   86, 49, 40, 58],
  [7, 19, 31, 41, 50, 59, 69, 78, 87, 94, 97, 100, 0, 103, 103, 94, 100, 97, 69, 87, 78, 41, 59, 50,
   7, 31, 19],
  [8, 20, 32, 42, 51, 60, 70, 79, 88, 95, 98, 101, 103, 0, 103, 101, 98, 95, 88, 79, 70, 60, 51, 42,
   32, 20, 8],
  [9, 21, 33, 43, 52, 61, 71, 80, 89, 96, 99, 102, 103, 103, 0, 99, 96, 102, 80, 71, 89, 52, 43, 61,
   21, 9, 33],
  [10, 22, 34, 44, 53, 62, 72, 81, 90, 94, 99, 101, 94, 101, 99, 0, 104, 104, 44, 62, 53, 10, 34,
   22, 72, 90, 81],
  [11, 23, 35, 45, 54, 63, 73, 82, 91, 96, 98, 100, 100, 98, 96, 104, 0, 104, 63, 54, 45, 35, 23,
   11, 91, 82, 73],
  [12, 24, 36, 46, 55, 64, 74, 83, 92, 95, 97, 102, 97, 95, 102, 104, 104, 0, 55, 46, 64, 24, 12,
   36, 83, 74, 92],
  [4, 18, 29, 44, 55, 63, 69, 80, 88, 4, 29, 18, 69, 88, 80, 44, 63, 55, 0, 105, 105, 106, 107, 108,
   106, 108, 107],
  [6, 17, 28, 46, 54, 62, 71, 79, 87, 28, 17, 6, 87, 79, 71, 62, 54, 46, 105, 0, 105, 109, 110, 111,
   111, 110, 109],
  [5, 16, 30, 45, 53, 64, 70, 78, 89, 16, 5, 30, 78, 70, 89, 53, 45, 64, 105, 105, 0, 112, 113, 114,
   113, 112, 114],
  [10, 24, 35, 41, 52, 60, 66, 77, 85, 66, 85, 77, 41, 60, 52, 10, 35, 24, 106, 109, 112, 0, 115,
   115, 106, 112, 109],
  [12, 23, 34, 43, 51, 59, 68, 76, 84, 84, 76, 68, 59, 51, 43, 34, 23, 12, 107, 110, 113, 115, 0,
   115, 113, 110, 107],
  [11, 22, 36, 42, 50, 61, 67, 75, 86, 75, 67, 86, 50, 42, 61, 22, 11, 36, 108, 111, 114, 115, 115,
   0, 111, 108, 114],
  [7, 21, 32, 38, 49, 57, 72, 83, 91, 38, 57, 49, 7, 32, 21, 72, 91, 83, 106, 111, 113, 106, 113,
   111, 0, 116, 116],
  [9, 20, 31, 40, 48, 56, 74, 82, 90, 56, 48, 40, 31, 20, 9, 90, 82, 74, 108, 110, 112, 112, 110,
   108, 116, 0, 116],
  [8, 19, 33, 39, 47, 58, 73, 81, 92, 47, 39, 58, 19, 8, 33, 81, 73, 92, 107, 109, 114, 109, 107,
   114, 116, 116, 0]]

def lpTab : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5,
   5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9,
   9, 10, 10, 10, 11, 11, 11, 12, 15, 18, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 24]

def lqTab : List ℕ :=
  [1, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 3, 4,
   5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17, 9, 10, 11, 12, 13,
   14, 15, 16, 17, 9, 10, 11, 12, 13, 14, 15, 16, 17, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 9, 10,
   11, 12, 13, 14, 15, 16, 17, 9, 10, 11, 12, 13, 14, 15, 16, 17, 10, 12, 13, 14, 12, 13, 14, 12,
   13, 14, 13, 16, 19, 21, 22, 23, 21, 22, 23, 21, 22, 23, 22, 25]

def lnN (a b : ℕ) : ℕ := (lnTab.getD a []).getD b 0 % 117
def lpN (L : ℕ) : ℕ := lpTab.getD L 0 % 27
def lqN (L : ℕ) : ℕ := lqTab.getD L 0 % 27
def memLN (L x : ℕ) : Bool := x == lpN L || x == lqN L || x == tpN (lpN L) (lqN L)

def lineIdx (a b : Fin 27) : Fin 117 := ⟨lnN a b, Nat.mod_lt _ (by decide)⟩
def lp (L : Fin 117) : Fin 27 := ⟨lpN L, Nat.mod_lt _ (by decide)⟩
def lq (L : Fin 117) : Fin 27 := ⟨lqN L, Nat.mod_lt _ (by decide)⟩
def lr (L : Fin 117) : Fin 27 := tp (lp L) (lq L)

/-! ### Árbol de movimientos entre ternas no colineales de un plano (coordenadas locales)

`trLTab[i][j][k] = 6 * d + m`: `d` es la profundidad de `(i,j,k)` en un árbol BFS con raíz `(0,1,3)`
y `m` el movimiento (sustituir una coordenada `x` por el tercer punto de la recta por `x` y otra
coordenada) que la acerca a la raíz. -/

def trLTab : List (List (List ℕ)) :=
 [[[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 16, 17, 10, 18, 11], [0, 0, 0, 8, 23, 22, 16, 17, 14],
   [0, 21, 27, 0, 22, 28, 0, 21, 15], [0, 20, 29, 14, 0, 23, 21, 27, 0],
   [0, 23, 26, 19, 29, 0, 15, 0, 21], [0, 26, 32, 0, 27, 21, 0, 26, 20],
   [0, 28, 23, 15, 21, 0, 22, 0, 29], [0, 17, 22, 9, 0, 27, 16, 23, 0]],
  [[0, 0, 0, 18, 35, 34, 29, 24, 28], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 12, 28, 29, 18, 23, 22],
   [39, 0, 33, 0, 33, 39, 33, 27, 0], [41, 0, 30, 24, 0, 35, 27, 0, 34],
   [24, 0, 35, 18, 29, 0, 0, 33, 28], [35, 0, 39, 27, 30, 0, 0, 41, 34],
   [33, 0, 29, 21, 0, 36, 35, 0, 28], [31, 0, 25, 0, 37, 31, 24, 30, 0]],
  [[0, 0, 0, 14, 28, 29, 23, 22, 20], [0, 0, 0, 6, 23, 22, 12, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [33, 27, 0, 0, 34, 28, 27, 0, 21], [32, 29, 0, 25, 0, 35, 0, 21, 27],
   [35, 26, 0, 20, 29, 0, 21, 27, 0], [29, 34, 0, 21, 0, 27, 0, 28, 35],
   [38, 32, 0, 0, 27, 33, 32, 0, 26], [28, 23, 0, 15, 33, 0, 29, 22, 0]],
  [[0, 41, 33, 0, 41, 35, 0, 25, 31], [19, 0, 25, 0, 29, 23, 13, 19, 0],
   [27, 35, 0, 0, 29, 35, 19, 0, 25], [0, 0, 0, 0, 0, 0, 0, 0, 0], [31, 35, 31, 0, 0, 0, 27, 27, 37],
   [25, 29, 37, 0, 0, 0, 21, 33, 31], [0, 30, 39, 0, 31, 27, 0, 31, 24],
   [33, 36, 0, 0, 33, 37, 25, 0, 30], [25, 0, 31, 0, 31, 25, 19, 25, 0]],
  [[0, 26, 33, 20, 0, 28, 25, 31, 0], [22, 0, 24, 18, 0, 28, 19, 0, 13],
   [24, 35, 0, 18, 0, 28, 0, 25, 19], [28, 27, 39, 0, 0, 0, 33, 33, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [30, 32, 31, 0, 0, 0, 27, 39, 26], [35, 41, 0, 24, 0, 33, 0, 30, 27],
   [28, 0, 35, 26, 0, 34, 27, 0, 20], [0, 23, 29, 12, 0, 22, 18, 28, 0]],
  [[0, 41, 30, 24, 34, 0, 31, 0, 25], [18, 0, 28, 12, 22, 0, 0, 25, 19],
   [27, 32, 0, 26, 34, 0, 25, 19, 0], [33, 33, 34, 0, 0, 0, 39, 27, 27],
   [37, 38, 36, 0, 0, 0, 33, 33, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0], [29, 0, 34, 20, 28, 0, 0, 33, 26],
   [0, 35, 29, 18, 27, 0, 24, 0, 33], [35, 29, 0, 18, 28, 0, 34, 24, 0]],
  [[0, 32, 27, 0, 31, 37, 0, 30, 26], [16, 0, 23, 7, 25, 0, 0, 22, 17],
   [21, 29, 0, 13, 0, 32, 0, 23, 27], [0, 27, 34, 0, 27, 33, 0, 28, 21],
   [28, 35, 0, 21, 0, 29, 0, 24, 31], [22, 0, 28, 14, 23, 0, 0, 29, 20], [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [27, 26, 29, 20, 33, 35, 0, 0, 0], [22, 23, 30, 15, 29, 28, 0, 0, 0]],
  [[0, 35, 27, 19, 38, 0, 29, 0, 33], [29, 0, 22, 13, 0, 19, 28, 0, 23],
   [33, 38, 0, 0, 31, 25, 24, 0, 32], [40, 33, 0, 0, 39, 33, 34, 0, 27],
   [34, 0, 28, 20, 0, 29, 35, 0, 26], [0, 29, 34, 27, 35, 0, 18, 0, 25],
   [35, 32, 33, 26, 41, 27, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [24, 29, 28, 21, 34, 35, 0, 0, 0]],
  [[0, 34, 36, 25, 0, 31, 35, 40, 0], [24, 0, 30, 0, 19, 25, 18, 24, 0],
   [30, 28, 0, 19, 25, 0, 34, 29, 0], [32, 0, 38, 0, 25, 31, 26, 32, 0],
   [0, 28, 35, 18, 0, 29, 24, 30, 0], [41, 34, 0, 24, 35, 0, 24, 30, 0],
   [41, 40, 36, 30, 33, 33, 0, 0, 0], [30, 34, 35, 24, 27, 39, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]]]

def trLN (i j k : ℕ) : ℕ := ((trLTab.getD i []).getD j []).getD k 0

/-- Los seis movimientos: se sustituye una coordenada `x` por `tpL x y`, con `y` otra coordenada. -/
def stepL (i j k m : ℕ) : ℕ × ℕ × ℕ :=
  match m with
  | 0 => (tpLN i j, j, k)
  | 1 => (tpLN i k, j, k)
  | 2 => (i, tpLN j i, k)
  | 3 => (i, tpLN j k, k)
  | 4 => (i, j, tpLN k i)
  | _ => (i, j, tpLN k j)

/-! ### Árbol sobre los pares (plano `P`, punto `e ∉ P`)

`qTab[P][e] = 3 * d + m`: con `r₁, r₂, r₃` los puntos locales `0, 1, 3` de `P`, el movimiento `m`
saca `r_{m+1}` y sustituye `P` por el plano por `e` y los otros dos. Raíz: `(P, e) = (0, 1)`. -/

def qTab : List (List ℕ) :=
 [[0, 0, 7, 0, 8, 8, 0, 8, 6, 0, 7, 7, 0, 9, 6, 0, 6, 9, 0, 7, 6, 0, 6, 9, 0, 9, 9],
  [10, 0, 10, 9, 0, 9, 11, 0, 11, 9, 0, 9, 12, 0, 12, 12, 0, 12, 10, 0, 10, 12, 0, 12, 9, 0, 9],
  [10, 10, 0, 9, 9, 0, 11, 11, 0, 9, 9, 0, 12, 12, 0, 12, 12, 0, 10, 10, 0, 12, 12, 0, 9, 9, 0],
  [0, 0, 0, 4, 8, 8, 4, 8, 6, 0, 0, 0, 4, 8, 6, 4, 6, 8, 0, 0, 0, 4, 6, 8, 4, 8, 8],
  [8, 8, 8, 0, 0, 0, 8, 8, 8, 9, 12, 12, 0, 0, 0, 9, 12, 12, 10, 12, 9, 0, 0, 0, 10, 12, 9],
  [8, 8, 8, 8, 8, 8, 0, 0, 0, 9, 12, 12, 9, 12, 12, 0, 0, 0, 10, 12, 9, 10, 12, 9, 0, 0, 0],
  [0, 8, 8, 8, 8, 0, 8, 0, 8, 0, 9, 9, 9, 9, 0, 9, 0, 9, 0, 9, 9, 9, 9, 0, 9, 0, 9],
  [7, 0, 7, 0, 9, 9, 9, 9, 0, 7, 0, 7, 0, 9, 9, 9, 9, 0, 7, 0, 7, 0, 9, 9, 9, 9, 0],
  [10, 10, 0, 9, 0, 9, 0, 11, 11, 9, 9, 0, 12, 0, 12, 0, 12, 12, 10, 10, 0, 12, 0, 12, 0, 9, 9],
  [0, 8, 8, 8, 0, 8, 8, 8, 0, 0, 9, 9, 9, 0, 9, 9, 9, 0, 0, 9, 9, 9, 0, 9, 9, 9, 0],
  [10, 0, 10, 9, 9, 0, 0, 11, 11, 9, 0, 9, 12, 12, 0, 0, 12, 12, 10, 0, 10, 12, 12, 0, 0, 9, 9],
  [7, 7, 0, 0, 9, 9, 9, 0, 9, 7, 7, 0, 0, 9, 9, 9, 0, 9, 7, 7, 0, 0, 9, 9, 9, 0, 9],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 8, 4, 8, 6, 4, 6, 8, 4, 8, 6, 4, 6, 8, 4, 8, 8],
  [8, 8, 8, 9, 12, 12, 10, 12, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 9, 12, 12, 10, 12, 9],
  [8, 8, 8, 9, 12, 12, 10, 12, 9, 8, 8, 8, 9, 12, 12, 10, 12, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 7, 7, 0, 9, 9, 0, 9, 9, 7, 7, 0, 9, 9, 0, 9, 9, 0, 7, 0, 7, 9, 0, 9, 9, 0, 9],
  [8, 0, 8, 8, 0, 8, 8, 0, 8, 0, 9, 9, 0, 9, 9, 0, 9, 9, 9, 9, 0, 9, 9, 0, 9, 9, 0],
  [10, 10, 0, 9, 9, 0, 11, 11, 0, 9, 0, 9, 12, 0, 12, 12, 0, 12, 0, 10, 10, 0, 12, 12, 0, 9, 9],
  [0, 0, 0, 4, 8, 8, 4, 8, 8, 4, 8, 8, 4, 8, 8, 0, 0, 0, 4, 8, 8, 0, 0, 0, 4, 8, 8],
  [8, 8, 8, 0, 0, 0, 8, 8, 8, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0],
  [8, 8, 8, 8, 8, 8, 0, 0, 0, 9, 12, 12, 0, 0, 0, 9, 12, 12, 0, 0, 0, 10, 12, 9, 10, 12, 9],
  [0, 10, 10, 9, 9, 0, 11, 0, 11, 9, 9, 0, 12, 0, 12, 0, 12, 12, 10, 0, 10, 0, 12, 12, 9, 9, 0],
  [3, 0, 7, 0, 8, 8, 3, 8, 0, 0, 7, 7, 3, 9, 0, 3, 0, 9, 3, 7, 0, 3, 0, 9, 0, 9, 9],
  [10, 10, 0, 9, 0, 9, 0, 11, 11, 9, 0, 9, 0, 12, 12, 12, 12, 0, 0, 10, 10, 12, 12, 0, 9, 0, 9],
  [0, 10, 10, 9, 0, 9, 11, 11, 0, 9, 9, 0, 0, 12, 12, 12, 0, 12, 10, 0, 10, 12, 12, 0, 0, 9, 9],
  [8, 0, 8, 8, 8, 0, 0, 8, 8, 0, 9, 9, 9, 0, 9, 9, 9, 0, 9, 9, 0, 0, 9, 9, 9, 0, 9],
  [7, 7, 0, 0, 9, 9, 9, 0, 9, 7, 0, 7, 9, 9, 0, 0, 9, 9, 0, 7, 7, 9, 0, 9, 9, 9, 0],
  [0, 7, 7, 0, 9, 9, 0, 9, 9, 7, 0, 7, 9, 0, 9, 9, 0, 9, 7, 7, 0, 9, 9, 0, 9, 9, 0],
  [10, 0, 10, 9, 0, 9, 11, 0, 11, 9, 9, 0, 12, 12, 0, 12, 12, 0, 0, 10, 10, 0, 12, 12, 0, 9, 9],
  [8, 8, 0, 8, 8, 0, 8, 8, 0, 0, 9, 9, 0, 9, 9, 0, 9, 9, 9, 0, 9, 9, 0, 9, 9, 0, 9],
  [0, 0, 0, 4, 8, 8, 4, 8, 8, 4, 8, 8, 0, 0, 0, 4, 8, 8, 4, 8, 8, 4, 8, 8, 0, 0, 0],
  [8, 8, 8, 0, 0, 0, 8, 8, 8, 9, 12, 12, 9, 12, 12, 0, 0, 0, 0, 0, 0, 10, 12, 9, 10, 12, 9],
  [8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9, 9, 9],
  [0, 10, 10, 9, 9, 0, 11, 0, 11, 9, 0, 9, 0, 12, 12, 12, 12, 0, 10, 10, 0, 12, 0, 12, 0, 9, 9],
  [7, 0, 7, 0, 9, 9, 9, 9, 0, 7, 7, 0, 9, 0, 9, 0, 9, 9, 0, 7, 7, 9, 9, 0, 9, 0, 9],
  [8, 8, 0, 8, 0, 8, 0, 8, 8, 0, 9, 9, 9, 9, 0, 9, 0, 9, 9, 0, 9, 0, 9, 9, 9, 9, 0],
  [0, 10, 10, 9, 0, 9, 11, 11, 0, 9, 0, 9, 12, 12, 0, 0, 12, 12, 10, 10, 0, 0, 12, 12, 9, 0, 9],
  [10, 0, 10, 9, 9, 0, 0, 11, 11, 9, 9, 0, 0, 12, 12, 12, 0, 12, 0, 10, 10, 12, 0, 12, 9, 9, 0],
  [7, 7, 0, 0, 8, 8, 8, 0, 8, 0, 7, 7, 9, 0, 9, 9, 9, 0, 7, 0, 7, 9, 9, 0, 0, 9, 9]]

def qN (P e : ℕ) : ℕ := (qTab.getD P []).getD e 0

def qstepN (P e m : ℕ) : ℕ × ℕ :=
  match m with
  | 0 => (planeN e (ptN P 1) (ptN P 3) % 39, ptN P 0)
  | 1 => (planeN e (ptN P 0) (ptN P 3) % 39, ptN P 1)
  | _ => (planeN e (ptN P 0) (ptN P 1) % 39, ptN P 3)

/-! ### El cociclo

`TN u L ∈ {0,1,2}` es `1 + φ(e₀ ∧ e_u ⊗ y_L)`, con `φ` invariante por traslaciones; la fila `u`
está empaquetada en base `3`. -/

def TRow : List ℕ :=
 [33277968516933911303947774620548241476508807917367613081,
  33643910952603550762497598082581561466375465771767806445,
  35376689713664194476528556527173555874747000693860328853,
  62492247727586935160672384600108907296638733990336470633,
  62858190163256574619222208062142227286505391844736663997,
  33247160221492206335389693318442561012514628195172509069,
  4063689306280887447223164640987575656378881844398755529,
  35773440444775538903636462876009189135386274025414889909,
  6162410503047423395776744343532779151348702911973851461,
  33277973155322834011148886372467623526954223409586970181,
  33277592806695006024354020221278911986830886335412299661,
  35743003279159045126912490048118258531293245647342396013,
  33277973155330616146075402403967129412520445843839125207,
  33277592806718352429154458848122089682058245420199480827,
  35743003279234376192460453845139196546071423473875778425,
  33277973155305090743443441926774023634497126282249035945,
  33277592806641776221822621789849284662314131057461604793,
  35743003279147527567238569414122066549917382949143200777,
  35743003221865471659397669754655582636391509356415162967,
  33277968516215308970174477940631971907263561509100963895,
  33308405682552440408246046104031572360290503713711117593,
  35743003221890997061971778792038735998229769503781760347,
  33277968516226515244453651594723621832208286745097535291,
  33308405682631818183936161129670738600830985211571416453,
  35743003221883214926840374819961185719520587546249773459,
  33277968516148382610284672300505556172066262754803211243,
  33308405682530027859629847355553021054921134851063565141]

def TN (u L : ℕ) : ℕ := TRow.getD u 0 / 3 ^ L % 3

/-- `1 + φ(e_x ∧ e_y ⊗ π(x_p x_q))`. -/
def plN (x y p q : ℕ) : ℕ := if p = q then 1 else TN (vsubN y x) (lnN (vsubN p x) (vsubN q x))

/-! ### Comprobaciones -/

set_option maxRecDepth 10000

theorem chk_tp : allB 27 (fun a => allB 27 (fun b =>
    (a == b || (tpN a b != a && tpN a b != b)) && tpN a b == tpN b a &&
      tpN a (tpN a b) == b)) = true := by decide +kernel

theorem chk_line_mem : allB 27 (fun a => allB 27 (fun b => allB 27 (fun x =>
    a == b || (memLN (lnN a b) x == (x == a || x == b || x == tpN a b))))) = true := by
  decide +kernel

theorem chk_line_basic : allB 117 (fun L =>
    lpN L != lqN L && lnN (lpN L) (lqN L) == L &&
      anyB 27 (fun x => !memLN L x)) = true := by decide +kernel

theorem chk_line_inj : allB 117 (fun L => allB 117 (fun L' =>
    !(memLN L' (lpN L) && memLN L' (lqN L)) || L == L')) = true := by decide +kernel

theorem chk_ln2 : allB 27 (fun a => allB 27 (fun b =>
    lnN a b == lnN b a && (a == b || lnN (tpN a b) b == lnN a b))) = true := by decide +kernel

theorem chk_plane_mem : allB 27 (fun a => allB 27 (fun b => allB 27 (fun c =>
    !noncolN a b c || (onPlaneN (planeN a b c % 39) a && onPlaneN (planeN a b c % 39) b &&
      onPlaneN (planeN a b c % 39) c)))) = true := by decide +kernel

theorem chk_pt : allB 39 (fun P => allB 9 (fun i => allB 9 (fun j =>
    tpN (ptN P i) (ptN P j) == ptN P (tpLN i j) && (ptN P i != ptN P j || i == j) &&
      onPlaneN P (ptN P i)))) = true := by decide +kernel

theorem chk_loc : allB 39 (fun P => allB 27 (fun x =>
    !onPlaneN P x || anyB 9 (fun i => ptN P i == x))) = true := by decide +kernel

theorem chk_uniq : allB 39 (fun P => allB 9 (fun i => allB 9 (fun j => allB 9 (fun k =>
    !noncolLN i j k || planeN (ptN P i) (ptN P j) (ptN P k) % 39 == P)))) = true := by
  decide +kernel

theorem chk_plane_ne : allB 39 (fun P => anyB 27 (fun x => !onPlaneN P x) &&
    allB 117 (fun L => anyB 9 (fun i => !memLN L (ptN P i))) &&
    allB 39 (fun P' => P == P' || anyB 27 (fun x => onPlaneN P x != onPlaneN P' x))) = true := by
  decide +kernel

theorem chk_trL : allB 9 (fun i => allB 9 (fun j => allB 9 (fun k =>
    !noncolLN i j k ||
      ((trLN i j k / 6 != 0 || (i == 0 && j == 1 && k == 3)) &&
        (trLN i j k / 6 == 0 ||
          (noncolLN (stepL i j k (trLN i j k % 6)).1 (stepL i j k (trLN i j k % 6)).2.1
              (stepL i j k (trLN i j k % 6)).2.2 &&
            decide (trLN (stepL i j k (trLN i j k % 6)).1 (stepL i j k (trLN i j k % 6)).2.1
              (stepL i j k (trLN i j k % 6)).2.2 / 6 < trLN i j k / 6))))))) = true := by
  decide +kernel

theorem chk_q : allB 39 (fun P => allB 27 (fun e =>
    onPlaneN P e ||
      ((qN P e / 3 != 0 || (P == 0 && e == 1)) &&
        (qN P e / 3 == 0 ||
          (!onPlaneN (qstepN P e (qN P e % 3)).1 (qstepN P e (qN P e % 3)).2 &&
            decide (qN (qstepN P e (qN P e % 3)).1 (qstepN P e (qN P e % 3)).2 / 3 <
              qN P e / 3)))))) = true := by decide +kernel

theorem chk_vec : allB 27 (fun a => vaddN 0 a == a && allB 27 (fun t =>
    vaddN (vsubN a t) t == a && vsubN (vaddN a t) t == a)) = true := by decide +kernel

theorem chk_sub : allB 27 (fun y => allB 27 (fun x => allB 27 (fun t =>
    vsubN (vaddN y t) (vaddN x t) == vsubN y x))) = true := by decide +kernel

theorem chk_C2 : allB 27 (fun p => allB 27 (fun q => allB 27 (fun x =>
    p == q || lnN (vsubN (lpN (lnN p q)) x) (vsubN (lqN (lnN p q)) x) ==
      lnN (vsubN p x) (vsubN q x)))) = true := by decide +kernel

theorem chk_cyc0 : allB 27 (fun a => allB 27 (fun b => allB 27 (fun c =>
    plN b c a 0 + plN a b c 0 == plN a c b 0 + 1))) = true := by decide +kernel

theorem chk_anti0 : allB 27 (fun u => allB 27 (fun p => allB 27 (fun q =>
    plN 0 u p q + plN u 0 p q == 2))) = true := by decide +kernel

/-! ## Consecuencias en `Fin 27` -/

theorem tp_facts (a b : Fin 27) :
    (a = b ∨ (tp a b ≠ a ∧ tp a b ≠ b)) ∧ tp a b = tp b a ∧ tp a (tp a b) = b := by
  have h := chk2 chk_tp a.isLt b.isLt
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, Fin.ext h2, Fin.ext h3⟩
  rcases h1 with h1 | ⟨h1, h1'⟩
  · exact Or.inl (Fin.ext h1)
  · exact Or.inr ⟨fun h => h1 (congrArg Fin.val h), fun h => h1' (congrArg Fin.val h)⟩

theorem tp_ne_left {a b : Fin 27} (h : a ≠ b) : tp a b ≠ a := ((tp_facts a b).1.resolve_left h).1
theorem tp_ne_right {a b : Fin 27} (h : a ≠ b) : tp a b ≠ b := ((tp_facts a b).1.resolve_left h).2
theorem tp_comm (a b : Fin 27) : tp a b = tp b a := (tp_facts a b).2.1
theorem tp_tp (a b : Fin 27) : tp a (tp a b) = b := (tp_facts a b).2.2

/-! ### Rectas -/

theorem memLN_iff (L : Fin 117) (x : Fin 27) :
    memLN L x = true ↔ (x = lp L ∨ x = lq L ∨ x = lr L) := by
  simp only [memLN, Bool.or_eq_true, beq_iff_eq, Fin.ext_iff, or_assoc]
  rfl

theorem line_mem (a b x : Fin 27) (hab : a ≠ b) :
    (x = lp (lineIdx a b) ∨ x = lq (lineIdx a b) ∨ x = lr (lineIdx a b)) ↔
      (x = a ∨ x = b ∨ x = tp a b) := by
  have h1 := chk3 chk_line_mem a.isLt b.isLt x.isLt
  have hab' : (a.val == b.val) = false :=
    Bool.eq_false_iff.2 fun h => hab (Fin.ext (beq_iff_eq.1 h))
  rw [hab', Bool.false_or, beq_iff_eq] at h1
  rw [← memLN_iff]
  change memLN (lnN a b) x = true ↔ _
  rw [h1]
  simp only [Bool.or_eq_true, beq_iff_eq, Fin.ext_iff, or_assoc]
  rfl

theorem line_basic (L : Fin 117) :
    lp L ≠ lq L ∧ lineIdx (lp L) (lq L) = L ∧ ∃ x : Fin 27, memLN L x = false := by
  have h := allB_spec chk_line_basic L L.isLt
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun h => h1 (congrArg Fin.val h), Fin.ext h2, ?_⟩
  obtain ⟨x, hx, hx'⟩ := anyB_spec h3
  exact ⟨⟨x, hx⟩, by simpa using hx'⟩

theorem lp_ne_lq (L : Fin 117) : lp L ≠ lq L := (line_basic L).1
theorem lineIdx_lp_lq (L : Fin 117) : lineIdx (lp L) (lq L) = L := (line_basic L).2.1

theorem line_inj {L L' : Fin 117} (h1 : memLN L' (lp L) = true) (h2 : memLN L' (lq L) = true) :
    L = L' := by
  have h := chk2 chk_line_inj L.isLt L'.isLt
  change memLN L' (lpN L) = true at h1
  change memLN L' (lqN L) = true at h2
  rw [h1, h2] at h
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact Fin.ext h

theorem lineIdx_facts (a b : Fin 27) :
    lineIdx a b = lineIdx b a ∧ (a = b ∨ lineIdx (tp a b) b = lineIdx a b) := by
  have h := chk2 chk_ln2 a.isLt b.isLt
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨Fin.ext h.1, ?_⟩
  rcases h.2 with h2 | h2
  · exact Or.inl (Fin.ext h2)
  · exact Or.inr (Fin.ext h2)

theorem lineIdx_comm (a b : Fin 27) : lineIdx a b = lineIdx b a := (lineIdx_facts a b).1
theorem lineIdx_tp {a b : Fin 27} (h : a ≠ b) : lineIdx (tp a b) b = lineIdx a b :=
  (lineIdx_facts a b).2.resolve_left h

/-- La recta `L` como conjunto de 3 puntos. -/
def lineSet (L : Fin 117) : Set (Fin 27) := {lp L, lq L, lr L}

theorem mem_lineSet {L : Fin 117} {x : Fin 27} : x ∈ lineSet L ↔ memLN L x = true := by
  rw [memLN_iff]; simp [lineSet]

theorem lineSet_eq {a b : Fin 27} (hab : a ≠ b) : lineSet (lineIdx a b) = {a, b, tp a b} := by
  ext x
  simpa [lineSet] using line_mem a b x hab

theorem lineSet_inj {L L' : Fin 117} (h : lineSet L = lineSet L') : L = L' := by
  have h1 : lp L ∈ lineSet L' := h ▸ (by simp [lineSet])
  have h2 : lq L ∈ lineSet L' := h ▸ (by simp [lineSet])
  exact line_inj (mem_lineSet.1 h1) (mem_lineSet.1 h2)

theorem lineSet_inj_iff {L L' : Fin 117} : lineSet L = lineSet L' ↔ L = L' :=
  ⟨lineSet_inj, fun h => h ▸ rfl⟩

theorem lineSet_ne_univ (L : Fin 117) : lineSet L ≠ Set.univ := by
  obtain ⟨x, hx⟩ := (line_basic L).2.2
  intro h
  have : x ∈ lineSet L := h ▸ Set.mem_univ x
  rw [mem_lineSet, hx] at this
  exact Bool.false_ne_true this

theorem lineSet_ne_singleton (L : Fin 117) (a : Fin 27) : lineSet L ≠ {a} := by
  intro h
  have h1 : lp L ∈ ({a} : Set (Fin 27)) := h ▸ (by simp [lineSet])
  have h2 : lq L ∈ ({a} : Set (Fin 27)) := h ▸ (by simp [lineSet])
  simp only [Set.mem_singleton_iff] at h1 h2
  exact lp_ne_lq L (h1.trans h2.symm)

theorem lineSet_ne_empty (L : Fin 117) : lineSet L ≠ ∅ := by
  intro h
  have : lp L ∈ lineSet L := by simp [lineSet]
  rw [h] at this
  exact this

/-! ### Planos -/

def planeSet (P : Fin 39) : Set (Fin 27) := {x | onPlane P x}

theorem mem_planeSet {P : Fin 39} {x : Fin 27} : x ∈ planeSet P ↔ onPlane P x := Iff.rfl

theorem pt_facts (P : Fin 39) {i j : ℕ} (hi : i < 9) (hj : j < 9) :
    tp (pt P i) (pt P j) = pt P (tpLN i j) ∧ (pt P i = pt P j → i = j) ∧ onPlane P (pt P i) := by
  have h := chk3 chk_pt P.isLt hi hj
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨Fin.ext h1, fun h => ?_, h3⟩
  rcases h2 with h2 | h2
  · exact absurd (congrArg Fin.val h) h2
  · exact h2

theorem pt_mem (P : Fin 39) {i : ℕ} (hi : i < 9) : onPlane P (pt P i) := (pt_facts P hi hi).2.2
theorem tp_pt (P : Fin 39) {i j : ℕ} (hi : i < 9) (hj : j < 9) :
    tp (pt P i) (pt P j) = pt P (tpLN i j) := (pt_facts P hi hj).1
theorem pt_inj (P : Fin 39) {i j : ℕ} (hi : i < 9) (hj : j < 9) (h : pt P i = pt P j) : i = j :=
  (pt_facts P hi hj).2.1 h

theorem pt_surj {P : Fin 39} {x : Fin 27} (h : onPlane P x) : ∃ i < 9, pt P i = x := by
  have h1 := chk2 chk_loc P.isLt x.isLt
  have h' : onPlaneN P x = true := h
  rw [h', Bool.not_true, Bool.false_or] at h1
  obtain ⟨i, hi, hi'⟩ := anyB_spec h1
  exact ⟨i, hi, Fin.ext (beq_iff_eq.1 hi')⟩

theorem plane_tp {P : Fin 39} {a b : Fin 27} (ha : onPlane P a) (hb : onPlane P b) :
    onPlane P (tp a b) := by
  obtain ⟨i, hi, rfl⟩ := pt_surj ha
  obtain ⟨j, hj, rfl⟩ := pt_surj hb
  rw [tp_pt P hi hj]
  exact pt_mem P (tpLN_lt i j)

/-- Terna no colineal de puntos distintos. -/
def noncol (a b c : Fin 27) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c ≠ tp a b

theorem noncolN_of {a b c : Fin 27} (h : noncol a b c) : noncolN a b c = true := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [noncolN, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h)⟩, fun h => h3 (Fin.ext h)⟩,
    fun h => h4 (Fin.ext h)⟩

theorem plane_mem {a b c : Fin 27} (h : noncol a b c) :
    onPlane (planeIdx a b c) a ∧ onPlane (planeIdx a b c) b ∧ onPlane (planeIdx a b c) c := by
  have h1 := chk3 chk_plane_mem a.isLt b.isLt c.isLt
  rw [noncolN_of h, Bool.not_true, Bool.false_or] at h1
  simp only [Bool.and_eq_true] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

theorem noncolLN_of {P : Fin 39} {i j k : ℕ} (hi : i < 9) (hj : j < 9)
    (h : noncol (pt P i) (pt P j) (pt P k)) : noncolLN i j k = true := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [noncolLN, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨fun h => h1 (by rw [h]), fun h => h2 (by rw [h])⟩, fun h => h3 (by rw [h])⟩,
    fun h => h4 ?_⟩
  rw [tp_pt P hi hj, h]

theorem noncol_of_L (P : Fin 39) {i j k : ℕ} (hi : i < 9) (hj : j < 9) (hk : k < 9)
    (h : noncolLN i j k = true) : noncol (pt P i) (pt P j) (pt P k) := by
  simp only [noncolLN, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun h => h1 (pt_inj P hi hj h), fun h => h2 (pt_inj P hi hk h),
    fun h => h3 (pt_inj P hj hk h), fun h => h4 ?_⟩
  rw [tp_pt P hi hj] at h
  exact pt_inj P hk (tpLN_lt i j) h

theorem noncol_root (P : Fin 39) : noncol (pt P 0) (pt P 1) (pt P 3) :=
  noncol_of_L P (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem plane_uniq {P : Fin 39} {a b c : Fin 27} (h : noncol a b c) (ha : onPlane P a)
    (hb : onPlane P b) (hc : onPlane P c) : planeIdx a b c = P := by
  obtain ⟨i, hi, rfl⟩ := pt_surj ha
  obtain ⟨j, hj, rfl⟩ := pt_surj hb
  obtain ⟨k, hk, rfl⟩ := pt_surj hc
  have h1 := chk4 chk_uniq P.isLt hi hj hk
  rw [noncolLN_of hi hj h, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
  exact Fin.ext h1

theorem plane_root (P : Fin 39) : planeIdx (pt P 0) (pt P 1) (pt P 3) = P :=
  plane_uniq (noncol_root P) (pt_mem P (by norm_num)) (pt_mem P (by norm_num))
    (pt_mem P (by norm_num))

theorem plane_ne (P : Fin 39) : (∃ x, ¬ onPlane P x) ∧
    (∀ L : Fin 117, ∃ i < 9, memLN L (pt P i) = false) ∧
    (∀ P' : Fin 39, planeSet P = planeSet P' → P = P') := by
  have h := allB_spec chk_plane_ne P P.isLt
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx, hx'⟩ := anyB_spec h1
    refine ⟨⟨x, hx⟩, fun h => ?_⟩
    have h' : onPlaneN P x = true := h
    rw [h'] at hx'
    exact Bool.false_ne_true hx'
  · intro L
    obtain ⟨i, hi, hi'⟩ := anyB_spec (allB_spec h2 L L.isLt)
    exact ⟨i, hi, by show memLN L (ptN P i) = false; simpa using hi'⟩
  · intro P' hP
    have h4 := allB_spec h3 P' P'.isLt
    simp only [Bool.or_eq_true, beq_iff_eq] at h4
    rcases h4 with h4 | h4
    · exact Fin.ext h4
    · exfalso
      obtain ⟨x, hx, hx'⟩ := anyB_spec h4
      have h5 : (⟨x, hx⟩ : Fin 27) ∈ planeSet P ↔ (⟨x, hx⟩ : Fin 27) ∈ planeSet P' := by rw [hP]
      have h6 : onPlaneN P x = onPlaneN P' x := Bool.eq_iff_iff.2 h5
      rw [h6] at hx'
      simp at hx'

theorem planeSet_inj_iff {P P' : Fin 39} : planeSet P = planeSet P' ↔ P = P' :=
  ⟨(plane_ne P).2.2 P', fun h => h ▸ rfl⟩

theorem planeSet_ne_univ (P : Fin 39) : planeSet P ≠ Set.univ := by
  obtain ⟨x, hx⟩ := (plane_ne P).1
  intro h
  exact hx (h ▸ Set.mem_univ x : x ∈ planeSet P)

theorem planeSet_ne_lineSet (P : Fin 39) (L : Fin 117) : planeSet P ≠ lineSet L := by
  obtain ⟨i, hi, hi'⟩ := (plane_ne P).2.1 L
  intro h
  have : pt P i ∈ lineSet L := h ▸ (pt_mem P hi : pt P i ∈ planeSet P)
  rw [mem_lineSet, hi'] at this
  exact Bool.false_ne_true this

theorem planeSet_ne_singleton (P : Fin 39) (a : Fin 27) : planeSet P ≠ {a} := by
  intro h
  have h1 : pt P 0 ∈ ({a} : Set (Fin 27)) := h ▸ (pt_mem P (by norm_num) : pt P 0 ∈ planeSet P)
  have h2 : pt P 1 ∈ ({a} : Set (Fin 27)) := h ▸ (pt_mem P (by norm_num) : pt P 1 ∈ planeSet P)
  simp only [Set.mem_singleton_iff] at h1 h2
  exact (noncol_root P).1 (h1.trans h2.symm)

theorem planeSet_ne_empty (P : Fin 39) : planeSet P ≠ ∅ := by
  intro h
  have : pt P 0 ∈ planeSet P := pt_mem P (by norm_num)
  rw [h] at this
  exact this

/-! ## El matroide `AG(3,3)` -/

/-- Independientes: a lo sumo 4 elementos, ninguna terna colineal y ninguna cuaterna coplanar. -/
def Ind (I : Set (Fin 27)) : Prop :=
  I.ncard ≤ 4 ∧ (∀ a ∈ I, ∀ b ∈ I, a ≠ b → tp a b ∉ I) ∧
    ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ d ∈ I, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ P : Fin 39, ¬ (onPlane P a ∧ onPlane P b ∧ onPlane P c ∧ onPlane P d)

theorem ncard4 {a b c d : Fin 27} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Set (Fin 27)).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
    Set.ncard_eq_three.2 ⟨b, c, d, hbc, hbd, hcd, rfl⟩]

theorem four_le {S : Set (Fin 27)} {a b c d : Fin 27} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : 4 ≤ S.ncard := by
  rw [← ncard4 hab hac had hbc hbd hcd]
  refine Set.ncard_le_ncard ?_ (Set.toFinite S)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

theorem ncard_eq_four {S : Set (Fin 27)} (h : S.ncard = 4) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ S = {a, b, c, d} := by
  obtain ⟨a, t, hat, rfl, ht⟩ := (Set.ncard_eq_succ (Set.toFinite S)).1 h
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_three.1 ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hat
  exact ⟨a, b, c, d, hat.1, hat.2.1, hat.2.2, hbc, hbd, hcd, rfl⟩

theorem ind_empty : Ind ∅ := ⟨by simp, by simp, by simp⟩

theorem ind_subset {I J : Set (Fin 27)} (hJ : Ind J) (hIJ : I ⊆ J) : Ind I :=
  ⟨(Set.ncard_le_ncard hIJ).trans hJ.1,
    fun a ha b hb hab hc => hJ.2.1 a (hIJ ha) b (hIJ hb) hab (hIJ hc),
    fun a ha b hb c hc d hd h1 h2 h3 h4 h5 h6 P =>
      hJ.2.2 a (hIJ ha) b (hIJ hb) c (hIJ hc) d (hIJ hd) h1 h2 h3 h4 h5 h6 P⟩

theorem ind_of_ncard_le_three {I : Set (Fin 27)} (h3 : I.ncard ≤ 3)
    (htp : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → tp a b ∉ I) : Ind I :=
  ⟨by omega, htp, fun _ ha _ hb _ hc _ hd h1 h2 h3' h4 h5 h6 _ _ => by
    have := four_le ha hb hc hd h1 h2 h3' h4 h5 h6; omega⟩

theorem ind_of_ncard_le_two {I : Set (Fin 27)} (h : I.ncard ≤ 2) : Ind I := by
  refine ind_of_ncard_le_three (by omega) ?_
  intro a ha b hb hab hc
  have h3 : ({a, b, tp a b} : Set (Fin 27)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨a, b, tp a b, hab, (tp_ne_left hab).symm, (tp_ne_right hab).symm, rfl⟩
  have : ({a, b, tp a b} : Set (Fin 27)).ncard ≤ I.ncard := Set.ncard_le_ncard (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  omega

theorem ind_insert {I : Set (Fin 27)} {e : Fin 27} (hI : Ind I) (h2 : I.ncard ≤ 2) (he : e ∉ I)
    (hf : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → tp a b ≠ e) : Ind (insert e I) := by
  refine ind_of_ncard_le_three ?_ ?_
  · rw [Set.ncard_insert_of_notMem he]; omega
  · intro a ha b hb hab hmem
    rw [Set.mem_insert_iff] at ha hb hmem
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hab (ha.trans hb.symm)
    · subst ha
      rcases hmem with h | h
      · exact tp_ne_left hab h
      · have hne : b ≠ tp a b := fun h' => tp_ne_right hab h'.symm
        exact hf b hb (tp a b) h hne (by rw [tp_comm a b, tp_tp b a])
    · subst hb
      rcases hmem with h | h
      · exact tp_ne_right hab h
      · have hne : a ≠ tp a b := fun h' => tp_ne_left hab h'.symm
        exact hf a ha (tp a b) h hne (tp_tp a b)
    · rcases hmem with h | h
      · exact hf a ha b hb hab h
      · exact hI.2.1 a ha b hb hab h

theorem ind_pair (a b : Fin 27) : Ind {a, b} :=
  ind_of_ncard_le_two ((Set.ncard_insert_le _ _).trans (by simp))

theorem ind3 {a b c : Fin 27} (h : noncol a b c) : Ind {a, b, c} := by
  obtain ⟨hab, hac, hbc, hc⟩ := h
  refine ind_insert (ind_pair b c) (Set.ncard_pair hbc).le (by simp [hab, hac]) ?_
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · intro h; apply hc; rw [← h, tp_comm (tp x y) x, tp_tp]
  · intro h; apply hc; rw [← h, tp_comm (tp x y) y, tp_comm x y, tp_tp]
  · exact absurd rfl hxy

theorem ind4 {x y z e : Fin 27} (hI : Ind {x, y, z}) (hnc : noncol x y z)
    (he : ¬ onPlane (planeIdx x y z) e) : Ind {e, x, y, z} := by
  obtain ⟨hxP, hyP, hzP⟩ := plane_mem hnc
  have hex : e ≠ x := fun h => he (h ▸ hxP)
  have hey : e ≠ y := fun h => he (h ▸ hyP)
  have hez : e ≠ z := fun h => he (h ▸ hzP)
  obtain ⟨hxy, hxz, hyz, hz⟩ := hnc
  have hxyzP : ∀ w ∈ ({x, y, z} : Set (Fin 27)), onPlane (planeIdx x y z) w := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  refine ⟨(ncard4 hex hey hez hxy hxz hyz).le, ?_, ?_⟩
  · intro a ha b hb hab hc
    rw [Set.mem_insert_iff] at ha hb hc
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hab (ha.trans hb.symm)
    · rw [ha] at hab hc
      rcases hc with hc | hc
      · exact tp_ne_left hab hc
      · apply he
        have h1 : tp b (tp e b) = e := by rw [tp_comm e b, tp_tp]
        rw [← h1]
        exact plane_tp (hxyzP b hb) (hxyzP _ hc)
    · rw [hb] at hab hc
      rcases hc with hc | hc
      · exact tp_ne_right hab hc
      · apply he
        rw [← tp_tp a e]
        exact plane_tp (hxyzP a ha) (hxyzP _ hc)
    · rcases hc with hc | hc
      · exact he (hc ▸ plane_tp (hxyzP a ha) (hxyzP b hb))
      · exact hI.2.1 a ha b hb hab hc
  · intro a ha b hb c hc d hd hab hac had hbc hbd hcd Q hQ
    have hsub : ({a, b, c, d} : Set (Fin 27)) ⊆ {e, x, y, z} := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have heq : ({a, b, c, d} : Set (Fin 27)) = {e, x, y, z} :=
      Set.eq_of_subset_of_ncard_le hsub
        (by rw [ncard4 hab hac had hbc hbd hcd, ncard4 hex hey hez hxy hxz hyz])
    have hall : ∀ w ∈ ({e, x, y, z} : Set (Fin 27)), onPlane Q w := by
      rw [← heq]
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2]
    have hQP : planeIdx x y z = Q :=
      plane_uniq ⟨hxy, hxz, hyz, hz⟩ (hall x (by simp)) (hall y (by simp)) (hall z (by simp))
    exact he (hQP ▸ hall e (by simp))

theorem ind_aug {I J : Set (Fin 27)} (hI : Ind I) (hJ : Ind J) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ Ind (insert e I) := by
  have hJ4 := hJ.1
  rcases Nat.lt_or_ge I.ncard 2 with h1 | h1
  · obtain ⟨e, heJ, heI⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    exact ⟨e, heJ, heI, ind_of_ncard_le_two ((Set.ncard_insert_le e I).trans (by omega))⟩
  rcases Nat.lt_or_ge I.ncard 3 with h2 | h2
  · have hI2 : I.ncard = 2 := by omega
    obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.1 hI2
    by_contra hcon
    push Not at hcon
    have hsub : J ⊆ {x, y, tp x y} := by
      intro e he
      by_cases heI : e ∈ ({x, y} : Set (Fin 27))
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heI ⊢
        tauto
      · by_cases het : e = tp x y
        · simp [het]
        · exfalso
          apply hcon e he heI
          apply ind_insert hI (by omega) heI
          intro a ha b hb hab
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact fun h => het h.symm
          · rw [tp_comm]; exact fun h => het h.symm
          · exact absurd rfl hab
    have h3 : ({x, y, tp x y} : Set (Fin 27)).ncard = 3 :=
      Set.ncard_eq_three.2 ⟨x, y, tp x y, hxy, (tp_ne_left hxy).symm, (tp_ne_right hxy).symm, rfl⟩
    have hJeq : J = {x, y, tp x y} := Set.eq_of_subset_of_ncard_le hsub (by omega)
    exact hJ.2.1 x (by rw [hJeq]; simp) y (by rw [hJeq]; simp) hxy (by rw [hJeq]; simp)
  · have hI3 : I.ncard = 3 := by omega
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.ncard_eq_three.1 hI3
    have hz : z ≠ tp x y := fun h => hI.2.1 x (by simp) y (by simp) hxy (by rw [← h]; simp)
    have hnc : noncol x y z := ⟨hxy, hxz, hyz, hz⟩
    by_contra hcon
    push Not at hcon
    have hJP : ∀ e ∈ J, onPlane (planeIdx x y z) e := by
      intro e he
      by_cases heI : e ∈ ({x, y, z} : Set (Fin 27))
      · obtain ⟨hxP, hyP, hzP⟩ := plane_mem hnc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heI
        rcases heI with rfl | rfl | rfl <;> assumption
      · by_contra hne
        exact hcon e he heI (ind4 hI hnc hne)
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := ncard_eq_four (by omega : J.ncard = 4)
    exact hJ.2.2 a (by simp) b (by simp) c (by simp) d (by simp) hab hac had hbc hbd hcd
      (planeIdx x y z) ⟨hJP a (by simp), hJP b (by simp), hJP c (by simp), hJP d (by simp)⟩

/-- El matroide `M = AG(3,3)` (conjunto base `Fin 27`). -/
noncomputable def M : Matroid (Fin 27) :=
  (IndepMatroid.ofFinite Set.finite_univ Ind ind_empty (fun _ _ hJ hIJ => ind_subset hJ hIJ)
    (fun _ _ hI hJ hlt => ind_aug hI hJ hlt) (fun _ _ => Set.subset_univ _)).matroid

theorem M_indep {I : Set (Fin 27)} : M.Indep I ↔ Ind I := by simp [M]

theorem M_E : M.E = Set.univ := by simp [M]

attribute [irreducible] M

theorem mem_cl {I : Set (Fin 27)} (hI : Ind I) (x : Fin 27) :
    x ∈ M.closure I ↔ (Ind (insert x I) → x ∈ I) := by
  rw [Matroid.Indep.mem_closure_iff' (M_indep.2 hI), M_indep, M_E]
  simp

theorem cl_empty : M.closure ∅ = ∅ := by
  ext x
  rw [mem_cl ind_empty]
  simp only [Set.mem_empty_iff_false, imp_false, iff_false, not_not]
  exact ind_of_ncard_le_two ((Set.ncard_insert_le _ _).trans (by simp))

theorem cl_single (e : Fin 27) : M.closure {e} = {e} := by
  ext x
  rw [mem_cl (ind_of_ncard_le_two (by simp))]
  constructor
  · intro h
    exact h (ind_pair x e)
  · intro h _
    exact h

theorem cl_pair {a b : Fin 27} (hab : a ≠ b) : M.closure {a, b} = {a, b, tp a b} := by
  have hI : Ind {a, b} := ind_pair a b
  ext x
  rw [mem_cl hI]
  constructor
  · intro h
    by_cases hx : x ∈ ({a, b} : Set (Fin 27))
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
      exact hind.2.1 a (by simp) b (by simp) hab (by simp)

theorem cl_pair' {a b : Fin 27} (hab : a ≠ b) : M.closure {a, b} = lineSet (lineIdx a b) := by
  rw [cl_pair hab, lineSet_eq hab]

theorem cl_triple {a b c : Fin 27} (h : noncol a b c) :
    M.closure {a, b, c} = planeSet (planeIdx a b c) := by
  have hI := ind3 h
  obtain ⟨haP, hbP, hcP⟩ := plane_mem h
  ext w
  rw [mem_cl hI]
  constructor
  · intro hw
    by_contra hwP
    have := hw (ind4 hI h hwP)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h1 | h1 | h1
    · exact hwP (by rw [h1]; exact haP)
    · exact hwP (by rw [h1]; exact hbP)
    · exact hwP (by rw [h1]; exact hcP)
  · intro hwP hind
    by_contra hwI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwI
    obtain ⟨hab, hac, hbc, _⟩ := h
    exact hind.2.2 w (by simp) a (by simp) b (by simp) c (by simp) hwI.1 hwI.2.1 hwI.2.2 hab hac
      hbc _ ⟨hwP, haP, hbP, hcP⟩

theorem cl_top {x y z e : Fin 27} (hnc : noncol x y z) (he : ¬ onPlane (planeIdx x y z) e) :
    M.closure {e, x, y, z} = Set.univ := by
  have hI := ind4 (ind3 hnc) hnc he
  obtain ⟨hxP, hyP, hzP⟩ := plane_mem hnc
  have hex : e ≠ x := fun h => he (h ▸ hxP)
  have hey : e ≠ y := fun h => he (h ▸ hyP)
  have hez : e ≠ z := fun h => he (h ▸ hzP)
  obtain ⟨hxy, hxz, hyz, _⟩ := hnc
  ext w
  simp only [Set.mem_univ, iff_true]
  rw [mem_cl hI]
  intro hw
  by_contra hwS
  have := hw.1
  rw [Set.ncard_insert_of_notMem hwS, ncard4 hex hey hez hxy hxz hyz] at this
  omega

theorem noncol_of_not_line {L : Fin 117} {e : Fin 27} (he : e ∉ lineSet L) :
    noncol e (lp L) (lq L) := by
  refine ⟨fun h => he (by simp [lineSet, h]), fun h => he (by simp [lineSet, h]), lp_ne_lq L, ?_⟩
  intro h
  apply he
  have : e = lr L := by
    show e = tp (lp L) (lq L)
    rw [h, tp_comm e (lp L), tp_tp]
  simp [lineSet, this]

theorem cl_line_ins {L : Fin 117} {e : Fin 27} (he : e ∉ lineSet L) :
    M.closure (insert e (lineSet L)) = planeSet (planeIdx e (lp L) (lq L)) := by
  have h1 : lineSet L = M.closure {lp L, lq L} := by
    rw [cl_pair' (lp_ne_lq L), lineIdx_lp_lq]
  rw [h1, Matroid.closure_insert_closure_eq_closure_insert, cl_triple (noncol_of_not_line he)]

theorem cl_plane_ins {P : Fin 39} {e : Fin 27} (he : e ∉ planeSet P) :
    M.closure (insert e (planeSet P)) = Set.univ := by
  have hnc := noncol_root P
  have h1 : planeSet P = M.closure {pt P 0, pt P 1, pt P 3} := by
    rw [cl_triple hnc, plane_root]
  rw [h1, Matroid.closure_insert_closure_eq_closure_insert]
  exact cl_top hnc (by rw [plane_root]; exact he)

/-! ## El ideal `I_M` -/

section Ideal

open MvPolynomial Classical

/-- Imagen de un monomio `x^s` en `GMA(M)`: `some F` si va a `y_F`, `none` si va a `0`. -/
noncomputable def iota (s : Fin 27 →₀ ℕ) : Option (Set (Fin 27)) :=
  if (∀ e, s e ≤ 1) ∧ M.Indep (↑s.support : Set (Fin 27)) then some (M.closure ↑s.support)
  else none

theorem iota_eq_some {s : Fin 27 →₀ ℕ} {F : Set (Fin 27)} :
    iota s = some F ↔
      ((∀ e, s e ≤ 1) ∧ M.Indep (↑s.support : Set (Fin 27)) ∧ M.closure ↑s.support = F) := by
  unfold iota
  split_ifs with h
  · simp [h]
  · constructor
    · intro h'; cases h'
    · intro h'; exact absurd ⟨h'.1, h'.2.1⟩ h

/-- Multiplicación por `x_e` en `GMA(M)`, al nivel de las imágenes de monomios. -/
noncomputable def fstep (e : Fin 27) (o : Option (Set (Fin 27))) : Option (Set (Fin 27)) :=
  o.bind fun G => if e ∈ G then none else some (M.closure (insert e G))

theorem supp_add_single (s : Fin 27 →₀ ℕ) (e : Fin 27) :
    (↑(s + Finsupp.single e 1).support : Set (Fin 27)) = insert e ↑s.support := by
  ext x
  by_cases h : x = e
  · subst h; simp
  · simp [h]

theorem iota_of {s : Fin 27 →₀ ℕ} (h : (∀ e, s e ≤ 1) ∧ M.Indep (↑s.support : Set (Fin 27))) :
    iota s = some (M.closure ↑s.support) := by
  unfold iota
  rw [if_pos h]

theorem iota_none {s : Fin 27 →₀ ℕ}
    (h : ¬ ((∀ e, s e ≤ 1) ∧ M.Indep (↑s.support : Set (Fin 27)))) : iota s = none := by
  unfold iota
  rw [if_neg h]

attribute [irreducible] iota

theorem fstep_some_mem {e : Fin 27} {G : Set (Fin 27)} (h : e ∈ G) : fstep e (some G) = none := by
  simp [fstep, h]

theorem fstep_some_nmem {e : Fin 27} {G : Set (Fin 27)} (h : e ∉ G) :
    fstep e (some G) = some (M.closure (insert e G)) := by
  simp [fstep, h]

theorem fstep_none (e : Fin 27) : fstep e none = none := rfl

attribute [irreducible] fstep

theorem iota_add (s : Fin 27 →₀ ℕ) (e : Fin 27) :
    iota (s + Finsupp.single e 1) = fstep e (iota s) := by
  have hsupp := supp_add_single s e
  have hval : ∀ x, (s + Finsupp.single e 1 : Fin 27 →₀ ℕ) x = s x + if x = e then 1 else 0 := by
    intro x; simp [Finsupp.single_apply, eq_comm]
  have hE : ∀ X : Set (Fin 27), X ⊆ M.E := fun X => by rw [M_E]; exact Set.subset_univ _
  by_cases hsq : ∀ x, s x ≤ 1
  · by_cases hind : M.Indep (↑s.support : Set (Fin 27))
    · rw [iota_of ⟨hsq, hind⟩]
      by_cases hecl : e ∈ M.closure ↑s.support
      · rw [fstep_some_mem hecl]
        apply iota_none
        rintro ⟨hsq', hind'⟩
        by_cases heI : e ∈ (↑s.support : Set (Fin 27))
        · have h2 := hsq' e
          rw [hval, if_pos rfl] at h2
          simp only [Finset.mem_coe, Finsupp.mem_support_iff] at heI
          omega
        · rw [hsupp] at hind'
          rcases (hind.insert_indep_iff).1 hind' with h | h
          · exact h.2 hecl
          · exact heI h
      · rw [fstep_some_nmem hecl]
        have heI : e ∉ (↑s.support : Set (Fin 27)) :=
          fun h => hecl (M.subset_closure _ (hE _) h)
        have hse : s e = 0 := by simpa using heI
        rw [iota_of, hsupp, Matroid.closure_insert_closure_eq_closure_insert]
        refine ⟨fun x => ?_, ?_⟩
        · rw [hval]
          split_ifs with h
          · subst h; omega
          · simpa using hsq x
        · rw [hsupp]
          exact (hind.insert_indep_iff).2 (Or.inl ⟨by rw [M_E]; trivial, hecl⟩)
    · rw [iota_none (fun h => hind h.2), fstep_none]
      apply iota_none
      rintro ⟨_, hind'⟩
      rw [hsupp] at hind'
      exact hind (hind'.subset (Set.subset_insert _ _))
  · rw [iota_none (fun h => hsq h.1), fstep_none]
    apply iota_none
    rintro ⟨hsq', _⟩
    apply hsq
    intro x
    have := hsq' x
    rw [hval] at this
    omega

theorem iota_zero : iota 0 = some ∅ := by
  rw [iota_of]
  · simp [cl_empty]
  · refine ⟨fun x => by simp, ?_⟩
    simpa [M_indep] using ind_empty

theorem fstep_empty (e : Fin 27) : fstep e (some ∅) = some {e} := by
  rw [fstep_some_nmem (Set.notMem_empty e)]
  simp [cl_single]

theorem fstep_point_same (a : Fin 27) : fstep a (some {a}) = none :=
  fstep_some_mem (Set.mem_singleton a)

theorem fstep_point {e a : Fin 27} (h : e ≠ a) :
    fstep e (some {a}) = some (lineSet (lineIdx a e)) := by
  rw [fstep_some_nmem (by simpa using h)]
  rw [cl_pair' h, lineIdx_comm]

theorem fstep_line_mem {e : Fin 27} {L : Fin 117} (h : e ∈ lineSet L) :
    fstep e (some (lineSet L)) = none := fstep_some_mem h

theorem fstep_line {e : Fin 27} {L : Fin 117} (h : e ∉ lineSet L) :
    fstep e (some (lineSet L)) = some (planeSet (planeIdx e (lp L) (lq L))) := by
  rw [fstep_some_nmem h, cl_line_ins h]

theorem fstep_plane_mem {e : Fin 27} {P : Fin 39} (h : e ∈ planeSet P) :
    fstep e (some (planeSet P)) = none := fstep_some_mem h

theorem fstep_plane {e : Fin 27} {P : Fin 39} (h : e ∉ planeSet P) :
    fstep e (some (planeSet P)) = some Set.univ := by
  rw [fstep_some_nmem h, cl_plane_ins h]

theorem fstep_univ (e : Fin 27) : fstep e (some Set.univ) = none :=
  fstep_some_mem (Set.mem_univ e)

theorem iota_single (a : Fin 27) : iota (Finsupp.single a 1) = some {a} := by
  rw [← zero_add (Finsupp.single a 1), iota_add, iota_zero, fstep_empty]

theorem iota_pair {a b : Fin 27} (h : a ≠ b) :
    iota (Finsupp.single a 1 + Finsupp.single b 1) = some (lineSet (lineIdx a b)) := by
  rw [iota_add, iota_single, fstep_point (Ne.symm h)]

theorem iota_sq (a : Fin 27) : iota (Finsupp.single a 1 + Finsupp.single a 1) = none := by
  rw [iota_add, iota_single, fstep_point_same]

/-- Coeficiente de `y_F` en la imagen de `p`. -/
noncomputable def cL (F : Set (Fin 27)) (p : MvPolynomial (Fin 27) ℚ) : ℚ :=
  ∑ s ∈ p.support, if iota s = some F then p.coeff s else 0

theorem cL_eq_of_subset (F : Set (Fin 27)) {p : MvPolynomial (Fin 27) ℚ}
    {T : Finset (Fin 27 →₀ ℕ)} (h : p.support ⊆ T) :
    cL F p = ∑ s ∈ T, if iota s = some F then p.coeff s else 0 := by
  unfold cL
  apply Finset.sum_subset h
  intro s _ hs
  rw [MvPolynomial.notMem_support_iff.1 hs]
  simp

theorem cL_add (F : Set (Fin 27)) (p q : MvPolynomial (Fin 27) ℚ) :
    cL F (p + q) = cL F p + cL F q := by
  rw [cL_eq_of_subset F (support_add (p := p) (q := q)),
    cL_eq_of_subset F (Finset.subset_union_left (s₁ := p.support) (s₂ := q.support)),
    cL_eq_of_subset F (Finset.subset_union_right (s₁ := p.support) (s₂ := q.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [MvPolynomial.coeff_add]

theorem cL_smul (F : Set (Fin 27)) (c : ℚ) (p : MvPolynomial (Fin 27) ℚ) :
    cL F (c • p) = c * cL F p := by
  rw [cL_eq_of_subset F (support_smul (a := c) (f := p)), cL_eq_of_subset F (subset_refl p.support),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [MvPolynomial.coeff_smul]

/-- `cL F` como aplicación lineal. -/
noncomputable def cLm (F : Set (Fin 27)) : MvPolynomial (Fin 27) ℚ →ₗ[ℚ] ℚ where
  toFun := cL F
  map_add' := cL_add F
  map_smul' := cL_smul F

theorem cLm_apply (F : Set (Fin 27)) (p : MvPolynomial (Fin 27) ℚ) : cLm F p = cL F p := rfl

theorem cL_monomial (F : Set (Fin 27)) (s : Fin 27 →₀ ℕ) (c : ℚ) :
    cL F (monomial s c) = if iota s = some F then c else 0 := by
  rw [cL_eq_of_subset F (support_monomial_subset), Finset.sum_singleton, coeff_monomial, if_pos rfl]

/-- Agrupación por flats: si todos los `cL F p` se anulan, cualquier suma ponderada por la imagen
de los monomios se anula. -/
theorem sum_iota_eq_zero {p : MvPolynomial (Fin 27) ℚ} (hp : ∀ F, cL F p = 0)
    {A : Type*} [AddCommGroup A] [Module ℚ A] (N : Option (Set (Fin 27)) → A) (hN : N none = 0) :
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

theorem X_mul_eq_sum (e : Fin 27) (p : MvPolynomial (Fin 27) ℚ) :
    X e * p = ∑ s ∈ p.support, monomial (s + Finsupp.single e 1) (p.coeff s) := by
  conv_lhs => rw [p.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [monomial_add_single, pow_one, mul_comm]

theorem cL_X_mul (F : Set (Fin 27)) (e : Fin 27) {p : MvPolynomial (Fin 27) ℚ}
    (hp : ∀ G, cL G p = 0) : cL F (X e * p) = 0 := by
  let g : Option (Set (Fin 27)) → ℚ := fun o => if fstep e o = some F then 1 else 0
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
noncomputable def IM : Ideal (MvPolynomial (Fin 27) ℚ) where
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

theorem mem_IM {p : MvPolynomial (Fin 27) ℚ} : p ∈ IM ↔ ∀ F, cL F p = 0 := Iff.rfl

theorem sum_filter_eq (p : MvPolynomial (Fin 27) ℚ) (F : Set (Fin 27))
    (P : (Fin 27 →₀ ℕ) → Prop) {_ : DecidablePred P} (h : ∀ s, P s ↔ iota s = some F) :
    ∑ s ∈ p.support with P s, p.coeff s = cL F p := by
  rw [Finset.sum_filter]
  unfold cL
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h' : iota s = some F
  · rw [if_pos ((h s).2 h'), if_pos h']
  · rw [if_neg (fun h'' => h' ((h s).1 h'')), if_neg h']

theorem mem_idealGMA {p : MvPolynomial (Fin 27) ℚ} : p ∈ idealGMA ℚ M ↔ p ∈ IM := by
  refine Iff.trans ?_ mem_IM.symm
  refine forall_congr' fun F => ?_
  exact iff_of_eq (congrArg (· = (0 : ℚ)) (sum_filter_eq p F _ fun s => iota_eq_some.symm))

end Ideal

/-! ## `GMA(M)` es cuadrática -/

section Quad

open MvPolynomial Classical

/-- Ideal generado por las cuádricas de `I_M`. -/
noncomputable def J : Ideal (MvPolynomial (Fin 27) ℚ) :=
  Ideal.span {q | q ∈ idealGMA ℚ M ∧ q.IsHomogeneous 2}

theorem mem_J_of {q : MvPolynomial (Fin 27) ℚ} (h1 : q ∈ IM) (h2 : q.IsHomogeneous 2) : q ∈ J :=
  Ideal.subset_span ⟨mem_idealGMA.2 h1, h2⟩

theorem XX (a b : Fin 27) :
    (X a * X b : MvPolynomial (Fin 27) ℚ) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [monomial_add_single, pow_one]; rfl

theorem isHom_XX (a b : Fin 27) : (X a * X b : MvPolynomial (Fin 27) ℚ).IsHomogeneous 2 :=
  (isHomogeneous_X ℚ a).mul (isHomogeneous_X ℚ b)

theorem cL_XX (F : Set (Fin 27)) (a b : Fin 27) :
    cL F (X a * X b) =
      if iota (Finsupp.single a 1 + Finsupp.single b 1) = some F then 1 else 0 := by
  rw [XX, cL_monomial]

theorem sq_IM (a : Fin 27) : X a * X a ∈ IM := fun F => by
  rw [cL_XX, iota_sq]; simp

theorem binom_IM {a b c d : Fin 27} (hab : a ≠ b) (hcd : c ≠ d)
    (h : lineIdx a b = lineIdx c d) : X a * X b - X c * X d ∈ IM := fun F => by
  rw [← cLm_apply, map_sub, cLm_apply, cLm_apply, cL_XX, cL_XX, iota_pair hab, iota_pair hcd, h,
    sub_self]

theorem sq_mem (a : Fin 27) : X a * X a ∈ J := mem_J_of (sq_IM a) (isHom_XX a a)

theorem binom_mem {a b c d : Fin 27} (hab : a ≠ b) (hcd : c ≠ d)
    (h : lineIdx a b = lineIdx c d) : X a * X b - X c * X d ∈ J :=
  mem_J_of (binom_IM hab hcd h) ((isHom_XX a b).sub (isHom_XX c d))

theorem binom_tp {x y : Fin 27} (h : x ≠ y) : X x * X y - X (tp x y) * X y ∈ J :=
  binom_mem h (tp_ne_right h) (lineIdx_tp h).symm

/-- `x_{tp a b} x_a x_b ∈ J`. -/
theorem tp_mul_mem {a b : Fin 27} (hab : a ≠ b) : X (tp a b) * (X a * X b) ∈ J := by
  have hb : X (tp a b) * X a - X b * X a ∈ J := by
    apply binom_mem (tp_ne_left hab) (Ne.symm hab)
    rw [tp_comm, lineIdx_tp (Ne.symm hab)]
  have := J.add_mem (J.mul_mem_left (X b) hb) (J.mul_mem_left (X a) (sq_mem b))
  convert this using 1; ring

/-- Representante del flat de rango 3 `P`. -/
noncomputable def NP (P : Fin 39) : MvPolynomial (Fin 27) ℚ := X (pt P 0) * X (pt P 1) * X (pt P 3)

/-- Representante del flat total `E`. -/
noncomputable def root : MvPolynomial (Fin 27) ℚ := X 1 * NP 0

theorem stepL_lt {i j k : ℕ} (hi : i < 9) (hj : j < 9) (hk : k < 9) (m : ℕ) :
    (stepL i j k m).1 < 9 ∧ (stepL i j k m).2.1 < 9 ∧ (stepL i j k m).2.2 < 9 := by
  unfold stepL
  split <;> exact ⟨by first | exact tpLN_lt _ _ | assumption,
    by first | exact tpLN_lt _ _ | assumption, by first | exact tpLN_lt _ _ | assumption⟩

theorem moveL_mem (P : Fin 39) {i j k : ℕ} (hi : i < 9) (hj : j < 9) (hk : k < 9)
    (h : noncolLN i j k = true) (m : ℕ) :
    X (pt P i) * X (pt P j) * X (pt P k) -
      X (pt P (stepL i j k m).1) * X (pt P (stepL i j k m).2.1) *
        X (pt P (stepL i j k m).2.2) ∈ J := by
  obtain ⟨hab, hac, hbc, _⟩ := noncol_of_L P hi hj hk h
  match m with
  | 0 =>
    show X (pt P i) * X (pt P j) * X (pt P k) - X (pt P (tpLN i j)) * X (pt P j) * X (pt P k) ∈ J
    have := J.mul_mem_left (X (pt P k)) (binom_tp hab)
    rw [tp_pt P hi hj] at this
    convert this using 1; ring
  | 1 =>
    show X (pt P i) * X (pt P j) * X (pt P k) - X (pt P (tpLN i k)) * X (pt P j) * X (pt P k) ∈ J
    have := J.mul_mem_left (X (pt P j)) (binom_tp hac)
    rw [tp_pt P hi hk] at this
    convert this using 1; ring
  | 2 =>
    show X (pt P i) * X (pt P j) * X (pt P k) - X (pt P i) * X (pt P (tpLN j i)) * X (pt P k) ∈ J
    have := J.mul_mem_left (X (pt P k)) (binom_tp (Ne.symm hab))
    rw [tp_pt P hj hi] at this
    convert this using 1; ring
  | 3 =>
    show X (pt P i) * X (pt P j) * X (pt P k) - X (pt P i) * X (pt P (tpLN j k)) * X (pt P k) ∈ J
    have := J.mul_mem_left (X (pt P i)) (binom_tp hbc)
    rw [tp_pt P hj hk] at this
    convert this using 1; ring
  | 4 =>
    show X (pt P i) * X (pt P j) * X (pt P k) - X (pt P i) * X (pt P j) * X (pt P (tpLN k i)) ∈ J
    have := J.mul_mem_left (X (pt P j)) (binom_tp (Ne.symm hac))
    rw [tp_pt P hk hi] at this
    convert this using 1; ring
  | _ + 5 =>
    show X (pt P i) * X (pt P j) * X (pt P k) - X (pt P i) * X (pt P j) * X (pt P (tpLN k j)) ∈ J
    have := J.mul_mem_left (X (pt P i)) (binom_tp (Ne.symm hbc))
    rw [tp_pt P hk hj] at this
    convert this using 1; ring

theorem tree_memL : ∀ d : ℕ, ∀ i j k : ℕ, i < 9 → j < 9 → k < 9 → trLN i j k / 6 = d →
    noncolLN i j k = true → ∀ P : Fin 39, X (pt P i) * X (pt P j) * X (pt P k) - NP P ∈ J := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i j k hi hj hk hd hnc P
    have hc := chk3 chk_trL hi hj hk
    rw [hnc, Bool.not_true, Bool.false_or] at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      decide_eq_true_eq] at hc
    obtain ⟨h0, h1⟩ := hc
    by_cases hz : trLN i j k / 6 = 0
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0.resolve_left (not_not.2 hz)
      simp [NP]
    · obtain ⟨hnc', hlt⟩ := h1.resolve_left hz
      obtain ⟨hs1, hs2, hs3⟩ := stepL_lt hi hj hk (trLN i j k % 6)
      have h2 := ih _ (by omega) _ _ _ hs1 hs2 hs3 rfl hnc' P
      have h3 := J.add_mem (moveL_mem P hi hj hk hnc (trLN i j k % 6)) h2
      rwa [sub_add_sub_cancel] at h3

/-- Toda terna no colineal es equivalente, módulo `J`, al representante de su plano. -/
theorem triple_mem {a b c : Fin 27} (h : noncol a b c) :
    X a * X b * X c - NP (planeIdx a b c) ∈ J := by
  obtain ⟨haP, hbP, hcP⟩ := plane_mem h
  generalize planeIdx a b c = P at haP hbP hcP ⊢
  obtain ⟨i, hi, rfl⟩ := pt_surj haP
  obtain ⟨j, hj, rfl⟩ := pt_surj hbP
  obtain ⟨k, hk, rfl⟩ := pt_surj hcP
  exact tree_memL _ i j k hi hj hk rfl (noncolLN_of hi hj h) P

theorem line_mul_mem {e : Fin 27} {L : Fin 117} (h : e ∈ lineSet L) :
    X e * (X (lp L) * X (lq L)) ∈ J := by
  simp only [lineSet, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl
  · have := J.mul_mem_left (X (lq L)) (sq_mem (lp L))
    convert this using 1; ring
  · have := J.mul_mem_left (X (lp L)) (sq_mem (lq L))
    convert this using 1; ring
  · exact tp_mul_mem (lp_ne_lq L)

theorem plane_mul_mem {P : Fin 39} {e : Fin 27} (he : onPlane P e) : X e * NP P ∈ J := by
  obtain ⟨k, hk, rfl⟩ := pt_surj he
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ noncolLN k 0 1 = true := by
    interval_cases k <;> decide
  rcases hcases with rfl | rfl | rfl | rfl | hnc
  · have := J.mul_mem_left (X (pt P 1) * X (pt P 3)) (sq_mem (pt P 0))
    convert this using 1; simp only [NP]; ring
  · have := J.mul_mem_left (X (pt P 0) * X (pt P 3)) (sq_mem (pt P 1))
    convert this using 1; simp only [NP]; ring
  · have h2 : pt P 2 = tp (pt P 0) (pt P 1) := by
      rw [tp_pt P (by norm_num) (by norm_num)]; rfl
    have := J.mul_mem_left (X (pt P 3)) (tp_mul_mem (noncol_root P).1)
    rw [← h2] at this
    convert this using 1; simp only [NP]; ring
  · have := J.mul_mem_left (X (pt P 0) * X (pt P 1)) (sq_mem (pt P 3))
    convert this using 1; simp only [NP]; ring
  · have h1 := tree_memL _ k 0 1 hk (by norm_num) (by norm_num) rfl hnc P
    have := J.add_mem (J.mul_mem_left (X (pt P 3)) h1)
      (J.mul_mem_left (X (pt P 0) * X (pt P 1)) (sq_mem (pt P 3)))
    convert this using 1; simp only [NP]; ring

/-- Movimientos del árbol de pares `(P, e)`. -/
def qstep (P : Fin 39) (e : Fin 27) (m : ℕ) : Fin 39 × Fin 27 :=
  match m with
  | 0 => (planeIdx e (pt P 1) (pt P 3), pt P 0)
  | 1 => (planeIdx e (pt P 0) (pt P 3), pt P 1)
  | _ => (planeIdx e (pt P 0) (pt P 1), pt P 3)

theorem qstep_val (P : Fin 39) (e : Fin 27) (m : ℕ) :
    ((qstep P e m).1.val, (qstep P e m).2.val) = qstepN P e m := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem q_facts (P : Fin 39) (e : Fin 27) (he : ¬ onPlane P e) :
    (qN P e / 3 = 0 → P = 0 ∧ e = 1) ∧
    (qN P e / 3 ≠ 0 → ¬ onPlane (qstep P e (qN P e % 3)).1 (qstep P e (qN P e % 3)).2 ∧
      qN (qstep P e (qN P e % 3)).1 (qstep P e (qN P e % 3)).2 / 3 < qN P e / 3) := by
  have hc := chk2 chk_q P.isLt e.isLt
  have he' : onPlaneN P e = false := by simpa [onPlane] using he
  rw [he', Bool.false_or, ← qstep_val] at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq] at hc
  obtain ⟨h0, h1⟩ := hc
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨hP, he1⟩ := h0.resolve_left (not_not.2 hz)
    exact ⟨Fin.ext hP, Fin.ext he1⟩
  · obtain ⟨hout, hlt⟩ := h1.resolve_left hz
    refine ⟨fun h => ?_, hlt⟩
    have h' : onPlaneN (qstep P e (qN P e % 3)).1 (qstep P e (qN P e % 3)).2 = true := h
    rw [h'] at hout
    simp at hout

theorem noncol_out {P : Fin 39} {e : Fin 27} (he : ¬ onPlane P e) {i j : ℕ} (hi : i < 9)
    (hj : j < 9) (hij : i ≠ j) : noncol e (pt P i) (pt P j) := by
  refine ⟨fun h => he (h ▸ pt_mem P hi), fun h => he (h ▸ pt_mem P hj),
    fun h => hij (pt_inj P hi hj h), ?_⟩
  intro h
  apply he
  have : e = tp (pt P i) (pt P j) := by rw [h, tp_comm e, tp_tp]
  rw [this]
  exact plane_tp (pt_mem P hi) (pt_mem P hj)

theorem qmove_mem {P : Fin 39} {e : Fin 27} (he : ¬ onPlane P e) (m : ℕ) :
    X e * NP P - X (qstep P e m).2 * NP (qstep P e m).1 ∈ J := by
  match m with
  | 0 =>
    show X e * NP P - X (pt P 0) * NP (planeIdx e (pt P 1) (pt P 3)) ∈ J
    have := J.mul_mem_left (X (pt P 0))
      (triple_mem (noncol_out he (i := 1) (j := 3) (by norm_num) (by norm_num) (by norm_num)))
    convert this using 1; simp only [NP]; ring
  | 1 =>
    show X e * NP P - X (pt P 1) * NP (planeIdx e (pt P 0) (pt P 3)) ∈ J
    have := J.mul_mem_left (X (pt P 1))
      (triple_mem (noncol_out he (i := 0) (j := 3) (by norm_num) (by norm_num) (by norm_num)))
    convert this using 1; simp only [NP]; ring
  | _ + 2 =>
    show X e * NP P - X (pt P 3) * NP (planeIdx e (pt P 0) (pt P 1)) ∈ J
    have := J.mul_mem_left (X (pt P 3))
      (triple_mem (noncol_out he (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num)))
    convert this using 1; simp only [NP]; ring

theorem qtree_mem : ∀ d : ℕ, ∀ (P : Fin 39) (e : Fin 27), qN P e / 3 = d → ¬ onPlane P e →
    X e * NP P - root ∈ J := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro P e hd he
    obtain ⟨h0, h1⟩ := q_facts P e he
    by_cases hz : qN P e / 3 = 0
    · obtain ⟨rfl, rfl⟩ := h0 hz
      simp [root]
    · obtain ⟨hout, hlt⟩ := h1 hz
      have h2 := ih _ (by omega) _ _ rfl hout
      have h3 := J.add_mem (qmove_mem he (qN P e % 3)) h2
      rwa [sub_add_sub_cancel] at h3

theorem X_mul_root (e : Fin 27) : X e * root ∈ J := by
  by_cases he : onPlane 0 e
  · have := J.mul_mem_left (X 1) (plane_mul_mem he)
    convert this using 1; simp only [root]; ring
  · have h1 := qtree_mem _ 0 e rfl he
    have := J.add_mem (J.mul_mem_left (X 1) h1) (J.mul_mem_left (NP 0) (sq_mem 1))
    convert this using 1; simp only [root]; ring

/-- Forma normal: representante monomial de cada flat. -/
noncomputable def N : Option (Set (Fin 27)) → MvPolynomial (Fin 27) ℚ
  | none => 0
  | some G => if G = ∅ then 1 else if G = Set.univ then root else
      (∑ a : Fin 27, if G = {a} then X a else 0) +
        (∑ L : Fin 117, if G = lineSet L then X (lp L) * X (lq L) else 0) +
          ∑ P : Fin 39, if G = planeSet P then NP P else 0

theorem N_empty : N (some ∅) = 1 := by simp [N]

theorem N_univ : N (some Set.univ) = root := by simp [N]

theorem N_point (a : Fin 27) : N (some {a}) = X a := by
  have h1 : ({a} : Set (Fin 27)) ≠ Set.univ := by
    intro h
    have : (if a = 0 then (1 : Fin 27) else 0) ∈ ({a} : Set (Fin 27)) := h ▸ Set.mem_univ _
    rw [Set.mem_singleton_iff] at this
    split_ifs at this with h' <;> simp_all
  have h2 : ∀ L : Fin 117, ¬ (({a} : Set (Fin 27)) = lineSet L) :=
    fun L h => lineSet_ne_singleton L a h.symm
  have h3 : ∀ P : Fin 39, ¬ (({a} : Set (Fin 27)) = planeSet P) :=
    fun P h => planeSet_ne_singleton P a h.symm
  simp [N, h1, h2, h3]

theorem N_line (L : Fin 117) : N (some (lineSet L)) = X (lp L) * X (lq L) := by
  have h2 : ∀ a : Fin 27, ¬ (lineSet L = {a}) := fun a => lineSet_ne_singleton L a
  have h3 : ∀ P : Fin 39, ¬ (lineSet L = planeSet P) := fun P h => planeSet_ne_lineSet P L h.symm
  simp [N, lineSet_ne_empty, lineSet_ne_univ, h2, h3, lineSet_inj_iff]

theorem N_plane (P : Fin 39) : N (some (planeSet P)) = NP P := by
  have h2 : ∀ a : Fin 27, ¬ (planeSet P = {a}) := fun a => planeSet_ne_singleton P a
  have h3 : ∀ L : Fin 117, ¬ (planeSet P = lineSet L) := fun L => planeSet_ne_lineSet P L
  simp [N, planeSet_ne_empty, planeSet_ne_univ, h2, h3, planeSet_inj_iff]

/-- Valores posibles de `ι`: `none` o un flat (vacío, punto, recta, plano o `E`). -/
def Good : Option (Set (Fin 27)) → Prop
  | none => True
  | some G => G = ∅ ∨ (∃ a, G = {a}) ∨ (∃ L, G = lineSet L) ∨ (∃ P, G = planeSet P) ∨
      G = Set.univ

theorem claimB (o : Option (Set (Fin 27))) (ho : Good o) (e : Fin 27) :
    Good (fstep e o) ∧ X e * N o - N (fstep e o) ∈ J := by
  cases o with
  | none =>
    rw [fstep_none]
    exact ⟨trivial, by simp [N]⟩
  | some G =>
    rcases ho with rfl | ⟨a, rfl⟩ | ⟨L, rfl⟩ | ⟨P, rfl⟩ | rfl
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
      · rw [fstep_line heL, N_line, N_plane]
        refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))), ?_⟩
        have := triple_mem (noncol_of_not_line heL)
        simpa [mul_assoc] using this
    · by_cases heP : e ∈ planeSet P
      · rw [fstep_plane_mem heP, N_plane]
        exact ⟨trivial, by simpa [N] using plane_mul_mem heP⟩
      · rw [fstep_plane heP, N_plane, N_univ]
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), qtree_mem _ P e rfl heP⟩
    · rw [fstep_univ, N_univ]
      exact ⟨trivial, by simpa [N] using X_mul_root e⟩

theorem claimA : ∀ n : ℕ, ∀ s : Fin 27 →₀ ℕ, s.degree = n →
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

theorem IM_le_J {p : MvPolynomial (Fin 27) ℚ} (hp : p ∈ IM) : p ∈ J := by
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

/-! ## El cociclo `φ` sobre `Λ²V ⊗ GMA₂`

`φ` es invariante por traslaciones: `φ(e_x ∧ e_y ⊗ y_L) = T(y - x, L - x)`, con `T` la tabla
`TN - 1`. La condición de cociclo se reduce, por traslación, a `p = 0` (`chk_cyc0`). -/

/-- `φ(e_x ∧ e_y ⊗ y_L)`. -/
def Phi (x y : Fin 27) (L : Fin 117) : ℤ :=
  (TN (vsubN y x) (lnN (vsubN (lp L) x) (vsubN (lq L) x)) : ℤ) - 1

/-- `φ(e_x ∧ e_y ⊗ π(x_p x_q))`. -/
def pl (x y p q : Fin 27) : ℤ := if p = q then 0 else Phi x y (lineIdx p q)

/-- `ψ_e(x_a x_b x_c)` (valor entero). -/
def Tt (e a b c : Fin 27) : ℤ := pl a e b c + pl b e a c + pl c e a b

theorem vec_facts {a t : ℕ} (ha : a < 27) (ht : t < 27) :
    vaddN 0 a = a ∧ vaddN (vsubN a t) t = a ∧ vsubN (vaddN a t) t = a := by
  have h := allB_spec chk_vec a ha
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have h2 := allB_spec h.2 t ht
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨h.1, h2.1, h2.2⟩

theorem sub_shift {y x t : ℕ} (hy : y < 27) (hx : x < 27) (ht : t < 27) :
    vsubN (vaddN y t) (vaddN x t) = vsubN y x := by
  have h := chk3 chk_sub hy hx ht
  simpa using h

theorem pl_eq (x y p q : Fin 27) : pl x y p q = (plN x y p q : ℤ) - 1 := by
  unfold pl plN
  by_cases hpq : p = q
  · simp [hpq]
  · have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    rw [if_neg hpq, if_neg hpq']
    have h := chk3 chk_C2 p.isLt q.isLt x.isLt
    have hb : (p.val == q.val) = false := Bool.eq_false_iff.2 fun h => hpq' (beq_iff_eq.1 h)
    rw [hb, Bool.false_or, beq_iff_eq] at h
    change (TN (vsubN y x) (lnN (vsubN (lpN (lnN p q)) x) (vsubN (lqN (lnN p q)) x)) : ℤ) - 1 =
      (TN (vsubN y x) (lnN (vsubN p x) (vsubN q x)) : ℤ) - 1
    rw [h]

theorem plN_shift {x y p q t : ℕ} (hx : x < 27) (hy : y < 27) (hp : p < 27) (hq : q < 27)
    (ht : t < 27) : plN (vaddN x t) (vaddN y t) (vaddN p t) (vaddN q t) = plN x y p q := by
  unfold plN
  by_cases hpq : p = q
  · subst hpq; simp
  · have hne : vaddN p t ≠ vaddN q t := fun h => hpq (by
      rw [← (vec_facts hp ht).2.2, h, (vec_facts hq ht).2.2])
    rw [if_neg hne, if_neg hpq, sub_shift hy hx ht, sub_shift hp hx ht, sub_shift hq hx ht]

/-- Condición de cociclo `φ(d(e_a ∧ e_b ∧ e_c ⊗ y_p)) = 0`. -/
theorem cycN {a b c p : ℕ} (ha : a < 27) (hb : b < 27) (hc : c < 27) (hp : p < 27) :
    plN b c a p + plN a b c p = plN a c b p + 1 := by
  have h := chk3 chk_cyc0 (vsubN_lt a p) (vsubN_lt b p) (vsubN_lt c p)
  simp only [beq_iff_eq] at h
  have h1 := plN_shift (vsubN_lt b p) (vsubN_lt c p) (vsubN_lt a p) (by norm_num : 0 < 27) hp
  have h2 := plN_shift (vsubN_lt a p) (vsubN_lt b p) (vsubN_lt c p) (by norm_num : 0 < 27) hp
  have h3 := plN_shift (vsubN_lt a p) (vsubN_lt c p) (vsubN_lt b p) (by norm_num : 0 < 27) hp
  rw [(vec_facts ha hp).2.1, (vec_facts hb hp).2.1, (vec_facts hc hp).2.1,
    (vec_facts hp hp).1] at h1 h2 h3
  omega

theorem antiN {x y p q : ℕ} (hx : x < 27) (hy : y < 27) (hp : p < 27) (hq : q < 27) :
    plN x y p q + plN y x p q = 2 := by
  have h := chk3 chk_anti0 (vsubN_lt y x) (vsubN_lt p x) (vsubN_lt q x)
  simp only [beq_iff_eq] at h
  have h1 := plN_shift (by norm_num : 0 < 27) (vsubN_lt y x) (vsubN_lt p x) (vsubN_lt q x) hx
  have h2 := plN_shift (vsubN_lt y x) (by norm_num : 0 < 27) (vsubN_lt p x) (vsubN_lt q x) hx
  rw [(vec_facts hx hx).1, (vec_facts hy hx).2.1, (vec_facts hp hx).2.1,
    (vec_facts hq hx).2.1] at h1 h2
  omega

theorem symN (x y p q : Fin 27) : plN x y p q = plN x y q p := by
  unfold plN
  by_cases hpq : p.val = q.val
  · rw [hpq]
  · rw [if_neg hpq, if_neg (Ne.symm hpq)]
    have h := chk2 chk_ln2 (vsubN_lt p x) (vsubN_lt q x)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1]

/-- Condición de cociclo, en la forma que se usa abajo. -/
theorem coc (e f a b : Fin 27) : Tt e f a b - Tt f e a b = -4 * pl e f a b := by
  simp only [Tt, pl_eq]
  have c1 := cycN a.isLt e.isLt f.isLt b.isLt
  have c2 := cycN b.isLt e.isLt f.isLt a.isLt
  have an := antiN f.isLt e.isLt a.isLt b.isLt
  have sy := symN e f b a
  omega

/-! ## `GMA(M)` no está linealmente presentada -/

section NoLP

open MvPolynomial Classical

/-- `ψ_e(P) = Σ_i Σ_L φ(e_i ∧ e_e ⊗ y_L) · c_L(∂_i P)` (sólo ve la parte de grado 3 de `P`). -/
noncomputable def psiL (e : Fin 27) : MvPolynomial (Fin 27) ℚ →ₗ[ℚ] ℚ :=
  ∑ i : Fin 27, ∑ L : Fin 117, (Phi i e L : ℚ) •
    ((cLm (lineSet L)).comp ((homogeneousComponent 2).comp (pderiv i).toLinearMap))

theorem psi_apply (e : Fin 27) (P : MvPolynomial (Fin 27) ℚ) :
    psiL e P = ∑ i : Fin 27, ∑ L : Fin 117,
      (Phi i e L : ℚ) * cL (lineSet L) (homogeneousComponent 2 (pderiv i P)) := by
  simp [psiL, cLm_apply]

theorem psi_hom {P : MvPolynomial (Fin 27) ℚ} {n : ℕ} (hP : P.IsHomogeneous n) (hn : n ≠ 3)
    (e : Fin 27) : psiL e P = 0 := by
  rw [psi_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun L _ => ?_
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (hP.pderiv (i := i))),
    if_neg (by omega), ← cLm_apply, map_zero, mul_zero]

theorem pderiv_XXX (i a b c : Fin 27) :
    pderiv i (X a * X b * X c : MvPolynomial (Fin 27) ℚ) =
      (if a = i then X b * X c else 0) + (if b = i then X a * X c else 0) +
        (if c = i then X a * X b else 0) := by
  simp only [pderiv_mul, pderiv_X, Pi.single_apply]
  split_ifs <;> ring

theorem sumL (x e p q : Fin 27) :
    ∑ L : Fin 117, (Phi x e L : ℚ) * cL (lineSet L) (X p * X q) = (pl x e p q : ℚ) := by
  simp only [cL_XX]
  by_cases hpq : p = q
  · subst hpq; simp [iota_sq, pl]
  · rw [iota_pair hpq]
    simp [lineSet_inj_iff, pl, hpq]

theorem sumL_ite (x e p q : Fin 27) (P : Prop) [Decidable P] :
    ∑ L : Fin 117, (Phi x e L : ℚ) * cL (lineSet L) (if P then X p * X q else 0) =
      if P then (pl x e p q : ℚ) else 0 := by
  split_ifs
  · exact sumL x e p q
  · simp [← cLm_apply]

theorem psi_X3 (e a b c : Fin 27) : psiL e (X a * X b * X c) = (Tt e a b c : ℚ) := by
  rw [psi_apply]
  have hh : ∀ i, homogeneousComponent 2 (pderiv i (X a * X b * X c : MvPolynomial (Fin 27) ℚ)) =
      pderiv i (X a * X b * X c) := fun i =>
    homogeneousComponent_eq_self ((isHom_XX a b).mul (isHomogeneous_X ℚ c)).pderiv
  simp only [hh]
  simp only [pderiv_XXX, cL_add, mul_add, Finset.sum_add_distrib, sumL_ite]
  simp [Finset.sum_ite_eq, Tt]

/-- `κ_{ef}(y_L) = -4 φ(e_e ∧ e_f ⊗ y_L)`. -/
noncomputable def kap (e f : Fin 27) : Option (Set (Fin 27)) → ℚ
  | none => 0
  | some G => -4 * ∑ L : Fin 117, if G = lineSet L then (Phi e f L : ℚ) else 0

theorem deg_two {s : Fin 27 →₀ ℕ} (hs : s.degree = 2) :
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
  have : t ∈ Set.range (fun a : Fin 27 => Finsupp.single a 1) := by
    rw [Finsupp.range_single_one]; exact ht
  obtain ⟨b, rfl⟩ := this
  exact ⟨b, e, rfl⟩

theorem psi_mono (e f : Fin 27) {s : Fin 27 →₀ ℕ} (hs : s.degree = 2) :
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
theorem psi_cocycle {Q : MvPolynomial (Fin 27) ℚ} (hQ : Q ∈ IM) (hQ2 : Q.IsHomogeneous 2)
    (e f : Fin 27) : psiL e (X f * Q) = psiL f (X e * Q) := by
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
noncomputable def W (q a : Fin m → MvPolynomial (Fin 27) ℚ) : ℚ :=
  ∑ i, ∑ e : Fin 27, psiL e (pderiv e (a i) * q i)

theorem W_add (q a b : Fin m → MvPolynomial (Fin 27) ℚ) : W q (a + b) = W q a + W q b := by
  simp only [W, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem W_zero (q : Fin m → MvPolynomial (Fin 27) ℚ) : W q 0 = 0 := by
  simp [W]

theorem W_smul (q b : Fin m → MvPolynomial (Fin 27) ℚ) (c : MvPolynomial (Fin 27) ℚ) :
    W q (c • b) = ∑ e : Fin 27, psiL e (pderiv e c * ∑ i, b i * q i) +
      ∑ e : Fin 27, psiL e (c * ∑ i, pderiv e (b i) * q i) := by
  have h : ∀ i (e : Fin 27), psiL e (pderiv e ((c • b) i) * q i) =
      psiL e (pderiv e c * (b i * q i)) + psiL e (c * (pderiv e (b i) * q i)) := by
    intro i e
    rw [Pi.smul_apply, smul_eq_mul, pderiv_mul, ← map_add]
    congr 1; ring
  have e1 : ∑ i, ∑ e : Fin 27, psiL e (pderiv e c * (b i * q i)) =
      ∑ e : Fin 27, psiL e (pderiv e c * ∑ i, b i * q i) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, map_sum]
  have e2 : ∑ i, ∑ e : Fin 27, psiL e (c * (pderiv e (b i) * q i)) =
      ∑ e : Fin 27, psiL e (c * ∑ i, pderiv e (b i) * q i) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, map_sum]
  simp only [W, h, Finset.sum_add_distrib, e1, e2]

theorem W_lin_aux (r : Fin 27 → MvPolynomial (Fin 27) ℚ) (hrI : ∀ e, r e ∈ IM)
    (hrH : ∀ e, (r e).IsHomogeneous 2) (hsum : ∑ e, X e * r e = 0) (c : MvPolynomial (Fin 27) ℚ) :
    ∑ e, psiL e (c * r e) = 0 := by
  induction c using MvPolynomial.induction_on' with
  | monomial u a =>
    by_cases hu : u.degree = 1
    · have : u ∈ Set.range (fun f : Fin 27 => Finsupp.single f 1) := by
        rw [Finsupp.range_single_one]; exact hu
      obtain ⟨f, rfl⟩ := this
      have hm : monomial (Finsupp.single f 1) a = a • (X f : MvPolynomial (Fin 27) ℚ) := by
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

theorem W_lin (q : Fin m → MvPolynomial (Fin 27) ℚ) (hq : ∀ i, q i ∈ IM ∧ (q i).IsHomogeneous 2)
    {b : Fin m → MvPolynomial (Fin 27) ℚ} (hb0 : ∑ i, b i * q i = 0)
    (hb1 : ∀ i, (b i).IsHomogeneous 1) (c : MvPolynomial (Fin 27) ℚ) : W q (c • b) = 0 := by
  rw [W_smul, hb0]
  simp only [mul_zero, map_zero, Finset.sum_const_zero, zero_add]
  have hrI : ∀ e : Fin 27, ∑ i, pderiv e (b i) * q i ∈ IM :=
    fun e => IM.sum_mem fun i _ => IM.mul_mem_left _ (hq i).1
  have hrH : ∀ e : Fin 27, (∑ i, pderiv e (b i) * q i).IsHomogeneous 2 := fun e =>
    IsHomogeneous.sum _ _ _ fun i _ => by simpa using ((hb1 i).pderiv (i := e)).mul (hq i).2
  have hsum : ∑ e : Fin 27, X e * ∑ i, pderiv e (b i) * q i = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [← hb0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hb1 i).sum_X_mul_pderiv, one_smul]
  exact W_lin_aux (fun e => ∑ i, pderiv e (b i) * q i) hrI hrH hsum c

theorem W_span (q : Fin m → MvPolynomial (Fin 27) ℚ) (hq : ∀ i, q i ∈ IM ∧ (q i).IsHomogeneous 2)
    {a : Fin m → MvPolynomial (Fin 27) ℚ}
    (ha : a ∈ Submodule.span (MvPolynomial (Fin 27) ℚ)
      {b : Fin m → MvPolynomial (Fin 27) ℚ | ∑ i, b i * q i = 0 ∧ ∀ i, (b i).IsHomogeneous 1}) :
    W q a = 0 := by
  have key : ∀ c : MvPolynomial (Fin 27) ℚ, W q (c • a) = 0 := by
    induction ha using Submodule.span_induction with
    | mem x hx => exact W_lin q hq hx.1 hx.2
    | zero => intro c; rw [smul_zero, W_zero]
    | add x y _ _ hx hy => intro c; rw [smul_add, W_add, hx c, hy c, add_zero]
    | smul d x _ hx => intro c; rw [smul_smul, hx]
  simpa using key 1

/-- `x_e x_l · v(τ)`, con `v(τ)_i = τ_i`. -/
noncomputable def vec (τ : Fin m → ℚ) : Fin m → MvPolynomial (Fin 27) ℚ := fun i => C (τ i)

noncomputable def term (e l : Fin 27) (τ : Fin m → ℚ) : Fin m → MvPolynomial (Fin 27) ℚ :=
  (X e : MvPolynomial (Fin 27) ℚ) • (X l : MvPolynomial (Fin 27) ℚ) • vec τ

theorem sum_C_mul (q : Fin m → MvPolynomial (Fin 27) ℚ) (τ : Fin m → ℚ) :
    ∑ i, C (τ i) * q i = ∑ i, τ i • q i := by
  simp only [C_mul']

theorem term_syz (q : Fin m → MvPolynomial (Fin 27) ℚ) (e l : Fin 27) (τ : Fin m → ℚ) :
    ∑ i, term e l τ i * q i = X e * X l * ∑ i, τ i • q i := by
  rw [← sum_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [term, vec, Pi.smul_apply, smul_eq_mul]
  ring

theorem term_W (q : Fin m → MvPolynomial (Fin 27) ℚ) (e l : Fin 27) (τ : Fin m → ℚ) :
    W q (term e l τ) = psiL e (X l * ∑ i, τ i • q i) + psiL l (X e * ∑ i, τ i • q i) := by
  rw [term, W_smul]
  have h1 : ∑ i, ((X l : MvPolynomial (Fin 27) ℚ) • vec τ) i * q i = X l * ∑ i, τ i • q i := by
    rw [← sum_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [vec, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ g : Fin 27, ∑ i, pderiv g (((X l : MvPolynomial (Fin 27) ℚ) • vec τ) i) * q i =
      if l = g then ∑ i, τ i • q i else 0 := by
    intro g
    simp only [vec, Pi.smul_apply, smul_eq_mul, pderiv_mul, pderiv_X, pderiv_C, mul_zero, add_zero,
      Pi.single_apply]
    split_ifs
    · simp [sum_C_mul]
    · simp
  have h3 : ∀ g : Fin 27, psiL g (pderiv g (X e) * (X l * ∑ i, τ i • q i)) =
      if e = g then psiL g (X l * ∑ i, τ i • q i) else 0 := by
    intro g
    rw [pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have h4 : ∀ g : Fin 27, psiL g (X e * if l = g then ∑ i, τ i • q i else 0) =
      if l = g then psiL g (X e * ∑ i, τ i • q i) else 0 := by
    intro g
    split_ifs <;> simp
  rw [h1]
  simp only [h2, h3, h4, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem psi_b (e l a b c d : Fin 27) :
    psiL e (X l * (X a * X b - X c * X d)) = ((Tt e l a b - Tt e l c d : ℤ) : ℚ) := by
  rw [mul_sub, ← mul_assoc, ← mul_assoc, map_sub, psi_X3, psi_X3]
  push_cast; ring

/-- Valor del funcional sobre la sicigia "prisma": tres rectas paralelas no coplanarias
`{0,1,2}`, `{3,4,5}`, `{9,10,11}`. -/
theorem val24 :
    Tt 3 11 9 0 - Tt 3 11 9 18 + (Tt 11 3 9 0 - Tt 11 3 9 18) +
    (Tt 3 9 11 18 - Tt 3 9 11 1 + (Tt 9 3 11 18 - Tt 9 3 11 1)) +
    (Tt 0 11 9 5 - Tt 0 11 9 25 + (Tt 11 0 9 5 - Tt 11 0 9 25)) +
    (Tt 0 9 11 25 - Tt 0 9 11 3 + (Tt 9 0 11 25 - Tt 9 0 11 3)) +
    (Tt 4 11 9 1 - Tt 4 11 9 20 + (Tt 11 4 9 1 - Tt 11 4 9 20)) +
    (Tt 4 9 11 20 - Tt 4 9 11 2 + (Tt 9 4 11 20 - Tt 9 4 11 2)) +
    (Tt 1 11 9 3 - Tt 1 11 9 24 + (Tt 11 1 9 3 - Tt 11 1 9 24)) +
    (Tt 1 9 11 24 - Tt 1 9 11 4 + (Tt 9 1 11 24 - Tt 9 1 11 4)) +
    (Tt 5 11 9 2 - Tt 5 11 9 19 + (Tt 11 5 9 2 - Tt 11 5 9 19)) +
    (Tt 5 9 11 19 - Tt 5 9 11 0 + (Tt 9 5 11 19 - Tt 9 5 11 0)) +
    (Tt 2 11 9 4 - Tt 2 11 9 26 + (Tt 11 2 9 4 - Tt 11 2 9 26)) +
    (Tt 2 9 11 26 - Tt 2 9 11 5 + (Tt 9 2 11 26 - Tt 9 2 11 5)) = 24 := by
  decide +kernel

theorem notLP : ¬ EsLinealmentePresentada ℚ M := by
  rintro ⟨_, m, q, hq, _, hspan, hsyz⟩
  have hq' : ∀ i, q i ∈ IM ∧ (q i).IsHomogeneous 2 :=
    fun i => ⟨mem_idealGMA.1 (hq i).1, (hq i).2⟩
  have hV : ∀ r : MvPolynomial (Fin 27) ℚ, r ∈ IM → r.IsHomogeneous 2 →
      ∃ τ : Fin m → ℚ, ∑ i, τ i • q i = r := fun r h1 h2 =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hspan r (mem_idealGMA.2 h1) h2)
  have hB : ∀ a b c : Fin 27, a ≠ b → a ≠ c → lineIdx a b = lineIdx a c →
      ∃ τ : Fin m → ℚ, ∑ i, τ i • q i = X a * X b - X a * X c := fun a b c hab hac h =>
    hV _ (binom_IM hab hac h) ((isHom_XX a b).sub (isHom_XX a c))
  obtain ⟨τ1, h1⟩ := hB 9 0 18 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ2, h2⟩ := hB 11 18 1 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ3, h3⟩ := hB 9 5 25 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ4, h4⟩ := hB 11 25 3 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ5, h5⟩ := hB 9 1 20 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ6, h6⟩ := hB 11 20 2 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ7, h7⟩ := hB 9 3 24 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ8, h8⟩ := hB 11 24 4 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ9, h9⟩ := hB 9 2 19 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ10, h10⟩ := hB 11 19 0 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ11, h11⟩ := hB 9 4 26 (by decide) (by decide) (by decide +kernel)
  obtain ⟨τ12, h12⟩ := hB 11 26 5 (by decide) (by decide) (by decide +kernel)
  let A : Fin m → MvPolynomial (Fin 27) ℚ :=
    term 3 11 τ1 + term 3 9 τ2 + term 0 11 τ3 + term 0 9 τ4 + term 4 11 τ5 + term 4 9 τ6 +
      term 1 11 τ7 + term 1 9 τ8 + term 5 11 τ9 + term 5 9 τ10 + term 2 11 τ11 + term 2 9 τ12
  have hsyzA : ∑ i, A i * q i = 0 := by
    simp only [A, Pi.add_apply, add_mul, Finset.sum_add_distrib, term_syz, h1, h2, h3, h4, h5,
      h6, h7, h8, h9, h10, h11, h12]
    ring
  have hW0 : W q A = 0 := W_span q hq' (hsyz A hsyzA)
  have hW24 : W q A = ((24 : ℤ) : ℚ) := by
    simp only [A, W_add, term_W, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, psi_b]
    rw [← val24]
    push_cast
    ring
  rw [hW0] at hW24
  norm_num at hW24

end NoLP

/-! ## Las hipótesis restantes -/

theorem simple (e f : Fin 27) : M.Indep {e, f} := M_indep.2 (ind_pair e f)

theorem sylv : EsSylvester M := by
  intro e f hef
  have h3 : ({e, f, tp e f} : Set (Fin 27)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨e, f, tp e f, hef, (tp_ne_left hef).symm, (tp_ne_right hef).symm, rfl⟩
  refine ⟨{e, f, tp e f}, ?_, h3, by simp, by simp⟩
  rw [Matroid.isCircuit_iff_forall_ssubset]
  refine ⟨?_, ?_⟩
  · rw [Matroid.dep_iff, M_indep, M_E]
    exact ⟨fun h => h.2.1 e (by simp) f (by simp) hef (by simp), Set.subset_univ _⟩
  · intro I hI
    rw [M_indep]
    apply ind_of_ncard_le_two
    have := Set.ncard_lt_ncard hI
    omega

end AG33

theorem refutacion_ag33 : ¬ Conjetura := by
  intro h
  have h1 := h (Fin 27) AG33.M AG33.M_E AG33.simple (by simp) ℚ AG33.quad
  exact AG33.notLP (h1.2 AG33.sylv)

end Conjeturas.Arxiv26090382701
