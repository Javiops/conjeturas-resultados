import Conjeturas.Arxiv26070324303.Enunciado

/-!
# Refutación de `R_k^k(C_n) = n` (arXiv:2607.03243, `conj:spanning.good.cycle`)

* `refutacion : ¬ Conjetura`. Contraejemplo `k = 3`, `n = 4`: se colorean las tres matchings
  perfectas de `K_4` (`{01, 23}`, `{02, 13}`, `{03, 12}`) con los colores `0`, `1`, `2`. La
  coloración es propia, así que en toda copia de `C_4` los 4 vértices son de cambio de color y
  `4 > 3`. Luego `4 ∉ {N | PropiedadRamsey C_4 3 3 N}` y `R_3^3(C_4) ≠ 4`.

* Resultado más fuerte, `numeroRamseyCambios_tres_ne`: para `k = 3` y **todo** `n ≥ 4`,
  `R_3^3(C_n) ≠ n`; por tanto tampoco vale la lectura «para `n` suficientemente grande»
  (`no_eventualmente`). Coloración: los vértices de `K_n` se reparten en 4 partes según su resto
  módulo 4 (tamaños `⌊n/4⌋` o `⌊n/4⌋ + 1`); con las partes etiquetadas por `Z_2^2`, una arista
  dentro de una parte o entre partes que solo difieren en el segundo bit tiene color `0`; si
  difiere solo el primer bit, color `1`; si difieren ambos, color `2`. Para cada color `c` hay un
  invariante `invariante c : Fin 4 → Bool` constante a lo largo de las aristas de color `c`.
  Si un ciclo hamiltoniano tuviera a lo sumo 3 vértices de cambio:
  1. todas las aristas de un mismo color `c` tienen el mismo valor de `invariante c` (si no, los
     comienzos y finales de las rachas de las dos clases dan 4 vértices de cambio distintos);
  2. como el ciclo recorre las 4 partes, se usan los 3 colores y las tres componentes forman una
     estrella de centro `P` (la parte de un vértice de cambio); todos los vértices de cambio están
     en `P`, y las hojas `Q` (color 1) y `R` (color 2) solo tocan aristas de su color, hacia `P`;
  3. contando las aristas de colores 1 y 2 por sus extremos, y usando dos vértices de cambio de
     `P` con una arista de color `0`, sale `|P| ≥ |Q| + |R| + 1`, contra `|P| ≤ |Q| + |R|`.
-/

namespace Conjeturas.Arxiv26070324303

open SimpleGraph Finset

/-- Si `N ≠ 0` no cumple la propiedad, `R_q^k(G) ≠ N` (definido con `sInf`, que vale `0` en el
conjunto vacío). -/
lemma numeroRamseyCambios_ne {V : Type*} (G : SimpleGraph V) (q k N : ℕ) (hN : N ≠ 0)
    (h : ¬ PropiedadRamsey G q k N) : numeroRamseyCambios G q k ≠ N := by
  intro hR
  unfold numeroRamseyCambios at hR
  rcases Set.eq_empty_or_nonempty {N : ℕ | PropiedadRamsey G q k N} with hvac | hne
  · rw [hvac, Nat.sInf_empty] at hR
    exact hN hR.symm
  · have hmem := Nat.sInf_mem hne
    rw [hR] at hmem
    exact h hmem

/-! ### El contraejemplo `k = 3`, `n = 4` -/

/-- Color de la arista `{i, j}` de `K_4`: `{0,1}`, `{2,3}` ↦ `0`; `{0,2}`, `{1,3}` ↦ `1`;
`{0,3}`, `{1,2}` ↦ `2` (las tres matchings perfectas de `K_4`). -/
def colorK4 (i j : Fin 4) : Fin 3 :=
  if i.val + j.val = 3 then 2 else if (i.val + j.val) % 2 = 0 then 1 else 0

lemma colorK4_comm : ∀ i j : Fin 4, colorK4 i j = colorK4 j i := by decide

/-- La coloración es propia: dos aristas distintas con un extremo común `v` tienen colores
distintos. -/
lemma colorK4_propia :
    ∀ v a b : Fin 4, a ≠ v → b ≠ v → a ≠ b → colorK4 v a ≠ colorK4 v b := by
  decide

/-- La 3-coloración de `E(K_4)` dada por `colorK4`. -/
def coloracionK4 : ColoracionAristas 4 3 :=
  fun e => Sym2.lift ⟨colorK4, colorK4_comm⟩ e.val

lemma fin4_add_one_ne_sub_one : ∀ v : Fin 4, v + 1 ≠ v - 1 := by decide

/-- Con la coloración `coloracionK4`, todo vértice de toda copia de `C_4` en `K_4` es de cambio
de color. -/
lemma esVerticeCambioColor_coloracionK4 (f : (cycleGraph 4).Copy (⊤ : SimpleGraph (Fin 4)))
    (v : Fin 4) : EsVerticeCambioColor coloracionK4 f v := by
  have h1 : (cycleGraph 4).Adj v (v + 1) :=
    cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left v 1))
  have h2 : (cycleGraph 4).Adj v (v - 1) :=
    cycleGraph_adj.mpr (Or.inl (sub_sub_cancel v 1))
  refine ⟨v + 1, v - 1, h1, h2, ?_⟩
  change colorK4 (f.toHom v) (f.toHom (v + 1)) ≠ colorK4 (f.toHom v) (f.toHom (v - 1))
  exact colorK4_propia _ _ _ (f.toHom.map_adj h1).ne.symm (f.toHom.map_adj h2).ne.symm
    fun h => fin4_add_one_ne_sub_one v (f.injective h)

/-- `K_4` no tiene la propiedad: con `coloracionK4`, toda copia de `C_4` tiene 4 > 3 vértices de
cambio de color. -/
lemma not_propiedadRamsey_cycleGraph_four : ¬ PropiedadRamsey (cycleGraph 4) 3 3 4 := by
  intro h
  obtain ⟨f, hf⟩ := h coloracionK4
  have hU : {v : Fin 4 | EsVerticeCambioColor coloracionK4 f v} = Set.univ :=
    Set.eq_univ_of_forall (esVerticeCambioColor_coloracionK4 f)
  rw [hU, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hf
  omega

theorem refutacion : ¬ Conjetura := fun h =>
  numeroRamseyCambios_ne _ 3 3 4 (by norm_num) not_propiedadRamsey_cycleGraph_four
    (h 3 4 (by norm_num) (by norm_num))

/-! ### Familia `k = 3`, `n ≥ 4`: coloración por partes -/

/-- Parte de un vértice de `K_n`: su resto módulo 4. -/
def parte {n : ℕ} (v : Fin n) : Fin 4 := ⟨v.val % 4, Nat.mod_lt _ (by norm_num)⟩

lemma parte_eq_iff {n : ℕ} (v : Fin n) (X : Fin 4) : parte v = X ↔ v.val % 4 = X.val := by
  simp [parte, Fin.ext_iff]

/-- Color de una arista entre las partes `X` e `Y` (etiquetas `00, 01, 10, 11` de `Z_2^2`):
`0` si coincide el primer bit (en particular dentro de una parte), `1` si solo difiere el primer
bit, `2` si difieren los dos. Es `(X xor Y) - 1` para `X ≠ Y`. -/
def colorPartes (X Y : Fin 4) : Fin 3 :=
  if X.val / 2 = Y.val / 2 then 0 else if X.val % 2 = Y.val % 2 then 1 else 2

lemma colorPartes_comm : ∀ X Y : Fin 4, colorPartes X Y = colorPartes Y X := by decide

/-- La 3-coloración de `E(K_n)` que da a la arista `{u, v}` el color de las partes de `u`, `v`. -/
def coloracionPartes (n : ℕ) : ColoracionAristas n 3 :=
  fun e => Sym2.lift ⟨fun u v => colorPartes (parte u) (parte v),
    fun _ _ => colorPartes_comm _ _⟩ e.val

/-- `invariante c X`: primer bit de `X` (`c = 0`), segundo bit (`c = 1`) o su suma (`c = 2`).
Es constante a lo largo de las aristas de color `c`; cada color tiene dos componentes, los dos
conjuntos de nivel de `invariante c`. -/
def invariante (c : Fin 3) (X : Fin 4) : Bool :=
  if c.val = 0 then decide (2 ≤ X.val)
  else if c.val = 1 then decide (X.val % 2 = 1)
  else decide (X.val = 1 ∨ X.val = 2)

lemma invariante_colorPartes :
    ∀ X Y : Fin 4, invariante (colorPartes X Y) X = invariante (colorPartes X Y) Y := by
  decide

/-- Dos invariantes distintos determinan la parte. -/
lemma eq_of_invariante : ∀ a b : Fin 3, a ≠ b → ∀ X Y : Fin 4,
    invariante a X = invariante a Y → invariante b X = invariante b Y → X = Y := by
  decide

lemma existe_invariante_distinto :
    ∀ (d : Fin 3) (Y : Fin 4), ∃ X, invariante d X ≠ invariante d Y := by
  decide

/-- La parte opuesta a `P` para los colores `a ≠ b` está, para el tercer color, en la misma
componente que `P`. -/
lemma tercera_componente : ∀ (a b : Fin 3) (P : Fin 4), a ≠ b → ∃ X : Fin 4,
    invariante a X ≠ invariante a P ∧ invariante b X ≠ invariante b P ∧
      ∀ e : Fin 3, e ≠ a → e ≠ b → invariante e X = invariante e P := by
  decide

lemma fin3_casos : ∀ a b e d : Fin 3, a ≠ b → e ≠ a → e ≠ b → d = a ∨ d = b ∨ d = e := by
  decide

/-- La hoja de color 1 de la estrella de centro `P` (`P xor 2`). -/
def hoja1 (P : Fin 4) : Fin 4 := ⟨(P.val + 2) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- La hoja de color 2 de la estrella de centro `P` (`P xor 3`). -/
def hoja2 (P : Fin 4) : Fin 4 := ⟨3 - P.val, by omega⟩

lemma hoja1_ne : ∀ P : Fin 4, P ≠ hoja1 P := by decide

lemma hoja2_ne : ∀ P : Fin 4, P ≠ hoja2 P := by decide

lemma hoja1_invariante :
    ∀ (P : Fin 4) (d : Fin 3), invariante d (hoja1 P) = invariante d P → d = 1 := by
  decide

lemma hoja2_invariante :
    ∀ (P : Fin 4) (d : Fin 3), invariante d (hoja2 P) = invariante d P → d = 2 := by
  decide

lemma arista_hoja1 : ∀ P X Y : Fin 4, colorPartes X Y = 1 → invariante 1 X = invariante 1 P →
    invariante 1 Y = invariante 1 P → (X = P ∧ Y = hoja1 P) ∨ (X = hoja1 P ∧ Y = P) := by
  decide

lemma arista_hoja2 : ∀ P X Y : Fin 4, colorPartes X Y = 2 → invariante 2 X = invariante 2 P →
    invariante 2 Y = invariante 2 P → (X = P ∧ Y = hoja2 P) ∨ (X = hoja2 P ∧ Y = P) := by
  decide

/-! ### Sucesiones cíclicas de partes -/

section Ciclo

variable {n : ℕ} [NeZero n]

/-- Color de la arista entre las posiciones `i` e `i + 1` de un ciclo cuya posición `k` está en
la parte `x k`. -/
def colorArista (x : Fin n → Fin 4) (i : Fin n) : Fin 3 := colorPartes (x i) (x (i + 1))

open Fin.NatCast in
/-- Un subconjunto no vacío y propio del ciclo `Fin n` tiene un elemento cuyo predecesor no está
en él. -/
lemma existe_borde (T : Fin n → Prop) {j j' : Fin n} (hj : T j) (hj' : ¬ T j') :
    ∃ s, T s ∧ ¬ T (s - 1) := by
  by_contra h
  push Not at h
  have key : ∀ k : ℕ, T (j - (k : Fin n)) := by
    intro k
    induction k with
    | zero => simpa using hj
    | succ k ih => rw [Nat.cast_succ, ← sub_sub]; exact h _ ih
  have := key (j - j').val
  rw [Fin.cast_val_eq_self, sub_sub_cancel] at this
  exact hj' this

lemma existe_borde' (T : Fin n → Prop) {j j' : Fin n} (hj : T j) (hj' : ¬ T j') :
    ∃ s, T (s - 1) ∧ ¬ T s := by
  obtain ⟨s, h1, h2⟩ := existe_borde (fun k => ¬ T k) hj' (not_not.mpr hj)
  exact ⟨s, not_not.mp h2, h1⟩

lemma card_filter_add_one (p : Fin n → Prop) [DecidablePred p] :
    (univ.filter fun k => p (k + 1)).card = (univ.filter p).card :=
  Finset.card_equiv (Equiv.addRight 1) (by simp)

lemma invariante_arista (x : Fin n → Fin 4) (k : Fin n) :
    invariante (colorArista x k) (x k) = invariante (colorArista x k) (x (k + 1)) :=
  invariante_colorPartes _ _

lemma invariante_arista_anterior (x : Fin n → Fin 4) (k : Fin n) :
    invariante (colorArista x (k - 1)) (x (k - 1)) =
      invariante (colorArista x (k - 1)) (x k) := by
  unfold colorArista
  rw [sub_add_cancel]
  exact invariante_colorPartes _ _

/-- Con a lo sumo 3 vértices de cambio, todas las aristas de un mismo color `d` están en la misma
componente de ese color. Si no, el comienzo y el final de una racha de cada una de las dos
componentes darían 4 vértices de cambio distintos. -/
lemma invariante_unico (x : Fin n → Fin 4)
    (hS : (univ.filter fun i => colorArista x (i - 1) ≠ colorArista x i).card ≤ 3)
    {d : Fin 3} {i j : Fin n} (hi : colorArista x i = d) (hj : colorArista x j = d) :
    invariante d (x i) = invariante d (x j) := by
  by_contra hne
  have hcomienzo : ∀ {i j : Fin n}, colorArista x i = d → colorArista x j = d →
      invariante d (x i) ≠ invariante d (x j) →
      ∃ s, colorArista x s = d ∧ invariante d (x s) = invariante d (x i) ∧
        colorArista x (s - 1) ≠ d := by
    intro i j hi hj hne
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := existe_borde
      (fun k => colorArista x k = d ∧ invariante d (x k) = invariante d (x i))
      ⟨hi, rfl⟩ (j' := j) (fun h => hne h.2.symm)
    refine ⟨s, hs1, hs2, fun h => hs3 ⟨h, ?_⟩⟩
    have := invariante_arista_anterior x s
    rw [h] at this
    rw [this, hs2]
  have hfin : ∀ {i j : Fin n}, colorArista x i = d → colorArista x j = d →
      invariante d (x i) ≠ invariante d (x j) →
      ∃ t, colorArista x (t - 1) = d ∧ invariante d (x (t - 1)) = invariante d (x i) ∧
        colorArista x t ≠ d := by
    intro i j hi hj hne
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := existe_borde'
      (fun k => colorArista x k = d ∧ invariante d (x k) = invariante d (x i))
      ⟨hi, rfl⟩ (j' := j) (fun h => hne h.2.symm)
    refine ⟨t, ht1, ht2, fun h => ht3 ⟨h, ?_⟩⟩
    have := invariante_arista_anterior x t
    rw [ht1] at this
    rw [← this, ht2]
  obtain ⟨s1, hs1c, hs1v, hs1n⟩ := hcomienzo hi hj hne
  obtain ⟨s2, hs2c, hs2v, hs2n⟩ := hcomienzo hj hi (Ne.symm hne)
  obtain ⟨t1, ht1c, ht1v, ht1n⟩ := hfin hi hj hne
  obtain ⟨t2, ht2c, ht2v, ht2n⟩ := hfin hj hi (Ne.symm hne)
  have hsub : ({s1, s2, t1, t2} : Finset (Fin n)) ⊆
      univ.filter fun i => colorArista x (i - 1) ≠ colorArista x i := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hk with rfl | rfl | rfl | rfl
    · rw [hs1c]; exact hs1n
    · rw [hs2c]; exact hs2n
    · rw [ht1c]; exact fun h => ht1n h.symm
    · rw [ht2c]; exact fun h => ht2n h.symm
  have h12 : s1 ≠ s2 := fun h => hne (by rw [← hs1v, ← hs2v, h])
  have h34 : t1 ≠ t2 := fun h => hne (by rw [← ht1v, ← ht2v, h])
  have h13 : s1 ≠ t1 := fun h => ht1n (by rw [← h]; exact hs1c)
  have h14 : s1 ≠ t2 := fun h => ht2n (by rw [← h]; exact hs1c)
  have h23 : s2 ≠ t1 := fun h => ht1n (by rw [← h]; exact hs2c)
  have h24 : s2 ≠ t2 := fun h => ht2n (by rw [← h]; exact hs2c)
  have hm1 : s1 ∉ ({s2, t1, t2} : Finset (Fin n)) := by simp [h12, h13, h14]
  have hm2 : s2 ∉ ({t1, t2} : Finset (Fin n)) := by simp [h23, h24]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
    Finset.card_pair h34] at hcard
  omega

omit [NeZero n] in
lemma tres_clases (F : Finset (Fin n)) (g : Fin n → Fin 3) {s : Fin n} (hs : s ∈ F)
    (hs0 : g s = 0) :
    (F.filter fun k => g k = 1).card + (F.filter fun k => g k = 2).card + 1 ≤ F.card := by
  have hdisj : Disjoint (F.filter fun k => g k = 1) (F.filter fun k => g k = 2) := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hsub : (F.filter fun k => g k = 1) ∪ (F.filter fun k => g k = 2) ⊆ F.erase s := by
    intro k hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hk
    rw [Finset.mem_erase]
    rcases hk with ⟨hkF, hk⟩ | ⟨hkF, hk⟩
    · refine ⟨fun h => ?_, hkF⟩
      rw [h, hs0] at hk
      exact absurd hk (by decide)
    · refine ⟨fun h => ?_, hkF⟩
      rw [h, hs0] at hk
      exact absurd hk (by decide)
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hs] at h
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨s, hs⟩
  omega

/-- Si todas las aristas de color `col` unen `P` con `Q` y los vértices de `Q` solo tocan aristas
de color `col`, contar esas aristas por su extremo en `Q` y por su extremo en `P` da
`2 |Q| = #{k ∈ P | arista k de color col} + #{k ∈ P | arista k - 1 de color col}`. -/
lemma conteo_hoja (x : Fin n → Fin 4) (P Q : Fin 4) (hPQ : P ≠ Q) (col : Fin 3)
    (h1 : ∀ k, x k = Q → colorArista x k = col ∧ colorArista x (k - 1) = col)
    (h2 : ∀ k, colorArista x k = col →
      (x k = P ∧ x (k + 1) = Q) ∨ (x k = Q ∧ x (k + 1) = P)) :
    2 * (univ.filter fun k => x k = Q).card =
      ((univ.filter fun k => x k = P).filter fun k => colorArista x k = col).card +
      ((univ.filter fun k => x k = P).filter fun k => colorArista x (k - 1) = col).card := by
  -- Conteo de las aristas de color `col` por su extremo en `Q`.
  have eQ1 : ((univ.filter fun k => colorArista x k = col).filter fun k => x k = Q) =
      univ.filter fun k => x k = Q := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨(h1 k h).1, h⟩⟩
  have eQ2 : ((univ.filter fun k => colorArista x k = col).filter fun k => ¬ x k = Q) =
      univ.filter fun k => x (k + 1) = Q ∧ colorArista x (k + 1 - 1) = col := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_right]
    constructor
    · rintro ⟨hc, hq⟩
      rcases h2 k hc with ⟨_, h⟩ | ⟨h, _⟩
      · exact ⟨h, hc⟩
      · exact absurd h hq
    · rintro ⟨hq, hc⟩
      refine ⟨hc, fun h => ?_⟩
      rcases h2 k hc with ⟨h', _⟩ | ⟨_, h'⟩
      · exact hPQ (h'.symm.trans h)
      · exact hPQ (h'.symm.trans hq)
  have eQ3 : (univ.filter fun k => x k = Q ∧ colorArista x (k - 1) = col) =
      univ.filter fun k => x k = Q := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, (h1 k h).2⟩⟩
  have hQ := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun k => colorArista x k = col) (fun k => x k = Q)
  rw [eQ1, eQ2, card_filter_add_one (fun k => x k = Q ∧ colorArista x (k - 1) = col), eQ3] at hQ
  -- Conteo de las mismas aristas por su extremo en `P`.
  have eP1 : ((univ.filter fun k => colorArista x k = col).filter fun k => x k = P) =
      (univ.filter fun k => x k = P).filter fun k => colorArista x k = col := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have eP2 : ((univ.filter fun k => colorArista x k = col).filter fun k => ¬ x k = P) =
      univ.filter fun k => x (k + 1) = P ∧ colorArista x (k + 1 - 1) = col := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_right]
    constructor
    · rintro ⟨hc, hp⟩
      rcases h2 k hc with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h hp
      · exact ⟨h, hc⟩
    · rintro ⟨hp, hc⟩
      refine ⟨hc, fun h => ?_⟩
      rcases h2 k hc with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hPQ (hp.symm.trans h')
      · exact hPQ (h.symm.trans h')
  have eP3 : (univ.filter fun k => x k = P ∧ colorArista x (k - 1) = col) =
      (univ.filter fun k => x k = P).filter fun k => colorArista x (k - 1) = col := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hP := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun k => colorArista x k = col) (fun k => x k = P)
  rw [eP1, eP2, card_filter_add_one (fun k => x k = P ∧ colorArista x (k - 1) = col), eP3] at hP
  omega

/-- Núcleo combinatorio: una sucesión cíclica de partes que recorre las 4 partes, con tamaños
que cumplen `|P| ≤ |Q| + |R|`, tiene al menos 4 posiciones donde cambia el color. -/
theorem cuatro_cambios (x : Fin n → Fin 4) (hcob : ∀ X, ∃ i, x i = X)
    (hbal : ∀ P Q R : Fin 4, (univ.filter fun i => x i = P).card ≤
      (univ.filter fun i => x i = Q).card + (univ.filter fun i => x i = R).card) :
    4 ≤ (univ.filter fun i => colorArista x (i - 1) ≠ colorArista x i).card := by
  by_contra hlt
  have hS : (univ.filter fun i => colorArista x (i - 1) ≠ colorArista x i).card ≤ 3 := by
    omega
  have uniq : ∀ {d : Fin 3} {i j : Fin n}, colorArista x i = d → colorArista x j = d →
      invariante d (x i) = invariante d (x j) := fun hi hj => invariante_unico x hS hi hj
  -- 1. Hay un vértice de cambio `s0`.
  obtain ⟨s0, hs0⟩ : ∃ s0, colorArista x (s0 - 1) ≠ colorArista x s0 := by
    by_contra hno
    push Not at hno
    have hconst : ∀ k, colorArista x k = colorArista x 0 := by
      intro k
      by_contra hk
      obtain ⟨s, hs1, hs2⟩ :=
        existe_borde (fun k => colorArista x k = colorArista x 0) (j := 0) rfl hk
      exact hs2 ((hno s).trans hs1)
    obtain ⟨X, hX⟩ := existe_invariante_distinto (colorArista x 0) (x 0)
    obtain ⟨j, rfl⟩ := hcob X
    exact hX (uniq (hconst j) rfl)
  -- 2. Las componentes usadas forman una estrella de centro `P = x s0`.
  obtain ⟨a, ha⟩ : ∃ a, colorArista x (s0 - 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, colorArista x s0 = b := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, x s0 = P := ⟨_, rfl⟩
  have hab : a ≠ b := by rw [← ha, ← hb]; exact hs0
  have hPa : invariante a (x (s0 - 1)) = invariante a P := by
    have := invariante_arista_anterior x s0
    rw [ha, hP] at this
    exact this
  have hPb : invariante b (x s0) = invariante b P := by rw [hP]
  obtain ⟨X, hXa, hXb, hXe⟩ := tercera_componente a b P hab
  obtain ⟨j, hj⟩ := hcob X
  obtain ⟨e, he⟩ : ∃ e, colorArista x j = e := ⟨_, rfl⟩
  have hea : e ≠ a := by
    intro h
    rw [h] at he
    apply hXa
    rw [← hj, uniq he ha, hPa]
  have heb : e ≠ b := by
    intro h
    rw [h] at he
    apply hXb
    rw [← hj, uniq he hb, hPb]
  have hPe : invariante e (x j) = invariante e P := by rw [hj]; exact hXe e hea heb
  have hstar : ∀ k, invariante (colorArista x k) (x k) = invariante (colorArista x k) P := by
    intro k
    rcases fin3_casos a b e (colorArista x k) hab hea heb with h | h | h
    · rw [h, uniq h ha, hPa]
    · rw [h, uniq h hb, hPb]
    · rw [h, uniq h he, hPe]
  have hstar' : ∀ k, invariante (colorArista x (k - 1)) (x k) =
      invariante (colorArista x (k - 1)) P := by
    intro k
    rw [← invariante_arista_anterior x k]
    exact hstar (k - 1)
  have hcambio : ∀ k, colorArista x (k - 1) ≠ colorArista x k → x k = P := fun k hk =>
    eq_of_invariante _ _ hk (x k) P (hstar' k) (hstar k)
  have husado : ∀ d : Fin 3, ∃ k, colorArista x k = d := by
    intro d
    rcases fin3_casos a b e d hab hea heb with rfl | rfl | rfl
    · exact ⟨s0 - 1, ha⟩
    · exact ⟨s0, hb⟩
    · exact ⟨j, he⟩
  -- 3. Las hojas de colores 1 y 2 solo tocan aristas de su color, que van a `P`.
  have hQ1 : ∀ k, x k = hoja1 P → colorArista x k = 1 ∧ colorArista x (k - 1) = 1 := by
    intro k hk
    constructor
    · apply hoja1_invariante P; rw [← hk]; exact hstar k
    · apply hoja1_invariante P; rw [← hk]; exact hstar' k
  have hQ2 : ∀ k, colorArista x k = 1 →
      (x k = P ∧ x (k + 1) = hoja1 P) ∨ (x k = hoja1 P ∧ x (k + 1) = P) := by
    intro k hk
    have h1 := hstar k
    have h2 := (invariante_arista x k).symm.trans (hstar k)
    rw [hk] at h1 h2
    exact arista_hoja1 P (x k) (x (k + 1)) hk h1 h2
  have hR1 : ∀ k, x k = hoja2 P → colorArista x k = 2 ∧ colorArista x (k - 1) = 2 := by
    intro k hk
    constructor
    · apply hoja2_invariante P; rw [← hk]; exact hstar k
    · apply hoja2_invariante P; rw [← hk]; exact hstar' k
  have hR2 : ∀ k, colorArista x k = 2 →
      (x k = P ∧ x (k + 1) = hoja2 P) ∨ (x k = hoja2 P ∧ x (k + 1) = P) := by
    intro k hk
    have h1 := hstar k
    have h2 := (invariante_arista x k).symm.trans (hstar k)
    rw [hk] at h1 h2
    exact arista_hoja2 P (x k) (x (k + 1)) hk h1 h2
  -- 4. Dos vértices de cambio (en `P`) con una arista de color 0: el comienzo y el final de una
  -- racha de color 0.
  obtain ⟨k0, hk0⟩ := husado 0
  obtain ⟨k1, hk1⟩ := husado 1
  have hk1' : ¬ colorArista x k1 = 0 := by rw [hk1]; decide
  obtain ⟨s, hs1, hs2⟩ := existe_borde (fun k => colorArista x k = 0) hk0 hk1'
  obtain ⟨t, ht1, ht2⟩ := existe_borde' (fun k => colorArista x k = 0) hk0 hk1'
  have hsP : x s = P := hcambio s (fun h => hs2 (h.trans hs1))
  have htP : x t = P := hcambio t (fun h => ht2 (h.symm.trans ht1))
  -- 5. Conteo: `2 |Q| + 2 |R| + 2 ≤ 2 |P|`, contra `|P| ≤ |Q| + |R|`.
  have hc1 := conteo_hoja x P (hoja1 P) (hoja1_ne P) 1 hQ1 hQ2
  have hc2 := conteo_hoja x P (hoja2 P) (hoja2_ne P) 2 hR1 hR2
  have hd1 := tres_clases (univ.filter fun k => x k = P) (colorArista x) (s := s)
    (by simp [hsP]) hs1
  have hd2 := tres_clases (univ.filter fun k => x k = P) (fun k => colorArista x (k - 1))
    (s := t) (by simp [htP]) ht1
  have hb := hbal P (hoja1 P) (hoja2 P)
  omega

end Ciclo

/-! ### Tamaños de las partes -/

/-- Cada parte tiene `⌊n/4⌋` o `⌊n/4⌋ + 1` vértices. -/
lemma tamano_parte {n : ℕ} (hn : 4 ≤ n) (X : Fin 4) :
    n / 4 ≤ (univ.filter fun v : Fin n => parte v = X).card ∧
      (univ.filter fun v : Fin n => parte v = X).card ≤ n / 4 + 1 := by
  have hX := X.isLt
  constructor
  · have := Finset.card_le_card_of_injOn (s := Finset.range (n / 4))
      (t := univ.filter fun v : Fin n => parte v = X)
      (fun j => (⟨(4 * j + X.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) ?_ ?_
    · simpa using this
    · intro j hj
      simp only [Finset.coe_range, Set.mem_Iio] at hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, parte_eq_iff]
      rw [Nat.mod_eq_of_lt (show 4 * j + X.val < n by omega)]
      omega
    · intro j hj j' hj' h
      simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
      simp only [Fin.mk.injEq] at h
      rw [Nat.mod_eq_of_lt (show 4 * j + X.val < n by omega),
        Nat.mod_eq_of_lt (show 4 * j' + X.val < n by omega)] at h
      omega
  · have := Finset.card_le_card_of_injOn (s := univ.filter fun v : Fin n => parte v = X)
      (t := Finset.range (n / 4 + 1)) (fun v => v.val / 4) ?_ ?_
    · simpa using this
    · intro v _
      simp only [Finset.coe_range, Set.mem_Iio]
      have := v.isLt
      omega
    · intro v hv w hw h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        parte_eq_iff] at hv hw
      simp only at h
      exact Fin.ext (by omega)

/-- Partes equilibradas: `|P| ≤ ⌊n/4⌋ + 1 ≤ 2 ⌊n/4⌋ ≤ |Q| + |R|` para `n ≥ 4`. -/
lemma balance_partes {n : ℕ} (hn : 4 ≤ n) (P Q R : Fin 4) :
    (univ.filter fun v : Fin n => parte v = P).card ≤
      (univ.filter fun v : Fin n => parte v = Q).card +
        (univ.filter fun v : Fin n => parte v = R).card := by
  have hP := tamano_parte hn P
  have hQ := tamano_parte hn Q
  have hR := tamano_parte hn R
  have : 1 ≤ n / 4 := by omega
  omega

/-! ### Copias de `C_n` en `K_n` -/

lemma adj_ciclo_iff {m : ℕ} (u v : Fin (m + 2)) :
    (cycleGraph (m + 2)).Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
  rw [cycleGraph_adj]
  constructor
  · rintro (h | h)
    · right; rw [← h, sub_sub_cancel]
    · left; rw [← h, add_sub_cancel]
  · rintro (rfl | rfl)
    · right; exact add_sub_cancel_left u 1
    · left; exact sub_sub_cancel u 1

/-- En una copia `f` de `C_n` en `K_n`, el vértice `i` es de cambio de color para
`coloracionPartes` si y solo si las aristas `{f (i-1), f i}` y `{f i, f (i+1)}` tienen colores
distintos. -/
lemma esVerticeCambioColor_iff_partes {m : ℕ}
    (f : (cycleGraph (m + 2)).Copy (⊤ : SimpleGraph (Fin (m + 2)))) (i : Fin (m + 2)) :
    EsVerticeCambioColor (coloracionPartes (m + 2)) f i ↔
      colorArista (fun k => parte (f k)) (i - 1) ≠ colorArista (fun k => parte (f k)) i := by
  have hc : ∀ a, (cycleGraph (m + 2)).Adj i a →
      colorPartes (parte (f i)) (parte (f a)) = colorArista (fun k => parte (f k)) i ∨
      colorPartes (parte (f i)) (parte (f a)) = colorArista (fun k => parte (f k)) (i - 1) := by
    intro a ha
    rcases (adj_ciclo_iff i a).mp ha with rfl | rfl
    · exact Or.inl rfl
    · right
      change colorPartes (parte (f i)) (parte (f (i - 1))) =
        colorPartes (parte (f (i - 1))) (parte (f (i - 1 + 1)))
      rw [sub_add_cancel]
      exact colorPartes_comm _ _
  constructor
  · rintro ⟨a, b, ha, hb, hne⟩
    change colorPartes (parte (f i)) (parte (f a)) ≠ colorPartes (parte (f i)) (parte (f b))
      at hne
    intro heq
    apply hne
    rcases hc a ha with h1 | h1 <;> rcases hc b hb with h2 | h2 <;> rw [h1, h2]
    · exact heq.symm
    · exact heq
  · intro hne
    refine ⟨i - 1, i + 1, (adj_ciclo_iff i _).mpr (Or.inr rfl),
      (adj_ciclo_iff i _).mpr (Or.inl rfl), ?_⟩
    change colorPartes (parte (f i)) (parte (f (i - 1))) ≠
      colorPartes (parte (f i)) (parte (f (i + 1)))
    have h := hne
    simp only [colorArista, sub_add_cancel] at h
    rwa [colorPartes_comm (parte (f (i - 1)))] at h

/-- Para todo `n ≥ 4`, con `coloracionPartes n` toda copia de `C_n` en `K_n` tiene al menos
4 vértices de cambio de color. -/
theorem no_propiedadRamsey_tres (n : ℕ) (hn : 4 ≤ n) :
    ¬ PropiedadRamsey (cycleGraph n) 3 3 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro h
  obtain ⟨f, hf⟩ := h (coloracionPartes (m + 2))
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp f.injective
  have hset : {v : Fin (m + 2) | EsVerticeCambioColor (coloracionPartes (m + 2)) f v} =
      ↑(univ.filter fun i => colorArista (fun k => parte (f k)) (i - 1) ≠
        colorArista (fun k => parte (f k)) i) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    exact esVerticeCambioColor_iff_partes f i
  rw [hset, Set.ncard_coe_finset] at hf
  have hcob : ∀ X : Fin 4, ∃ i, parte (f i) = X := by
    intro X
    obtain ⟨i, hi⟩ := hsurj ⟨X.val, by omega⟩
    refine ⟨i, ?_⟩
    rw [hi, parte_eq_iff]
    exact Nat.mod_eq_of_lt X.isLt
  have hcard : ∀ X : Fin 4, (univ.filter fun i => parte (f i) = X).card =
      (univ.filter fun v : Fin (m + 2) => parte v = X).card := fun X =>
    Finset.card_equiv (Equiv.ofBijective f ⟨f.injective, hsurj⟩) fun i => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl
  have hbal : ∀ P Q R : Fin 4, (univ.filter fun i => parte (f i) = P).card ≤
      (univ.filter fun i => parte (f i) = Q).card +
        (univ.filter fun i => parte (f i) = R).card := by
    intro P Q R
    rw [hcard, hcard, hcard]
    exact balance_partes hn P Q R
  have := cuatro_cambios (fun k => parte (f k)) hcob hbal
  omega

/-- Para `k = 3` y todo `n ≥ 4`, `R_3^3(C_n) ≠ n`. -/
theorem numeroRamseyCambios_tres_ne (n : ℕ) (hn : 4 ≤ n) :
    numeroRamseyCambios (cycleGraph n) 3 3 ≠ n :=
  numeroRamseyCambios_ne _ 3 3 n (by omega) (no_propiedadRamsey_tres n hn)

/-- Tampoco vale la lectura «para `n` suficientemente grande»: con `k = 3` no existe `n₀` tal
que `R_3^3(C_n) = n` para todo `n ≥ n₀`. -/
theorem no_eventualmente :
    ¬ ∃ n₀ : ℕ, ∀ n ≥ n₀, numeroRamseyCambios (cycleGraph n) 3 3 = n := by
  rintro ⟨n₀, h⟩
  exact numeroRamseyCambios_tres_ne (max n₀ 4) (le_max_right _ _) (h _ (le_max_left _ _))

end Conjeturas.Arxiv26070324303
