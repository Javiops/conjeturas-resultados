import Conjeturas.Arxiv26071291202.Enunciado

/-!
# Teorema de tipo Hilton–Milner para conjuntos `s`-estables (arXiv 2607.12912)

Se demuestra `Conjetura` (versión asintótica) con el umbral explícito
`N = umbral s k = k (k³ + k (k + 8s) + 4 s k²) + (4s + 1) k + k + 8`, siguiendo `prueba.md`:

1. `Lejos`, `cerca`: la estabilidad par a par; `card_cerca_le`: hay a lo sumo `4s` puntos a
   distancia cíclica `< s` de uno dado (cota más grosera que `2(s - 1)`; sólo cambia constantes).
2. `card_filter_superset`: hay `C(n - t, k - t)` `k`-conjuntos que contienen un `t`-conjunto fijo.
3. `extension_voraz` (Lema 0) y `existe_maximal` (extensión a una familia intersecante maximal).
4. `pares_cubiertas_se_cortan` (Lema 2) y `card_familia_pares_le` (Lema 7: estrella o triángulo).
5. `caso_estrella` (Lema 3): si `x` está en `k` 2-cubiertas útiles, `𝓕 ⊆ 𝓕_{s,k}(x, Y)`.
6. `cota_arbol` (Lema 1): `|𝓕| ≤ ∑_{T ∈ U} N(T) + k³ C(n - 3, k - 3)`.
7. `cota_inferior` (Lema 4 con un conjunto prohibido `Z`): hay al menos
   `C(n-2, k-2) - (|Z| + 8s) C(n-3, k-3) - 4 s n C(n-4, k-4)` conjuntos estables que contienen
   `{x, y}` (par útil) y no cortan a `Z`.
8. `aritmetica` (Lema 6) y `teorema` (casos A y B).

Diferencias con `prueba.md`: las constantes son más groseras (el umbral es mayor que `N₀(s, k)`);
`Y₀` se construye por extensión voraz de `{x₀}` a un conjunto estable de tamaño `k + 1` en lugar de
tomar `{s, 2s, …, ks}`; y la cota inferior de `|𝓕_{s,k}(x₀, Y₀)|` usa la unión disjunta de los
`A'_y = {G : x₀, y ∈ G, G ∩ Y₀ = {y}}` en lugar de Bonferroni (Lema 5). No se usan las hipótesis
`s ≥ 2` ni `τ(𝓕) ≥ 2` (basta «no estrella»). Todo lo comprueba el kernel, sin evaluación nativa.
-/

namespace Conjeturas.Arxiv26071291202

open Finset

namespace HM

/-! ## 1. Distancia cíclica -/

/-- `a` y `b` están a distancia cíclica al menos `s` (o son iguales). -/
def Lejos (n s : ℕ) (a b : Fin n) : Prop :=
  ((a : ℕ) < b → s ≤ (b : ℕ) - a ∧ s ≤ n + a - b) ∧ ((b : ℕ) < a → s ≤ (a : ℕ) - b ∧ s ≤ n + b - a)

instance (n s : ℕ) : DecidableRel (Lejos n s) := fun a b => by unfold Lejos; infer_instance

lemma lejos_comm {n s : ℕ} {a b : Fin n} : Lejos n s a b ↔ Lejos n s b a := by
  unfold Lejos
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩

lemma lejos_self (n s : ℕ) (a : Fin n) : Lejos n s a a := by
  simp [Lejos]

lemma esEstable_iff {n s : ℕ} {S : Finset (Fin n)} :
    EsEstable n s S ↔ ∀ a ∈ S, ∀ b ∈ S, Lejos n s a b := by
  constructor
  · intro h a ha b hb
    exact ⟨fun hab => h a ha b hb hab, fun hba => h b hb a ha hba⟩
  · intro h i hi j hj hij
    exact (h i hi j hj).1 hij

lemma mem_estables {n k s : ℕ} {G : Finset (Fin n)} :
    G ∈ estables n k s ↔ G.card = k ∧ ∀ a ∈ G, ∀ b ∈ G, Lejos n s a b := by
  simp [estables, mem_powersetCard, esEstable_iff]

/-- Los puntos a distancia cíclica menor que `s` de `a` (no incluye a `a`). -/
def cerca (n s : ℕ) (a : Fin n) : Finset (Fin n) := univ.filter fun b => ¬ Lejos n s a b

lemma mem_cerca {n s : ℕ} {a b : Fin n} : b ∈ cerca n s a ↔ ¬ Lejos n s a b := by
  simp [cerca]

lemma card_cerca_le (n s : ℕ) (a : Fin n) : (cerca n s a).card ≤ 4 * s := by
  have hsub : (cerca n s a).map Fin.valEmbedding ⊆
      Ioo (a : ℕ) (a + s) ∪ Ioo (n + a - s) n ∪ Ico (a + 1 - s) a ∪ range (a + s - n) := by
    intro b hb
    simp only [mem_map, mem_cerca, Fin.valEmbedding_apply] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    have ha := a.isLt
    have hb' := b.isLt
    simp only [Lejos, not_and_or, not_imp] at hb
    simp only [mem_union, mem_Ioo, mem_Ico, mem_range]
    omega
  have h1 := card_union_le (Ioo (a : ℕ) (a + s) ∪ Ioo (n + a - s) n ∪ Ico (a + 1 - s) a)
    (range (a + s - n))
  have h2 := card_union_le (Ioo (a : ℕ) (a + s) ∪ Ioo (n + a - s) n) (Ico (a + 1 - s) a)
  have h3 := card_union_le (Ioo (a : ℕ) (a + s)) (Ioo (n + a - s) n)
  have h4 := card_le_card hsub
  rw [card_map] at h4
  simp only [Nat.card_Ioo, Nat.card_Ico, card_range] at h1 h2 h3
  have ha := a.isLt
  omega

/-! ## 2. Conteo de `k`-conjuntos que contienen a un conjunto dado -/

lemma card_filter_superset (n k : ℕ) (T : Finset (Fin n)) (hT : T.card ≤ k) :
    ((powersetCard k (univ : Finset (Fin n))).filter fun G => T ⊆ G).card =
      (n - T.card).choose (k - T.card) := by
  have himg : (powersetCard k (univ : Finset (Fin n))).filter (fun G => T ⊆ G) =
      (powersetCard (k - T.card) (univ \ T)).image fun R => R ∪ T := by
    ext G
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨hG, hTG⟩
      refine ⟨G \ T, ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩, sdiff_union_of_subset hTG⟩
      rw [card_sdiff_of_subset hTG, hG]
    · rintro ⟨R, ⟨hR, hRc⟩, rfl⟩
      refine ⟨?_, subset_union_right⟩
      have hdis : Disjoint R T := disjoint_of_subset_left hR sdiff_disjoint
      rw [card_union_of_disjoint hdis, hRc]
      omega
  rw [himg, card_image_of_injOn, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_fin]
  intro R₁ hR₁ R₂ hR₂ h
  simp only [mem_coe, mem_powersetCard] at hR₁ hR₂
  have h₁ : Disjoint R₁ T := disjoint_of_subset_left hR₁.1 sdiff_disjoint
  have h₂ : Disjoint R₂ T := disjoint_of_subset_left hR₂.1 sdiff_disjoint
  have := congrArg (· \ T) h
  simp only at this
  rwa [union_sdiff_cancel_right h₁, union_sdiff_cancel_right h₂] at this

lemma card_estables_superset_le {n k s : ℕ} (T : Finset (Fin n)) (hT : T.card ≤ k) :
    ((estables n k s).filter fun G => T ⊆ G).card ≤ (n - T.card).choose (k - T.card) := by
  rw [← card_filter_superset n k T hT]
  apply card_le_card
  intro G hG
  simp only [estables, mem_filter] at hG ⊢
  exact ⟨hG.1.1, hG.2⟩

/-! ## 3. Extensión voraz (Lema 0) -/

lemma extension_voraz {n s m : ℕ} (X : Finset (Fin n))
    (hn : (4 * s + 1) * (m - 1) + X.card < n) :
    ∀ d : ℕ, ∀ P : Finset (Fin n), P.card + d = m → (∀ a ∈ P, ∀ b ∈ P, Lejos n s a b) →
      Disjoint P X → ∃ G : Finset (Fin n), G.card = m ∧ P ⊆ G ∧
        (∀ a ∈ G, ∀ b ∈ G, Lejos n s a b) ∧ Disjoint G X := by
  intro d
  induction d with
  | zero =>
    intro P hP hst hdis
    exact ⟨P, by omega, subset_rfl, hst, hdis⟩
  | succ d ih =>
    intro P hP hst hdis
    have hPm : P.card ≤ m - 1 := by omega
    have hcard : (P ∪ P.biUnion (cerca n s) ∪ X).card < (univ : Finset (Fin n)).card := by
      have h1 := card_union_le (P ∪ P.biUnion (cerca n s)) X
      have h2 := card_union_le P (P.biUnion (cerca n s))
      have h3 : (P.biUnion (cerca n s)).card ≤ P.card * (4 * s) :=
        card_biUnion_le_card_mul _ _ _ fun a _ => card_cerca_le n s a
      have h4 : (4 * s + 1) * P.card ≤ (4 * s + 1) * (m - 1) := Nat.mul_le_mul_left _ hPm
      have h5 : P.card * (4 * s) + P.card = (4 * s + 1) * P.card := by ring
      rw [card_univ, Fintype.card_fin]
      omega
    obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_card_lt_card hcard
    simp only [mem_union, mem_biUnion, mem_cerca, not_or, not_exists, not_and, not_not] at hv
    obtain ⟨⟨hvP, hvc⟩, hvX⟩ := hv
    obtain ⟨G, hG, hPG, hGst, hGX⟩ := ih (insert v P)
      (by rw [card_insert_of_notMem hvP]; omega)
      (by
        intro a ha b hb
        rw [mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact lejos_self n s _
        · exact lejos_comm.mp (hvc b hb)
        · exact hvc a ha
        · exact hst a ha b hb)
      (disjoint_insert_left.mpr ⟨hvX, hdis⟩)
    exact ⟨G, hG, (subset_insert v P).trans hPG, hGst, hGX⟩

/-! ## 4. Familias intersecantes maximales -/

lemma existe_maximal {n k s : ℕ} (hk : 1 ≤ k) (𝓕 : Finset (Finset (Fin n)))
    (hsub : 𝓕 ⊆ estables n k s) (hint : ∀ F ∈ 𝓕, ∀ G ∈ 𝓕, (F ∩ G).Nonempty) :
    ∃ 𝓕' : Finset (Finset (Fin n)), 𝓕 ⊆ 𝓕' ∧ 𝓕' ⊆ estables n k s ∧
      (∀ F ∈ 𝓕', ∀ G ∈ 𝓕', (F ∩ G).Nonempty) ∧
      ∀ G ∈ estables n k s, (∀ F ∈ 𝓕', (F ∩ G).Nonempty) → G ∈ 𝓕' := by
  classical
  set 𝒞 := (estables n k s).powerset.filter
    (fun 𝓖 => 𝓕 ⊆ 𝓖 ∧ ∀ F ∈ 𝓖, ∀ G ∈ 𝓖, (F ∩ G).Nonempty) with h𝒞
  have h𝓕 : 𝓕 ∈ 𝒞 := by
    rw [h𝒞, mem_filter, mem_powerset]
    exact ⟨hsub, subset_rfl, hint⟩
  obtain ⟨𝓕', h𝓕', hmax⟩ := exists_max_image 𝒞 card ⟨𝓕, h𝓕⟩
  rw [h𝒞, mem_filter, mem_powerset] at h𝓕'
  obtain ⟨hsub', h𝓕𝓕', hint'⟩ := h𝓕'
  refine ⟨𝓕', h𝓕𝓕', hsub', hint', fun G hG hcov => ?_⟩
  by_contra hG'
  have hins : insert G 𝓕' ∈ 𝒞 := by
    rw [h𝒞, mem_filter, mem_powerset]
    refine ⟨insert_subset hG hsub', h𝓕𝓕'.trans (subset_insert _ _), ?_⟩
    intro F hF F' hF'
    rw [mem_insert] at hF hF'
    rcases hF with rfl | hF <;> rcases hF' with rfl | hF'
    · rw [inter_self, ← card_pos, (mem_estables.mp hG).1]
      omega
    · rw [inter_comm]
      exact hcov F' hF'
    · exact hcov F hF
    · exact hint' F hF F' hF'
  have := hmax _ hins
  rw [card_insert_of_notMem hG'] at this
  omega

/-! ## 5. Las 2-cubiertas útiles de una familia maximal se cortan (Lema 2) -/

lemma pares_cubiertas_se_cortan {n k s : ℕ} (hk : 2 ≤ k) {𝓕 : Finset (Finset (Fin n))}
    (hmax : ∀ G ∈ estables n k s, (∀ F ∈ 𝓕, (F ∩ G).Nonempty) → G ∈ 𝓕)
    (hint : ∀ F ∈ 𝓕, ∀ G ∈ 𝓕, (F ∩ G).Nonempty)
    (hn : (4 * s + 1) * (k - 1) + k < n)
    {T₁ T₂ : Finset (Fin n)} (h₁ : T₁.card = 2) (h₂ : T₂.card = 2)
    (hs₁ : ∀ a ∈ T₁, ∀ b ∈ T₁, Lejos n s a b) (hs₂ : ∀ a ∈ T₂, ∀ b ∈ T₂, Lejos n s a b)
    (hc₁ : ∀ F ∈ 𝓕, (F ∩ T₁).Nonempty) (hc₂ : ∀ F ∈ 𝓕, (F ∩ T₂).Nonempty) :
    (T₁ ∩ T₂).Nonempty := by
  by_contra hdis
  rw [← not_disjoint_iff_nonempty_inter, not_not] at hdis
  obtain ⟨G₁, hG₁, hTG₁, hst₁, hdis₁⟩ := extension_voraz (s := s) (m := k) T₂
    (by rw [h₂]; omega) (k - 2) T₁ (by omega) hs₁ hdis
  obtain ⟨G₂, hG₂, hTG₂, hst₂, hdis₂⟩ := extension_voraz (s := s) (m := k) G₁
    (by rw [hG₁]; omega) (k - 2) T₂ (by omega) hs₂ hdis₁.symm
  have hG₁F : G₁ ∈ 𝓕 := hmax G₁ (mem_estables.mpr ⟨hG₁, hst₁⟩) fun F hF =>
    (hc₁ F hF).mono (inter_subset_inter subset_rfl hTG₁)
  have hG₂F : G₂ ∈ 𝓕 := hmax G₂ (mem_estables.mpr ⟨hG₂, hst₂⟩) fun F hF =>
    (hc₂ F hF).mono (inter_subset_inter subset_rfl hTG₂)
  exact not_disjoint_iff_nonempty_inter.mpr (hint G₁ hG₁F G₂ hG₂F) hdis₂.symm

/-! ## 6. Familias intersecantes de pares (Lema 7) -/

lemma inter_par_iff {α : Type*} [DecidableEq α] {T : Finset α} {a b : α} :
    (T ∩ {a, b}).Nonempty ↔ a ∈ T ∨ b ∈ T := by
  constructor
  · rintro ⟨x, hx⟩
    rw [mem_inter, mem_insert, mem_singleton] at hx
    rcases hx with ⟨hxT, rfl | rfl⟩
    · exact Or.inl hxT
    · exact Or.inr hxT
  · rintro (h | h)
    · exact ⟨a, mem_inter.mpr ⟨h, mem_insert_self _ _⟩⟩
    · exact ⟨b, mem_inter.mpr ⟨h, mem_insert_of_mem (mem_singleton_self _)⟩⟩

lemma par_de_mem {α : Type*} [DecidableEq α] {T : Finset α} {v : α} (hT : T.card = 2)
    (hv : v ∈ T) : ∃ y, T = {v, y} := by
  obtain ⟨a, b, -, rfl⟩ := card_eq_two.mp hT
  rw [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨b, rfl⟩
  · exact ⟨a, pair_comm _ _⟩

lemma card_familia_pares_le {α : Type*} [DecidableEq α] {U : Finset (Finset α)} {k : ℕ}
    (hk : 4 ≤ k) (h2 : ∀ T ∈ U, T.card = 2) (hint : ∀ T ∈ U, ∀ T' ∈ U, (T ∩ T').Nonempty)
    (hdeg : ∀ v, (U.filter fun T => v ∈ T).card ≤ k - 1) : U.card ≤ k - 1 := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨T₀, hT₀⟩
  · simp
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (h2 _ hT₀)
  have hab' : ∀ T ∈ U, a ∈ T ∨ b ∈ T := fun T hT => inter_par_iff.mp (hint T hT _ hT₀)
  by_cases hA : ∀ T ∈ U, a ∈ T
  · rw [← filter_true_of_mem hA]
    exact hdeg a
  by_cases hB : ∀ T ∈ U, b ∈ T
  · rw [← filter_true_of_mem hB]
    exact hdeg b
  push Not at hA hB
  obtain ⟨T₁, hT₁, haT₁⟩ := hA
  obtain ⟨T₂, hT₂, hbT₂⟩ := hB
  have hbT₁ : b ∈ T₁ := (hab' T₁ hT₁).resolve_left haT₁
  have haT₂ : a ∈ T₂ := (hab' T₂ hT₂).resolve_right hbT₂
  obtain ⟨c, rfl⟩ := par_de_mem (h2 T₁ hT₁) hbT₁
  have hca : c ≠ a := fun h => haT₁ (h ▸ mem_insert_of_mem (mem_singleton_self c))
  have hbc : b ≠ c := by
    intro h
    have := h2 _ hT₁
    rw [h, insert_eq_of_mem (mem_singleton_self c), card_singleton] at this
    omega
  have hcT₂ : c ∈ T₂ := by
    rcases inter_par_iff.mp (hint T₂ hT₂ _ hT₁) with h | h
    · exact absurd h hbT₂
    · exact h
  have hT₂eq : T₂ = {a, c} := (eq_of_subset_of_card_le
    (insert_subset haT₂ (singleton_subset_iff.mpr hcT₂))
    (by rw [h2 T₂ hT₂, card_pair hca.symm])).symm
  have hsub : U ⊆ {{a, b}, {b, c}, {a, c}} := by
    intro T hT
    have hTc := h2 T hT
    have e1 := hab' T hT
    have e2 : b ∈ T ∨ c ∈ T := inter_par_iff.mp (hint T hT _ hT₁)
    have e3 : a ∈ T ∨ c ∈ T := by
      rw [← inter_par_iff, ← hT₂eq]
      exact hint T hT T₂ hT₂
    simp only [mem_insert, mem_singleton]
    by_cases ha : a ∈ T
    · by_cases hb : b ∈ T
      · left
        exact (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
          (by rw [hTc, card_pair hab])).symm
      · right; right
        have hc : c ∈ T := e2.resolve_left hb
        exact (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hc))
          (by rw [hTc, card_pair hca.symm])).symm
    · right; left
      have hb : b ∈ T := e1.resolve_left ha
      have hc : c ∈ T := e3.resolve_left ha
      exact (eq_of_subset_of_card_le (insert_subset hb (singleton_subset_iff.mpr hc))
        (by rw [hTc, card_pair hbc])).symm
  calc U.card ≤ ({{a, b}, {b, c}, {a, c}} : Finset (Finset α)).card := card_le_card hsub
    _ ≤ 3 := card_le_three
    _ ≤ k - 1 := by omega

/-! ## 7. Caso Hilton–Milner (Lema 3) -/

lemma caso_estrella {n k s : ℕ} {𝓕 : Finset (Finset (Fin n))} (hsub : 𝓕 ⊆ estables n k s)
    (hint : ∀ F ∈ 𝓕, ∀ G ∈ 𝓕, (F ∩ G).Nonempty) (hstar : ∀ x, ∃ F ∈ 𝓕, x ∉ F)
    (x : Fin n) (D : Finset (Fin n)) (hD : k ≤ D.card)
    (hDc : ∀ y ∈ D, ∀ F ∈ 𝓕, x ∈ F ∨ y ∈ F) :
    ∃ Y ∈ estables n k s, x ∉ Y ∧ 𝓕 ⊆ familiaHM n k s x Y := by
  have hclave : ∀ F ∈ 𝓕, x ∉ F → D = F := by
    intro F hF hxF
    apply eq_of_subset_of_card_le
    · intro y hy
      exact (hDc y hy F hF).resolve_left hxF
    · rw [(mem_estables.mp (hsub hF)).1]
      exact hD
  obtain ⟨G, hG, hxG⟩ := hstar x
  refine ⟨G, hsub hG, hxG, fun F hF => ?_⟩
  rw [familiaHM, mem_union, mem_singleton, mem_filter]
  by_cases hxF : x ∈ F
  · exact Or.inr ⟨hsub hF, hxF, hint F hF G hG⟩
  · exact Or.inl ((hclave F hF hxF).symm.trans (hclave G hG hxG))

/-! ## 8. Árbol de cubiertas (Lema 1) -/

/-- Las 2-cubiertas útiles de `𝓕`: pares `s`-estables que cortan a todos sus miembros. -/
def cubiertas (n s : ℕ) (𝓕 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (powersetCard 2 univ).filter fun T => EsEstable n s T ∧ ∀ F ∈ 𝓕, (F ∩ T).Nonempty

lemma card_trio {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset (Fin n)).card = 3 := by
  have hnot : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
  rw [card_insert_of_notMem hnot, card_pair hbc]

lemma card_cuarteto {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset (Fin n)).card = 4 := by
  have hnot : a ∉ ({b, c, d} : Finset (Fin n)) := by simp [hab, hac, had]
  rw [card_insert_of_notMem hnot, card_trio hbc hbd hcd]

lemma cota_arbol {n k s : ℕ} (hk : 3 ≤ k) {𝓕 : Finset (Finset (Fin n))}
    (hsub : 𝓕 ⊆ estables n k s) (hint : ∀ F ∈ 𝓕, ∀ G ∈ 𝓕, (F ∩ G).Nonempty)
    (hstar : ∀ x, ∃ F ∈ 𝓕, x ∉ F) :
    𝓕.card ≤ ∑ T ∈ cubiertas n s 𝓕, ((estables n k s).filter fun G => T ⊆ G).card +
      k ^ 3 * (n - 3).choose (k - 3) := by
  rcases 𝓕.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
  · simp
  choose B hB hB' using hstar
  have hC : ∀ a b : Fin n, ∃ C : Finset (Fin n),
      (C = ∅ ∧ ∀ F ∈ 𝓕, (F ∩ {a, b}).Nonempty) ∨ (C ∈ 𝓕 ∧ a ∉ C ∧ b ∉ C) := by
    intro a b
    by_cases h : ∀ F ∈ 𝓕, (F ∩ {a, b}).Nonempty
    · exact ⟨∅, Or.inl ⟨rfl, h⟩⟩
    · simp only [not_forall] at h
      obtain ⟨F, hF, hFab⟩ := h
      rw [inter_par_iff, not_or] at hFab
      exact ⟨F, Or.inr ⟨hF, hFab⟩⟩
  choose C hC using hC
  have hcub : 𝓕 ⊆ (cubiertas n s 𝓕).biUnion (fun T => (estables n k s).filter fun G => T ⊆ G) ∪
      A.biUnion fun a => (B a).biUnion fun b => (C a b).biUnion fun c =>
        (estables n k s).filter fun G => ({a, b, c} : Finset (Fin n)) ⊆ G := by
    intro G hG
    have hGst := mem_estables.mp (hsub hG)
    obtain ⟨a, ha⟩ := hint G hG A hA
    rw [mem_inter] at ha
    obtain ⟨b, hb⟩ := hint G hG (B a) (hB a)
    rw [mem_inter] at hb
    have hab : a ≠ b := fun h => hB' a (h ▸ hb.2)
    rw [mem_union, mem_biUnion, mem_biUnion]
    rcases hC a b with ⟨-, hcov⟩ | ⟨hCF, -, -⟩
    · left
      have habG : ({a, b} : Finset (Fin n)) ⊆ G :=
        insert_subset ha.1 (singleton_subset_iff.mpr hb.1)
      refine ⟨{a, b}, ?_, mem_filter.mpr ⟨hsub hG, habG⟩⟩
      simp only [cubiertas, mem_filter, mem_powersetCard, subset_univ, true_and]
      refine ⟨card_pair hab, esEstable_iff.mpr fun x hx y hy => hGst.2 x (habG hx) y (habG hy), ?_⟩
      exact hcov
    · right
      obtain ⟨c, hc⟩ := hint G hG (C a b) hCF
      rw [mem_inter] at hc
      refine ⟨a, ha.2, mem_biUnion.mpr ⟨b, hb.2, mem_biUnion.mpr ⟨c, hc.2, ?_⟩⟩⟩
      exact mem_filter.mpr ⟨hsub hG, insert_subset ha.1 (insert_subset hb.1
        (singleton_subset_iff.mpr hc.1))⟩
  have hk3 : ∀ a ∈ A, ((B a).biUnion fun b => (C a b).biUnion fun c =>
      (estables n k s).filter fun G => ({a, b, c} : Finset (Fin n)) ⊆ G).card ≤
        k * (k * (n - 3).choose (k - 3)) := by
    intro a _
    have hBa : (B a).card = k := (mem_estables.mp (hsub (hB a))).1
    calc _ ≤ (B a).card * (k * (n - 3).choose (k - 3)) := by
          apply card_biUnion_le_card_mul
          intro b hb
          have hab : a ≠ b := fun h => hB' a (h ▸ hb)
          have hCk : (C a b).card ≤ k := by
            rcases hC a b with ⟨hCe, -⟩ | ⟨hCF, -, -⟩
            · rw [hCe, card_empty]
              omega
            · rw [(mem_estables.mp (hsub hCF)).1]
          calc _ ≤ (C a b).card * (n - 3).choose (k - 3) := by
                apply card_biUnion_le_card_mul
                intro c hc
                rcases hC a b with ⟨hCe, -⟩ | ⟨-, haC, hbC⟩
                · rw [hCe] at hc
                  exact absurd hc (notMem_empty c)
                · have hca : a ≠ c := fun h => haC (h ▸ hc)
                  have hcb : b ≠ c := fun h => hbC (h ▸ hc)
                  have h3 := card_trio hab hca hcb
                  have := card_estables_superset_le (s := s) (k := k)
                    ({a, b, c} : Finset (Fin n)) (by rw [h3]; omega)
                  rwa [h3] at this
            _ ≤ k * (n - 3).choose (k - 3) := Nat.mul_le_mul_right _ hCk
      _ = k * (k * (n - 3).choose (k - 3)) := by rw [hBa]
  have hA' : A.card = k := (mem_estables.mp (hsub hA)).1
  calc 𝓕.card ≤ _ := card_le_card hcub
    _ ≤ _ := card_union_le _ _
    _ ≤ ∑ T ∈ cubiertas n s 𝓕, ((estables n k s).filter fun G => T ⊆ G).card +
          A.card * (k * (k * (n - 3).choose (k - 3))) :=
        add_le_add card_biUnion_le (card_biUnion_le_card_mul _ _ _ hk3)
    _ = _ := by rw [hA']; ring

/-! ## 9. Cota inferior para los conjuntos estables que contienen un par útil (Lema 4) -/

lemma cota_inferior {n k s : ℕ} (hk : 4 ≤ k) {x y : Fin n} (hxy : x ≠ y) (hl : Lejos n s x y)
    (Z : Finset (Fin n)) (hxZ : x ∉ Z) (hyZ : y ∉ Z) :
    (n - 2).choose (k - 2) ≤
      ((estables n k s).filter fun G => x ∈ G ∧ y ∈ G ∧ Disjoint G Z).card +
      (Z.card + 8 * s) * (n - 3).choose (k - 3) + n * (4 * s) * (n - 4).choose (k - 4) := by
  set K := (powersetCard k (univ : Finset (Fin n))).filter
    fun G => ({x, y} : Finset (Fin n)) ⊆ G with hKdef
  have hK : K.card = (n - 2).choose (k - 2) := by
    have := card_filter_superset n k {x, y} (by rw [card_pair hxy]; omega)
    rwa [card_pair hxy] at this
  set Good := (estables n k s).filter fun G => x ∈ G ∧ y ∈ G ∧ Disjoint G Z with hGood
  set R₁ := Z ∪ cerca n s x ∪ cerca n s y with hR₁def
  set Bad₁ := R₁.biUnion fun r => (powersetCard k (univ : Finset (Fin n))).filter
    fun G => ({x, y, r} : Finset (Fin n)) ⊆ G with hBad₁
  set Bad₂ := (univ.filter fun u => u ≠ x ∧ u ≠ y).biUnion fun u =>
    ((cerca n s u).filter fun v => v ≠ x ∧ v ≠ y).biUnion fun v =>
      (powersetCard k (univ : Finset (Fin n))).filter
        fun G => ({x, y, u, v} : Finset (Fin n)) ⊆ G with hBad₂
  have hyx : Lejos n s y x := lejos_comm.mp hl
  -- los elementos de `R₁` son distintos de `x` e `y`
  have hR₁ne : ∀ r ∈ R₁, x ≠ r ∧ y ≠ r := by
    intro r hr
    rw [hR₁def, mem_union, mem_union, mem_cerca, mem_cerca] at hr
    rcases hr with (hr | hr) | hr
    · exact ⟨fun h => hxZ (h ▸ hr), fun h => hyZ (h ▸ hr)⟩
    · exact ⟨fun h => hr (h ▸ lejos_self n s x), fun h => hr (h ▸ hl)⟩
    · exact ⟨fun h => hr (h ▸ hyx), fun h => hr (h ▸ lejos_self n s y)⟩
  have hsub : K ⊆ Good ∪ Bad₁ ∪ Bad₂ := by
    intro G hG
    rw [hKdef, mem_filter, mem_powersetCard] at hG
    obtain ⟨⟨-, hGk⟩, hxyG⟩ := hG
    have hxG : x ∈ G := hxyG (mem_insert_self _ _)
    have hyG : y ∈ G := hxyG (mem_insert_of_mem (mem_singleton_self _))
    have hGpow : G ∈ powersetCard k (univ : Finset (Fin n)) :=
      mem_powersetCard.mpr ⟨subset_univ _, hGk⟩
    have enBad₁ : ∀ r ∈ R₁, r ∈ G → G ∈ Bad₁ := by
      intro r hr hrG
      rw [hBad₁, mem_biUnion]
      exact ⟨r, hr, mem_filter.mpr ⟨hGpow, insert_subset hxG (insert_subset hyG
        (singleton_subset_iff.mpr hrG))⟩⟩
    rw [mem_union, mem_union]
    by_cases hZ : Disjoint G Z
    · by_cases hst : ∀ a ∈ G, ∀ b ∈ G, Lejos n s a b
      · left; left
        rw [hGood, mem_filter]
        exact ⟨mem_estables.mpr ⟨hGk, hst⟩, hxG, hyG, hZ⟩
      · push Not at hst
        obtain ⟨u, huG, v, hvG, huv⟩ := hst
        by_cases hux : u = x
        · subst hux
          left; right
          exact enBad₁ v (by rw [hR₁def]; simp [mem_cerca, huv]) hvG
        by_cases huy : u = y
        · subst huy
          left; right
          exact enBad₁ v (by rw [hR₁def]; simp [mem_cerca, huv]) hvG
        by_cases hvx : v = x
        · subst hvx
          left; right
          have : ¬ Lejos n s v u := fun h => huv (lejos_comm.mp h)
          exact enBad₁ u (by rw [hR₁def]; simp [mem_cerca, this]) huG
        by_cases hvy : v = y
        · subst hvy
          left; right
          have : ¬ Lejos n s v u := fun h => huv (lejos_comm.mp h)
          exact enBad₁ u (by rw [hR₁def]; simp [mem_cerca, this]) huG
        right
        rw [hBad₂, mem_biUnion]
        refine ⟨u, mem_filter.mpr ⟨mem_univ _, hux, huy⟩, mem_biUnion.mpr ⟨v,
          mem_filter.mpr ⟨mem_cerca.mpr huv, hvx, hvy⟩, mem_filter.mpr ⟨hGpow, ?_⟩⟩⟩
        exact insert_subset hxG (insert_subset hyG (insert_subset huG
          (singleton_subset_iff.mpr hvG)))
    · left; right
      obtain ⟨r, hr⟩ := not_disjoint_iff_nonempty_inter.mp hZ
      rw [mem_inter] at hr
      exact enBad₁ r (by rw [hR₁def]; simp [hr.2]) hr.1
  have hR₁card : R₁.card ≤ Z.card + 8 * s := by
    have h1 := card_union_le (Z ∪ cerca n s x) (cerca n s y)
    have h2 := card_union_le Z (cerca n s x)
    have h3 := card_cerca_le n s x
    have h4 := card_cerca_le n s y
    rw [hR₁def]
    omega
  have hB₁ : Bad₁.card ≤ (Z.card + 8 * s) * (n - 3).choose (k - 3) := by
    calc Bad₁.card ≤ R₁.card * (n - 3).choose (k - 3) := by
          rw [hBad₁]
          apply card_biUnion_le_card_mul
          intro r hr
          obtain ⟨hxr, hyr⟩ := hR₁ne r hr
          have h3 := card_trio hxy hxr hyr
          have := card_filter_superset n k ({x, y, r} : Finset (Fin n)) (by rw [h3]; omega)
          rw [h3] at this
          exact this.le
      _ ≤ _ := Nat.mul_le_mul_right _ hR₁card
  have hB₂ : Bad₂.card ≤ n * (4 * s) * (n - 4).choose (k - 4) := by
    have hfu : (univ.filter fun u : Fin n => u ≠ x ∧ u ≠ y).card ≤ n := by
      calc _ ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
        _ = n := by rw [card_univ, Fintype.card_fin]
    calc Bad₂.card ≤ (univ.filter fun u : Fin n => u ≠ x ∧ u ≠ y).card *
          (4 * s * (n - 4).choose (k - 4)) := by
          rw [hBad₂]
          apply card_biUnion_le_card_mul
          intro u hu
          rw [mem_filter] at hu
          obtain ⟨-, hux, huy⟩ := hu
          calc _ ≤ ((cerca n s u).filter fun v => v ≠ x ∧ v ≠ y).card *
                (n - 4).choose (k - 4) := by
                apply card_biUnion_le_card_mul
                intro v hv
                rw [mem_filter, mem_cerca] at hv
                obtain ⟨huv, hvx, hvy⟩ := hv
                have huv' : u ≠ v := fun h => huv (h ▸ lejos_self n s u)
                have h4 := card_cuarteto hxy (Ne.symm hux) (Ne.symm hvx) (Ne.symm huy)
                  (Ne.symm hvy) huv'
                have := card_filter_superset n k ({x, y, u, v} : Finset (Fin n))
                  (by rw [h4]; omega)
                rw [h4] at this
                exact this.le
            _ ≤ 4 * s * (n - 4).choose (k - 4) :=
                Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_cerca_le n s u))
      _ ≤ n * (4 * s * (n - 4).choose (k - 4)) := Nat.mul_le_mul_right _ hfu
      _ = n * (4 * s) * (n - 4).choose (k - 4) := by ring
  have hU := card_union_le (Good ∪ Bad₁) Bad₂
  have hU' := card_union_le Good Bad₁
  have hKle := card_le_card hsub
  omega

/-! ## 10. Desigualdad numérica (Lema 6) -/

/-- Umbral explícito a partir del cual se demuestra la cota. -/
def umbral (s k : ℕ) : ℕ :=
  k * (k ^ 3 + k * (k + 8 * s) + 4 * s * k * k) + (4 * s + 1) * k + k + 8

lemma aritmetica {n k s F P : ℕ} (hk : 4 ≤ k) (hn : umbral s k ≤ n)
    (h1 : F ≤ (k - 1) * (n - 2).choose (k - 2) + k ^ 3 * (n - 3).choose (k - 3))
    (h2 : k * (n - 2).choose (k - 2) ≤
      P + k * ((k - 1 + 8 * s) * (n - 3).choose (k - 3) + n * (4 * s) * (n - 4).choose (k - 4))) :
    F ≤ P := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  have hU : (j + 4) * ((j + 4) ^ 3 + (j + 4) * (j + 4 + 8 * s) + 4 * s * (j + 4) * (j + 4)) + 8
      ≤ n := by
    unfold umbral at hn
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have e1 : j + 4 - 1 = j + 3 := by omega
  have e2 : j + 4 - 2 = j + 2 := by omega
  have e3 : j + 4 - 3 = j + 1 := by omega
  have e4 : j + 4 - 4 = j := by omega
  have f2 : m + 4 - 2 = m + 2 := by omega
  have f3 : m + 4 - 3 = m + 1 := by omega
  have f4 : m + 4 - 4 = m := by omega
  rw [e1, e2, e3, f2, f3] at h1
  rw [e1, e2, e3, e4, f2, f3, f4] at h2
  -- identidades de absorción y de Pascal
  have i1 : (m + 1 + 1) * (m + 1).choose (j + 1) = (m + 1 + 1).choose (j + 1 + 1) * (j + 1 + 1) :=
    Nat.add_one_mul_choose_eq (m + 1) (j + 1)
  have i2 : (m + 1) * m.choose j = (m + 1).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq m j
  have i3 : (m + 1).choose (j + 1) = m.choose j + m.choose (j + 1) := Nat.choose_succ_succ' m j
  -- la constante necesaria
  have hmono : (j + 2) * ((j + 4) ^ 3 + (j + 4) * (j + 3 + 8 * s) + 4 * s * (j + 4) * (j + 4)) ≤
      (j + 4) * ((j + 4) ^ 3 + (j + 4) * (j + 4 + 8 * s) + 4 * s * (j + 4) * (j + 4)) := by
    gcongr <;> omega
  generalize (m + 1 + 1).choose (j + 1 + 1) = b₂ at *
  generalize (m + 1).choose (j + 1) = b₃ at *
  generalize m.choose j = b₄ at *
  generalize m.choose (j + 1) = b₅ at *
  generalize hC : (j + 4) ^ 3 + (j + 4) * (j + 3 + 8 * s) + 4 * s * (j + 4) * (j + 4) = C at hmono
  have hthr : (j + 2) * C ≤ m + 2 := by omega
  have h3 : (m + 4) * b₄ ≤ (j + 4) * b₃ := by nlinarith
  have hCb : C * b₃ ≤ b₂ := by
    have : (j + 2) * (C * b₃) ≤ (j + 2) * b₂ := by
      calc (j + 2) * (C * b₃) = ((j + 2) * C) * b₃ := by ring
        _ ≤ (m + 2) * b₃ := Nat.mul_le_mul_right _ hthr
        _ = (j + 2) * b₂ := by linarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  rw [← hC] at hCb
  have h3' : 4 * s * (j + 4) * ((m + 4) * b₄) ≤ 4 * s * (j + 4) * ((j + 4) * b₃) :=
    Nat.mul_le_mul_left _ h3
  linarith

/-! ## 11. Demostración del teorema -/

theorem teorema {s k : ℕ} (hk : 4 ≤ k) {n : ℕ} (hn : umbral s k ≤ n)
    (𝓕 : Finset (Finset (Fin n))) (hsub : 𝓕 ⊆ estables n k s)
    (hint : ∀ F ∈ 𝓕, ∀ G ∈ 𝓕, (F ∩ G).Nonempty) (hstar : ∀ x, ∃ F ∈ 𝓕, x ∉ F) :
    ∃ x : Fin n, ∃ Y ∈ estables n k s, x ∉ Y ∧ 𝓕.card ≤ (familiaHM n k s x Y).card := by
  obtain ⟨𝓕', h𝓕𝓕', hsub', hint', hmax⟩ := existe_maximal (by omega) 𝓕 hsub hint
  have hstar' : ∀ x, ∃ F ∈ 𝓕', x ∉ F := fun x => by
    obtain ⟨F, hF, hxF⟩ := hstar x
    exact ⟨F, h𝓕𝓕' hF, hxF⟩
  have hn1 : (4 * s + 1) * k + k < n := by
    unfold umbral at hn
    omega
  by_cases hA : ∃ x : Fin n,
      k ≤ (univ.filter fun y => ({x, y} : Finset (Fin n)) ∈ cubiertas n s 𝓕').card
  · -- Caso A: alguna `x` está en al menos `k` cubiertas útiles
    obtain ⟨x, hx⟩ := hA
    obtain ⟨Y, hY, hxY, hFY⟩ := caso_estrella hsub' hint' hstar' x _ hx (by
      intro y hy F hF
      rw [mem_filter] at hy
      exact inter_par_iff.mp ((mem_filter.mp hy.2).2.2 F hF))
    exact ⟨x, Y, hY, hxY, card_le_card (h𝓕𝓕'.trans hFY)⟩
  push Not at hA
  -- Caso B: cada `x` está en a lo sumo `k - 1` cubiertas útiles
  have hdeg : ∀ v, ((cubiertas n s 𝓕').filter fun T => v ∈ T).card ≤ k - 1 := by
    intro v
    have hle : ((cubiertas n s 𝓕').filter fun T => v ∈ T) ⊆
        (univ.filter fun y => ({v, y} : Finset (Fin n)) ∈ cubiertas n s 𝓕').image
          fun y => ({v, y} : Finset (Fin n)) := by
      intro T hT
      rw [mem_filter] at hT
      obtain ⟨hTc, hvT⟩ := hT
      have hT2 : T.card = 2 := (mem_powersetCard.mp (mem_filter.mp hTc).1).2
      obtain ⟨y, rfl⟩ := par_de_mem hT2 hvT
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hTc⟩, rfl⟩
    have h1 := card_le_card hle
    have h2 := card_image_le
      (s := univ.filter fun y => ({v, y} : Finset (Fin n)) ∈ cubiertas n s 𝓕')
      (f := fun y => ({v, y} : Finset (Fin n)))
    have h3 := hA v
    omega
  have hnL : (4 * s + 1) * (k - 1) + k < n := by
    have : (4 * s + 1) * (k - 1) ≤ (4 * s + 1) * k := Nat.mul_le_mul_left _ (Nat.sub_le k 1)
    omega
  have hcorta : ∀ T ∈ cubiertas n s 𝓕', ∀ T' ∈ cubiertas n s 𝓕', (T ∩ T').Nonempty := by
    intro T hT T' hT'
    simp only [cubiertas, mem_filter, mem_powersetCard] at hT hT'
    exact pares_cubiertas_se_cortan (by omega) hmax hint' hnL hT.1.2 hT'.1.2
      (esEstable_iff.mp hT.2.1) (esEstable_iff.mp hT'.2.1) hT.2.2 hT'.2.2
  have hcub : (cubiertas n s 𝓕').card ≤ k - 1 :=
    card_familia_pares_le hk (fun T hT => (mem_powersetCard.mp (mem_filter.mp hT).1).2)
      hcorta hdeg
  have hF' : 𝓕'.card ≤ (k - 1) * (n - 2).choose (k - 2) + k ^ 3 * (n - 3).choose (k - 3) := by
    have h := cota_arbol (by omega) hsub' hint' hstar'
    have hsum : ∑ T ∈ cubiertas n s 𝓕', ((estables n k s).filter fun G => T ⊆ G).card ≤
        (cubiertas n s 𝓕').card * (n - 2).choose (k - 2) := by
      have := sum_le_card_nsmul (cubiertas n s 𝓕')
        (fun T => ((estables n k s).filter fun G => T ⊆ G).card) ((n - 2).choose (k - 2)) (by
          intro T hT
          have hT2 : T.card = 2 := (mem_powersetCard.mp (mem_filter.mp hT).1).2
          have := card_estables_superset_le (s := s) (k := k) T (by rw [hT2]; omega)
          rwa [hT2] at this)
      simpa using this
    have := Nat.mul_le_mul_right ((n - 2).choose (k - 2)) hcub
    omega
  -- La familia de comparación `𝓕_{s,k}(x₀, Y₀)`
  have hn0 : 0 < n := by omega
  set x₀ : Fin n := ⟨0, hn0⟩
  obtain ⟨G₀, hG₀, hxG₀, hG₀st, -⟩ := extension_voraz (s := s) (m := k + 1)
    (∅ : Finset (Fin n)) (by rw [card_empty, Nat.add_sub_cancel]; omega) k {x₀}
    (by rw [card_singleton]; omega) (by simp [lejos_self]) (disjoint_empty_right _)
  have hx₀ : x₀ ∈ G₀ := singleton_subset_iff.mp hxG₀
  set Y₀ := G₀.erase x₀ with hY₀
  have hY₀card : Y₀.card = k := by simp [hY₀, card_erase_of_mem hx₀, hG₀]
  have hY₀est : Y₀ ∈ estables n k s := mem_estables.mpr ⟨hY₀card, fun a ha b hb =>
    hG₀st a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩
  have hx₀Y₀ : x₀ ∉ Y₀ := notMem_erase x₀ G₀
  refine ⟨x₀, Y₀, hY₀est, hx₀Y₀, ?_⟩
  set A' : Fin n → Finset (Finset (Fin n)) := fun y =>
    (estables n k s).filter fun G => x₀ ∈ G ∧ y ∈ G ∧ Disjoint G (Y₀.erase y) with hA'
  have hsubHM : Y₀.biUnion A' ⊆ familiaHM n k s x₀ Y₀ := by
    intro G hG
    rw [mem_biUnion] at hG
    obtain ⟨y, hy, hGy⟩ := hG
    simp only [hA', mem_filter] at hGy
    rw [familiaHM, mem_union, mem_filter]
    exact Or.inr ⟨hGy.1, hGy.2.1, ⟨y, mem_inter.mpr ⟨hGy.2.2.1, hy⟩⟩⟩
  have hdisj : (Y₀ : Set (Fin n)).PairwiseDisjoint A' := by
    intro y hy y' hy' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro G hG hG'
    simp only [hA', mem_filter] at hG hG'
    have hmem : y' ∈ Y₀.erase y := mem_erase.mpr ⟨Ne.symm hne, hy'⟩
    exact disjoint_left.mp hG.2.2.2 hG'.2.2.1 hmem
  have hcardHM : ∑ y ∈ Y₀, (A' y).card ≤ (familiaHM n k s x₀ Y₀).card := by
    rw [← card_biUnion hdisj]
    exact card_le_card hsubHM
  have hlow : ∀ y ∈ Y₀, (n - 2).choose (k - 2) ≤ (A' y).card +
      ((k - 1 + 8 * s) * (n - 3).choose (k - 3) + n * (4 * s) * (n - 4).choose (k - 4)) := by
    intro y hy
    have hyx₀ : x₀ ≠ y := fun h => hx₀Y₀ (h ▸ hy)
    have hl : Lejos n s x₀ y := hG₀st x₀ hx₀ y (mem_of_mem_erase hy)
    have h := cota_inferior (s := s) hk hyx₀ hl (Y₀.erase y)
      (fun h => hx₀Y₀ (mem_of_mem_erase h)) (notMem_erase y Y₀)
    rw [card_erase_of_mem hy, hY₀card] at h
    change (n - 2).choose (k - 2) ≤
      ((estables n k s).filter fun G => x₀ ∈ G ∧ y ∈ G ∧ Disjoint G (Y₀.erase y)).card +
      ((k - 1 + 8 * s) * (n - 3).choose (k - 3) + n * (4 * s) * (n - 4).choose (k - 4))
    omega
  have hsum := sum_le_sum hlow
  rw [sum_const, sum_add_distrib, sum_const, hY₀card, smul_eq_mul, smul_eq_mul] at hsum
  calc 𝓕.card ≤ 𝓕'.card := card_le_card h𝓕𝓕'
    _ ≤ ∑ y ∈ Y₀, (A' y).card := aritmetica hk hn hF' hsum
    _ ≤ _ := hcardHM

end HM

open HM in
/-- **Teorema.** La conjetura (versión asintótica) es cierta, con umbral `N = umbral s k`. -/
theorem demostracion : Conjetura := by
  intro s k _ hk
  refine ⟨umbral s k, fun n hn 𝓕 hsub hint hstar _ => ?_⟩
  have hint' : ∀ F ∈ 𝓕, ∀ G ∈ 𝓕, (F ∩ G).Nonempty := fun F hF G hG =>
    not_disjoint_iff_nonempty_inter.mp (hint hF hG)
  have hstar' : ∀ x, ∃ F ∈ 𝓕, x ∉ F := by
    intro x
    by_contra h
    push Not at h
    exact hstar ⟨x, h⟩
  exact teorema hk hn 𝓕 hsub hint' hstar'

end Conjeturas.Arxiv26071291202
