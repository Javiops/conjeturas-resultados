import Conjeturas.Arxiv26011261302.Enunciado
import Conjeturas.Arxiv26011261302.EnunciadoB

/-!
# Equivalencia de las dos formalizaciones de la conjetura de Lindzey (arXiv 2601.12613)

`Conjetura` y `B.Conjetura` afirman lo mismo: para `q = p ^ a` (`p` primo, `a ≥ 1`) y `n ≥ 2`, una
familia finita de `GL_n(𝔽_q)` es extremal si y solo si es un doble trasladado `g P h` de un
`p`-subgrupo de Sylow. Sólo difieren en la presentación:

* **Cuerpo.** `Conjetura` usa el modelo concreto `GaloisField p a`; `B.Conjetura` cuantifica sobre
  todo cuerpo finito `K : Type` con `Fintype.card K = p ^ a`. Un tal `K` es isomorfo a
  `GaloisField p a` (`FiniteField.ringEquivOfCardEq`), lo que induce un isomorfismo de grupos
  `GL_n(K) ≃* GL_n(GaloisField p a)`, y las nociones del enunciado (familia `p`-singular, familia
  extremal, doble trasladado de un `p`-subgrupo de Sylow) son invariantes por isomorfismos de
  grupos (`transporte`). En el otro sentido basta tomar `K = GaloisField p a`.
* **Primalidad.** `[Fact p.Prime]` en `Conjetura`, hipótesis `p.Prime` en `B.Conjetura`.
* **Familia `p`-singular.** `EsFamiliaPSingular` está escrita con cuantificadores y
  `B.FamiliaPSingular` con `Set.Pairwise`; al desplegar sólo cambian los argumentos implícitos
  (`familiaPSingular_iff`). Las definiciones de familia extremal y de doble trasladado coinciden
  literalmente.

La equivalencia se prueba para cada `p`, `a ≥ 1` y `n` por separado (`equivalencia_parametros`):
es estructural y no depende de que las conjeturas sean ciertas o falsas.

## Observación: las dos formalizaciones son falsas

El formalizador de `EnunciadoB.lean` advierte, con un argumento hecho a mano, de que con esta
definición de familia `p`-singular la implicación `→` falla si `q ≥ 3`. Al final del archivo se
comprueba ese argumento:

* `existe_extremal_no_doble_trasladado`: si `p ^ a ≥ 3` y `n ≥ 2`, en `GL_n(𝔽_q)` hay una familia
  extremal que no es un doble trasladado de un `p`-subgrupo de Sylow. Si `P` es un `p`-subgrupo de
  Sylow, `u ∈ P` una transvección y `z ≠ 1` una matriz escalar, la familia `(P \ {u}) ∪ {z * u}`
  es `p`-singular, tiene tantos elementos como `P` y no es de la forma `g P' h`; así que o ella es
  extremal, o el cardinal máximo supera al de `P` y entonces ninguna familia extremal es de esa
  forma.
* `conjetura_falsa_tal_como_esta_formalizada : ¬ Conjetura` (caso `GL_2(𝔽_3)`) y
  `conjeturaB_falsa_tal_como_esta_formalizada : ¬ B.Conjetura`.

Lo que falla es la implicación `→` (unicidad); la implicación `←` (los dobles trasladados de los
`p`-subgrupos de Sylow son extremales) no queda afectada. Esto no aclara qué quiso decir el
artículo: o bien la conjetura, leída como caracterización, es falsa para `q ≥ 3`, o bien la
definición de familia `p`-singular (inferida del contexto, según `EnunciadoB.lean`) o el alcance
del enunciado no son los del artículo.
-/

namespace Conjeturas.Arxiv26011261302

section Transporte

variable {G H : Type*} [Group G] [Group H]

/-- Aplicar `e` y luego `e.symm` a un `Finset` lo deja igual. -/
private theorem map_symm_map (e : G ≃* H) (F : Finset G) :
    (F.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = F := by
  ext x
  simp

/-- Un isomorfismo de grupos lleva familias `p`-singulares a familias `p`-singulares. -/
private theorem esFamiliaPSingular_map (e : G ≃* H) {p : ℕ} {F : Finset G}
    (hF : EsFamiliaPSingular p F) : EsFamiliaPSingular p (F.map e.toEquiv.toEmbedding) := by
  intro σ hσ π hπ hne
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hσ
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hπ
  have hst : s ≠ t := fun h => hne (by rw [h])
  have h := hF s hs t ht hst
  have h2 : (e.toEquiv.toEmbedding s) * (e.toEquiv.toEmbedding t)⁻¹ = e (s * t⁻¹) := by
    simp
  rw [h2, e.orderOf_eq]
  exact h

/-- Un isomorfismo de grupos lleva familias extremales a familias extremales. -/
private theorem esExtremal_map (e : G ≃* H) {p : ℕ} {F : Finset G}
    (hF : EsExtremal p F) : EsExtremal p (F.map e.toEquiv.toEmbedding) := by
  refine ⟨esFamiliaPSingular_map e hF.1, fun ℬ hℬ => ?_⟩
  have h := hF.2 _ (esFamiliaPSingular_map e.symm hℬ)
  simpa using h

/-- Ser familia extremal es invariante por isomorfismos de grupos. -/
private theorem esExtremal_map_iff (e : G ≃* H) (p : ℕ) (F : Finset G) :
    EsExtremal p (F.map e.toEquiv.toEmbedding) ↔ EsExtremal p F := by
  refine ⟨fun h => ?_, fun h => esExtremal_map e h⟩
  have := esExtremal_map e.symm h
  rwa [map_symm_map] at this

/-- Un isomorfismo de grupos lleva dobles trasladados de `p`-subgrupos de Sylow a dobles
trasladados de `p`-subgrupos de Sylow. -/
private theorem esDobleTrasladadoDeSylow_map (e : G ≃* H) {p : ℕ} {F : Finset G}
    (hF : EsDobleTrasladadoDeSylow p F) :
    EsDobleTrasladadoDeSylow p (F.map e.toEquiv.toEmbedding) := by
  obtain ⟨P, g, h, hP⟩ := hF
  have hrange : (P : Subgroup G) ≤ e.symm.toMonoidHom.range := fun x _ => ⟨e x, by simp⟩
  refine ⟨P.comapOfInjective e.symm.toMonoidHom e.symm.injective hrange, e g, e h, ?_⟩
  ext y
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ (F : Set G) := hx
    rw [hP] at hx'
    obtain ⟨u, hu, rfl⟩ := hx'
    refine ⟨e u, ?_, by simp⟩
    change e.symm (e u) ∈ P
    simpa using hu
  · rintro ⟨v, hv, rfl⟩
    have hv' : e.symm v ∈ P := hv
    refine ⟨g * e.symm v * h, ?_, by simp⟩
    have : g * e.symm v * h ∈ (F : Set G) := by
      rw [hP]
      exact ⟨e.symm v, hv', rfl⟩
    exact this

/-- Ser doble trasladado de un `p`-subgrupo de Sylow es invariante por isomorfismos de grupos. -/
private theorem esDobleTrasladadoDeSylow_map_iff (e : G ≃* H) (p : ℕ) (F : Finset G) :
    EsDobleTrasladadoDeSylow p (F.map e.toEquiv.toEmbedding) ↔ EsDobleTrasladadoDeSylow p F := by
  refine ⟨fun h => ?_, fun h => esDobleTrasladadoDeSylow_map e h⟩
  have := esDobleTrasladadoDeSylow_map e.symm h
  rwa [map_symm_map] at this

/-- La caracterización de las familias extremales se transporta por isomorfismos de grupos. -/
private theorem transporte (e : G ≃* H) (p : ℕ)
    (h : ∀ F : Finset H, EsExtremal p F ↔ EsDobleTrasladadoDeSylow p F) (F : Finset G) :
    EsExtremal p F ↔ EsDobleTrasladadoDeSylow p F := by
  rw [← esExtremal_map_iff e, ← esDobleTrasladadoDeSylow_map_iff e]
  exact h _

end Transporte

/-- Las dos definiciones de familia `p`-singular coinciden. -/
private theorem familiaPSingular_iff {G : Type*} [Group G] (p : ℕ) (F : Finset G) :
    B.FamiliaPSingular p F ↔ EsFamiliaPSingular p F :=
  ⟨fun h _ hσ _ hπ hne => h hσ hπ hne, fun h σ hσ π hπ hne => h σ hσ π hπ hne⟩

/-- Las dos definiciones de familia extremal coinciden. -/
private theorem familiaExtremal_iff {G : Type*} [Group G] (p : ℕ) (F : Finset G) :
    B.FamiliaExtremal p F ↔ EsExtremal p F := by
  unfold B.FamiliaExtremal EsExtremal
  simp only [familiaPSingular_iff]

/-- Las dos definiciones de doble trasladado de un `p`-subgrupo de Sylow coinciden. -/
private theorem dobleTrasladadoDeSylow_iff {G : Type*} [Group G] (p : ℕ) (F : Finset G) :
    B.DobleTrasladadoDeSylow p F ↔ EsDobleTrasladadoDeSylow p F :=
  Iff.rfl

/-- Para `p`, `a ≥ 1` y `n` fijos, la caracterización de las familias extremales de
`GL_n(GaloisField p a)` equivale a la misma caracterización en `GL_n(K)` para todo cuerpo finito
`K` con `p ^ a` elementos. -/
theorem equivalencia_parametros (p : ℕ) [Fact p.Prime] (a n : ℕ) (ha : 1 ≤ a) :
    (∀ 𝒜 : Finset (GL (Fin n) (GaloisField p a)),
        EsExtremal p 𝒜 ↔ EsDobleTrasladadoDeSylow p 𝒜) ↔
      ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = p ^ a →
        ∀ F : Finset (Matrix.GeneralLinearGroup (Fin n) K),
          B.FamiliaExtremal p F ↔ B.DobleTrasladadoDeSylow p F := by
  let _ : Fintype (GaloisField p a) := Fintype.ofFinite _
  have hcardG : Fintype.card (GaloisField p a) = p ^ a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p a (by omega)]
  constructor
  · intro hA K _ _ hcard F
    let e₀ : K ≃+* GaloisField p a := FiniteField.ringEquivOfCardEq (hcard.trans hcardG.symm)
    let e : Matrix.GeneralLinearGroup (Fin n) K ≃* GL (Fin n) (GaloisField p a) :=
      Units.mapEquiv (RingEquiv.mapMatrix e₀).toMulEquiv
    rw [familiaExtremal_iff, dobleTrasladadoDeSylow_iff]
    exact transporte e p hA F
  · intro hB 𝒜
    have h := hB (GaloisField p a) hcardG 𝒜
    rwa [familiaExtremal_iff, dobleTrasladadoDeSylow_iff] at h

/-- **Equivalencia** de las dos formalizaciones. -/
theorem equivalencia : Conjetura ↔ B.Conjetura := by
  constructor
  · intro hA p a n K _ _ hp ha hcard hn F
    have : Fact p.Prime := ⟨hp⟩
    exact (equivalencia_parametros p a n ha).mp (hA p a n ha hn) K hcard F
  · intro hB p _ a n ha hn 𝒜
    exact (equivalencia_parametros p a n ha).mpr
      (fun K _ _ hcard F => hB p a n K Fact.out ha hcard hn F) 𝒜

/-! ### Observación: las dos formalizaciones son falsas -/

section Observacion

variable {G : Type*} [Group G]

/-- Si `w ≠ 1` está en un `p`-subgrupo `P`, `z` conmuta con `w` y el orden de `z` es coprimo con
`p`, entonces `p` divide al orden de `z * w`. -/
private theorem dvd_orderOf_mul_of_mem {p : ℕ} [Fact p.Prime] {P : Subgroup G}
    (hP : IsPGroup p P) {z w : G} (hzw : Commute z w) (hz : (orderOf z).Coprime p)
    (hw : w ∈ P) (hw1 : w ≠ 1) : p ∣ orderOf (z * w) := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hP) ⟨w, hw⟩
  rw [Subgroup.orderOf_mk] at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hw1 (orderOf_eq_one_iff.mp (by simpa using hk))
  rw [hzw.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hk]; exact hz.pow_right k), hk]
  exact Dvd.dvd.mul_left (dvd_pow_self p hk0) _

/-- Si `z ≠ 1` conmuta con `u`, el orden de `z` es coprimo con `p` y `u ^ p = 1`, entonces
`z * u` no es un `p`-elemento. -/
private theorem mul_pow_prime_pow_ne_one {p : ℕ} {z u : G} (hzu : Commute z u)
    (hz : (orderOf z).Coprime p) (hz1 : z ≠ 1) (hu : u ^ p = 1) (k : ℕ) :
    (z * u) ^ p ^ k ≠ 1 := by
  intro h
  have h1 : (z * u) ^ p ^ (k + 1) = 1 := by rw [pow_succ, pow_mul, h, one_pow]
  have h2 : u ^ p ^ (k + 1) = 1 := by rw [pow_succ', pow_mul, hu, one_pow]
  rw [hzu.mul_pow, h2, mul_one] at h1
  have h3 : orderOf z ∣ p ^ (k + 1) := orderOf_dvd_of_pow_eq_one h1
  have h4 : orderOf z = 1 := Nat.Coprime.eq_one_of_dvd (hz.pow_right (k + 1)) h3
  exact hz1 (orderOf_eq_one_iff.mp h4)

/-- En un grupo finito, todos los dobles trasladados de `p`-subgrupos de Sylow tienen el mismo
número de elementos. -/
private theorem card_of_esDobleTrasladadoDeSylow [Finite G] {p : ℕ} [Fact p.Prime]
    {𝒜 : Finset G} (h𝒜 : EsDobleTrasladadoDeSylow p 𝒜) :
    𝒜.card = p ^ (Nat.card G).factorization p := by
  obtain ⟨Q, g, h, hQ⟩ := h𝒜
  have hinj : Function.Injective fun x : G => g * x * h := fun x y hxy => by simpa using hxy
  rw [← Q.card_eq_multiplicity, ← Set.ncard_coe_finset, hQ, Set.ncard_image_of_injective _ hinj]
  rfl

/-- En un grupo finito `G` con un elemento central `z ≠ 1` de orden coprimo con `p` y un elemento
`u ≠ 1` con `u ^ p = 1` hay una familia extremal que no es un doble trasladado de un
`p`-subgrupo de Sylow. Si `P` es un `p`-subgrupo de Sylow con `u ∈ P`, la familia
`F = (P \ {u}) ∪ {z * u}` es `p`-singular, tiene tantos elementos como `P` y no es de la forma
`g P' h`. Si una familia `p`-singular `M` de cardinal máximo es de esa forma, tiene tantos
elementos como `F`, luego `F` es extremal; si no, sirve `M`. -/
private theorem exists_extremal_no_doble_trasladado_of_central [Finite G] {p : ℕ}
    [Fact p.Prime] {z u : G} (hzc : ∀ g : G, Commute z g) (hz : (orderOf z).Coprime p)
    (hz1 : z ≠ 1) (hu : u ^ p = 1) (hu1 : u ≠ 1) :
    ∃ 𝒜 : Finset G, EsExtremal p 𝒜 ∧ ¬ EsDobleTrasladadoDeSylow p 𝒜 := by
  classical
  cases nonempty_fintype G
  have hpu : IsPGroup p (Subgroup.zpowers u) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, orderOf_eq_prime hu hu1, pow_one])
  obtain ⟨P, hP⟩ := hpu.exists_le_sylow
  have huP : u ∈ P := hP (Subgroup.mem_zpowers u)
  let S : Finset G := Finset.univ.filter (· ∈ P)
  have hmem : ∀ x, x ∈ S ↔ x ∈ P := fun x => by simp [S]
  have hS : EsDobleTrasladadoDeSylow p S := ⟨P, 1, 1, by ext x; simp [S]⟩
  have hzuP : z * u ∉ P := fun h => by
    obtain ⟨k, hk⟩ := P.isPGroup ⟨z * u, h⟩
    exact mul_pow_prime_pow_ne_one (hzc u) hz hz1 hu k (by simpa using congrArg Subtype.val hk)
  let F : Finset G := insert (z * u) (S.erase u)
  have hcard : F.card = S.card := by
    rw [Finset.card_insert_of_notMem, Finset.card_erase_add_one ((hmem u).mpr huP)]
    intro h
    exact hzuP ((hmem _).mp (Finset.mem_of_mem_erase h))
  have key : ∀ x ∈ P, x ≠ u → p ∣ orderOf (z * u * x⁻¹) := by
    intro x hx hxu
    rw [mul_assoc]
    refine dvd_orderOf_mul_of_mem P.isPGroup (hzc _) hz (mul_mem huP (inv_mem hx)) ?_
    intro h
    exact hxu (mul_inv_eq_one.mp h).symm
  have hsing : EsFamiliaPSingular p F := by
    intro σ hσ π hπ hne
    rcases Finset.mem_insert.mp hσ with rfl | hσ' <;>
      rcases Finset.mem_insert.mp hπ with rfl | hπ'
    · exact absurd rfl hne
    · exact key π ((hmem π).mp (Finset.mem_of_mem_erase hπ')) (Finset.ne_of_mem_erase hπ')
    · have := key σ ((hmem σ).mp (Finset.mem_of_mem_erase hσ')) (Finset.ne_of_mem_erase hσ')
      rwa [← orderOf_inv, mul_inv_rev, inv_inv] at this
    · have hσP := (hmem σ).mp (Finset.mem_of_mem_erase hσ')
      have hπP := (hmem π).mp (Finset.mem_of_mem_erase hπ')
      have := dvd_orderOf_mul_of_mem P.isPGroup (Commute.one_left (σ * π⁻¹)) (by simp)
        (mul_mem hσP (inv_mem hπP)) (fun h => hne (mul_inv_eq_one.mp h))
      simpa using this
  have hFno : ¬ EsDobleTrasladadoDeSylow p F := by
    rintro ⟨Q, g, h, hQ⟩
    have h1F : (1 : G) ∈ (F : Set G) := by
      have : (1 : G) ∈ S.erase u := Finset.mem_erase.mpr ⟨hu1.symm, (hmem 1).mpr (one_mem P)⟩
      exact Finset.mem_insert_of_mem this
    have hzuF : z * u ∈ (F : Set G) := Finset.mem_insert_self _ _
    rw [hQ] at h1F hzuF
    obtain ⟨a, ha, ha'⟩ := h1F
    obtain ⟨b, hb, hb'⟩ := hzuF
    have hconj : z * u = g * (b * a⁻¹) * g⁻¹ := by
      have h1 : g * a * h = 1 := ha'
      have h2 : g * b * h = z * u := hb'
      have h3 : z * u = (g * b * h) * (g * a * h)⁻¹ := by rw [h1, h2]; simp
      rw [h3]
      group
    obtain ⟨k, hk⟩ := Q.isPGroup ⟨b * a⁻¹, mul_mem hb (inv_mem ha)⟩
    have hk' : (b * a⁻¹) ^ p ^ k = 1 := by simpa using congrArg Subtype.val hk
    refine mul_pow_prime_pow_ne_one (hzc u) hz hz1 hu k ?_
    rw [hconj, conj_pow, hk', mul_one, mul_inv_cancel]
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun ℬ : Finset G => EsFamiliaPSingular p ℬ) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun σ hσ => absurd hσ (Finset.notMem_empty σ)⟩⟩
  have hMext : EsExtremal p M :=
    ⟨(Finset.mem_filter.mp hM).2, fun ℬ hℬ =>
      hmax ℬ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℬ⟩)⟩
  by_cases hMD : EsDobleTrasladadoDeSylow p M
  · refine ⟨F, ⟨hsing, fun ℬ hℬ => ?_⟩, hFno⟩
    have hMF : M.card = F.card := by
      rw [hcard, card_of_esDobleTrasladadoDeSylow hMD, card_of_esDobleTrasladadoDeSylow hS]
    exact (hMext.2 ℬ hℬ).trans hMF.le
  · exact ⟨M, hMext, hMD⟩

/-- Para `q = p ^ a ≥ 3` y `n ≥ 2`, en `GL_n(𝔽_q)` hay una familia extremal (con las definiciones
de `Enunciado.lean`) que no es un doble trasladado de un `p`-subgrupo de Sylow: se aplica
`exists_extremal_no_doble_trasladado_of_central` a una matriz escalar `z ≠ 1` y a una
transvección `u`. -/
theorem existe_extremal_no_doble_trasladado (p : ℕ) [Fact p.Prime] (a n : ℕ) (hq : 3 ≤ p ^ a)
    (hn : 2 ≤ n) :
    ∃ 𝒜 : Finset (GL (Fin n) (GaloisField p a)),
      EsExtremal p 𝒜 ∧ ¬ EsDobleTrasladadoDeSylow p 𝒜 := by
  classical
  have hp : p.Prime := Fact.out
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hq
  let _ : Fintype (GaloisField p a) := Fintype.ofFinite _
  have hcardK : Fintype.card (GaloisField p a) = p ^ a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p a ha]
  have hcardU : Fintype.card (GaloisField p a)ˣ = p ^ a - 1 := by
    rw [Fintype.card_units, hcardK]
  obtain ⟨c, hc⟩ : ∃ c : (GaloisField p a)ˣ, c ≠ 1 :=
    Fintype.exists_ne_of_one_lt_card (by omega) 1
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let z : GL (Fin n) (GaloisField p a) := Matrix.GeneralLinearGroup.scalar (Fin n) c
  let u : GL (Fin n) (GaloisField p a) := Matrix.GeneralLinearGroup.transvection i j hij 1
  have hzc : ∀ g : GL (Fin n) (GaloisField p a), Commute z g := fun g =>
    Matrix.GeneralLinearGroup.scalar_commute c g
  have hzpow : z ^ (p ^ a - 1) = 1 := by
    rw [← map_pow, ← hcardU, pow_card_eq_one, map_one]
  have hcop : (p ^ a - 1).Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have h1 : p ∣ p ^ a - (p ^ a - 1) := Nat.dvd_sub (dvd_pow_self p ha) hdvd
    have h2 : p ^ a - (p ^ a - 1) = 1 := by omega
    rw [h2] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hz : (orderOf z).Coprime p := hcop.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hzpow)
  have hz1 : z ≠ 1 := by
    intro h
    apply hc
    have h' : (z : Matrix (Fin n) (Fin n) (GaloisField p a)) i i =
        (1 : Matrix (Fin n) (Fin n) (GaloisField p a)) i i := by rw [h]; rfl
    ext
    simpa [z] using h'
  have hupow : ∀ k : ℕ, (u : Matrix (Fin n) (Fin n) (GaloisField p a)) ^ k =
      Matrix.transvection i j (k : GaloisField p a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      simp [u, Matrix.transvection_mul_transvection_same i j hij]
  have hu : u ^ p = 1 := by
    ext : 1
    rw [Units.val_pow_eq_pow_val, hupow, CharP.cast_eq_zero, Matrix.transvection_zero,
      Units.val_one]
  have hu1 : u ≠ 1 := by
    intro h
    have h' : (u : Matrix (Fin n) (Fin n) (GaloisField p a)) i j =
        (1 : Matrix (Fin n) (Fin n) (GaloisField p a)) i j := by rw [h]; rfl
    simp [u, Matrix.transvection, hij] at h'
  exact exists_extremal_no_doble_trasladado_of_central hzc hz hz1 hu hu1

/-- **Observación.** `Conjetura` es falsa tal como está formalizada: la implicación `→` ya falla
en `GL_2(𝔽_3)` (`p = 3`, `a = 1`, `n = 2`). -/
theorem conjetura_falsa_tal_como_esta_formalizada : ¬ Conjetura := by
  intro h
  obtain ⟨𝒜, hext, hno⟩ := existe_extremal_no_doble_trasladado 3 1 2 (by norm_num) le_rfl
  exact hno ((h 3 1 2 le_rfl le_rfl 𝒜).mp hext)

/-- **Observación.** `B.Conjetura` también es falsa tal como está formalizada. -/
theorem conjeturaB_falsa_tal_como_esta_formalizada : ¬ B.Conjetura := fun h =>
  conjetura_falsa_tal_como_esta_formalizada (equivalencia.mpr h)

end Observacion

end Conjeturas.Arxiv26011261302
