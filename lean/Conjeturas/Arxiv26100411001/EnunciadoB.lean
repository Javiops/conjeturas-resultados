import Mathlib

/-!
# arXiv 2610.04110, conjetura `maincon` (formalización B)

Restricción a `W_J` de la acción punto de Tymoczko sobre la cohomología de las variedades de
Hessenberg regulares semisimples.

Mathlib no dispone de grupos reductivos, variedades bandera ni cohomología singular de
variedades complejas con acción de grupo. Por eso:

* el grupo reductivo `G ⊇ B ⊇ T` se codifica por su datum de raíces complejo: un
  `RootPairing ι ℂ (Fin n → ℂ) N` finito, cristalográfico y reducido (`𝔱^* = ℂ^n`, `𝔱 = N`),
  más una base `b : P.Base` (las raíces simples de `B`);
* `H^*(Hess(s,H); ℂ)` con la acción punto se describe mediante la presentación GKM de
  Tymoczko, que es también la definición de la acción punto usada en el artículo:
  `H_T^*(Hess(s,H)) = {p : W → S | u(γ) ∣ p(u) - p(u s_γ) para u ∈ W, γ ∈ Φ_H^-}` con
  `S = Sym(𝔱^*)`, `(w · p)(u) = w (p (w⁻¹ u))`, y
  `H^*(Hess(s,H)) = H_T^*(Hess(s,H)) / S₊ · H_T^*(Hess(s,H))` (formalidad equivariante),
  con `H^{2j}` = parte de grado polinomial `j`.

Los puntos fijos de `T` en `Hess(s,H)` son los `uB`, `u ∈ W`. Para `γ ∈ Φ_H^-` la curva
`T`-invariante `\overline{U_{uγ} u̇ B}` está contenida en `Hess(s,H)` (porque `s` es regular),
une `uB` con `u s_γ B` y tiene peso `u(γ)`; son todas las curvas `T`-invariantes. Este grafo
GKM no depende del elemento regular `s`.
-/

namespace Conjeturas.Arxiv26100411001.B

open MvPolynomial

/-- `S = Sym(𝔱^*) = H_T^*(pt; ℂ)`. Se identifica `𝔱^*` con `ℂ^n = (Fin n → ℂ)`, de modo que
`S = ℂ[x_0, …, x_{n-1}]`, donde `x_i` es el `i`-ésimo vector coordenado de `𝔱^*`. El grado
polinomial `d` corresponde al grado cohomológico `2d`. -/
abbrev Pol (n : ℕ) : Type := MvPolynomial (Fin n) ℂ

/-- Un elemento `m = (mᵢ) ∈ 𝔱^* = ℂ^n`, visto como el polinomio lineal `∑ mᵢ xᵢ ∈ S`. -/
noncomputable def lin (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] Pol n where
  toFun m := ∑ i, m i • X i
  map_add' m m' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c m := by simp [Finset.smul_sum, smul_smul]

/-- El endomorfismo de `ℂ`-álgebras de `S = Sym(𝔱^*)` que extiende un endomorfismo lineal `f`
de `𝔱^*` (`xᵢ ↦ lin (f eᵢ)`), junto con su propiedad característica `φ (lin m) = lin (f m)`. -/
noncomputable def polAct {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    {φ : Pol n →ₐ[ℂ] Pol n // ∀ m, φ (lin n m) = lin n (f m)} :=
  ⟨aeval fun i => lin n (f (Pi.single i 1)), fun m => by
    have h : (aeval fun i => lin n (f (Pi.single i 1)) : Pol n →ₐ[ℂ] Pol n).toLinearMap ∘ₗ lin n
        = lin n ∘ₗ f := by
      ext i : 1
      apply LinearMap.ext_ring
      simp [lin, Pi.single_apply]
    exact LinearMap.congr_fun h m⟩

variable {ι N : Type} [AddCommGroup N] [Module ℂ N] {n : ℕ}

/-- Acción de `w ∈ Aut(P)` (en particular de `w ∈ W`) sobre `S = Sym(𝔱^*)`, inducida por su
acción lineal `RootPairing.Equiv.weightHom P w` sobre `𝔱^*`. -/
noncomputable def wAct (P : RootPairing ι ℂ (Fin n → ℂ) N) : P.Aut →* (Pol n →ₐ[ℂ] Pol n) where
  toFun w := (polAct (RootPairing.Equiv.weightHom P w).toLinearMap).1
  map_one' := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [polAct, lin, Pi.single_apply]
  map_mul' w₁ w₂ := by
    apply MvPolynomial.algHom_ext
    intro i
    have hX : ∀ (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)), (polAct f).1 (X i) = lin n (f (Pi.single i 1)) :=
      fun f => aeval_X _ _
    have hk : ∀ (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) m, (polAct f).1 (lin n m) = lin n (f m) :=
      fun f => (polAct f).2
    simp only [AlgHom.mul_apply, hX, hk]
    simp

/-- Acción punto de Tymoczko de un subgrupo `K ≤ Aut(P)` (será `W` o `W_J`) sobre las tuplas
`p : K → S` (un polinomio por cada punto fijo `uB`, `u ∈ K`): `(w · p)(u) = w (p (w⁻¹ u))`. -/
noncomputable def dotRep (P : RootPairing ι ℂ (Fin n → ℂ) N) (K : Subgroup P.Aut) :
    Representation ℂ K (K → Pol n) where
  toFun w := LinearMap.pi fun u => (wAct P w).toLinearMap ∘ₗ LinearMap.proj (w⁻¹ * u)
  map_one' := by
    refine LinearMap.ext fun p => funext fun u => ?_
    simp
  map_mul' w₁ w₂ := by
    refine LinearMap.ext fun p => funext fun u => ?_
    simp only [Subgroup.coe_mul, map_mul]
    simp [mul_assoc]

/-- Presentación GKM de `H_T^*(Hess; ℂ)` para la variedad de Hessenberg regular semisimple cuyos
puntos fijos son los `uB`, `u ∈ K`, y cuyo conjunto de raíces negativas de Hessenberg es `E`:
las tuplas `p : K → S` tales que `u(γ) ∣ p(u) - p(u s_γ)` para todo `u ∈ K` y `γ ∈ E`
(arista GKM entre `u` y `u s_γ` con peso `u(γ)`). -/
noncomputable def gkm (P : RootPairing ι ℂ (Fin n → ℂ) N) (K : Subgroup P.Aut) (E : Set ι) :
    Submodule ℂ (K → Pol n) where
  carrier := {p | ∀ (u u' : K) (γ : ι), γ ∈ E →
    (u' : P.Aut) = u * RootPairing.Equiv.reflection P γ →
    lin n (RootPairing.Equiv.weightHom P u (P.root γ)) ∣ p u - p u'}
  add_mem' := by
    intro p q hp hq u u' γ hγ h
    simpa [add_sub_add_comm] using dvd_add (hp u u' γ hγ h) (hq u u' γ hγ h)
  zero_mem' := by
    intro u u' γ _ _
    simp
  smul_mem' := by
    intro c p hp u u' γ hγ h
    simpa [smul_eq_C_mul, mul_sub] using dvd_mul_of_dvd_right (hp u u' γ hγ h) (C c)

/-- `H_T^*(Hess)` (modelo GKM) es estable bajo la acción punto. -/
noncomputable def gkmSub (P : RootPairing ι ℂ (Fin n → ℂ) N) (K : Subgroup P.Aut) (E : Set ι) :
    Subrepresentation (dotRep P K) where
  toSubmodule := gkm P K E
  apply_mem_toSubmodule := by
    intro w p hp u u' γ hγ h
    have h' : ((w⁻¹ * u' : K) : P.Aut) = ((w⁻¹ * u : K) : P.Aut) * RootPairing.Equiv.reflection P γ := by
      simp [h]
    have hd := map_dvd (wAct P w) (hp (w⁻¹ * u) (w⁻¹ * u') γ hγ h')
    have hk : wAct P w (lin n (RootPairing.Equiv.weightHom P ((w⁻¹ * u : K) : P.Aut) (P.root γ)))
        = lin n (RootPairing.Equiv.weightHom P u (P.root γ)) := by
      rw [show (wAct P w) = (polAct (RootPairing.Equiv.weightHom P w).toLinearMap).1 from rfl,
        (polAct _).2]
      congr 1
      rw [LinearEquiv.coe_coe, ← mul_apply_eq_comp, ← map_mul, ← Subgroup.coe_mul,
        mul_inv_cancel_left]
    rw [hk, map_sub] at hd
    simpa [dotRep] using hd

/-- Las tuplas cuyas componentes son todas homogéneas de grado `j` (grado cohomológico `2j`). -/
noncomputable def degSub (P : RootPairing ι ℂ (Fin n → ℂ) N) (K : Subgroup P.Aut) (j : ℕ) :
    Subrepresentation (dotRep P K) where
  toSubmodule := Submodule.pi Set.univ fun _ => homogeneousSubmodule (Fin n) ℂ j
  apply_mem_toSubmodule := by
    intro w p hp u _
    have hl : ∀ m, (lin n m).IsHomogeneous 1 := by
      intro m
      rw [← mem_homogeneousSubmodule]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℂ i))
    have h := ((mem_homogeneousSubmodule _ _).1 (hp (w⁻¹ * u) (Set.mem_univ _))).aeval
      (fun i => lin n ((RootPairing.Equiv.weightHom P w).toLinearMap (Pi.single i 1)))
      (fun i => hl _)
    rw [one_mul] at h
    exact (mem_homogeneousSubmodule _ _).2 h

/-- `S₊ · H_T^*(Hess)`: el subespacio generado por los productos `f • p` con `f ∈ S₊`
(término constante nulo) y `p ∈ H_T^*(Hess)`. -/
noncomputable def augSub (P : RootPairing ι ℂ (Fin n → ℂ) N) (K : Subgroup P.Aut) (E : Set ι) :
    Subrepresentation (dotRep P K) where
  toSubmodule := Submodule.span ℂ
    {q | ∃ f : Pol n, constantCoeff f = 0 ∧ ∃ p ∈ gkm P K E, q = f • p}
  apply_mem_toSubmodule := by
    intro w
    have hc : ∀ f : Pol n, constantCoeff (wAct P w f) = constantCoeff f := by
      intro f
      have : (constantCoeff : Pol n →+* ℂ).comp (wAct P w).toRingHom = constantCoeff := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp
        · intro i
          simp [wAct, polAct, lin]
      exact RingHom.congr_fun this f
    have hle : Submodule.span ℂ
          {q | ∃ f : Pol n, constantCoeff f = 0 ∧ ∃ p ∈ gkm P K E, q = f • p} ≤
        (Submodule.span ℂ
          {q | ∃ f : Pol n, constantCoeff f = 0 ∧ ∃ p ∈ gkm P K E, q = f • p}).comap
          (dotRep P K w) := by
      rw [Submodule.span_le]
      rintro _ ⟨f, hf, p, hp, rfl⟩
      apply Submodule.subset_span
      refine ⟨wAct P w f, by rw [hc, hf], dotRep P K w p,
        (gkmSub P K E).apply_mem_toSubmodule w hp, ?_⟩
      funext u
      simp [dotRep]
    exact fun q hq => hle hq

/-- `H_T^{2j}(Hess)`: la parte de grado `j` del modelo GKM. -/
noncomputable def gkmDegSub (P : RootPairing ι ℂ (Fin n → ℂ) N) (K : Subgroup P.Aut) (E : Set ι)
    (j : ℕ) : Subrepresentation (dotRep P K) where
  toSubmodule := (gkmSub P K E).toSubmodule ⊓ (degSub P K j).toSubmodule
  apply_mem_toSubmodule w _ hv :=
    ⟨(gkmSub P K E).apply_mem_toSubmodule w hv.1, (degSub P K j).apply_mem_toSubmodule w hv.2⟩

/-- `H^{2j}(Hess) = (H_T^*(Hess) / S₊ · H_T^*(Hess))_j
= H_T^{2j}(Hess) / (H_T^{2j}(Hess) ∩ S₊ · H_T^*(Hess))`, con la acción punto inducida. -/
noncomputable def cohRep (P : RootPairing ι ℂ (Fin n → ℂ) N) (K : Subgroup P.Aut) (E : Set ι)
    (j : ℕ) :
    Representation ℂ K ((gkmDegSub P K E j).toSubmodule ⧸
      (augSub P K E).toSubmodule.comap (gkmDegSub P K E j).toSubmodule.subtype) :=
  Representation.quotient (gkmDegSub P K E j).toRepresentation _ (by
    intro w x hx
    exact (augSub P K E).apply_mem_toSubmodule w hx)

/-- Longitud de Coxeter respecto de las reflexiones simples `s_α`, `α ∈ Δ`: el mínimo número
de reflexiones simples cuyo producto es `w` (para `w ∈ W` ese conjunto es no vacío). -/
noncomputable def coxLength (P : RootPairing ι ℂ (Fin n → ℂ) N) (b : P.Base) (w : P.Aut) : ℕ :=
  sInf {k | ∃ l : List ι, l.length = k ∧ (∀ i ∈ l, i ∈ b.support) ∧
    (l.map (RootPairing.Equiv.reflection P)).prod = w}

/-- `ᴶW = {v ∈ W : ℓ(s_α v) = ℓ(v) + 1 para todo α ∈ J}`. -/
def minReps (P : RootPairing ι ℂ (Fin n → ℂ) N) (b : P.Base) (J : Set ι) : Set P.weylGroup :=
  {v | ∀ i ∈ J, coxLength P b (RootPairing.Equiv.reflection P i * v) = coxLength P b v + 1}

/-- `ℓ_H(w) = #{α ∈ Φ_H^- : w(α) ∈ Φ⁺}` (`indexHom P w i` es el índice de la raíz `w(αᵢ)`). -/
noncomputable def lengthH (P : RootPairing ι ℂ (Fin n → ℂ) N) (b : P.Base) (ΦH : Set ι)
    (w : P.Aut) : ℕ :=
  {i | i ∈ ΦH ∧ b.IsPos (RootPairing.Equiv.indexHom P w i)}.ncard

/-- `W_J = ⟨s_α : α ∈ J⟩`. -/
noncomputable def weylJ (P : RootPairing ι ℂ (Fin n → ℂ) N) (J : Set ι) : Subgroup P.Aut :=
  Subgroup.closure (RootPairing.Equiv.reflection P '' J)

/-- La inclusión `W_J ≤ W`. -/
noncomputable def inclJ (P : RootPairing ι ℂ (Fin n → ℂ) N) (J : Set ι) :
    weylJ P J →* P.weylGroup :=
  Subgroup.inclusion (Subgroup.closure_mono (Set.image_subset_range _ _))

/-- `Φ_{H_v}^-`: las raíces negativas `β ∈ Φ_J = ℤJ ∩ Φ` con `𝔤_β ⊆ H_v = Ad(v̇)H ∩ 𝔩_J`, es decir,
con `v⁻¹(β) ∈ Φ⁺ ∪ Φ_H^-` (pues `Ad(v̇)⁻¹ 𝔤_β = 𝔤_{v⁻¹β}`). -/
def negRootsHv (P : RootPairing ι ℂ (Fin n → ℂ) N) (b : P.Base) (ΦH J : Set ι) (v : P.Aut) :
    Set ι :=
  {k | P.root k ∈ AddSubgroup.closure (P.root '' J) ∧ b.height k < 0 ∧
    (b.IsPos (RootPairing.Equiv.indexHom P v⁻¹ k) ∨ RootPairing.Equiv.indexHom P v⁻¹ k ∈ ΦH)}

/-- `ΦH` (índices de raíces) es el conjunto `Φ_H^-` de un espacio de Hessenberg
`H = 𝔟 ⊕ ⨁_{α ∈ ΦH} 𝔤_α`: son raíces negativas y `H` es `B`-estable, i.e. `[𝔟, H] ⊆ H`; como
`[𝔤_β, 𝔤_α] = 𝔤_{α+β}` cuando `α, β, α + β ∈ Φ`, esto equivale a: si `α ∈ ΦH`, `β ∈ Φ⁺` y
`α + β ∈ Φ⁻`, entonces `α + β ∈ ΦH`. -/
def IsHessenberg (P : RootPairing ι ℂ (Fin n → ℂ) N) (b : P.Base) (ΦH : Set ι) : Prop :=
  (∀ i ∈ ΦH, b.height i < 0) ∧
  ∀ i ∈ ΦH, ∀ k l : ι, b.IsPos k → P.root l = P.root i + P.root k → b.height l < 0 → l ∈ ΦH

/-- **Conjetura `maincon` de arXiv 2610.04110.**

> If $s \in \mathfrak t$ is regular semisimple, $H \subseteq \mathfrak g$ is a Hessenberg space,
> and $J \subseteq \Delta$, then for each $j \geq 0$, we have an isomorphism of
> $W_J$-representations (with respect to the various dot actions),
> $$H^{2j}(\mathrm{Hess}(s,H))\downarrow^W_{W_J} \cong
>   \bigoplus_{v \in {}^JW} H^{2(j-\ell_H(v))}(\mathrm{Hess}(s,H_v)).$$

Formalización:
* `G` reductivo conexo complejo, `T ⊆ B`: su datum de raíces complejo, un
  `RootPairing ι ℂ (Fin n → ℂ) N` finito, cristalográfico y reducido `P` (`𝔱^* = ℂ^n` contiene
  las raíces `P.root i`; `𝔱 = N` contiene las corraíces), sin exigir que las raíces generen
  `𝔱^*` (puede haber centro); `b : P.Base` son las raíces simples `Δ` de `B` y
  `Φ⁺ = {i | b.IsPos i}`, `Φ⁻ = {i | b.height i < 0}`.
* `W = N_G(T)/T`: `P.weylGroup` (generado por las reflexiones), que actúa sobre `𝔱^*` por
  `RootPairing.Equiv.weightHom` y sobre las raíces por `RootPairing.Equiv.indexHom`.
* `s ∈ 𝔱` regular semisimple: `α(s) ≠ 0` para toda raíz `α`. (El modelo GKM no depende de `s`.)
* espacio de Hessenberg `H`: `ΦH = Φ_H^-` con `IsHessenberg P b ΦH`.
* `J ⊆ Δ`: `J ⊆ b.support`; `W_J = weylJ P J`; `ᴶW = minReps P b J`; `ℓ_H = lengthH P b ΦH`;
  `Φ_{H_v}^- = negRootsHv P b ΦH J v`.
* `H^{2j}(Hess(s,H))` con la acción punto de `W`: `cohRep P P.weylGroup ΦH j` (modelo GKM);
  `↓^W_{W_J}`: composición con `inclJ P J : W_J →* W`.
* `H^{2k}(Hess(s,H_v))` con la acción punto de `W_J` (el grupo de Weyl de `L_J`):
  `cohRep P (weylJ P J) (negRootsHv P b ΦH J v) k`.
* la suma directa con la convención `H^{2m} = 0` para `m < 0`: `Representation.directSum`
  indexada por los `v ∈ ᴶW` con `ℓ_H(v) ≤ j` (así `j - ℓ_H(v)` no se trunca en `ℕ`).
* isomorfismo de `W_J`-representaciones: `Nonempty (Representation.Equiv _ _)`. -/
def Conjetura : Prop :=
  ∀ (n : ℕ) (ι N : Type) [Finite ι] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ (Fin n → ℂ) N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (s : N), (∀ i, P.toLinearMap (P.root i) s ≠ 0) →
    ∀ ΦH : Set ι, IsHessenberg P b ΦH →
    ∀ J : Set ι, J ⊆ b.support →
    ∀ j : ℕ,
      Nonempty (Representation.Equiv
        ((cohRep P P.weylGroup ΦH j).comp (inclJ P J))
        (Representation.directSum
          fun v : {v : P.weylGroup // v ∈ minReps P b J ∧ lengthH P b ΦH v ≤ j} =>
            cohRep P (weylJ P J) (negRootsHv P b ΦH J v) (j - lengthH P b ΦH v)))

end Conjeturas.Arxiv26100411001.B
