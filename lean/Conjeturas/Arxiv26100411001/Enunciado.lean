import Mathlib

/-!
# Restricción de la acción punto a subgrupos parabólicos (arXiv 2610.04110, conjetura principal)

Mathlib no dispone de grupos algebraicos reductivos, variedades de banderas ni cohomología
singular de variedades complejas. Por eso se usa el modelo estándar (GKM / Tymoczko) de la
cohomología de las variedades de Hessenberg semisimples regulares, que es precisamente el marco
en el que Tymoczko *define* la acción punto:

* `G` reductivo conexo complejo con toro `T ⊆ B` se codifica por su sistema de raíces
  (complejificado) `P : RootPairing ι ℂ M N`, finito, cristalográfico y reducido, con
  `M = 𝔱^*` (contiene las raíces) y `N = 𝔱` (contiene las corraíces); las raíces no tienen por
  qué generar `M` (centro de `G`).
* `H_T^*(pt; ℂ) = ℂ[𝔱] = Sym(𝔱^*)` es `SymmetricAlgebra ℂ M`; el grado polinomial `j`
  corresponde al grado cohomológico `2j`.
* Por la teoría GKM (los puntos fijos de `T` en `Hess(s,H)` son los `wB`, `w ∈ W`, y las curvas
  `T`-invariantes unen `wB` con `w s_α B` para `α ∈ Φ_H^-`, con peso `w(α)`),
  `H_T^*(Hess(s,H)) ≅ {(p_w)_{w ∈ W} : w(α) ∣ p_w - p_{w s_α} ∀ w ∈ W, α ∈ Φ_H^-}`; por ser
  equivariantemente formal, `H^*(Hess(s,H)) = H_T^*/𝔪 H_T^*` con `𝔪 = Sym^{>0}(𝔱^*)`.
  La acción punto es `(w·p)(u) = w(p(w⁻¹u))`, que desciende al cociente.
* Todo este modelo es independiente del elemento semisimple regular `s ∈ 𝔱 = N` (sólo se usa
  que ninguna raíz se anula en `s`); `s` se cuantifica en el enunciado como en el artículo, pero
  no interviene en la conclusión.
-/

namespace Conjeturas.Arxiv26100411001

noncomputable section

/-- `ℂ[𝔱] = Sym(𝔱^*) = H_T^*(pt; ℂ)`, donde `M` hace el papel de `𝔱^*`. -/
abbrev Pol (M : Type*) [AddCommGroup M] [Module ℂ M] : Type _ := SymmetricAlgebra ℂ M

/-- Acción natural de `g ∈ GL(𝔱^*)` sobre `ℂ[𝔱] = Sym(𝔱^*)`: el automorfismo de álgebras que
extiende `g` (manda la forma lineal `λ` a `g λ`). -/
def polAct {M : Type*} [AddCommGroup M] [Module ℂ M] (g : M ≃ₗ[ℂ] M) : Pol M →ₐ[ℂ] Pol M :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ M).comp g.toLinearMap)

/-- Polinomios homogéneos de grado `j` (grado cohomológico `2j`): el subespacio generado por los
productos de `j` formas lineales (para `j = 0`, las constantes). -/
def polDeg (M : Type*) [AddCommGroup M] [Module ℂ M] (j : ℕ) : Submodule ℂ (Pol M) :=
  LinearMap.range (SymmetricAlgebra.ι ℂ M) ^ j

/-- Ideal de aumento `𝔪 = Sym^{>0}(𝔱^*)` (polinomios sin término constante). -/
def aug (M : Type*) [AddCommGroup M] [Module ℂ M] : Ideal (Pol M) :=
  Ideal.span (Set.range (SymmetricAlgebra.ι ℂ M))

/-- Acción punto de Tymoczko sobre las tuplas `(p_u)_{u ∈ W'}`: `(w·p)(u) = w(p(w⁻¹ u))`. -/
def dot {M : Type*} [AddCommGroup M] [Module ℂ M] (W' : Subgroup (M ≃ₗ[ℂ] M)) (w : W') :
    (W' → Pol M) →ₗ[ℂ] (W' → Pol M) :=
  LinearMap.pi fun u => (polAct (w : M ≃ₗ[ℂ] M)).toLinearMap ∘ₗ LinearMap.proj (w⁻¹ * u)

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N)

/-- Subgrupo de `GL(𝔱^*)` generado por las reflexiones `s_i`, `i ∈ S`.
`weylSub P Set.univ` es el grupo de Weyl `W` (en su acción fiel sobre `𝔱^*`), y para
`J ⊆ Δ`, `weylSub P J = W_J = ⟨s_α : α ∈ J⟩`. -/
def weylSub (S : Set ι) : Subgroup (M ≃ₗ[ℂ] M) := Subgroup.closure (P.reflection '' S)

/-- La inclusión `W_J ↪ W` (para restringir representaciones de `W` a `W_J`). -/
def inclJ (J : Set ι) : weylSub P J →* weylSub P Set.univ :=
  Subgroup.inclusion (Subgroup.closure_mono (Set.image_mono (Set.subset_univ J)))

/-- `m` es combinación con coeficientes enteros `≥ 0` de las raíces simples `Δ = b.support`.
Para una raíz `m`, esto significa `m ∈ Φ⁺` (raíces de `𝔟`); si no, `m ∈ Φ⁻`. -/
def IsPositive (b : P.Base) (m : M) : Prop :=
  m ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι))

/-- `ΦH` (conjunto de índices de raíces) es `Φ_H^-` para un espacio de Hessenberg
`H = 𝔟 ⊕ ⨁_{α ∈ Φ_H^-} 𝔤_α`: `Φ_H^- ⊆ Φ⁻`, y `H` es `B`-estable, es decir
(`[𝔤_β, 𝔤_α] = 𝔤_{α+β}` si `α+β` es raíz) si `α ∈ Φ_H^-`, `β ∈ Φ⁺` y `α + β ∈ Φ⁻`,
entonces `α + β ∈ Φ_H^-`. -/
def IsHessenberg (b : P.Base) (ΦH : Set ι) : Prop :=
  (∀ i ∈ ΦH, ¬ IsPositive P b (P.root i)) ∧
  ∀ i ∈ ΦH, ∀ k m : ι, IsPositive P b (P.root k) → P.root m = P.root i + P.root k →
    ¬ IsPositive P b (P.root m) → m ∈ ΦH

/-- Modelo GKM de `H_T^*(Hess)` para la variedad de Hessenberg semisimple regular con grupo de
Weyl `W'` (puntos fijos) y conjunto `E` de raíces negativas del espacio de Hessenberg (aristas):
tuplas `(p_u)_{u ∈ W'}` con `u(α) ∣ p_u - p_{u s_α}` para todo `u ∈ W'` y `α ∈ E`.
Es un `ℂ[𝔱]`-submódulo (estructura de `H_T^*(pt)`-módulo: producto coordenada a coordenada). -/
def gkm (W' : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) : Submodule (Pol M) (W' → Pol M) :=
  ⨅ (u : W') (u' : W') (i : ι) (_ : i ∈ E) (_ : (u' : M ≃ₗ[ℂ] M) = u * P.reflection i),
    Submodule.comap (LinearMap.proj (R := Pol M) (φ := fun _ : W' => Pol M) u -
        LinearMap.proj (R := Pol M) (φ := fun _ : W' => Pol M) u')
      (Ideal.span {SymmetricAlgebra.ι ℂ M ((u : M ≃ₗ[ℂ] M) (P.root i))})

/-- Parte de grado `j` (grado cohomológico `2j`) del módulo GKM. -/
def gkmDeg (W' : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (j : ℕ) : Submodule ℂ (W' → Pol M) :=
  (gkm P W' E).restrictScalars ℂ ⊓ Submodule.pi Set.univ (fun _ => polDeg M j)

/-- Parte de grado `j` de `𝔪 · H_T^*(Hess)`. -/
def augGkmDeg (W' : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (j : ℕ) : Submodule ℂ (W' → Pol M) :=
  (aug M • gkm P W' E).restrictScalars ℂ ⊓ Submodule.pi Set.univ (fun _ => polDeg M j)

/-- `H^{2j}(Hess; ℂ) = (H_T^*(Hess) / 𝔪 H_T^*(Hess))` en grado `j`. -/
abbrev Coh (W' : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (j : ℕ) : Type _ :=
  gkmDeg P W' E j ⧸ (augGkmDeg P W' E j).comap (gkmDeg P W' E j).subtype

/-- La acción punto de `w ∈ W'` sobre `H^{2j}(Hess; ℂ)`, inducida por `dot` (se comprueba aquí
que `dot` preserva el módulo GKM, el grado y `𝔪 · H_T^*`, así que pasa al cociente). -/
def cohAct (W' : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) (j : ℕ) (w : W') :
    Coh P W' E j →ₗ[ℂ] Coh P W' E j :=
  have hι : ∀ (g : M ≃ₗ[ℂ] M) (m : M),
      polAct g (SymmetricAlgebra.ι ℂ M m) = SymmetricAlgebra.ι ℂ M (g m) := fun g m => by
    simp [polAct]
  have hdeg : ∀ x ∈ polDeg M j, polAct (w : M ≃ₗ[ℂ] M) x ∈ polDeg M j := by
    intro x hx
    have h1 : (LinearMap.range (SymmetricAlgebra.ι ℂ M)).map
        (polAct (w : M ≃ₗ[ℂ] M)).toLinearMap ≤ LinearMap.range (SymmetricAlgebra.ι ℂ M) := by
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨(w : M ≃ₗ[ℂ] M) m, (hι _ m).symm⟩
    have h2 := Submodule.mem_map_of_mem (f := (polAct (w : M ≃ₗ[ℂ] M)).toLinearMap) hx
    rw [polDeg, Submodule.map_pow] at h2
    exact pow_le_pow_left' h1 j h2
  have hgkm : ∀ p ∈ gkm P W' E, dot W' w p ∈ gkm P W' E := by
    intro p hp
    simp only [gkm, Submodule.mem_iInf, Submodule.mem_comap, Ideal.mem_span_singleton,
      LinearMap.sub_apply, LinearMap.proj_apply] at hp ⊢
    intro u u' i hi h
    have h' : ((w⁻¹ * u' : W') : M ≃ₗ[ℂ] M) =
        ((w⁻¹ * u : W') : M ≃ₗ[ℂ] M) * P.reflection i := by
      simp [h, mul_assoc]
    have := map_dvd (polAct (w : M ≃ₗ[ℂ] M)) (hp (w⁻¹ * u) (w⁻¹ * u') i hi h')
    rw [map_sub, hι] at this
    have e1 : ∀ v, dot W' w p v = polAct (w : M ≃ₗ[ℂ] M) (p (w⁻¹ * v)) := fun v => rfl
    rw [e1, e1]
    convert this using 2
    simp
  have haug : ∀ f ∈ aug M, polAct (w : M ≃ₗ[ℂ] M) f ∈ aug M := by
    intro f hf
    have := Ideal.mem_map_of_mem (polAct (w : M ≃ₗ[ℂ] M)) hf
    rw [aug, Ideal.map_span] at this
    refine Ideal.span_mono ?_ this
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨(w : M ≃ₗ[ℂ] M) m, (hι _ m).symm⟩
  have hsmul : ∀ p ∈ aug M • gkm P W' E, dot W' w p ∈ aug M • gkm P W' E := by
    intro p hp
    refine Submodule.smul_induction_on hp ?_ ?_
    · intro f hf q hq
      have : dot W' w (f • q) = polAct (w : M ≃ₗ[ℂ] M) f • dot W' w q := by
        ext u; simp [dot]
      rw [this]
      exact Submodule.smul_mem_smul (haug f hf) (hgkm q hq)
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy
  have hpi : ∀ p ∈ Submodule.pi Set.univ (fun _ : W' => polDeg M j),
      dot W' w p ∈ Submodule.pi Set.univ (fun _ : W' => polDeg M j) := by
    intro p hp
    simp only [Submodule.mem_pi, Set.mem_univ, true_implies] at hp ⊢
    intro u
    exact hdeg _ (hp _)
  Submodule.mapQ _ _
    ((dot W' w).restrict (p := gkmDeg P W' E j) (q := gkmDeg P W' E j)
      (fun p hp => ⟨hgkm p hp.1, hpi p hp.2⟩))
    (fun p hp => ⟨hsmul p hp.1, hpi p hp.2⟩)

/-- Longitud de Coxeter `ℓ(w)`: mínima longitud de una palabra en las reflexiones simples
`s_i`, `i ∈ Δ = b.support`, cuyo producto es `w`. -/
def len (b : P.Base) (w : M ≃ₗ[ℂ] M) : ℕ :=
  sInf {n | ∃ l : List ι, l.length = n ∧ (∀ i ∈ l, i ∈ b.support) ∧
    (l.map P.reflection).prod = w}

/-- `^J W = {v ∈ W : ℓ(s_α v) = ℓ(v) + 1 ∀ α ∈ J}` (representantes de longitud mínima de las
coclases `W_J v`). -/
def minReps (b : P.Base) (J : Set ι) : Set (M ≃ₗ[ℂ] M) :=
  {v | v ∈ weylSub P Set.univ ∧ ∀ i ∈ J, len P b (P.reflection i * v) = len P b v + 1}

/-- `ℓ_H(w) = |{α ∈ Φ_H^- : w(α) ∈ Φ⁺}|`. -/
def ellH (b : P.Base) (ΦH : Set ι) (w : M ≃ₗ[ℂ] M) : ℕ :=
  Set.ncard {i | i ∈ ΦH ∧ IsPositive P b (w (P.root i))}

/-- Raíces negativas `Φ_{H_v}^-` del espacio de Hessenberg `H_v = Ad(v̇)H ∩ 𝔩_J` de `𝔩_J`
(respecto de `𝔟 ∩ 𝔩_J`): las `γ ∈ Φ_J = ℤJ ∩ Φ` con `γ ∈ Φ⁻` y `𝔤_γ ⊆ Ad(v̇)H`, es decir
`v⁻¹(γ) ∈ Φ⁺ ∪ Φ_H^-` (pues `Ad(v̇) 𝔤_β = 𝔤_{v(β)}`). -/
def leviHess (b : P.Base) (ΦH J : Set ι) (v : M ≃ₗ[ℂ] M) : Set ι :=
  {k | P.root k ∈ AddSubgroup.closure (P.root '' J) ∧ ¬ IsPositive P b (P.root k) ∧
    (IsPositive P b (v.symm (P.root k)) ∨ ∃ m ∈ ΦH, P.root m = v.symm (P.root k))}

end

/-- **Conjetura principal** (arXiv 2610.04110):

"If $s \in \mathfrak t$ is regular semisimple, $H \subseteq \mathfrak g$ is a Hessenberg space,
and $J \subseteq \Delta$, then for each $j \geq 0$, we have an isomorphism of
$W_J$-representations (with respect to the various dot actions),
$$H^{2j}(\mathrm{Hess}(s,H))\downarrow^W_{W_J} \cong
  \bigoplus_{v \in {}^J W} H^{2(j-\ell_H(v))}(\mathrm{Hess}(s,H_v)).$$"

Formalización:
* `G` (reductivo conexo complejo) ↔ `P : RootPairing ι ℂ M N` con `ι` finito,
  cristalográfico y reducido (`M = 𝔱^*`, `N = 𝔱`); `B ⊇ T` ↔ una base `b : P.Base`,
  `Δ = b.support`, `Φ⁺` = raíces en el cono `ℕ`-generado por `Δ` (`IsPositive`).
* `s ∈ 𝔱` semisimple regular ↔ `s : N` con `α(s) ≠ 0` para toda raíz `α` (el modelo GKM no
  depende de `s`).
* `W` ↔ `weylSub P Set.univ` (subgrupo de `GL(𝔱^*)` generado por las reflexiones);
  `W_J = ⟨s_α : α ∈ J⟩` ↔ `weylSub P J`; restricción a `W_J` vía `inclJ`.
* `H` ↔ `ΦH = Φ_H^-` (índices de raíces) con `IsHessenberg`.
* `H^{2j}(Hess(s,H))` con la acción punto ↔ `Coh P (weylSub P Set.univ) ΦH j` con `cohAct`
  (modelo GKM, ver la cabecera del fichero); `H^{2k}(Hess(s,H_v))` con la acción punto de `W_J`
  ↔ `Coh P (weylSub P J) (leviHess P b ΦH J v) k` (mismo toro `T`, puntos fijos `W_J`).
* `^J W` ↔ `minReps`, `ℓ_H` ↔ `ellH`, `ℓ` ↔ `len`.
* Convenio `H^{2m} = 0` si `m < 0`: la suma directa se toma sólo sobre los `v ∈ ^J W` con
  `ℓ_H(v) ≤ j` (los demás sumandos son nulos), así que la resta natural `j - ℓ_H(v)` es exacta.
* "Isomorfismo de `W_J`-representaciones" ↔ existe un isomorfismo `ℂ`-lineal `e` hacia el
  producto (finito, luego suma directa) que entrelaza las acciones punto:
  `e (x · c) = (x · (e c)_v)_v` para todo `x ∈ W_J`. -/
def Conjetura : Prop :=
  ∀ (ι M N : Type) [Finite ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (s : N), (∀ i, P.toLinearMap (P.root i) s ≠ 0) →
    ∀ ΦH : Set ι, IsHessenberg P b ΦH →
    ∀ (J : Set ι), J ⊆ (b.support : Set ι) → ∀ j : ℕ,
      ∃ e : Coh P (weylSub P Set.univ) ΦH j ≃ₗ[ℂ]
          ((v : {v : M ≃ₗ[ℂ] M // v ∈ minReps P b J ∧ ellH P b ΦH v ≤ j}) →
            Coh P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1)),
        ∀ (x : weylSub P J) (c : Coh P (weylSub P Set.univ) ΦH j) v,
          e (cohAct P (weylSub P Set.univ) ΦH j (inclJ P J x) c) v =
            cohAct P (weylSub P J) (leviHess P b ΦH J v.1) (j - ellH P b ΦH v.1) x (e c v)

end Conjeturas.Arxiv26100411001
