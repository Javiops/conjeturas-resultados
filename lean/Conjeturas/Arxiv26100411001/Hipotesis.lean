import Conjeturas.Arxiv26100411001.Enunciado

/-!
# El «Hecho A» de la prueba escrita (arXiv 2610.04110) como hipótesis explícita

La prueba escrita de la conjetura principal (`casos/arxiv-2610-04110-01/prueba.md`, revisada por
dos árbitros) es elemental salvo por un único ingrediente externo, el **Hecho A** de su §1:
resultados geométricos publicados sobre las variedades de Hessenberg semisimples regulares
`X = Hess(s,H') ⊆ G'/B'` de un grupo reductivo conexo complejo `G' ⊇ B' ⊇ T`. Mathlib no tiene esa
geometría. Este archivo **enuncia** el Hecho A (no lo demuestra) con las definiciones de
`Enunciado.lean`, para poder usarlo como hipótesis de una prueba formal condicional.

## Diccionario

En `Enunciado.lean` la cohomología ES el modelo GKM, de modo que el Hecho A pasa a ser un
enunciado puramente algebraico. Para `G'` con grupo de Weyl `W'` (subgrupo de `GL(𝔱^*)`) y espacio
de Hessenberg `H'` con raíces negativas `E = Φ_{H'}^-`:

* `S = Sym(𝔱^*) = H_T^*(pt)` ↔ `Pol M`;
* el anillo GKM `R_{H'}` de la prueba (§0) ↔ `gkm P W' E`;
* `H^{2k}(X) ≅ (R_{H'} / S⁺ R_{H'})_k` ↔ `Coh P W' E k`;
* `ℓ_{H'}(x) = |{α ∈ Φ_{H'}^- : x(α) ∈ Φ⁺}|` ↔ `ellH P b E x`.

El Hecho A tiene tres partes. **(A1)** (`H_T^*(X) ≅ R_{H'}` por restricción a los puntos fijos) es
justamente la identificación que `Enunciado.lean` adopta como definición, y a través de ella se
define la acción punto (Tymoczko, *Permutation actions on equivariant cohomology of flag
varieties*, Contemp. Math. 460 (2008)): no tiene contenido en el modelo y no se incluye. Las otras
dos son `HechoA2` (libertad sobre `S`) y `HechoA3` (números de Betti), y `HechoA` las afirma para
los dos casos a los que la prueba las aplica: `(G, B, H)` y los factores de Levi `(L_J, B_J, H_v)`.

## Precisiones de los árbitros sobre las citas

No cambian los enunciados, pero hacen falta para leerlos como teoremas publicados:

* la filtrabilidad de la descomposición de Białynicki-Birula, necesaria para deducir
  `H^{impar}(X) = 0` y contar celdas, está en Białynicki-Birula, Bull. Acad. Polon. Sci. 24 (1976);
* De Mari–Procesi–Shayman trabajan con `G'` semisimple; si `G'` es reductivo se pasa al grupo
  derivado (`G'/B'` no cambia y la parte central de `s` no interviene);
* `T` puede actuar de forma no efectiva (el centro de `G'`, o `Z(L_J)°` sobre `L_J/B_J`, actúa
  trivialmente): la formalidad equivariante y el teorema de localización siguen valiendo, con
  `S = Sym(𝔱^*)` para el toro completo;
* Goresky–Kottwitz–MacPherson usan coeficientes reales; el paso a `ℂ` es un cambio de base plano.
-/

namespace Conjeturas.Arxiv26100411001

section

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N)

/-- **(A2) del Hecho A** en el modelo GKM: el módulo GKM `R_{H'} = gkm P W' E`
(`≅ H_T^*(Hess(s,H'))`) es un módulo **libre** sobre `S = Pol M = H_T^*(pt)`.

Es la única parte de (A2) con contenido en el modelo: «`H^{impar}(X) = 0`» no se puede enunciar
(el modelo sólo tiene grados pares) y «`H_T^*(X) ⊗_S ℂ ≅ H^*(X)`» es la definición de `Coh`
(`R_{H'} / S⁺ R_{H'}`, grado a grado). No se pide base homogénea ni se fija el rango: la prueba
los obtiene de la libertad (Nakayama graduado, Lema 2.2).

Por qué es un teorema publicado (prueba.md, §1):
* `X = Hess(s,H')` es cerrada en `G'/B'`, lisa y de dimensión `|Φ_{H'}^-|` para `s` semisimple
  regular (De Mari–Procesi–Shayman, *Hessenberg varieties*, Trans. AMS 332 (1992) 529–534), y es
  `T`-estable con puntos fijos aislados `xB'`, `x ∈ W'`.
* Por el teorema de Białynicki-Birula (Ann. of Math. 98 (1973) 480–497, Thm. 4.3; véase también
  Tymoczko, *Paving Hessenberg varieties by affines*, Selecta Math. 13 (2007)), `X` tiene una
  descomposición filtrable en celdas afines, luego `H^{impar}(X) = 0`.
* Con `H^{impar}(X) = 0` la sucesión espectral de `X_T → BT` degenera (formalidad equivariante):
  `H_T^*(X)` es un `S`-módulo libre y `H_T^*(X) ⊗_S ℂ ≅ H^*(X)` (Goresky–Kottwitz–MacPherson,
  Invent. Math. 131 (1998) 25–83, §1.2; Brion, *Equivariant cohomology and equivariant
  intersection theory*, 1998, §1).
* Por el teorema de localización (Goresky–Kottwitz–MacPherson 1998, Thm. 1.2.2), la restricción a
  los puntos fijos identifica `H_T^*(X)`, como `S`-módulo, con `R_{H'}`: las curvas `T`-invariantes
  de `X` unen `xB'` con `x s_β B'` (`β ∈ -Φ_{H'}^-`) y tienen peso `±x(β)`. Es la parte (A1). -/
def HechoA2 (W' : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) : Prop :=
  Module.Free (Pol M) (gkm P W' E)

/-- **(A3) del Hecho A** en el modelo GKM: fórmula de los números de Betti,
`dim H^{2k}(Hess(s,H')) = #{x ∈ W' : ℓ_{H'}(x) = k}` para todo `k`, es decir,
`∑_k dim H^{2k}(Hess(s,H')) t^k = P_{H'}(t) := ∑_{x ∈ W'} t^{ℓ_{H'}(x)}`, con
`H^{2k}(Hess(s,H')) = Coh P W' E k` y `ℓ_{H'} = ellH P b E`.

De las otras dos igualdades que la prueba escribe en (A3), `HS(R_{H'}/S⁺R_{H'}) = P_{H'}(t)` es
en el modelo esta misma fórmula, y `HS(R_{H'}) = P_{H'}(t)/(1-t)^r` es consecuencia de ella y de
(A2); no se incluye aparte.

Por qué es un teorema publicado (prueba.md, §1): sea `λ₀` un cocarácter de `T` con
`⟨β, λ₀⟩ > 0` para toda raíz positiva `β` de `G'`. Sus puntos fijos en la variedad proyectiva lisa
`X` son los `xB'`, aislados, y `T_{xB'} X = ⨁_{γ ∈ x(Φ_{H'}^-)} 𝔤_γ`. Por el teorema de
Białynicki-Birula (Ann. of Math. 98 (1973) 480–497, Thm. 4.3), `X` tiene una descomposición
filtrable en celdas afines, una por cada `x ∈ W'`, de dimensión
`|x(Φ_{H'}^-) ∩ Φ'⁺| = ℓ_{H'}(x)`. Por tanto el polinomio de Poincaré de `X` es
`∑_x t^{ℓ_{H'}(x)}` (es palíndromo, así que da igual contar dimensiones o codimensiones de
celdas). Véanse también De Mari–Procesi–Shayman (1992) y Tymoczko, *Paving Hessenberg varieties by
affines*, Selecta Math. 13 (2007). La identificación de `H^{2k}(X)` con `Coh P W' E k` es
(A1) + (A2). -/
def HechoA3 (b : P.Base) (W' : Subgroup (M ≃ₗ[ℂ] M)) (E : Set ι) : Prop :=
  ∀ k : ℕ, Module.finrank ℂ (Coh P W' E k) =
    Nat.card {x : M ≃ₗ[ℂ] M // x ∈ W' ∧ ellH P b E x = k}

end

/-- **Hecho A** de la prueba escrita (prueba.md, §1), partes (A2) y (A3), para los dos casos a los
que la prueba lo aplica: «Aplicaremos el Hecho A dos veces. Primero, a `(G,B,H)`. Segundo, a
`(L_J,B_J,H_v)`». Los datos se cuantifican como en el enunciado principal de `Enunciado.lean`:
`P` ↔ `G ⊇ T` (reductivo conexo complejo), `b` ↔ `B` (`Δ = b.support`), `s ∈ 𝔱` semisimple
regular y `ΦH = Φ_H^-` de Hessenberg.

1. **`(G, B, H)`**: vértices `W = weylSub P Set.univ`, aristas `Φ_H^- = ΦH`. El módulo GKM de
   `Hess(s,H)` es libre sobre `S` (`HechoA2`) y `dim H^{2k}(Hess(s,H)) = #{x ∈ W : ℓ_H(x) = k}`
   (`HechoA3`).
2. **`(L_J, B_J, H_v)`** para cada `J ⊆ Δ` y cada `v ∈ ^J W`: vértices `W_J = weylSub P J`, aristas
   `Φ_{H_v}^- = leviHess P b ΦH J v`. El módulo GKM de `Hess(s,H_v)` es libre sobre el mismo `S`
   (`HechoA2`) y `dim H^{2k}(Hess(s,H_v)) = #{u ∈ W_J : ℓ_{H_v}(u) = k}` (`HechoA3`).

Cada cláusula es el teorema publicado que explican `HechoA2` y `HechoA3`, aplicado a un grupo
reductivo conexo con toro maximal `T` y a un espacio de Hessenberg suyo. Para la segunda aplicación
(prueba.md, §0, §1 y Lema 3.2):
* `L_J` es reductivo conexo con el **mismo** toro maximal `T` (luego el mismo `S = Pol M`), sistema
  de raíces `Φ_J = ℤJ ∩ Φ`, Borel `B_J = B ∩ L_J` con raíces simples `J`, y grupo de Weyl
  `N_{L_J}(T)/T = W_J ⊆ W` con la acción restringida sobre `𝔱^*` (Springer, *Linear Algebraic
  Groups*, 2ª ed., §8.4 y §9.2; Humphreys, *Linear Algebraic Groups*, §30.2);
* `s` es regular para `L_J` porque `Φ_J ⊆ Φ`;
* para `v ∈ ^J W`, `H_v = Ad(v̇)H ∩ 𝔩_J` es un espacio de Hessenberg de `(L_J, B_J)` con
  `Φ_{H_v}^- = {γ ∈ Φ_J^- : v⁻¹γ ∈ Φ_H^-}`, que es `leviHess P b ΦH J v` (Lema 3.2 de la prueba;
  es el hecho citado de Precup);
* `ℓ_{H_v}(u) = |{γ ∈ Φ_{H_v}^- : u(γ) ∈ Φ_J⁺}|` es `ellH P b (leviHess P b ΦH J v) u`, porque
  `u(γ) ∈ Φ_J` para `u ∈ W_J` y `Φ_J⁺ = Φ_J ∩ Φ⁺`.

Las hipótesis no sobran. La cláusula 2 sólo se afirma para `v ∈ minReps P b J` (los `v` a los que
la prueba la aplica): para otros `v`, `leviHess P b ΦH J v` no es en general de Hessenberg y la
cláusula sería falsa. Por ejemplo, en tipo `A₂` con `Φ_H^- = ∅`, `J = Δ` y `v = s₂s₁` sale
`{-α₂, -α₁-α₂}`, cuyo grafo GKM es un hexágono conexo (`dim Coh_0 = 1`), mientras que
`#{x ∈ W : ℓ(x) = 0} = 2`. El mismo ejemplo muestra que la cláusula 1 necesita `IsHessenberg`.

El modelo GKM no depende de `s`; se cuantifica igual que en el enunciado principal y que en el
Hecho A. La cláusula 1 es el caso `J = Δ`, `v = 1` de la cláusula 2 (`W_Δ = W`, `^Δ W = {1}`,
`H_1 = H`); se enuncia aparte porque así la usa la prueba.

Lo que `HechoA` **no** dice: nada sobre la acción punto de Tymoczko ni sobre la restricción de
representaciones a `W_J`. Sólo habla de la estructura de `S`-módulo del modelo GKM y de las
dimensiones de sus cocientes graduados. -/
def HechoA : Prop :=
  ∀ (ι M N : Type) [Finite ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (s : N), (∀ i, P.toLinearMap (P.root i) s ≠ 0) →
    ∀ ΦH : Set ι, IsHessenberg P b ΦH →
      (HechoA2 P (weylSub P Set.univ) ΦH ∧ HechoA3 P b (weylSub P Set.univ) ΦH) ∧
      ∀ J : Set ι, J ⊆ (b.support : Set ι) → ∀ v ∈ minReps P b J,
        HechoA2 P (weylSub P J) (leviHess P b ΦH J v) ∧
          HechoA3 P b (weylSub P J) (leviHess P b ΦH J v)

end Conjeturas.Arxiv26100411001
