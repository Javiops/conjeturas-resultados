import Mathlib

open scoped LinearAlgebra.Projectivization

namespace Conjeturas.Arxiv26072229701.B

/-- Conjunto de direcciones determinadas por `T ⊆ AG(4,p)`.

Se identifica `AG(4,p)` con `GF(p)^4 = (Fin 4 → ZMod p)` y su hiperplano del infinito con
`PG(3,p) = ℙ (ZMod p) (Fin 4 → ZMod p)` (proyectivización de `GF(p)^4`). Entonces
`D(T) = {[t - t'] : t, t' ∈ T, t ≠ t'}`, donde `[v] = Projectivization.mk _ v _` es el punto
proyectivo generado por el vector no nulo `v` (y `t ≠ t'` equivale a `t - t' ≠ 0`). -/
def direcciones (p : ℕ) [Fact p.Prime] (T : Finset (Fin 4 → ZMod p)) :
    Set (ℙ (ZMod p) (Fin 4 → ZMod p)) :=
  {x | ∃ t ∈ T, ∃ t' ∈ T, ∃ h : t - t' ≠ 0, Projectivization.mk (ZMod p) (t - t') h = x}

/-- Puntos de `PG(3,p)` contenidos en el subespacio vectorial `W ≤ GF(p)^4`, es decir, los
puntos proyectivos `[v]` con `v ∈ W`, `v ≠ 0` (`x.submodule` es la recta vectorial `⟨v⟩` que
representa al punto `x = [v]`). Cuando `finrank W = 2` esto es exactamente una recta de
`PG(3,p)`, y toda recta de `PG(3,p)` es de esta forma. -/
def puntosDe (p : ℕ) [Fact p.Prime] (W : Submodule (ZMod p) (Fin 4 → ZMod p)) :
    Set (ℙ (ZMod p) (Fin 4 → ZMod p)) :=
  {x | x.submodule ≤ W}

/-- Parte (i) para el primo `p`: todo conjunto de `p^2` puntos de `AG(4,p)` determina todos los
puntos de alguna recta de `PG(3,p)`. -/
def ParteI (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ T : Finset (Fin 4 → ZMod p), T.card = p ^ 2 →
    ∃ W : Submodule (ZMod p) (Fin 4 → ZMod p),
      Module.finrank (ZMod p) W = 2 ∧ puntosDe p W ⊆ direcciones p T

open Classical in
/-- El código `C ⊆ F^m` tiene distancia mínima de Hamming exactamente `d`: dos palabras
distintas están siempre a distancia `≥ d`, y algún par de palabras distintas está a distancia
`d`. (`hammingDist` es la distancia de Hamming de Mathlib; la decidibilidad de la igualdad en
el alfabeto se toma clásica, lo cual no afecta al valor.) -/
def TieneDistanciaMinima {m : ℕ} {F : Type*} (C : Set (Fin m → F)) (d : ℕ) : Prop :=
  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = d

/-- Pinchado (puncturing) de una palabra de longitud `n + 1` en la coordenada nueva, que es la
última (`Fin.last n`): se conservan las coordenadas `0, …, n - 1`. -/
def pinchar {n : ℕ} {F : Type*} (x : Fin (n + 1) → F) : Fin n → F :=
  fun i => x i.castSucc

/-- `C'` es una extensión del código `C` (de longitud `n` y distancia mínima `d`): un código de
longitud `n + 1` sobre el mismo alfabeto, con el mismo número de palabras, distancia mínima
`d + 1`, y cuyo pinchado en la coordenada nueva es `C`. -/
def EsExtension {n : ℕ} {F : Type*} (C : Set (Fin n → F)) (d : ℕ)
    (C' : Set (Fin (n + 1) → F)) : Prop :=
  C'.ncard = C.ncard ∧ TieneDistanciaMinima C' (d + 1) ∧ pinchar '' C' = C

/-- Parte (ii) para el primo `p`: todo `(n,2,d)_{p^2/p}`-código aditivo extensible admite una
extensión aditiva.

Alfabeto `GF(p^2) = GaloisField p 2`. Un `(n,2,d)_{p^2/p}`-código aditivo es un subespacio
`GF(p)`-lineal (`Submodule (ZMod p)`) de `GF(p^2)^n` de `GF(p)`-dimensión `2·2 = 4` (luego con
`(p^2)^2 = p^4` palabras) y distancia mínima `d`. "Extensible" = admite alguna extensión
(no necesariamente aditiva, un subconjunto arbitrario de `GF(p^2)^{n+1}`); "extensión aditiva" =
extensión que es a su vez un subespacio `GF(p)`-lineal de `GF(p^2)^{n+1}`. -/
def ParteII (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n d : ℕ) (C : Submodule (ZMod p) (Fin n → GaloisField p 2)),
    Module.finrank (ZMod p) C = 4 →
    TieneDistanciaMinima (C : Set (Fin n → GaloisField p 2)) d →
    (∃ C' : Set (Fin (n + 1) → GaloisField p 2),
      EsExtension (C : Set (Fin n → GaloisField p 2)) d C') →
    ∃ C' : Submodule (ZMod p) (Fin (n + 1) → GaloisField p 2),
      EsExtension (C : Set (Fin n → GaloisField p 2)) d (C' : Set (Fin (n + 1) → GaloisField p 2))

/-- Conjetura (`conj:m2`, arXiv 2607.22297), enunciado original:

> Let $p$ be a prime.
> (i) Every set of $p^{2}$ points of $\AG{4}{p}$ determines all points of some line of
> $\PG{3}{p}$.
> (ii) Consequently, every extendable additive $(n,2,d)_{p^2/p}$-code admits an additive
> extension.

Formalización: para todo primo `p` (con `GF(p) = ZMod p`) se afirman ambas partes,
`ParteI p ∧ ParteII p`.

* (i) `ParteI`: para todo `T : Finset (Fin 4 → ZMod p)` con `|T| = p^2` existe un subespacio
  `W ≤ GF(p)^4` de dimensión 2 (una recta de `PG(3,p)`) cuyos `p + 1` puntos proyectivos están
  todos en `D(T) = {[t - t'] : t ≠ t' ∈ T}` (`direcciones`), con `PG(3,p)` modelado como
  `ℙ (ZMod p) (Fin 4 → ZMod p)`.
* (ii) `ParteII`: para todos `n d`, todo `C : Submodule (ZMod p) (Fin n → GaloisField p 2)` de
  `GF(p)`-dimensión 4 y distancia mínima de Hamming `d` que tenga alguna extensión (código
  arbitrario `C' ⊆ GF(p^2)^{n+1}` con `|C'| = |C|`, distancia mínima `d + 1` y cuyo pinchado en
  la última coordenada es `C`) tiene también una extensión que es un `Submodule (ZMod p)`.

El "Consequently" de (ii) indica que (ii) se deduce de (i) en el artículo; aquí se enuncian las
dos afirmaciones de la conjetura en conjunción. -/
def Conjetura : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ParteI p ∧ ParteII p

end Conjeturas.Arxiv26072229701.B
