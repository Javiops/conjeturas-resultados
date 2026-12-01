import Mathlib

namespace Conjeturas.Arxiv26071291202.B

/-- Un conjunto `S ⊆ [n] = {1, …, n}` (identificado con el ciclo `ℤ_n`) es `s`-estable si
`min {j - i, n + i - j} ≥ s` para todo par `i < j` de elementos de `S`, es decir, dos elementos
cualesquiera de `S` están a distancia cíclica al menos `s`.
(Sólo se aplica a `S ⊆ [n]`; ahí `i < j ≤ n`, así que ambas restas en `ℕ` son exactas.) -/
def EsEstable (n s : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → s ≤ min (j - i) (n + i - j)

instance (n s : ℕ) : DecidablePred (EsEstable n s) := fun S => by
  unfold EsEstable; infer_instance

/-- `\binom{[n]}{k}_{s\text{-stable}}`: todos los `k`-subconjuntos `s`-estables de `[n]`. -/
def estables (n s k : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 n).powersetCard k).filter (EsEstable n s)

/-- `𝓕` es una estrella si algún elemento `x` pertenece a todos sus miembros. -/
def EsEstrella (𝓕 : Finset (Finset ℕ)) : Prop :=
  ∃ x, ∀ F ∈ 𝓕, x ∈ F

/-- Número de cubrimiento `τ(𝓕)`: el menor tamaño de un conjunto `T` que corta a todos los
miembros de `𝓕` (`T ∩ F ≠ ∅` para todo `F ∈ 𝓕`). -/
noncomputable def tau (𝓕 : Finset (Finset ℕ)) : ℕ :=
  sInf {t | ∃ T : Finset ℕ, T.card = t ∧ ∀ F ∈ 𝓕, (T ∩ F).Nonempty}

/-- `𝓕_{s,k}(x, Y) = {Y} ∪ {F ∈ \binom{[n]}{k}_{s\text{-stable}} : x ∈ F, F ∩ Y ≠ ∅}`. -/
def familiaHM (n s k x : ℕ) (Y : Finset ℕ) : Finset (Finset ℕ) :=
  insert Y ((estables n s k).filter fun F => x ∈ F ∧ (F ∩ Y).Nonempty)

/-- `𝒢_{s,k}`: el conjunto de todas las familias `𝓕_{s,k}(x, Y)` con `x ∈ [n]`,
`Y ∈ \binom{[n]}{k}_{s\text{-stable}}` y `x ∉ Y`. -/
def familiasG (n s k : ℕ) : Finset (Finset (Finset ℕ)) :=
  ((Finset.Icc 1 n ×ˢ estables n s k).filter fun p => p.1 ∉ p.2).image
    fun p => familiaHM n s k p.1 p.2

/-- La cota del enunciado para `n`, `s`, `k` fijos: toda familia `𝓕` de `k`-subconjuntos
`s`-estables de `[n]` que es intersectante, no es estrella y tiene `τ(𝓕) ≥ 2` cumple
`|𝓕| ≤ max {|G| : G ∈ 𝒢_{s,k}}`. El máximo se escribe como `sup` de los cardinales; en cuanto
`n ≥ ks` se tiene `𝒢_{s,k} ≠ ∅` (para `s ≥ 2`), así que el `sup` es un máximo alcanzado. -/
def CotaHM (n s k : ℕ) : Prop :=
  ∀ 𝓕 : Finset (Finset ℕ), 𝓕 ⊆ estables n s k →
    (𝓕 : Set (Finset ℕ)).Intersecting → ¬ EsEstrella 𝓕 → 2 ≤ tau 𝓕 →
      𝓕.card ≤ (familiasG n s k).sup Finset.card

/-- **Conjetura** (arXiv 2607.12912), tal como aparece en el artículo:

> Let $k \geq 4$ and suppose $\mathcal{F} \subseteq \bstable{n}{k}{s}$ is a non-star
> intersecting family with $\tau(\mathcal{F}) \geq 2$. Then, for $n$ large enough,
> \textcolor{blue}{$n \geq k(2s-1)+1$?}
> $$|\mathcal{F}| \leq \max\{|F| \mid F \in \mathcal{G}_{s,k}\}.$$

Formalización:
* `[n] = {1, …, n}` es `Finset.Icc 1 n ⊆ ℕ`; `\bstable{n}{k}{s}` es `estables n s k`, los
  `k`-subconjuntos de `[n]` con distancia cíclica `≥ s` entre dos elementos cualesquiera
  (`EsEstable`).
* "intersectante" es `Set.Intersecting` de Mathlib (dos miembros cualesquiera no son disjuntos);
  "no estrella" es `¬ EsEstrella 𝓕`; `τ(𝓕) ≥ 2` es `2 ≤ tau 𝓕`. Se conservan ambas hipótesis,
  como en el original, aunque para familias intersectantes son equivalentes.
* `𝒢_{s,k}` es `familiasG n s k`, el conjunto de las familias
  `𝓕_{s,k}(x, Y) = {Y} ∪ {F : x ∈ F, F ∩ Y ≠ ∅}` (`familiaHM`), y el máximo de sus tamaños es
  `(familiasG n s k).sup Finset.card`.
* "para `n` suficientemente grande" se lee como: para cada `s ≥ 2` y `k ≥ 4` existe `N` (que
  depende sólo de `s` y `k`) tal que la cota vale para todo `n ≥ N` y toda familia `𝓕`.
  El umbral explícito en azul y con interrogación no forma parte de la afirmación principal;
  la variante con ese umbral es `ConjeturaUmbral`.
* `s ≥ 2`: el enunciado no restringe `s`, pero el contexto del artículo es `s ≥ 2`. -/
def Conjetura : Prop :=
  ∀ s k : ℕ, 2 ≤ s → 4 ≤ k → ∃ N : ℕ, ∀ n ≥ N, CotaHM n s k

/-- Variante con el umbral tentativo `n ≥ k(2s-1)+1` que el artículo escribe en azul y con signo
de interrogación. **No** es la conjetura principal (ésta es `Conjetura`): la implica, y a
diferencia de ella podría refutarse con un único contraejemplo finito. -/
def ConjeturaUmbral : Prop :=
  ∀ s k : ℕ, 2 ≤ s → 4 ≤ k → ∀ n : ℕ, k * (2 * s - 1) + 1 ≤ n → CotaHM n s k

end Conjeturas.Arxiv26071291202.B
