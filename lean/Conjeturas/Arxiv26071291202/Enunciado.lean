import Mathlib

namespace Conjeturas.Arxiv26071291202

/-- Un conjunto `S ⊆ [n]` es `s`-estable si, para todos `i < j` en `S`,
`min {j - i, n + i - j} ≥ s`, es decir, dos elementos cualesquiera de `S` están a distancia
cíclica al menos `s` en `ℤ_n`.

Codificamos `[n] = {1, …, n}` como `Fin n = {0, …, n - 1}` mediante `i ↦ i - 1`; esta
biyección preserva el orden y las diferencias, luego también la condición. Las restas en `ℕ`
no truncan: si `i < j < n` entonces `j - i ≥ 1` y `n + i - j ≥ 1`. -/
def EsEstable (n s : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → s ≤ (j : ℕ) - (i : ℕ) ∧ s ≤ n + (i : ℕ) - (j : ℕ)

instance (n s : ℕ) : DecidablePred (EsEstable n s) := fun S => by
  unfold EsEstable; infer_instance

/-- `\binom{[n]}{k}_{s\text{-stable}}`: los `k`-subconjuntos `s`-estables de `[n]`. -/
def estables (n k s : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (EsEstable n s)

/-- La familia `𝓕_{s,k}(x, Y) = {Y} ∪ {F ∈ \binom{[n]}{k}_{s\text{-stable}} : x ∈ F, F ∩ Y ≠ ∅}`.
(El artículo escribe "`F ⊆`", errata evidente de "`F ∈`".) Sólo se usa con `x ∉ Y` e
`Y ∈ estables n k s`, que son las condiciones que definen `𝒢_{s,k}`. -/
def familiaHM (n k s : ℕ) (x : Fin n) (Y : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  {Y} ∪ (estables n k s).filter (fun F => x ∈ F ∧ (F ∩ Y).Nonempty)

/-- **Conjetura (arXiv 2607.12912): teorema de tipo Hilton–Milner para conjuntos `s`-estables.**

Enunciado original:

> Let $k \geq 4$ and suppose $\mathcal{F} \subseteq \bstable{n}{k}{s}$ is a non-star
> intersecting family with $\tau(\mathcal{F}) \geq 2$. Then, for $n$ large enough,
> \textcolor{blue}{$n \geq k(2s-1)+1$?}
> $$|\mathcal{F}| \leq \max\{|F| \mid F \in \mathcal{G}_{s,k}\}.$$

donde `𝒢_{s,k}` es el conjunto de las familias `𝓕_{s,k}(x, Y)` (`familiaHM n k s x Y`) con
`x ∈ [n]`, `Y ∈ \binom{[n]}{k}_{s\text{-stable}}` y `x ∉ Y`.

Formalización:
* `s ≥ 2` (marco general del artículo; la conjetura no restringe `s` explícitamente) y `k ≥ 4`
  se cuantifican universalmente.
* "para `n` suficientemente grande" se lee `∃ N, ∀ n ≥ N`, con `N` dependiente sólo de `s` y
  `k`; la familia `𝓕` vive en `[n]`, así que se cuantifica después de `n`.
* `[n]` se codifica como `Fin n` (véase `EsEstable`) y `\binom{[n]}{k}_{s\text{-stable}}` es
  `estables n k s`; `𝓕 ⊆ estables n k s`.
* "intersecting" es `Set.Intersecting` de Mathlib: `¬ Disjoint F F'` para todo par de miembros
  (incluido `F = F'`), es decir `F ∩ F' ≠ ∅`.
* "non-star": no existe `x ∈ [n]` que pertenezca a todos los miembros de `𝓕`.
* "`τ(𝓕) ≥ 2`": todo transversal `T ⊆ [n]` (conjunto que corta a todos los miembros) tiene al
  menos 2 elementos. Para una familia intersecante equivale a "non-star" (y fuerza `𝓕 ≠ ∅`);
  se incluyen ambas hipótesis literalmente.
* `|𝓕| ≤ max {|G| : G ∈ 𝒢_{s,k}}` se expresa como `∃ x Y, Y ∈ estables n k s ∧ x ∉ Y ∧
  |𝓕| ≤ |𝓕_{s,k}(x, Y)|`. Como `𝒢_{s,k}` es finito, es equivalente cuando `𝒢_{s,k} ≠ ∅`; si
  `𝒢_{s,k} = ∅`, ambas lecturas (con `max ∅ = 0`) obligan a que no exista tal `𝓕`, pues
  `τ(𝓕) ≥ 2` implica `|𝓕| ≥ 1`.
* El umbral explícito "`n ≥ k(2s-1)+1`?" aparece en azul y con signo de interrogación: es una
  sugerencia tentativa de los autores y NO forma parte de este enunciado, que es la versión
  asintótica. (La variante con umbral sustituiría `∃ N, ∀ n ≥ N` por
  `∀ n ≥ k * (2 * s - 1) + 1`.) -/
def Conjetura : Prop :=
  ∀ s k : ℕ, 2 ≤ s → 4 ≤ k →
    ∃ N : ℕ, ∀ n ≥ N, ∀ 𝓕 : Finset (Finset (Fin n)),
      𝓕 ⊆ estables n k s →
      (𝓕 : Set (Finset (Fin n))).Intersecting →
      (¬ ∃ x : Fin n, ∀ F ∈ 𝓕, x ∈ F) →
      (∀ T : Finset (Fin n), (∀ F ∈ 𝓕, (F ∩ T).Nonempty) → 2 ≤ T.card) →
      ∃ x : Fin n, ∃ Y ∈ estables n k s, x ∉ Y ∧ 𝓕.card ≤ (familiaHM n k s x Y).card

end Conjeturas.Arxiv26071291202
