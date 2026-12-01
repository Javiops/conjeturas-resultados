import Mathlib

namespace Conjeturas.Arxiv26070324303

/-- Una `q`-coloración de las aristas del grafo completo `K_N` (vértices `Fin N`): una función
arbitraria `c : E(K_N) → [q]`, con `[q]` modelado como `Fin q`. No se exige que se usen todos
los colores. -/
abbrev ColoracionAristas (N q : ℕ) : Type :=
  (⊤ : SimpleGraph (Fin N)).edgeSet → Fin q

/-- Sea `f` una copia de `G` en `K_N` (un `SimpleGraph.Copy`, es decir, un homomorfismo inyectivo
`G →g K_N`; subgrafo no necesariamente inducido) y `c` una coloración de `E(K_N)`. El vértice
`f v` de la copia es un *vértice de cambio de color* si las aristas de la copia incidentes en
`f v` no tienen todas el mismo color. Por inyectividad, esas aristas son exactamente las
`{f v, f a}` con `a` vecino de `v` en `G`, así que la condición es: hay vecinos `a`, `b` de `v`
con `c {f v, f a} ≠ c {f v, f b}`. -/
def EsVerticeCambioColor {V : Type*} {G : SimpleGraph V} {N q : ℕ} (c : ColoracionAristas N q)
    (f : G.Copy (⊤ : SimpleGraph (Fin N))) (v : V) : Prop :=
  ∃ (a b : V) (ha : G.Adj v a) (hb : G.Adj v b),
    c ⟨s(f.toHom v, f.toHom a), f.toHom.map_adj ha⟩ ≠
      c ⟨s(f.toHom v, f.toHom b), f.toHom.map_adj hb⟩

/-- Toda `q`-coloración de las aristas de `K_N` contiene una copia de `G` con a lo sumo `k`
vértices de cambio de color (contados en la copia; como `f` es inyectiva, se cuentan los
`v ∈ V(G)` tales que `f v` es de cambio de color). -/
def PropiedadRamsey {V : Type*} (G : SimpleGraph V) (q k N : ℕ) : Prop :=
  ∀ c : ColoracionAristas N q, ∃ f : G.Copy (⊤ : SimpleGraph (Fin N)),
    {v : V | EsVerticeCambioColor c f v}.ncard ≤ k

/-- `R_q^k(G)`: el menor `N` tal que toda `q`-coloración de las aristas de `K_N` contiene una
copia de `G` con a lo sumo `k` vértices de cambio de color (ínfimo en `ℕ` de tales `N`). -/
noncomputable def numeroRamseyCambios {V : Type*} (G : SimpleGraph V) (q k : ℕ) : ℕ :=
  sInf {N : ℕ | PropiedadRamsey G q k N}

/-- **Conjetura (Allen–Böttcher–Clemens–Hamann–Skokan–Taraz)**, arXiv:2607.03243.

Enunciado original: «For all $k,n \in \mathbb{N}$, we have $R_k^{k}(C_n) = n$.»

Aquí `R_q^k(G)` es el menor `N` tal que toda `q`-coloración (arbitraria) de las aristas de `K_N`
contiene una copia de `G` con a lo sumo `k` vértices de cambio de color; un vértice de un
subgrafo `G ⊆ K_N` es de cambio de color si las aristas de `G` que inciden en él no tienen todas
el mismo color.

Formalización:
* `K_N` es `(⊤ : SimpleGraph (Fin N))`; una `q`-coloración es cualquier función
  `E(K_N) → Fin q` (`ColoracionAristas N q`).
* `C_n` es `SimpleGraph.cycleGraph n` (el ciclo `0 ~ 1 ~ ⋯ ~ n-1 ~ 0` sobre `Fin n`); se exige
  `3 ≤ n` para que `C_n` sea un ciclo.
* Una copia de `G` en `K_N` es un `SimpleGraph.Copy G ⊤` (homomorfismo inyectivo).
* `R_k^k(C_n)` es `numeroRamseyCambios (SimpleGraph.cycleGraph n) k k`, definido con `sInf`; como
  `n ≥ 3 > 0`, la igualdad con `n` equivale a que `n` sea el mínimo del conjunto (no vacío).
* `ℕ = {1, 2, …}`: se toma `k ≥ 1` (hay `k` colores).

Observación: tomado literalmente (sin «`n` suficientemente grande», que el artículo no dice), el
enunciado es falso: para `k = 3`, `n = 4`, coloreando con tres colores distintos las tres
matchings perfectas de `K_4`, todo ciclo hamiltoniano alterna dos colores y tiene sus 4 vértices
de cambio de color (se comprobó en Lean `¬ Conjetura` con una prueba temporal, retirada de este
archivo). Aun así se formaliza el enunciado literal del artículo. -/
def Conjetura : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 3 ≤ n → numeroRamseyCambios (SimpleGraph.cycleGraph n) k k = n

end Conjeturas.Arxiv26070324303
