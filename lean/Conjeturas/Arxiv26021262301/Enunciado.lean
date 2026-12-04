import Mathlib

namespace Conjeturas.Arxiv26021262301

/-- Índices de las variables `x_{\{i,j\}}` (`1 ≤ i < j ≤ n`): los 2-subconjuntos de `[n]`
(aquí `[n]` es `Fin n`), es decir, el conjunto `\binom{[n]}{2}`. El anillo `ℂ[x]` del artículo es
`MvPolynomial (Pares n) ℂ` y el espacio ambiente `ℂ^{\binom{[n]}{2}}` es `Pares n → ℂ`. -/
abbrev Pares (n : ℕ) : Type := {s : Finset (Fin n) // s.card = 2}

/-- El punto `z(π) ∈ ℂ^{\binom{[n]}{2}}` asociado a una partición conjuntista (no ordenada) `π`
de `[n]`: `z_{\{i,j\}} = 1` si `i` y `j` están en un mismo bloque de `π` (es decir, si el
2-subconjunto `\{i,j\}` está contenido en algún bloque), y `z_{\{i,j\}} = 0` en caso contrario. -/
def punto {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) : Pares n → ℂ :=
  fun s => if ∃ B ∈ π.parts, s.1 ⊆ B then 1 else 0

/-- `Π_λ`: el conjunto (finito) de los puntos `z(π)`, donde `π` recorre todas las particiones
conjuntistas (no ordenadas) de `[n]` cuyos tamaños de bloque son las partes de `λ`. La forma `λ`
se da como el multiconjunto `forma` de sus partes; así, `(b^a)` (`a` bloques de tamaño `b`) es
`Multiset.replicate a b`. -/
def puntosDeForma (n : ℕ) (forma : Multiset ℕ) : Set (Pares n → ℂ) :=
  punto '' {π : Finpartition (Finset.univ : Finset (Fin n)) |
    π.parts.val.map Finset.card = forma}

/-- `gr I`: el ideal generado por las componentes homogéneas de grado máximo `τ(f)` de todos
los `f ∈ I` no nulos (armónicos de órbita). Para `f ≠ 0`, `τ(f)` es la componente homogénea de
`f` de grado `f.totalDegree`. -/
noncomputable def gr {σ : Type*} (I : Ideal (MvPolynomial σ ℂ)) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span {g | ∃ f ∈ I, f ≠ 0 ∧ g = MvPolynomial.homogeneousComponent f.totalDegree f}

/-- **Conjetura `conj:contain` de arXiv:2602.12623.** Enunciado original:

> For positive integers $a\ge b$, we have that
> $$\gr\II(\Pi_{(b^a)})\subseteq\gr\II(\Pi_{(a^b)}).$$

Contexto del artículo: sea `n = ab` y `ℂ[x] = ℂ[x_{\{i,j\}} : 1 ≤ i < j ≤ n]` el anillo de
polinomios en `\binom{n}{2}` variables indexadas por los 2-subconjuntos de `[n]`. Una partición
conjuntista no ordenada `π` de `[n]` se identifica con el punto `z(π) ∈ ℂ^{\binom{[n]}{2}}` dado
por `z_{\{i,j\}} = 1` si `i, j` están en el mismo bloque de `π`, y `z_{\{i,j\}} = 0` si no. Para
`λ ⊢ n`, `Π_λ` es el conjunto de los puntos `z(π)` con `π` recorriendo las particiones
conjuntistas de `[n]` cuyos tamaños de bloque son las partes de `λ`; `(b^a)` significa `a` bloques
de tamaño `b`. Para un conjunto finito de puntos `Z`, `I(Z) ⊆ ℂ[x]` es el ideal de los polinomios
que se anulan en `Z`, y `gr I(Z)` es el ideal generado por las componentes homogéneas de grado
máximo `τ(f)` de todos los `f ∈ I(Z)` no nulos.

Formalización de cada noción:
* «enteros positivos `a ≥ b`»: `a b : ℕ` con `0 < b` y `b ≤ a` (de donde `0 < a`); `n = a * b`
  y `[n]` es `Fin (a * b)`.
* variables y anillo: `Pares n` son los 2-subconjuntos de `Fin n` y `ℂ[x]` es
  `MvPolynomial (Pares n) ℂ`.
* particiones conjuntistas de `[n]`: `Finpartition (Finset.univ : Finset (Fin n))`.
* `z(π)`: `punto π`.
* `Π_{(b^a)}` (`a` bloques de tamaño `b`): `puntosDeForma (a * b) (Multiset.replicate a b)`;
  `Π_{(a^b)}` (`b` bloques de tamaño `a`): `puntosDeForma (a * b) (Multiset.replicate b a)`.
* `I(Z)`: `MvPolynomial.vanishingIdeal ℂ Z`, el ideal de los `p` con `p(z) = 0` para todo `z ∈ Z`.
* `gr I`: `gr I`, el ideal generado por las componentes de grado máximo de los `f ∈ I` no nulos.
* la inclusión `⊆` de ideales es `≤` en `Ideal (MvPolynomial (Pares (a * b)) ℂ)`.

Los casos `a = b` y `b = 1` (triviales) y `b = 2` (probado en el artículo) quedan incluidos, igual
que en el enunciado original. La hipótesis `0 < b` («enteros positivos») no es decorativa: con
`b = 0 < a` no hay particiones con bloques vacíos, así que `Π_{(0^a)} = ∅` y `gr I(∅) = ⊤`,
mientras que `Π_{(a^0)}` es un punto y su `gr I` es `⊥`. -/
def Conjetura : Prop :=
  ∀ a b : ℕ, 0 < b → b ≤ a →
    gr (MvPolynomial.vanishingIdeal ℂ (puntosDeForma (a * b) (Multiset.replicate a b))) ≤
      gr (MvPolynomial.vanishingIdeal ℂ (puntosDeForma (a * b) (Multiset.replicate b a)))

end Conjeturas.Arxiv26021262301
