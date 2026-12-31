module

public import Mathlib

/-!
# The two-ray indicator (Lemma 9.8 of arXiv:2608.12191v4) and two theorems of Levin

This is the statement surface of the Palomar registration *two-ray indicator*. It imports only
Mathlib.

**Context.** In arXiv:2608.12191v4 the spectral determinant `D(a)` of the cubic oscillator is an
entire function of order `ρ = 5/4` whose zeros of large modulus lie near two rays, `arg a = π`
(the resonance family) and `arg a = 3π/5` (its mirror image under the reflection symmetry of
`D`), with the same counting function on each. Lemma 9.8 (*Two-ray indicator*) computes the
growth of the model genus-one canonical product with zeros exactly on these two rays: it has
completely regular growth in the sense of Levin, with the three-arc indicator (eq. (9.15))
`h = A` on `[0, 3π/5]`, `h = A + C` on `[3π/5, π]`, `h = C` on `[π, 2π]`, where
`A(θ) = β cos (5θ/4 − 3π/4)`, `C(θ) = β cos (5θ/4 − 5π/4)` and `β = 2πc`; in particular
`h(0) = −β/√2` and `h(π) = β`. The application to `D` itself (which zeros lie near the rays, and
with which counting function) is not part of this registration.

The paper's proof cites two classical results from B. Ja. Levin, *Distribution of zeros of entire
functions*: the single-ray theorem (zeros of regular density `c r^ρ` on one ray give completely
regular growth with an explicit indicator) and the product theorem (completely regular growth is
preserved under products, and the indicators add). Neither the notion of completely regular
growth nor these theorems are in Mathlib; both are stated here as separate theorems.

**Restrictions.** The single-ray theorem is stated, and proved, only for `1 < ρ < 2` (genus one),
not for every non-integer `ρ` as in Levin; this covers `ρ = 5/4`. Completely regular growth is
taken with respect to the order function `r^ρ` (Levin's proximate order `ρ(r) ≡ ρ`); see the
docstring of `IsCRG` for its relation to Levin's definition.

## Statements

* `isCRG_mul`: Levin's product theorem for completely regular growth;
* `single_ray`: Levin's single-ray theorem, for `1 < ρ < 2`;
* `det_tworay`: Lemma 9.8: the two-ray product is entire and has completely regular growth with
  the three-arc indicator;
* `det_tworay_values`: `h(0) = −β/√2` and `h(π) = β`.
-/

@[expose] public section

noncomputable section

namespace Palomar.TwoRay

open Filter Topology Set
open scoped ENNReal NNReal

/-! ### Growth indicator, `C₀`-sets, completely regular growth -/

/-- **The growth indicator** of `f` with respect to the order `ρ` (Levin):
`h_f(θ) = limsup_{r → ∞} log |f(r e^{iθ})| / r^ρ`, taken in `EReal`, with the convention
`log 0 = −∞` (a zero of `f` on the ray contributes `⊥`, so it does not raise the `limsup`). -/
def indicator (f : ℂ → ℂ) (ρ θ : ℝ) : EReal :=
  limsup (fun r : ℝ ↦
    if f (r * Complex.exp (θ * Complex.I)) = 0 then (⊥ : EReal)
    else ((Real.log ‖f (r * Complex.exp (θ * Complex.I))‖ / r ^ ρ : ℝ) : EReal)) atTop

/-- **`C₀`-sets** (Levin): a set `E ⊆ ℂ` is a `C₀`-set if it can be covered by countably
many open discs `B(c_k, s_k)` whose radii have zero linear density:
`(1/R) ∑_{|c_k| < R} s_k → 0` as `R → ∞`. (The sum is taken in `ℝ≥0∞`.) -/
def IsC0Set (E : Set ℂ) : Prop :=
  ∃ (c : ℕ → ℂ) (s : ℕ → ℝ≥0), E ⊆ ⋃ k, Metric.ball (c k) (s k) ∧
    Tendsto (fun R : ℝ ↦ (∑' k, if ‖c k‖ < R then (s k : ℝ≥0∞) else 0) / ENNReal.ofReal R)
      atTop (𝓝 0)

/-- **Completely regular growth** with respect to the order `ρ` (Levin), with
indicator `h : ℝ → ℝ`:
1. `h` is the growth indicator of `f` on every ray: `indicator f ρ θ = h θ` for all `θ`;
2. there is a `C₀`-set `E` such that `log |f(z)| / |z|^ρ − h(arg z) → 0` as `|z| → ∞` with
   `z ∉ E`, uniformly in `arg z`, and `f(z) ≠ 0` at these points.

Relation to Levin's definition (proximate order `ρ(r) ≡ ρ`): Levin calls an entire function `f`
of order `ρ` of completely regular growth if `log |f(z)| / |z|^ρ → h_f(arg z)` as `|z| → ∞`
outside a `C₀`-set, uniformly in `arg z`, where `h_f` is its indicator. Clause 1 makes explicit
that `h` is that indicator (in particular that it is finite on every ray); clause 2 asks
`f(z) ≠ 0` explicitly because `Real.log 0 = 0` in Mathlib (with Levin's `log 0 = −∞` it is
implied by the convergence). The definition is stated for every `f : ℂ → ℂ`; it is at least as
strong as Levin's notion, and for the entire functions below it is that notion. -/
def IsCRG (f : ℂ → ℂ) (ρ : ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ θ, indicator f ρ θ = h θ) ∧
  ∃ E, IsC0Set E ∧ ∀ ε > 0, ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ E →
    f z ≠ 0 ∧ |Real.log ‖f z‖ / ‖z‖ ^ ρ - h (Complex.arg z)| < ε

/-! ### Zeros on a ray and canonical products of genus one -/

/-- The counting function `n(r) = #{k | t k ≤ r}` of a sequence of moduli `t`. -/
def count (t : ℕ → ℝ) (r : ℝ) : ℕ := {k | t k ≤ r}.ncard

/-- **Regular density on a ray**: the moduli `t k > 0` of the zeros (listed with multiplicity) are
nondecreasing and tend to `∞`, and the counting function satisfies `n(r) / r^ρ → c`, i.e.
`n(r) = c r^ρ (1 + o(1))` for `c > 0` (for `c = 0` it means `n(r) = o(r^ρ)`). -/
def RegularDensity (ρ c : ℝ) (t : ℕ → ℝ) : Prop :=
  (∀ k, 0 < t k) ∧ Monotone t ∧ Tendsto t atTop atTop ∧
    Tendsto (fun r : ℝ ↦ (count t r : ℝ) / r ^ ρ) atTop (𝓝 c)

/-- The Weierstrass primary factor of genus one, `E₁(z) = (1 − z) e^z`. -/
def primaryFactor (z : ℂ) : ℂ := (1 - z) * Complex.exp z

/-- The genus-one canonical product `∏_k E₁(z / a_k)` with zeros `a_k = t k e^{iψ}` on the ray
`arg a = ψ`. (`∏'` is Mathlib's unconditional product; under `RegularDensity ρ c t` with
`ρ < 2` it converges and defines an entire function, see `single_ray`.) -/
def rayProduct (t : ℕ → ℝ) (ψ : ℝ) (z : ℂ) : ℂ :=
  ∏' k, primaryFactor (z / (t k * Complex.exp (ψ * Complex.I)))

/-- **Levin's single-ray indicator** `h_ψ(θ) = (πc / sin πρ) cos ρ(θ − ψ − π)` for
`ψ ≤ θ < ψ + 2π`, extended `2π`-periodically (`toIcoMod` reduces `θ` into `[ψ, ψ + 2π)`). -/
def rayIndicator (ρ c ψ θ : ℝ) : ℝ :=
  Real.pi * c / Real.sin (Real.pi * ρ) *
    Real.cos (ρ * (toIcoMod Real.two_pi_pos ψ θ - ψ - Real.pi))

/-- The zeros of the two-ray product, indexed by `ℕ ⊕ ℕ`: `t₁ k e^{iπ}` on the ray `arg a = π`
and `t₂ k e^{3πi/5}` on the ray `arg a = 3π/5`. -/
def twoRayZeros (t₁ t₂ : ℕ → ℝ) : ℕ ⊕ ℕ → ℂ :=
  Sum.elim (fun k ↦ t₁ k * Complex.exp (Real.pi * Complex.I))
    (fun k ↦ t₂ k * Complex.exp ((3 * Real.pi / 5 : ℝ) * Complex.I))

/-- The genus-one canonical product `P(z) = ∏_i E₁(z / a_i)` over all zeros `a_i` of
`twoRayZeros t₁ t₂`, i.e. with zeros on the two rays `arg a = π` and `arg a = 3π/5`. -/
def twoRayProduct (t₁ t₂ : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∏' i, primaryFactor (z / twoRayZeros t₁ t₂ i)

/-! ### The three-arc indicator, eq. (9.15) -/

/-- `A(θ) = β cos (5θ/4 − 3π/4)`. -/
def arcA (β θ : ℝ) : ℝ := β * Real.cos (5 / 4 * θ - 3 * Real.pi / 4)

/-- `C(θ) = β cos (5θ/4 − 5π/4)`. -/
def arcC (β θ : ℝ) : ℝ := β * Real.cos (5 / 4 * θ - 5 * Real.pi / 4)

/-- **The three-arc indicator** of eq. (9.15): for `x = θ mod 2π ∈ [0, 2π)`, `h = A(x)` on
`[0, 3π/5]`, `A(x) + C(x)` on `(3π/5, π]`, `C(x)` on `(π, 2π)`. (Since `C(3π/5) = 0`,
`A(π) = 0` and `C(2π) = A(0)`, this agrees with the paper's closed arcs at the seams.) -/
def threeArc (β θ : ℝ) : ℝ :=
  let x := toIcoMod Real.two_pi_pos 0 θ
  if x ≤ 3 * Real.pi / 5 then arcA β x
  else if x ≤ Real.pi then arcA β x + arcC β x else arcC β x

/-! ### Levin's theorems -/

/-- **The product theorem for completely regular growth** (Levin): if `f` and `g` have completely
regular growth with respect to the same order `ρ`, with indicators `h₁` and `h₂`, then `f g` has
completely regular growth with indicator `h₁ + h₂`. (Stated for arbitrary functions; no
analyticity or `ρ > 0` is needed.) -/
theorem isCRG_mul {f g : ℂ → ℂ} {ρ : ℝ} {h₁ h₂ : ℝ → ℝ} (hf : IsCRG f ρ h₁)
    (hg : IsCRG g ρ h₂) : IsCRG (f * g) ρ (h₁ + h₂) := by
  sorry

/-- **Levin's single-ray theorem, for `1 < ρ < 2`**: if the zeros `t k e^{iψ}` on the ray
`arg a = ψ` have regular density, `n(r) = c r^ρ (1 + o(1))`, then the genus-one canonical product
is entire and has completely regular growth with indicator
`h_ψ(θ) = (πc / sin πρ) cos ρ(θ − ψ − π)`, `ψ ≤ θ ≤ ψ + 2π`. (Levin states it for every
non-integer `ρ`, with the canonical product of genus `⌊ρ⌋`; only the genus-one range `1 < ρ < 2`
is stated here.) -/
theorem single_ray {ρ c : ℝ} {t : ℕ → ℝ} (hρ₁ : 1 < ρ) (hρ₂ : ρ < 2)
    (h : RegularDensity ρ c t) (ψ : ℝ) :
    Differentiable ℂ (rayProduct t ψ) ∧ IsCRG (rayProduct t ψ) ρ (rayIndicator ρ c ψ) := by
  sorry

/-! ### Lemma 9.8 -/

/-- **Lemma 9.8 of arXiv:2608.12191v4 (Two-ray indicator).** Let `ρ = 5/4` and let `P` be the
genus-one canonical product with zeros `t₁ k e^{iπ}` and `t₂ k e^{3πi/5}`, each family of regular
density `n(r) = c r^{5/4} (1 + o(1))` with the same `c`. Then `P` is entire and has completely
regular growth with the three-arc indicator (9.15), `β = 2πc`. -/
theorem det_tworay {c : ℝ} {t₁ t₂ : ℕ → ℝ}
    (h₁ : RegularDensity (5 / 4) c t₁) (h₂ : RegularDensity (5 / 4) c t₂) :
    Differentiable ℂ (twoRayProduct t₁ t₂) ∧
      IsCRG (twoRayProduct t₁ t₂) (5 / 4) (threeArc (2 * Real.pi * c)) := by
  sorry

/-- **Lemma 9.8, last sentence: `h(0) = −β/√2` and `h(π) = β`**, `β = 2πc`, for the indicator of
the two-ray product. -/
theorem det_tworay_values {c : ℝ} {t₁ t₂ : ℕ → ℝ}
    (h₁ : RegularDensity (5 / 4) c t₁) (h₂ : RegularDensity (5 / 4) c t₂) :
    indicator (twoRayProduct t₁ t₂) (5 / 4) 0 = ((-(2 * Real.pi * c / √2) : ℝ) : EReal) ∧
      indicator (twoRayProduct t₁ t₂) (5 / 4) Real.pi = ((2 * Real.pi * c : ℝ) : EReal) := by
  sorry

end Palomar.TwoRay
