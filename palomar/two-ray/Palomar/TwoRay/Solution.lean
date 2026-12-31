module

public import Mathlib
public import K3Atoms.DetTwoRay

/-!
# Proof of the Palomar registration *two-ray indicator* (Lemma 9.8 of arXiv:2608.12191v4)

The definitions are repeated verbatim from `Palomar.TwoRay.Challenge`. Bridge lemmas identify them
with the K3Atoms constants in namespace `K3Atoms.DetTwoRay` (`K3Atoms.LevinGrowth`,
`K3Atoms.DetTwoRay`): all by `rfl` except the primary factor, which is Tau Ceti's
`Complex.weierstrassFactor 1`, and `RegularDensity`, a structure in K3Atoms. The theorems are then
the K3Atoms ones:

* product theorem: `K3Atoms.LevinProduct.isCRG_mul`;
* single-ray theorem: `K3Atoms.DetTwoRay.single_ray` (off the zero ray
  `K3Atoms.LevinSingleRay`, on it `K3Atoms.LevinIndicator`, near it `K3Atoms.LevinNear`), with
  `K3Atoms.DetTwoRay.differentiable_rayProduct`;
* Lemma 9.8: `K3Atoms.DetTwoRay.det_tworay`, `K3Atoms.DetTwoRay.det_tworay_values`, with
  `K3Atoms.DetTwoRay.twoRayProduct_eq_mul` for analyticity.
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


/-! ### Bridges to K3Atoms -/

theorem primaryFactor_eq (z : ℂ) : primaryFactor z = Complex.weierstrassFactor 1 z := by
  rw [Complex.weierstrassFactor_def]
  simp [primaryFactor, Complex.logTaylor, Finset.sum_range_succ]

theorem indicator_eq : indicator = K3Atoms.DetTwoRay.indicator := rfl

theorem isCRG_iff {f : ℂ → ℂ} {ρ : ℝ} {h : ℝ → ℝ} :
    IsCRG f ρ h ↔ K3Atoms.DetTwoRay.IsCRG f ρ h := Iff.rfl

theorem regularDensity_iff {ρ c : ℝ} {t : ℕ → ℝ} :
    RegularDensity ρ c t ↔ K3Atoms.DetTwoRay.RegularDensity ρ c t :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨h.pos, h.mono, h.tendsto, h.density⟩⟩

theorem rayProduct_eq (t : ℕ → ℝ) (ψ : ℝ) :
    rayProduct t ψ = K3Atoms.DetTwoRay.rayProduct t ψ := by
  funext z
  simp only [rayProduct, K3Atoms.DetTwoRay.rayProduct, primaryFactor_eq]

theorem rayIndicator_eq : rayIndicator = K3Atoms.DetTwoRay.rayIndicator := rfl

theorem twoRayZeros_eq : twoRayZeros = K3Atoms.DetTwoRay.twoRayZeros := rfl

theorem twoRayProduct_eq (t₁ t₂ : ℕ → ℝ) :
    twoRayProduct t₁ t₂ = K3Atoms.DetTwoRay.twoRayProduct t₁ t₂ := by
  funext z
  simp only [twoRayProduct, K3Atoms.DetTwoRay.twoRayProduct, primaryFactor_eq, twoRayZeros_eq]

theorem threeArc_eq : threeArc = K3Atoms.DetTwoRay.threeArc := rfl

/-! ### Levin's theorems -/

/-- **The product theorem for completely regular growth** (Levin): if `f` and `g` have completely
regular growth with respect to the same order `ρ`, with indicators `h₁` and `h₂`, then `f g` has
completely regular growth with indicator `h₁ + h₂`. (Stated for arbitrary functions; no
analyticity or `ρ > 0` is needed.) -/
theorem isCRG_mul {f g : ℂ → ℂ} {ρ : ℝ} {h₁ h₂ : ℝ → ℝ} (hf : IsCRG f ρ h₁)
    (hg : IsCRG g ρ h₂) : IsCRG (f * g) ρ (h₁ + h₂) :=
  isCRG_iff.2 (K3Atoms.LevinProduct.isCRG_mul (isCRG_iff.1 hf) (isCRG_iff.1 hg))

/-- **Levin's single-ray theorem, for `1 < ρ < 2`**: if the zeros `t k e^{iψ}` on the ray
`arg a = ψ` have regular density, `n(r) = c r^ρ (1 + o(1))`, then the genus-one canonical product
is entire and has completely regular growth with indicator
`h_ψ(θ) = (πc / sin πρ) cos ρ(θ − ψ − π)`, `ψ ≤ θ ≤ ψ + 2π`. (Levin states it for every
non-integer `ρ`, with the canonical product of genus `⌊ρ⌋`; only the genus-one range `1 < ρ < 2`
is stated here.) -/
theorem single_ray {ρ c : ℝ} {t : ℕ → ℝ} (hρ₁ : 1 < ρ) (hρ₂ : ρ < 2)
    (h : RegularDensity ρ c t) (ψ : ℝ) :
    Differentiable ℂ (rayProduct t ψ) ∧ IsCRG (rayProduct t ψ) ρ (rayIndicator ρ c ψ) := by
  have h' := regularDensity_iff.1 h
  rw [rayProduct_eq, rayIndicator_eq, isCRG_iff]
  exact ⟨K3Atoms.DetTwoRay.differentiable_rayProduct h' (by linarith) hρ₂ ψ,
    K3Atoms.DetTwoRay.single_ray hρ₁ hρ₂ h' ψ⟩

/-! ### Lemma 9.8 -/

/-- **Lemma 9.8 of arXiv:2608.12191v4 (Two-ray indicator).** Let `ρ = 5/4` and let `P` be the
genus-one canonical product with zeros `t₁ k e^{iπ}` and `t₂ k e^{3πi/5}`, each family of regular
density `n(r) = c r^{5/4} (1 + o(1))` with the same `c`. Then `P` is entire and has completely
regular growth with the three-arc indicator (9.15), `β = 2πc`. -/
theorem det_tworay {c : ℝ} {t₁ t₂ : ℕ → ℝ}
    (h₁ : RegularDensity (5 / 4) c t₁) (h₂ : RegularDensity (5 / 4) c t₂) :
    Differentiable ℂ (twoRayProduct t₁ t₂) ∧
      IsCRG (twoRayProduct t₁ t₂) (5 / 4) (threeArc (2 * Real.pi * c)) := by
  have h₁' := regularDensity_iff.1 h₁
  have h₂' := regularDensity_iff.1 h₂
  rw [twoRayProduct_eq, threeArc_eq, isCRG_iff]
  refine ⟨?_, K3Atoms.DetTwoRay.det_tworay h₁' h₂'⟩
  rw [K3Atoms.DetTwoRay.twoRayProduct_eq_mul h₁' h₂' (by norm_num) (by norm_num)]
  exact (K3Atoms.DetTwoRay.differentiable_rayProduct h₁' (by norm_num) (by norm_num) _).mul
    (K3Atoms.DetTwoRay.differentiable_rayProduct h₂' (by norm_num) (by norm_num) _)

/-- **Lemma 9.8, last sentence: `h(0) = −β/√2` and `h(π) = β`**, `β = 2πc`, for the indicator of
the two-ray product. -/
theorem det_tworay_values {c : ℝ} {t₁ t₂ : ℕ → ℝ}
    (h₁ : RegularDensity (5 / 4) c t₁) (h₂ : RegularDensity (5 / 4) c t₂) :
    indicator (twoRayProduct t₁ t₂) (5 / 4) 0 = ((-(2 * Real.pi * c / √2) : ℝ) : EReal) ∧
      indicator (twoRayProduct t₁ t₂) (5 / 4) Real.pi = ((2 * Real.pi * c : ℝ) : EReal) := by
  rw [indicator_eq, twoRayProduct_eq]
  exact K3Atoms.DetTwoRay.det_tworay_values (regularDensity_iff.1 h₁) (regularDensity_iff.1 h₂)

end Palomar.TwoRay
