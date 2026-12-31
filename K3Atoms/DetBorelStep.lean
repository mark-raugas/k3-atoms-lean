module

public import Mathlib
public import TauCeti.Analysis.LaplaceTransform.Ray
public import K3Atoms.DetThreeStateAtlas

/-!
# The Borel–Laplace step of Theorem `thm:det-stokes`: Borel sums in every direction of a
sector, lateral sums and the jump

Supports arXiv:2608.12191v4 and the companion paper on the cubic oscillator (in preparation): the
Borel–Laplace part of the proof of Theorem `thm:det-stokes`(ii), (iii) of v4 (Steps S1–S4) and of
parts (b), (c) of the companion paper's sectorial gluing lemma, in a form parametric in the
sector of directions, so that it applies on
the slice (singular direction `−π/4`, sectors `(−π/4, 3π/4)` and `(−5π/4, −π/4)`) and off it.

Coordinates: `ω` (written `ζ`) is the logarithm of the Laplace variable `v = e^ω` (`v = u = a^{5/4}`
on the slice, `v = 1/ħ` off it), so sectors of any opening need no Riemann surface. The Laplace
integral along the ray `arg t = θ` is Tau Ceti's `TauCeti.rayLaplace b θ ζ =
∫₀^{∞e^{iθ}} e^{−vt} b(t) dt`, which converges on the strip `TauCeti.rayLaplaceDomain σ θ =
{|Im ζ + θ| < π/2, Re(e^{iθ}v) > σ}` when `b` has exponential type `σ`.

## The hypotheses

* `SectorialExpansion g K α₁ α₂ ρ`: `g` holomorphic on `{Re ω > ρ, α₁ < Im ω < α₂}` with the
  power-rate expansion `Σ_{k≥0} K_{k+1} e^{−(2k+1)ω}` at every order (the output of
  Theorem `thm:det-lg` carried around by the `T`-system; no Gevrey bound and no reality of `K`).
* `BorelSector θ₁ θ₂ a σ`: a function `b` holomorphic on the sector of directions
  `θ₁ < arg t < θ₂` (inside `[−π, π]`), `O(|t|^{a−1})` at `0` and of exponential type `σ` at
  infinity on its closed subsectors: the continuation of the Borel transform, conclusion (i) of
  Theorem `thm:det-stokes` (Steps S1–S3, the Ramis–Sibuya argument), and in general the output of
  the sectorial inverse Laplace transform (`lem:sr-laplace`) or of Ramis's theorem
  (Gevrey-one asymptotics on a sector of opening `> π` give Borel summability). Not
  formalized; a hypothesis.
* `BorelStrip g B`: the Laplace integral of `b` in **one** direction `θ₀` of the sector is `g`
  on the strip of `θ₀`: Borel summability in one direction (Proposition `prop:det-borel`,
  from Nemes's strip theorem, or Step S1). A hypothesis.

## Main results

* `rayLaplaceDomain_eq_image`, `isPreconnected_rayLaplaceDomain`: the strip of a direction is
  the logarithm of a half-plane, so it is connected.
* `BorelStrip.eqOn`: **Borel sums in every direction** (Theorem `thm:det-stokes`(ii),
  the sectorial gluing lemma (b)): if `g` is holomorphic on a set containing the strips of all directions of the
  sector, the Laplace integral of `b` along every ray of the sector is `g` on its strip (Tau
  Ceti's gluing `TauCeti.eqOn_rayLaplace` between rays less than `π` apart, the identity theorem
  on the connected strip, and one intermediate direction).
* `SectorialExpansion.strip_subset`, `BorelStrip.eqOn_of_sectorial`: the strips of the
  directions `π/2 − α₂ ≤ θ ≤ −π/2 − α₁` lie in the domain of `g` once `σ ≥ e^ρ`.
* `BorelStrip.tendsto_lateral_plus`, `BorelStrip.tendsto_lateral_minus`: **the lateral sums
  exist** at a singular direction `θ_s` bounding the sector: for `ζ` in the strip of `θ_s`, the
  Laplace integrals along `θ → θ_s ± 0` are eventually equal to `g_±(ζ)`.
* `lateral_jump`: **the jump** (Theorem `thm:det-stokes`(iii), the sectorial gluing lemma (c)): if
  `exp(gp − gm) = (1 + 𝔈)^ε` with `|𝔈| ≤ 1/2` and `|gp − gm| + (3/4)|ε| < 2π`, the lateral
  sums exist and differ by `ε Log(1 + 𝔈)`.
* `slice_jump`: the slice instance, `θ_s = −π/4`, `ε = 1`, `𝔈 = e^{X}`:
  `S_{−π/4+0} − S_{−π/4−0} = log(1 + e^{X})` (eq. `eq:sr-jump`).

## What is not formalized

The construction of the Borel transform and its bounds (Steps S1–S3: the inverse Laplace
integral over the contour, the crossing of the singular ray, the shrinking of the contour to the
explicit `H₀`), the coefficient identification (Watson's lemma and the uniqueness of asymptotic
expansions), the form of the singularity at `t₀` (Steps S5–S6, Theorem `thm:det-stokes`(iv)) and
the radius `|t₀| = β`. The `T`-system relation between `gp` and `gm` enters `slice_jump` as a
hypothesis; it is proved from Sibuya's Cauchy data in `K3Atoms.DetTSystem` and
`K3Atoms.DetTwoTerm` for the determinant.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II*, Lecture Notes in
  Mathematics 2154, Springer, 2016, Proposition 5.3.7 (Laplace integrals along neighbouring
  rays), Definition 5.3.1.
* J.-P. Ramis, Y. Sibuya, Hukuhara domains and fundamental existence and uniqueness theorems for
  asymptotic solutions of Gevrey type, Asymptotic Anal. 2 (1989).
-/

@[expose] public section

open Complex Filter Topology Set Asymptotics TauCeti
open scoped Real

namespace K3Atoms.DetBorelStep

/-! ### The strip of a direction is connected -/

/-- The strip of the direction `θ` is the logarithm of the half-plane
`Re w > max(σ, 0)`, rotated by `−θ`. -/
theorem rayLaplaceDomain_eq_image (σ θ : ℝ) :
    rayLaplaceDomain σ θ = (fun w : ℂ ↦ log w - θ * I) '' {w : ℂ | max σ 0 < w.re} := by
  have hπ := Real.pi_pos
  ext ζ
  rw [mem_rayLaplaceDomain]
  constructor
  · rintro ⟨h1, h2⟩
    have hb := abs_lt.mp h1
    have hre : 0 < (cexp (ζ + θ * I)).re := by
      rw [Complex.exp_re]
      refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;>
        simp only [add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, mul_one,
          add_zero] <;> linarith
    refine ⟨cexp (ζ + θ * I), max_lt h2 hre, ?_⟩
    show log (cexp (ζ + θ * I)) - θ * I = ζ
    have him : (ζ + θ * I).im = ζ.im + θ := by simp
    rw [Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith)]
    ring
  · rintro ⟨w, hw, rfl⟩
    have hw0 : 0 < w.re := (le_max_right σ 0).trans_lt hw
    have hne : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hw0; exact lt_irrefl _ hw0
    have harg : |arg w| < π / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw0)
    refine ⟨?_, ?_⟩
    · simpa [log_im] using harg
    · rw [sub_add_cancel, Complex.exp_log hne]
      exact (le_max_left σ 0).trans_lt hw

/-- The strip of a direction is preconnected. -/
theorem isPreconnected_rayLaplaceDomain (σ θ : ℝ) : IsPreconnected (rayLaplaceDomain σ θ) := by
  rw [rayLaplaceDomain_eq_image]
  refine (convex_halfSpace_re_gt (max σ 0)).isPreconnected.image _ ?_
  refine fun w hw ↦ ((continuousAt_clog ?_).sub continuousAt_const).continuousWithinAt
  exact mem_slitPlane_iff.mpr (Or.inl ((le_max_right σ 0).trans_lt hw))

/-! ### The hypotheses -/

/-- **Sectorial input on the logarithmic cover**: `g(ω)`, at `v = e^ω`, is holomorphic on
`{Re ω > ρ, α₁ < Im ω < α₂}` and has there the expansion `Σ_{k<N} K_{k+1} e^{−(2k+1)ω}` with
remainder `≤ C_N e^{−(2N+1) Re ω}` for `Re ω ≥ ρ_N`, at every order `N`. On the slice,
`g = log D − Z₀(γ₋) − κ₀` as a function of `log u`, `K k = K_{2k}`, and the sectors are those of
Steps S1 and S1′ of the proof of Theorem `thm:det-stokes` (Theorem `thm:det-lg` with the
`T`-system and the reflection); off the slice, `K k = Z_{2k}(γ)(a, b)`.

v3: beyond (cf. thm:det-stokes, l. 8056) -/
structure SectorialExpansion (g : ℂ → ℂ) (K : ℕ → ℂ) (α₁ α₂ ρ : ℝ) where
  hα : α₁ < α₂
  holo : DifferentiableOn ℂ g {ω : ℂ | ρ < ω.re ∧ α₁ < ω.im ∧ ω.im < α₂}
  /-- The constants `C_N`. -/
  C : ℕ → ℝ
  /-- The thresholds `ρ_N`. -/
  ρN : ℕ → ℝ
  expansion : ∀ (N : ℕ) (ω : ℂ), ρN N ≤ ω.re → α₁ < ω.im → ω.im < α₂ →
    ‖g ω - ∑ k ∈ Finset.range N, K (k + 1) * cexp (-((2 * k + 1 : ℂ) * ω))‖ ≤
      C N * Real.exp (-((2 * N + 1) * ω.re))

/-- **The continued Borel transform on a sector of directions, as a hypothesis**: `b` is
holomorphic on `θ₁ < arg t < θ₂` (`−π ≤ θ₁ < θ₂ ≤ π`), `O(|t|^{a−1})` at `0` and
`O(e^{σ|t|})` at infinity on the closed subsectors (the hypotheses of Tau Ceti's
`TauCeti.rayLaplace_differentiableOn_and_eqOn`). On the slice this is Theorem
`thm:det-stokes`(i) on the sectors `(−π/4, 3π/4)` and `(−π, −π/4)` of directions, with `a = 1`
(the Borel transform is holomorphic at `0`) and `σ = τ₀`.

v3: beyond (cf. thm:det-stokes, l. 8056) -/
structure BorelSector (θ₁ θ₂ a σ : ℝ) where
  /-- The Borel transform. -/
  b : ℂ → ℂ
  hθ₁ : -π ≤ θ₁
  hθ₂ : θ₂ ≤ π
  hθ : θ₁ < θ₂
  a_pos : 0 < a
  holo : DifferentiableOn ℂ b {t | t ≠ 0 ∧ θ₁ < arg t ∧ arg t < θ₂}
  zero : ∀ δ > 0, b =O[𝓝[{t | t ≠ 0 ∧ θ₁ + δ ≤ arg t ∧ arg t ≤ θ₂ - δ}] 0]
    fun t ↦ ‖t‖ ^ (a - 1)
  growth : ∀ δ > 0, b =O[Bornology.cobounded ℂ ⊓ 𝓟 {t | θ₁ + δ ≤ arg t ∧ arg t ≤ θ₂ - δ}]
    fun t ↦ Real.exp (σ * ‖t‖)

/-- **Borel summability in one direction, as a hypothesis**: for one direction `θ₀` of the
sector, the Laplace integral of `b` along `arg t = θ₀` is `g` on the whole strip of `θ₀`
(Proposition `prop:det-borel` on the slice, from Nemes's strip theorem; Step S1 of the proof of
Theorem `thm:det-stokes`, from the inverse Laplace integral).

v3: beyond (cf. prop:det-borel, l. 7361; thm:det-stokes, l. 8056) -/
structure BorelStrip (g : ℂ → ℂ) {θ₁ θ₂ a σ : ℝ} (B : BorelSector θ₁ θ₂ a σ) where
  /-- The direction. -/
  θ₀ : ℝ
  mem : θ₀ ∈ Ioo θ₁ θ₂
  laplace : EqOn (rayLaplace B.b θ₀) g (rayLaplaceDomain σ θ₀)

/-! ### Borel sums in every direction of the sector -/

namespace BorelSector

variable {θ₁ θ₂ a σ : ℝ} (B : BorelSector θ₁ θ₂ a σ)

/-- **One step of the gluing**: if the Laplace integral along `θ′` is `g` on its strip and
`|θ − θ′| < π`, the same holds along `θ`, provided `g` is holomorphic on the strip of `θ`. -/
theorem eqOn_of_near {g : ℂ → ℂ} {θ θ' : ℝ} (hθ : θ ∈ Ioo θ₁ θ₂) (hθ' : θ' ∈ Ioo θ₁ θ₂)
    (hd : |θ - θ'| < π) (hg : DifferentiableOn ℂ g (rayLaplaceDomain σ θ))
    (h' : EqOn (rayLaplace B.b θ') g (rayLaplaceDomain σ θ')) :
    EqOn (rayLaplace B.b θ) g (rayLaplaceDomain σ θ) := by
  have hπ := Real.pi_pos
  obtain ⟨hdiff, hglue⟩ := rayLaplace_differentiableOn_and_eqOn B.hθ₁ B.hθ₂ B.holo B.a_pos
    B.zero B.growth hθ hθ'
  -- a common point of the two strips
  set d : ℝ := (θ - θ') / 2 with hd_def
  have hdπ : |d| < π / 2 := by rw [hd_def, abs_div, abs_two]; linarith
  have hcos : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hdπ).1],
    by linarith [(abs_lt.mp hdπ).2]⟩
  set R : ℝ := (|σ| + 1) / Real.cos d with hR
  have hR0 : 0 < R := by positivity
  set ζ₀ : ℂ := (Real.log R : ℂ) + ((-(θ + θ') / 2 : ℝ) : ℂ) * I with hζ₀
  have hmem : ∀ φ : ℝ, |φ - (θ + θ') / 2| = |d| → ζ₀ ∈ rayLaplaceDomain σ φ := by
    intro φ hφ
    have him : ζ₀.im + φ = φ - (θ + θ') / 2 := by
      simp only [hζ₀, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero, mul_one,
        zero_add]; ring
    rw [mem_rayLaplaceDomain, him, hφ]
    refine ⟨hdπ, ?_⟩
    rw [Complex.exp_re]
    have hre : (ζ₀ + φ * I).re = Real.log R := by simp [hζ₀]
    have himφ : (ζ₀ + φ * I).im = φ - (θ + θ') / 2 := by
      rw [← him]; simp
    rw [hre, himφ, Real.exp_log hR0]
    have hc : Real.cos (φ - (θ + θ') / 2) = Real.cos d := by
      rcases abs_eq_abs.mp hφ with h | h
      · rw [h]
      · rw [h, Real.cos_neg]
    rw [hc, hR, div_mul_cancel₀ _ hcos.ne']
    linarith [le_abs_self σ]
  have h1 : ζ₀ ∈ rayLaplaceDomain σ θ := hmem θ (by rw [hd_def]; congr 1; ring)
  have h2 : ζ₀ ∈ rayLaplaceDomain σ θ' := hmem θ' (by
    rw [hd_def, show θ' - (θ + θ') / 2 = -((θ - θ') / 2) by ring, abs_neg])
  -- the identity theorem on the strip of `θ`
  have hopen := isOpen_rayLaplaceDomain σ θ
  have hev : rayLaplace B.b θ =ᶠ[𝓝 ζ₀] g := by
    filter_upwards [hopen.mem_nhds h1, (isOpen_rayLaplaceDomain σ θ').mem_nhds h2] with ζ hζ hζ'
    rw [hglue ⟨hζ, hζ'⟩, h' hζ']
  exact (hdiff.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd hopen) (isPreconnected_rayLaplaceDomain σ θ) h1 hev

end BorelSector

namespace BorelStrip

variable {g : ℂ → ℂ} {θ₁ θ₂ a σ : ℝ} {B : BorelSector θ₁ θ₂ a σ}

/-- **Borel sums in every direction of the sector** (Theorem `thm:det-stokes`(ii),
the sectorial gluing lemma (b)): if `g` is holomorphic on a set `U` containing the strips of all the directions
of the sector, then for every `θ₁ < θ < θ₂` the Laplace integral of `b` along `arg t = θ` is `g`
on the strip of `θ`.

v3-note: the continuation of the Borel transform (`BorelSector`) and the representation in one
direction (`BorelStrip`) are hypotheses.

v3: thm:det-stokes, l. 8056; eq:sr-sum, l. 8072 -/
theorem eqOn (S : BorelStrip g B) {U : Set ℂ} (hg : DifferentiableOn ℂ g U)
    (hU : ∀ θ ∈ Ioo θ₁ θ₂, rayLaplaceDomain σ θ ⊆ U) {θ : ℝ} (hθ : θ ∈ Ioo θ₁ θ₂) :
    EqOn (rayLaplace B.b θ) g (rayLaplaceDomain σ θ) := by
  have hπ := Real.pi_pos
  have hw : θ₂ - θ₁ ≤ 2 * π := by linarith [B.hθ₁, B.hθ₂]
  obtain ⟨h01, h02⟩ := S.mem
  obtain ⟨h1, h2⟩ := hθ
  set θm := (θ + S.θ₀) / 2 with hθm
  have hm : θm ∈ Ioo θ₁ θ₂ := ⟨by rw [hθm]; linarith, by rw [hθm]; linarith⟩
  have hdist : |θ - S.θ₀| < 2 * π := by rw [abs_lt]; constructor <;> linarith
  have hm1 : |θm - S.θ₀| < π := by
    rw [hθm, show (θ + S.θ₀) / 2 - S.θ₀ = (θ - S.θ₀) / 2 by ring, abs_div, abs_two]; linarith
  have hm2 : |θ - θm| < π := by
    rw [hθm, show θ - (θ + S.θ₀) / 2 = (θ - S.θ₀) / 2 by ring, abs_div, abs_two]; linarith
  have hmid := B.eqOn_of_near hm S.mem hm1 (hg.mono (hU θm hm)) S.laplace
  exact B.eqOn_of_near ⟨h1, h2⟩ hm hm2 (hg.mono (hU θ ⟨h1, h2⟩)) hmid

end BorelStrip

/-- **The strips of the directions of a sectorial expansion lie in its domain**: for
`π/2 − α₂ ≤ θ ≤ −π/2 − α₁` and `σ ≥ e^ρ`, the strip of `θ` lies in
`{Re ω > ρ, α₁ < Im ω < α₂}`. -/
theorem SectorialExpansion.strip_subset {g : ℂ → ℂ} {K : ℕ → ℂ} {α₁ α₂ ρ : ℝ}
    (_E : SectorialExpansion g K α₁ α₂ ρ) {σ θ : ℝ} (hσ : Real.exp ρ ≤ σ)
    (hθ₁ : π / 2 - α₂ ≤ θ) (hθ₂ : θ ≤ -(π / 2) - α₁) :
    rayLaplaceDomain σ θ ⊆ {ω : ℂ | ρ < ω.re ∧ α₁ < ω.im ∧ ω.im < α₂} := by
  intro ζ hζ
  rw [mem_rayLaplaceDomain] at hζ
  obtain ⟨h1, h2⟩ := hζ
  obtain ⟨h1a, h1b⟩ := abs_lt.mp h1
  refine ⟨?_, by linarith, by linarith⟩
  have hle : (cexp (ζ + θ * I)).re ≤ Real.exp ζ.re := by
    refine (re_le_norm _).trans ?_
    rw [Complex.norm_exp]; simp
  have : Real.exp ρ < Real.exp ζ.re := by linarith
  exact Real.exp_lt_exp.mp this

/-- **Borel sums in every direction, from the sectorial expansion** (Theorem
`thm:det-stokes`(ii), the sectorial gluing lemma (b)): if `g` has a sectorial expansion on
`{Re ω > ρ, α₁ < Im ω < α₂}`, `b` is a Borel transform on directions
`(θ₁, θ₂) ⊆ [π/2 − α₂, −π/2 − α₁]` of type `σ ≥ e^ρ`, and its Laplace integral is `g` in one
direction, then it is `g` in every direction of `(θ₁, θ₂)`.

v3-note: the continuation of the Borel transform (`BorelSector`) and the representation in one
direction (`BorelStrip`) are hypotheses.

v3: thm:det-stokes, l. 8056; eq:sr-sum, l. 8072 -/
theorem BorelStrip.eqOn_of_sectorial {g : ℂ → ℂ} {K : ℕ → ℂ} {α₁ α₂ ρ θ₁ θ₂ a σ : ℝ}
    (E : SectorialExpansion g K α₁ α₂ ρ) {B : BorelSector θ₁ θ₂ a σ} (S : BorelStrip g B)
    (hσ : Real.exp ρ ≤ σ) (h₁ : π / 2 - α₂ ≤ θ₁) (h₂ : θ₂ ≤ -(π / 2) - α₁) {θ : ℝ}
    (hθ : θ ∈ Ioo θ₁ θ₂) : EqOn (rayLaplace B.b θ) g (rayLaplaceDomain σ θ) :=
  S.eqOn E.holo (fun φ hφ ↦ E.strip_subset hσ (by linarith [hφ.1]) (by linarith [hφ.2])) hθ

/-! ### Lateral sums and the jump across a singular direction -/

/-- For fixed `ζ`, the set of directions whose strip contains `ζ` is open. -/
theorem isOpen_setOf_mem_rayLaplaceDomain (σ : ℝ) (ζ : ℂ) :
    IsOpen {θ : ℝ | ζ ∈ rayLaplaceDomain σ θ} := by
  simp only [mem_rayLaplaceDomain]
  have h1 : Continuous fun θ : ℝ ↦ |ζ.im + θ| := (continuous_const.add continuous_id).abs
  have h2 : Continuous fun θ : ℝ ↦ (cexp (ζ + θ * I)).re :=
    Complex.continuous_re.comp (Complex.continuous_exp.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt continuous_const h2)

namespace BorelStrip

variable {g : ℂ → ℂ} {a σ : ℝ}

/-- **The lateral sum from above** at a singular direction `θ_s` bounding the sector
`(θ_s, θ₂)`: for `ζ` in the strip of `θ_s`, the Laplace integral along `arg t = θ` tends to
`g(ζ)` as `θ → θ_s + 0` (it is equal to `g(ζ)` for `θ` close to `θ_s`).

v3-note: the continuation of the Borel transform and the representation in one direction are
hypotheses.

v3: thm:det-stokes, l. 8056; eq:sr-jump, l. 8084 -/
theorem tendsto_lateral_plus {θs θ₂ : ℝ} {B : BorelSector θs θ₂ a σ} (S : BorelStrip g B)
    {U : Set ℂ} (hg : DifferentiableOn ℂ g U) (hU : ∀ θ ∈ Ioo θs θ₂, rayLaplaceDomain σ θ ⊆ U)
    {ζ : ℂ} (hζ : ζ ∈ rayLaplaceDomain σ θs) :
    Tendsto (fun θ ↦ rayLaplace B.b θ ζ) (𝓝[>] θs) (𝓝 (g ζ)) := by
  refine tendsto_const_nhds.congr' ?_
  have h1 : Ioo θs θ₂ ∈ 𝓝[>] θs := Ioo_mem_nhdsGT B.hθ
  have h2 : {θ : ℝ | ζ ∈ rayLaplaceDomain σ θ} ∈ 𝓝[>] θs :=
    nhdsWithin_le_nhds ((isOpen_setOf_mem_rayLaplaceDomain σ ζ).mem_nhds hζ)
  filter_upwards [h1, h2] with θ hθ hθζ
  exact (S.eqOn hg hU hθ hθζ).symm

/-- **The lateral sum from below** at a singular direction `θ_s` bounding the sector
`(θ₁, θ_s)`.

v3-note: as `tendsto_lateral_plus`.

v3: thm:det-stokes, l. 8056; eq:sr-jump, l. 8084 -/
theorem tendsto_lateral_minus {θ₁ θs : ℝ} {B : BorelSector θ₁ θs a σ} (S : BorelStrip g B)
    {U : Set ℂ} (hg : DifferentiableOn ℂ g U) (hU : ∀ θ ∈ Ioo θ₁ θs, rayLaplaceDomain σ θ ⊆ U)
    {ζ : ℂ} (hζ : ζ ∈ rayLaplaceDomain σ θs) :
    Tendsto (fun θ ↦ rayLaplace B.b θ ζ) (𝓝[<] θs) (𝓝 (g ζ)) := by
  refine tendsto_const_nhds.congr' ?_
  have h1 : Ioo θ₁ θs ∈ 𝓝[<] θs := Ioo_mem_nhdsLT B.hθ
  have h2 : {θ : ℝ | ζ ∈ rayLaplaceDomain σ θ} ∈ 𝓝[<] θs :=
    nhdsWithin_le_nhds ((isOpen_setOf_mem_rayLaplaceDomain σ ζ).mem_nhds hζ)
  filter_upwards [h1, h2] with θ hθ hθζ
  exact (S.eqOn hg hU hθ hθζ).symm

end BorelStrip

/-- **The jump across a singular direction** (Theorem `thm:det-stokes`(iii),
the sectorial gluing lemma (c)): let `b₋` on the directions `(θ₁, θ_s)` and `b₊` on `(θ_s, θ₂)` be Borel
transforms whose Laplace integrals represent `gm` and `gp` in one direction each. For `ζ` in the
strip of `θ_s`, the lateral sums `S_{θ_s±0}(ζ)` exist and are `g_±(ζ)`; if moreover
`exp(gp − gm) = (1 + 𝔈)^ε` at `ζ` with `|𝔈| ≤ 1/2` and `|gp − gm| + (3/4)|ε| < 2π` (hypothesis
(G2) of the sectorial gluing lemma, for `|v|` large), then `S_{θ_s+0}(ζ) − S_{θ_s−0}(ζ) = ε Log(1 + 𝔈)`.

v3-note: the continuations of the Borel transforms and the representations in one direction are
hypotheses; the relation between `gp` and `gm` is the `T`-system.

v3: thm:det-stokes, l. 8056; eq:sr-jump, l. 8084 -/
theorem lateral_jump {gm gp : ℂ → ℂ} {θ₁ θs θ₂ a σ : ℝ} {Bm : BorelSector θ₁ θs a σ}
    {Bp : BorelSector θs θ₂ a σ} (Tm : BorelStrip gm Bm) (Tp : BorelStrip gp Bp)
    {Um Up : Set ℂ} (hgm : DifferentiableOn ℂ gm Um) (hgp : DifferentiableOn ℂ gp Up)
    (hUm : ∀ θ ∈ Ioo θ₁ θs, rayLaplaceDomain σ θ ⊆ Um)
    (hUp : ∀ θ ∈ Ioo θs θ₂, rayLaplaceDomain σ θ ⊆ Up)
    {ζ : ℂ} (hζ : ζ ∈ rayLaplaceDomain σ θs) {𝔈 : ℂ} {ε : ℤ}
    (hexp : cexp (gp ζ - gm ζ) = (1 + 𝔈) ^ ε) (hsmall : ‖𝔈‖ ≤ 1 / 2)
    (hgap : ‖gp ζ - gm ζ‖ + |(ε : ℝ)| * (3 / 4) < 2 * π) :
    ∃ Sp Sm : ℂ, Tendsto (fun θ ↦ rayLaplace Bp.b θ ζ) (𝓝[>] θs) (𝓝 Sp) ∧
      Tendsto (fun θ ↦ rayLaplace Bm.b θ ζ) (𝓝[<] θs) (𝓝 Sm) ∧
      Sp = gp ζ ∧ Sm = gm ζ ∧ Sp - Sm = ε * log (1 + 𝔈) :=
  ⟨gp ζ, gm ζ, Tp.tendsto_lateral_plus hgp hUp hζ, Tm.tendsto_lateral_minus hgm hUm hζ, rfl, rfl,
    K3Atoms.DetThreeStateAtlas.log_branch hsmall hgap hexp⟩

/-- **The jump on the slice** (Theorem `thm:det-stokes`(iii), eq. `eq:sr-jump`): with the
singular direction `−π/4`, Borel transforms on the directions `(−π, −π/4)` and `(−π/4, 3π/4)`
representing `gm` and `gp` (`gp = log D − Z₀(γ₋) − κ₀` in the variable `log u`, `gm` its
continuation across the ray from below), and the `T`-system relation `e^{gp − gm} = 1 + e^{X}`
with `|e^{X}| ≤ 1/2` and `|gp − gm| < 2π − 3/4` at `ζ = log u` in the strip of `−π/4`, the lateral
sums exist and `S_{−π/4+0}(u) − S_{−π/4−0}(u) = log(1 + e^{X})` (principal branch).

v3-note: the continuations of the Borel transform (Theorem `thm:det-stokes`(i)) and the
representations in one direction are hypotheses; the relation between `gp` and `gm` is a
hypothesis here (it is the `T`-system of `K3Atoms.DetTSystem` with the reflection).

v3: thm:det-stokes, l. 8056; eq:sr-jump, l. 8084 -/
theorem slice_jump {gm gp : ℂ → ℂ} {a σ : ℝ} {Bm : BorelSector (-π) (-(π / 4)) a σ}
    {Bp : BorelSector (-(π / 4)) (3 * π / 4) a σ} (Tm : BorelStrip gm Bm)
    (Tp : BorelStrip gp Bp) {Um Up : Set ℂ} (hgm : DifferentiableOn ℂ gm Um)
    (hgp : DifferentiableOn ℂ gp Up)
    (hUm : ∀ θ ∈ Ioo (-π) (-(π / 4)), rayLaplaceDomain σ θ ⊆ Um)
    (hUp : ∀ θ ∈ Ioo (-(π / 4)) (3 * π / 4), rayLaplaceDomain σ θ ⊆ Up)
    {ζ X : ℂ} (hζ : ζ ∈ rayLaplaceDomain σ (-(π / 4)))
    (hT : cexp (gp ζ - gm ζ) = 1 + cexp X) (hsmall : ‖cexp X‖ ≤ 1 / 2)
    (hgap : ‖gp ζ - gm ζ‖ + 3 / 4 < 2 * π) :
    Tendsto (fun θ ↦ rayLaplace Bp.b θ ζ) (𝓝[>] (-(π / 4))) (𝓝 (gp ζ)) ∧
      Tendsto (fun θ ↦ rayLaplace Bm.b θ ζ) (𝓝[<] (-(π / 4))) (𝓝 (gm ζ)) ∧
      gp ζ - gm ζ = log (1 + cexp X) := by
  obtain ⟨Sp, Sm, hp, hm, rfl, rfl, hj⟩ := lateral_jump Tm Tp hgm hgp hUm hUp hζ
    (ε := 1) (by rw [zpow_one]; exact hT) hsmall (by simpa using hgap)
  exact ⟨hp, hm, by simpa using hj⟩

end K3Atoms.DetBorelStep
