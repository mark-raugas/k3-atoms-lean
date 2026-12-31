module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Beta.Complex
public import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin
public import TauCeti.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor
public import TauCeti.Analysis.Complex.Sector.Bounds

/-!
# The Voros kernel `Log (1 + w) − w` and its Mellin transform along a ray

The first step of the Mellin-transform dictionary between the large-`a` expansion of the
zeta-normalised determinant `Δ_ζ` and the singularities of `ζ_D` (arXiv:2608.12191 (v3),
eq. `eq:det-zetanorm` and the sentence before eq. `eq:det-zeta0`). The genus-one factor of
`Δ_ζ` at a zero `−λ` is `(1 + a/λ) e^{−a/λ} = exp g(a/λ)` with the kernel
`g(w) = Log (1 + w) − w`, so `∑_ρ g(a/λ_ρ)` is a logarithm of the canonical product, and its
Mellin transform is computed zero by zero: for real `1 < s < 2` and `λ` off `(−∞, 0]`,
`∫₀^∞ g(a/λ) a^{−s−1} da = λ^{−s} · π / (s sin πs)`.

## Main definitions

* `voroKernel w = Log (1 + w) − w` (principal logarithm).

## Main results

* `exp_voroKernel`: `exp (g w) = E₁(−w) = (1 + w) e^{−w}` for `1 + w ≠ 0` (Tau Ceti's primary
  factor `Complex.weierstrassFactor 1`).
* `norm_voroKernel_le_sq`: `‖g w‖ ≤ ‖w‖²` for `‖w‖ ≤ 1/2`.
* `norm_voroKernel_le_of_abs_arg_le`: in the closed sector `|arg w| ≤ π − δ`,
  `‖g w‖ ≤ sin(δ/2)⁻¹ · ‖w‖² / (1 + ‖w‖)` (uniformly; mean value inequality on `t ↦ g(tw)`);
  `exists_norm_voroKernel_le`: the form `‖g w‖ ≤ K min (‖w‖, ‖w‖²)`.
* `hasDerivAt_voroKernel_div`: `d/da g(a/λ) = −a / (λ(λ + a))` for `a ≥ 0`, `λ` in the slit
  plane.
* `integral_voroKernel_div_mul_cpow`: the Mellin integral above.
* `integral_norm_voroKernel_div_mul_rpow_le`: the bound
  `∫₀^∞ ‖g(a/λ)‖ a^{−s−1} da ≤ sin(δ/2)⁻¹ · π / sin(π(2 − s)) · ‖λ‖^{−s}`, uniform for
  `|arg λ| ≤ π − δ`, which makes the sum over a zero family with `∑ ‖λ‖^{−s} < ∞` absolutely
  convergent.
* `integral_voroKernel_mul_cpow_three_halves`: a consistency check, `λ = 1`, `s = 3/2`:
  `∫₀^∞ (log (1 + a) − a) a^{−5/2} da = −2π/3`.

## What is assumed

Nothing: everything is proved. The integral is an integration by parts
(`MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul`) reducing it to Tau Ceti's complex
Stieltjes integral `∫₀^∞ t^{−α} / (t + z) dt = π / sin (πα) · z^{−α}`
(`Complex.integral_cpow_neg_mul_inv_add`) at `α = s − 1`, `z = λ`; it is the complex (not
real-part) twin of `K3Atoms.LevinIntegrals.integral_log_norm_weierstrassFactor_one_mul_rpow`.
The sector bound uses Tau Ceti's `Complex.sin_half_mul_norm_add_le_norm_add_ofReal_of_abs_arg_le`.
The summation over the zeros and the continuation of the Mellin transform are not in this file.
A Tau Ceti module.

## References

* arXiv:2608.12191 (v3), eq. `eq:det-zetanorm`, the Mellin dictionary before eq. `eq:det-zeta0`
* A. Voros, *Spectral functions, special functions and the Selberg zeta function*,
  Comm. Math. Phys. **110** (1987)
-/

@[expose] public section

namespace K3Atoms.VorosKernel

open Real Set MeasureTheory Filter Topology
open Complex (exp slitPlane weierstrassFactor arg)

/-! ### Slit-plane and sector facts -/

/-- A point of the slit plane has `|arg z| < π`. -/
theorem abs_arg_lt_pi_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : |arg z| < π :=
  abs_lt.2 ⟨Complex.neg_pi_lt_arg z,
    lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.1 hz).1⟩

/-- A nonzero point of a closed sector `|arg z| ≤ π − δ`, `δ > 0`, lies in the slit plane. -/
theorem mem_slitPlane_of_abs_arg_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| ≤ π - δ) : z ∈ slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h ↦ ?_, hz0⟩
  rw [h, abs_of_pos Real.pi_pos] at hz
  linarith

/-- `1 + t w` lies in the slit plane for `t ≥ 0` when `|arg w| < π`. -/
theorem one_add_ofReal_mul_mem_slitPlane {w : ℂ} (hw : |arg w| < π) {t : ℝ} (ht : 0 ≤ t) :
    1 + (t : ℂ) * w ∈ slitPlane := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hws : w ∈ slitPlane := Complex.mem_slitPlane_iff_arg.2
    ⟨fun h ↦ by rw [h, abs_of_pos Real.pi_pos] at hw; exact lt_irrefl _ hw, hw0⟩
  rw [Complex.mem_slitPlane_iff] at hws ⊢
  simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.add_im,
    Complex.one_im, Complex.im_ofReal_mul, zero_add]
  rcases hws with h | h
  · left; positivity
  · right; exact mul_ne_zero ht.ne' h

/-- `1 + a/λ` lies in the slit plane for `a ≥ 0` and `λ` in the slit plane. -/
theorem one_add_ofReal_div_mem_slitPlane {l : ℂ} (hl : l ∈ slitPlane) {a : ℝ} (ha : 0 ≤ a) :
    1 + (a : ℂ) / l ∈ slitPlane := by
  have h : |arg l⁻¹| < π := by
    rw [Complex.arg_inv]
    split_ifs with h
    · exact absurd h (Complex.mem_slitPlane_iff_arg.1 hl).1
    · rw [abs_neg]; exact abs_arg_lt_pi_of_mem_slitPlane hl
  rw [div_eq_mul_inv]
  exact one_add_ofReal_mul_mem_slitPlane h ha

/-! ### The kernel -/

/-- **The Voros kernel** `g(w) = Log (1 + w) − w` (principal logarithm). At `w = a/λ` it is the
logarithm of the genus-one factor `(1 + a/λ) e^{−a/λ}` of the zeta-normalised determinant that
is continuous in `a ∈ [0, ∞)` and vanishes at `a = 0` (for `λ` off `(−∞, 0]`).

v3: beyond (cf. eq:det-zetanorm, l. 5022) -/
noncomputable def voroKernel (w : ℂ) : ℂ := Complex.log (1 + w) - w

/-- `g(0) = Log 1 − 0 = 0`. -/
@[simp]
theorem voroKernel_zero : voroKernel 0 = 0 := by simp [voroKernel]

/-- `exp (Log (1 + w) − w) = E₁(−w) = (1 + w) e^{−w}`: the kernel is a logarithm of the
genus-one primary factor at `−w`.

v3: beyond (cf. eq:det-zetanorm, l. 5022) -/
theorem exp_voroKernel {w : ℂ} (hw : 1 + w ≠ 0) :
    exp (voroKernel w) = weierstrassFactor 1 (-w) := by
  rw [voroKernel, Complex.exp_sub, Complex.exp_log hw, Complex.weierstrassFactor_one_left,
    Complex.exp_neg, sub_neg_eq_add, div_eq_mul_inv]

/-- Quadratic bound near `0`: `‖Log (1 + w) − w‖ ≤ ‖w‖²` for `‖w‖ ≤ 1/2`. -/
theorem norm_voroKernel_le_sq {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖voroKernel w‖ ≤ ‖w‖ ^ 2 := by
  refine (Complex.norm_log_one_add_sub_self_le (z := w) (by linarith)).trans ?_
  have : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ ‖w‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖w‖ ^ 2 := by ring

/-- **Uniform sector bound**: for `|arg w| ≤ π − δ`, `δ > 0`,
`‖Log (1 + w) − w‖ ≤ sin(δ/2)⁻¹ · ‖w‖² / (1 + ‖w‖)`.

The derivative of `t ↦ g(tw)` is `−t w² / (1 + tw)`, and `|1 + tw| ≥ sin(δ/2)(1 + t‖w‖)` in
the sector; the mean value inequality on `[0, 1]` concludes. -/
theorem norm_voroKernel_le_of_abs_arg_le {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : |arg w| ≤ π - δ) :
    ‖voroKernel w‖ ≤ (Real.sin (δ / 2))⁻¹ * (‖w‖ ^ 2 / (1 + ‖w‖)) := by
  have hsin : 0 < Real.sin (δ / 2) := TauCeti.sin_half_pos_of_abs_arg_le hδ hw
  have hwπ : |arg w| < π := by linarith
  set φ : ℝ → ℂ := fun t ↦ Complex.log (1 + (t : ℂ) * w) - (t : ℂ) * w with hφ_def
  have hφ' : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ (w / (1 + (t : ℂ) * w) - w) t := by
    intro t ht
    have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + (t : ℂ) * w) w t := by
      simpa using h2.const_add 1
    exact (h1.clog_real (one_add_ofReal_mul_mem_slitPlane hwπ ht)).sub h2
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖w / (1 + (t : ℂ) * w) - w‖ ≤ (Real.sin (δ / 2))⁻¹ * (‖w‖ ^ 2 / (1 + ‖w‖)) := by
    rintro t ⟨ht0, ht1⟩
    have hne : 1 + (t : ℂ) * w ≠ 0 :=
      Complex.slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hwπ ht0)
    have heq : w / (1 + (t : ℂ) * w) - w = -((t : ℂ) * w ^ 2) / (1 + (t : ℂ) * w) := by
      rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
    have htw : ‖(t : ℂ) * w‖ = t * ‖w‖ := by rw [norm_mul, Complex.norm_of_nonneg ht0]
    have hlow : Real.sin (δ / 2) * (t * ‖w‖ + 1) ≤ ‖1 + (t : ℂ) * w‖ := by
      rcases ht0.eq_or_lt with rfl | htp
      · simpa using Real.sin_le_one (δ / 2)
      have harg : |arg ((t : ℂ) * w)| ≤ π - δ := by rw [Complex.arg_ofReal_mul htp]; exact hw
      have h := Complex.sin_half_mul_norm_add_le_norm_add_ofReal_of_abs_arg_le hδ.le harg 1
      rw [htw, Complex.ofReal_one, add_comm ((t : ℂ) * w)] at h
      exact h
    have hpos : 0 < Real.sin (δ / 2) * (t * ‖w‖ + 1) := by positivity
    rw [heq, norm_div, norm_neg, norm_mul, Complex.norm_of_nonneg ht0, norm_pow,
      div_le_iff₀ (lt_of_lt_of_le hpos hlow)]
    have hq : t * ‖w‖ ^ 2 / (t * ‖w‖ + 1) ≤ ‖w‖ ^ 2 / (1 + ‖w‖) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right ht1.le (sq_nonneg ‖w‖), norm_nonneg w,
        mul_nonneg (mul_nonneg ht0 (norm_nonneg w)) (sq_nonneg ‖w‖)]
    calc t * ‖w‖ ^ 2
        = (Real.sin (δ / 2))⁻¹ * (t * ‖w‖ ^ 2 / (t * ‖w‖ + 1)) *
            (Real.sin (δ / 2) * (t * ‖w‖ + 1)) := by
          field_simp
      _ ≤ (Real.sin (δ / 2))⁻¹ * (‖w‖ ^ 2 / (1 + ‖w‖)) * ‖1 + (t : ℂ) * w‖ := by
          gcongr
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (a := 0) (b := 1)
    (fun t ht ↦ (hφ' t ht.1).hasDerivWithinAt) hbound 1 (right_mem_Icc.2 zero_le_one)
  simpa [hφ_def, voroKernel] using h

/-- **Uniform sector bound, `min` form**: for `δ > 0` there is `K > 0` with
`‖Log (1 + w) − w‖ ≤ K min (‖w‖, ‖w‖²)` whenever `|arg w| ≤ π − δ`. -/
theorem exists_norm_voroKernel_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ K, 0 < K ∧ ∀ w : ℂ, |arg w| ≤ π - δ → ‖voroKernel w‖ ≤ K * min ‖w‖ (‖w‖ ^ 2) := by
  rcases le_or_gt δ π with hδπ | hδπ
  · have hsin : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    refine ⟨(Real.sin (δ / 2))⁻¹, inv_pos.2 hsin, fun w hw ↦ ?_⟩
    refine (norm_voroKernel_le_of_abs_arg_le hδ hw).trans ?_
    gcongr
    have h0 := norm_nonneg w
    rw [div_le_iff₀ (by positivity)]
    rcases le_total ‖w‖ 1 with h1 | h1
    · rw [min_eq_right (by nlinarith)]; nlinarith
    · rw [min_eq_left (by nlinarith)]; nlinarith
  · exact ⟨1, one_pos, fun w hw ↦ absurd hw (by linarith [abs_nonneg (arg w)])⟩

/-- The sector bound along the ray `a ↦ a/λ`: for `|arg λ| ≤ π − δ`, `λ ≠ 0`, `a ≥ 0`,
`‖g(a/λ)‖ ≤ sin(δ/2)⁻¹ · a² / (‖λ‖ (‖λ‖ + a))`. -/
theorem norm_voroKernel_div_le {δ : ℝ} (hδ : 0 < δ) {l : ℂ} (hl0 : l ≠ 0)
    (hl : |arg l| ≤ π - δ) {a : ℝ} (ha : 0 ≤ a) :
    ‖voroKernel (a / l)‖ ≤ (Real.sin (δ / 2))⁻¹ * (a ^ 2 / (‖l‖ * (‖l‖ + a))) := by
  have harg : |arg ((a : ℂ) / l)| ≤ π - δ := by
    rcases ha.eq_or_lt with rfl | ha
    · simp; linarith [abs_nonneg (arg l)]
    · rwa [Complex.abs_arg_ofReal_div l ha]
  have hL : 0 < ‖l‖ := norm_pos_iff.2 hl0
  refine (norm_voroKernel_le_of_abs_arg_le hδ harg).trans_eq ?_
  rw [norm_div, Complex.norm_of_nonneg ha]
  congr 1
  field_simp

/-- The quadratic form of the ray bound: `‖g(a/λ)‖ ≤ sin(δ/2)⁻¹ · a² / ‖λ‖²`. -/
theorem norm_voroKernel_div_le_sq {δ : ℝ} (hδ : 0 < δ) {l : ℂ} (hl0 : l ≠ 0)
    (hl : |arg l| ≤ π - δ) {a : ℝ} (ha : 0 ≤ a) :
    ‖voroKernel (a / l)‖ ≤ (Real.sin (δ / 2))⁻¹ * (a ^ 2 / ‖l‖ ^ 2) := by
  have hsin : 0 < Real.sin (δ / 2) := TauCeti.sin_half_pos_of_abs_arg_le hδ hl
  refine (norm_voroKernel_div_le hδ hl0 hl ha).trans ?_
  have hL : 0 < ‖l‖ := norm_pos_iff.2 hl0
  gcongr
  rw [sq]; gcongr; linarith

/-- **The derivative along the ray**: `d/da Log (1 + a/λ) − a/λ = −a / (λ(λ + a))` for `a ≥ 0`
and `λ` in the slit plane. -/
theorem hasDerivAt_voroKernel_div {l : ℂ} (hl : l ∈ slitPlane) {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (fun a : ℝ ↦ voroKernel (a / l)) (-(a / (l * (l + a)))) a := by
  have hl0 : l ≠ 0 := Complex.slitPlane_ne_zero hl
  have hmem := one_add_ofReal_div_mem_slitPlane hl ha
  have h1 : 1 + (a : ℂ) / l ≠ 0 := Complex.slitPlane_ne_zero hmem
  have he : (1 : ℂ) + a / l = (l + a) / l := by field_simp
  have hla : l + a ≠ 0 := by
    intro h; apply h1; rw [he, h, zero_div]
  have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) / l) (1 / l) a := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := a)).div_const l
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 + (t : ℂ) / l) (1 / l) a := by
    simpa using h2.const_add 1
  refine ((h3.clog_real hmem).sub h2).congr_deriv ?_
  rw [he]
  field_simp
  ring

/-- `t + λ ≠ 0` for `t ≥ 0` and `λ` in the slit plane. -/
theorem ofReal_add_ne_zero {l : ℂ} (hl : l ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) + l ≠ 0 := by
  have h := Complex.slitPlane_ne_zero (one_add_ofReal_div_mem_slitPlane hl ht)
  have hl0 := Complex.slitPlane_ne_zero hl
  intro h0; apply h
  rw [show (1 : ℂ) + t / l = (t + l) / l by field_simp; ring, h0, zero_div]

/-! ### Integrability and the Mellin integral -/

/-- The pointwise majorant of the Mellin integrand: for `|arg λ| ≤ π − δ`, `λ ≠ 0`, `a > 0`,
`‖g(a/λ)‖ a^{−s−1} ≤ sin(δ/2)⁻¹ ‖λ‖⁻¹ · a^{(2−s)−1} / (a + ‖λ‖)`. -/
theorem norm_voroKernel_div_mul_rpow_le {δ : ℝ} (hδ : 0 < δ) {l : ℂ} (hl0 : l ≠ 0)
    (hl : |arg l| ≤ π - δ) (s : ℝ) {a : ℝ} (ha : 0 < a) :
    ‖voroKernel (a / l)‖ * a ^ (-s - 1) ≤
      (Real.sin (δ / 2))⁻¹ / ‖l‖ * (a ^ ((2 - s) - 1) / (a + ‖l‖)) := by
  have hL : 0 < ‖l‖ := norm_pos_iff.2 hl0
  have hp : 0 < a ^ (-s - 1) := Real.rpow_pos_of_pos ha _
  have hpow : a ^ ((2 - s) - 1) = a ^ 2 * a ^ (-s - 1) := by
    rw [show (2 - s) - 1 = (-s - 1) + 2 by ring, Real.rpow_add ha,
      show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm]
  calc ‖voroKernel (a / l)‖ * a ^ (-s - 1)
      ≤ (Real.sin (δ / 2))⁻¹ * (a ^ 2 / (‖l‖ * (‖l‖ + a))) * a ^ (-s - 1) := by
        gcongr; exact norm_voroKernel_div_le hδ hl0 hl ha.le
    _ = _ := by rw [hpow]; field_simp; ring

/-- Integrability of the majorant `‖g(a/λ)‖ a^{−s−1}` on `(0, ∞)`, `1 < s < 2`, in a closed
sector. -/
theorem integrableOn_norm_voroKernel_div_mul_rpow {δ : ℝ} (hδ : 0 < δ) {l : ℂ} (hl0 : l ≠ 0)
    (hl : |arg l| ≤ π - δ) {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    IntegrableOn (fun a : ℝ ↦ ‖voroKernel (a / l)‖ * a ^ (-s - 1)) (Ioi 0) := by
  have hL : 0 < ‖l‖ := norm_pos_iff.2 hl0
  refine ((TauCeti.integrableOn_rpow_div_add (2 - s) ‖l‖ (by linarith) (by linarith)
    hL).const_mul ((Real.sin (δ / 2))⁻¹ / ‖l‖)).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha ↦ ?_))
  · exact (by unfold voroKernel; fun_prop :
      Measurable fun a : ℝ ↦ ‖voroKernel (a / l)‖ * a ^ (-s - 1)).aestronglyMeasurable
  · have ha : (0 : ℝ) < a := ha
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact norm_voroKernel_div_mul_rpow_le hδ hl0 hl s ha

/-- The norm of the complex Mellin integrand: `‖g · a^{−s−1}‖ = ‖g‖ a^{−s−1}` for `a > 0`. -/
theorem norm_voroKernel_div_mul_cpow {l : ℂ} (s : ℝ) {a : ℝ} (ha : 0 < a) :
    ‖voroKernel (a / l) * (a : ℂ) ^ (-(s : ℂ) - 1)‖ = ‖voroKernel (a / l)‖ * a ^ (-s - 1) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha]
  simp

/-- Integrability of the Mellin integrand `g(a/λ) a^{−s−1}` on `(0, ∞)` for `1 < s < 2` and
`λ` in the slit plane. -/
theorem integrableOn_voroKernel_div_mul_cpow {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) {l : ℂ}
    (hl : l ∈ slitPlane) :
    IntegrableOn (fun a : ℝ ↦ voroKernel (a / l) * (a : ℂ) ^ (-(s : ℂ) - 1)) (Ioi 0) := by
  have hl0 : l ≠ 0 := Complex.slitPlane_ne_zero hl
  have hδ : 0 < π - |arg l| := sub_pos.2 (abs_arg_lt_pi_of_mem_slitPlane hl)
  refine (integrableOn_norm_voroKernel_div_mul_rpow hδ hl0 (by linarith) hs1 hs2).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha ↦ ?_))
  · exact (by unfold voroKernel; fun_prop : Measurable fun a : ℝ ↦
      voroKernel (a / l) * (a : ℂ) ^ (-(s : ℂ) - 1)).aestronglyMeasurable
  · exact (norm_voroKernel_div_mul_cpow s ha).le

/-- **The Mellin transform of the Voros kernel along a ray**: for real `1 < s < 2` and `λ` in
the slit plane,
`∫₀^∞ (Log (1 + a/λ) − a/λ) a^{−s−1} da = λ^{−s} · π / (s sin πs)`.

Integration by parts (`u = g(a/λ)`, `u′ = −a / (λ(λ + a))`, `v = a^{−s} / (−s)`; the boundary
terms vanish since `|g(a/λ)| ≲ min (a, a²)`) gives `−(sλ)⁻¹ ∫₀^∞ a^{1−s} / (a + λ) da`, which is
Tau Ceti's `Complex.integral_cpow_neg_mul_inv_add` at `α = s − 1`, `z = λ`; then
`sin (π(s − 1)) = −sin πs` and `λ^{1−s} λ^{−1} = λ^{−s}`. Summed over the zeros this is the
Mellin multiplier `π / (s sin πs)` of the dictionary between the expansion of `log Δ_ζ` and
`ζ_D`.

v3: beyond (cf. eq:det-zetanorm, l. 5022; l. 4988–4994) -/
theorem integral_voroKernel_div_mul_cpow {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) {l : ℂ}
    (hl : l ∈ slitPlane) :
    ∫ a in Ioi (0 : ℝ), voroKernel (a / l) * (a : ℂ) ^ (-(s : ℂ) - 1) =
      l ^ (-(s : ℂ)) * ((π / (s * Real.sin (π * s)) : ℝ) : ℂ) := by
  have hs0 : 0 < s := by linarith
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hl0 : l ≠ 0 := Complex.slitPlane_ne_zero hl
  have hL : 0 < ‖l‖ := norm_pos_iff.2 hl0
  have hδ : 0 < π - |arg l| := sub_pos.2 (abs_arg_lt_pi_of_mem_slitPlane hl)
  have hsec : |arg l| ≤ π - (π - |arg l|) := by linarith
  set α : ℝ := s - 1 with hα_def
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun a : ℝ ↦ voroKernel (a / l))
      (-(x / (l * (l + x)))) x := fun x hx ↦ hasDerivAt_voroKernel_div hl (le_of_lt hx)
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun a : ℝ ↦ (a : ℂ) ^ (-(s : ℂ)) / (-(s : ℂ)))
      ((x : ℂ) ^ (-(s : ℂ) - 1)) x := by
    intro x hx
    have h := (hasDerivAt_ofReal_cpow_const (x := x) (ne_of_gt hx) (r := -(s : ℂ))
      (neg_ne_zero.2 hsC)).div_const (-(s : ℂ))
    convert h using 1
    field_simp
  -- the kernel `u′ v`
  have hu'v : ∀ x ∈ Ioi (0 : ℝ), -((x : ℂ) / (l * (l + x))) * ((x : ℂ) ^ (-(s : ℂ)) / (-(s : ℂ)))
      = (s * l)⁻¹ * ((x : ℂ) ^ (-(α : ℂ)) * ((x : ℂ) + l)⁻¹) := by
    intro x hx
    have hx : (0 : ℝ) < x := hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hxl : (x : ℂ) + l ≠ 0 := ofReal_add_ne_zero hl hx.le
    have hlx : l + (x : ℂ) ≠ 0 := by rwa [add_comm]
    have hpow : (x : ℂ) ^ (-(α : ℂ)) = (x : ℂ) ^ (-(s : ℂ)) * x := by
      rw [show -(α : ℂ) = -(s : ℂ) + 1 by rw [hα_def]; push_cast; ring,
        Complex.cpow_add _ _ hx0, Complex.cpow_one]
    rw [hpow, add_comm (x : ℂ) l]
    field_simp
  have hker := Complex.integrableOn_cpow_neg_mul_inv_add hα0 hα1 hl
  have hu'vI : IntegrableOn (fun x : ℝ ↦
      -((x : ℂ) / (l * (l + x))) * ((x : ℂ) ^ (-(s : ℂ)) / (-(s : ℂ)))) (Ioi 0) :=
    IntegrableOn.congr_fun (hker.const_mul (s * l)⁻¹) (fun x hx ↦ (hu'v x hx).symm)
      measurableSet_Ioi
  have huv'I := integrableOn_voroKernel_div_mul_cpow hs1 hs2 hl
  -- boundary terms
  have hbd : ∀ x : ℝ, 0 < x →
      ‖voroKernel (x / l) * ((x : ℂ) ^ (-(s : ℂ)) / (-(s : ℂ)))‖ ≤
        (Real.sin ((π - |arg l|) / 2))⁻¹ * (x ^ 2 / (‖l‖ * (‖l‖ + x))) * (x ^ (-s) / s) := by
    intro x hx
    rw [norm_mul, norm_div, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.norm_of_nonneg hs0.le]
    simp only [Complex.neg_re, Complex.ofReal_re]
    gcongr
    exact norm_voroKernel_div_le hδ hl0 hsec hx.le
  have hsin : 0 < Real.sin ((π - |arg l|) / 2) := TauCeti.sin_half_pos_of_abs_arg_le hδ hsec
  have h_zero : Tendsto ((fun a : ℝ ↦ voroKernel (a / l)) *
      fun a : ℝ ↦ (a : ℂ) ^ (-(s : ℂ)) / (-(s : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    have hc0 : Tendsto (fun y : ℝ ↦
        (Real.sin ((π - |arg l|) / 2))⁻¹ / (‖l‖ ^ 2 * s) * y ^ (2 - s)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (2 - s) (Or.inr (by linarith))).const_mul
        ((Real.sin ((π - |arg l|) / 2))⁻¹ / (‖l‖ ^ 2 * s))
      rw [ContinuousAt, Real.zero_rpow (by linarith), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hc0
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : (0 : ℝ) < y := hy
    refine (hbd y hy).trans ?_
    have e : (Real.sin ((π - |arg l|) / 2))⁻¹ * (y ^ 2 / (‖l‖ * (‖l‖ + y))) * (y ^ (-s) / s) =
        (Real.sin ((π - |arg l|) / 2))⁻¹ * y ^ (2 - s) / (‖l‖ * (‖l‖ + y) * s) := by
      rw [show 2 - s = -s + 2 by ring, Real.rpow_add hy,
        show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    rw [e, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ (Real.sin ((π - |arg l|) / 2))⁻¹ * y ^ (2 - s) := by positivity
    have h1 : ‖l‖ ^ 2 * s ≤ ‖l‖ * (‖l‖ + y) * s := by gcongr; nlinarith
    exact mul_le_mul_of_nonneg_left h1 h0
  have h_infty : Tendsto ((fun a : ℝ ↦ voroKernel (a / l)) *
      fun a : ℝ ↦ (a : ℂ) ^ (-(s : ℂ)) / (-(s : ℂ))) atTop (𝓝 0) := by
    have hc0 : Tendsto (fun y : ℝ ↦
        (Real.sin ((π - |arg l|) / 2))⁻¹ / (‖l‖ * s) * y ^ (-(s - 1))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (y := s - 1) (by linarith)).const_mul
        ((Real.sin ((π - |arg l|) / 2))⁻¹ / (‖l‖ * s))
    refine squeeze_zero_norm' ?_ hc0
    filter_upwards [eventually_gt_atTop 0] with y hy
    refine (hbd y hy).trans ?_
    have hy1 : y ^ (-(s - 1)) = y ^ (-s) * y := by
      rw [show -(s - 1) = -s + 1 by ring, Real.rpow_add_one hy.ne']
    rw [hy1, div_mul_eq_mul_div, mul_div_assoc]
    have hp : 0 < y ^ (-s) := Real.rpow_pos_of_pos hy _
    rw [mul_assoc, mul_le_mul_iff_right₀ (inv_pos.2 hsin)]
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ y ^ (-s) * y * ‖l‖ * ‖l‖ * s := by positivity
    nlinarith
  -- integrate by parts and evaluate
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv'I hu'vI h_zero h_infty
  rw [key, setIntegral_congr_fun measurableSet_Ioi hu'v, integral_const_mul,
    Complex.integral_cpow_neg_mul_inv_add hα0 hα1 hl]
  have hlpow : l ^ (-(α : ℂ)) = l ^ (-(s : ℂ)) * l := by
    rw [show -(α : ℂ) = -(s : ℂ) + 1 by rw [hα_def]; push_cast; ring,
      Complex.cpow_add _ _ hl0, Complex.cpow_one]
  have hsinα : Real.sin (π * α) = -Real.sin (π * s) := by
    rw [hα_def, show π * (s - 1) = π * s - π by ring, Real.sin_sub_pi]
  have hsins : Real.sin (π * s) ≠ 0 := by
    have : Real.sin (π * s) < 0 := by
      rw [show π * s = (π * s - π) + π by ring, Real.sin_add_pi, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    exact this.ne
  rw [hlpow, hsinα]
  have hsC' : ((Real.sin (π * s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsins
  push_cast
  field_simp
  ring

/-- **The summation bound**: for `1 < s < 2` and `|arg λ| ≤ π − δ`, `δ > 0`,
`∫₀^∞ ‖g(a/λ)‖ a^{−s−1} da ≤ sin(δ/2)⁻¹ · π / sin(π(2 − s)) · ‖λ‖^{−s}`.
The constant depends only on `δ` and `s`, so for a zero family in the sector with
`∑ ‖λ_i‖^{−s} < ∞` the Mellin integrals of the terms `g(a/λ_i)` are absolutely summable. -/
theorem integral_norm_voroKernel_div_mul_rpow_le {δ : ℝ} (hδ : 0 < δ) {l : ℂ}
    (hl : |arg l| ≤ π - δ) {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    ∫ a in Ioi (0 : ℝ), ‖voroKernel (a / l)‖ * a ^ (-s - 1) ≤
      (Real.sin (δ / 2))⁻¹ * (π / Real.sin (π * (2 - s))) * ‖l‖ ^ (-s) := by
  rcases eq_or_ne l 0 with rfl | hl0
  · simp [Real.zero_rpow (by linarith : -s ≠ 0)]
  have hL : 0 < ‖l‖ := norm_pos_iff.2 hl0
  have hg := (TauCeti.integrableOn_rpow_div_add (2 - s) ‖l‖ (by linarith) (by linarith)
    hL).const_mul ((Real.sin (δ / 2))⁻¹ / ‖l‖)
  refine (setIntegral_mono_on (integrableOn_norm_voroKernel_div_mul_rpow hδ hl0 hl hs1 hs2) hg
    measurableSet_Ioi fun a ha ↦ norm_voroKernel_div_mul_rpow_le hδ hl0 hl s ha).trans_eq ?_
  rw [integral_const_mul, TauCeti.integral_rpow_div_add (2 - s) ‖l‖ (by linarith) (by linarith)
    hL]
  have : ‖l‖ ^ (-s) = ‖l‖ ^ ((2 - s) - 1) / ‖l‖ := by
    rw [← Real.rpow_sub_one hL.ne']; ring_nf
  rw [this]
  ring

/-! ### Consistency check -/

/-- **Consistency check** at `λ = 1`, `s = 3/2`:
`∫₀^∞ (log (1 + a) − a) a^{−5/2} da = −2π/3` (negative, as `log (1 + a) < a`). -/
theorem integral_voroKernel_mul_cpow_three_halves :
    ∫ a in Ioi (0 : ℝ), voroKernel a * (a : ℂ) ^ (-(3 / 2 : ℂ) - 1) = ((-(2 * π / 3)) : ℝ) := by
  have h := integral_voroKernel_div_mul_cpow (s := 3 / 2) (by norm_num) (by norm_num)
    (l := 1) (by simp [Complex.mem_slitPlane_iff])
  simp only [div_one, Complex.one_cpow, one_mul] at h
  have hsin : Real.sin (π * (3 / 2)) = -1 := by
    rw [show π * (3 / 2) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [hsin] at h
  push_cast at h ⊢
  rw [h]
  ring

end K3Atoms.VorosKernel
