module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Beta.Complex
public import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin
public import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor
public import TauCeti.Analysis.Complex.SlitPlane

/-!
# The Mellin integral behind Levin's single-ray indicator

A first proved piece of Levin's single-ray theorem `K3Atoms.DetTwoRay.single_ray`
(Levin, *Distribution of zeros of entire functions*, Ch. II §1) of Lemma `lem:det-tworay`
(v3: lem:det-tworay, l. 5470). For zeros of exact density `n(t) = c t^ρ` on the ray `arg a = ψ`,
`1 < ρ < 2`, the genus-one canonical product formally satisfies
`log |P(r e^{iθ})| = ∫₀^∞ log |E₁(r e^{iθ} / (t e^{iψ}))| dn(t)
  = c ρ r^ρ ∫₀^∞ log |E₁(x e^{i(θ−ψ)})| x^{−ρ−1} dx` (`t = r / x`). This file evaluates the last
integral, the classical computation behind Levin's formula:

* `integral_log_norm_weierstrassFactor_one_mul_rpow`: for `1 < ρ < 2` and `0 < φ < 2π`,
  `∫₀^∞ log ‖E₁(x e^{iφ})‖ x^{−ρ−1} dx = π / (ρ sin πρ) · cos ρ(φ − π)`.

So `c ρ` times the integral is exactly `h_ψ(θ) = (πc / sin πρ) cos ρ(θ − ψ − π)` for
`ψ < θ < ψ + 2π` (`K3Atoms.DetTwoRay.rayIndicator_eq_mul_integral`). The single-ray theorem off
the zero ray (Abel summation for a counting function `c t^ρ (1 + o(1))`, the error term,
uniformity) is proved in `K3Atoms.LevinAbel` and `K3Atoms.LevinSingleRay`, which use the
derivative form `K3Atoms.LevinSingleRay.integral_dLogNorm_mul_rpow` of this integral; completely
regular growth on and near the zero ray is `K3Atoms.LevinIndicator` and `K3Atoms.LevinNear`.

Uses Tau Ceti's genus-one factor `Complex.weierstrassFactor 1`, its complex Stieltjes integral
`Complex.integral_cpow_neg_mul_inv_add` and integrability `TauCeti.integrableOn_rpow_div_add`,
and the slit-plane bound `TauCeti.exists_pos_mul_one_add_le_norm_ofReal_add`. A Tau Ceti module.
-/

@[expose] public section

namespace K3Atoms.LevinIntegrals

open Real Set MeasureTheory Filter Topology
open Complex (I exp slitPlane weierstrassFactor)

variable {φ : ℝ}

/-- For `0 < φ < 2π` and `x ≥ 0`, `1 − x e^{iφ}` lies in the slit plane. -/
theorem one_sub_mul_mem_slitPlane (hφ : φ ∈ Ioo 0 (2 * π)) {x : ℝ} (hx : 0 ≤ x) :
    1 - (x : ℂ) * exp (φ * I) ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hre : (1 - (x : ℂ) * exp (φ * I)).re = 1 - x * Real.cos φ := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (1 - (x : ℂ) * exp (φ * I)).im = -(x * Real.sin φ) := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hc1 : Real.cos φ ≠ 1 := by
    rw [Ne, Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hφ.1, Real.pi_pos]) hφ.2]
    exact hφ.1.ne'
  by_cases hs : Real.sin φ = 0
  · left
    have hc : Real.cos φ = -1 := by
      have := Real.sin_sq_add_cos_sq φ
      rw [hs] at this
      have : (Real.cos φ - 1) * (Real.cos φ + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith) hc1
      · linarith
    rw [hc]; linarith
  · rcases hx.eq_or_lt with rfl | hx
    · left; simp
    · right; exact neg_ne_zero.2 (mul_ne_zero hx.ne' hs)

/-- For `0 < φ < 2π`, `−e^{−iφ} = e^{i(π − φ)}` lies in the slit plane. -/
theorem neg_inv_exp_mem_slitPlane (hφ : φ ∈ Ioo 0 (2 * π)) :
    -(exp (φ * I))⁻¹ ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hw : -(exp (φ * I))⁻¹ = exp (((π - φ : ℝ)) * I) := by
    rw [← Complex.exp_neg, show ((π - φ : ℝ) : ℂ) * I = π * I + -(φ * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hw, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  by_cases hs : Real.sin (π - φ) = 0
  · left
    rw [Real.sin_pi_sub] at hs
    have hc1 : Real.cos φ ≠ 1 := by
      rw [Ne, Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hφ.1, Real.pi_pos]) hφ.2]
      exact hφ.1.ne'
    have hc : Real.cos φ = -1 := by
      have := Real.sin_sq_add_cos_sq φ
      rw [hs] at this
      have : (Real.cos φ - 1) * (Real.cos φ + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith) hc1
      · linarith
    rw [Real.cos_pi_sub, hc]; norm_num
  · right; exact hs


/-- `log ‖E₁(x w)‖ = Re (log (1 − x w) + x w)` when `1 − x w ≠ 0`. -/
theorem log_norm_weierstrassFactor_one_eq_re {q : ℂ} (hq : q ≠ 1) :
    Real.log ‖weierstrassFactor 1 q‖ = (Complex.log (1 - q) + q).re := by
  rw [Complex.log_norm_weierstrassFactor 1 hq, Complex.add_re, Complex.log_re]
  simp

/-- Quadratic bound near `0`: `|log ‖E₁(q)‖| ≤ ‖q‖²` for `‖q‖ ≤ 1/2`. -/
theorem abs_log_norm_weierstrassFactor_one_le_sq {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) :
    |Real.log ‖weierstrassFactor 1 q‖| ≤ ‖q‖ ^ 2 := by
  have hq1 : q ≠ 1 := by rintro rfl; norm_num at hq
  rw [log_norm_weierstrassFactor_one_eq_re hq1]
  have h := Complex.norm_log_one_add_sub_self_le (z := -q) (by rw [norm_neg]; linarith)
  rw [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
  refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
  have : (1 - ‖q‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have h0 : 0 ≤ ‖q‖ ^ 2 := by positivity
  nlinarith

/-- **The angular Mellin integral of the genus-one factor**: for `1 < ρ < 2` and `0 < φ < 2π`,
`∫₀^∞ log ‖E₁(x e^{iφ})‖ x^{−ρ−1} dx = π / (ρ sin πρ) · cos ρ(φ − π)`.

Integration by parts (`u = log ‖E₁(x e^{iφ})‖`, `v = x^{−ρ} / (−ρ)`, with `|u| ≤ C x² / (1 + x)`)
reduces it to `Re (w² ∫₀^∞ x^{1−ρ} / (1 − x w) dx)`, `w = e^{iφ}`, which is Tau Ceti's complex
Stieltjes integral `∫₀^∞ t^{−α} / (t + z) dt = π / sin (πα) · z^{−α}` at `α = ρ − 1`,
`z = −w⁻¹ = e^{i(π − φ)}` (`Complex.integral_cpow_neg_mul_inv_add`).

v3: beyond (cf. lem:det-tworay, l. 5470; l. 5493–5501) -/
theorem integral_log_norm_weierstrassFactor_one_mul_rpow {ρ : ℝ} (hρ1 : 1 < ρ) (hρ2 : ρ < 2)
    (hφ : φ ∈ Ioo 0 (2 * π)) :
    ∫ x in Ioi (0 : ℝ), Real.log ‖weierstrassFactor 1 (x * exp (φ * I))‖ * x ^ (-ρ - 1) =
      π / (ρ * Real.sin (π * ρ)) * Real.cos (ρ * (φ - π)) := by
  have hρ0 : 0 < ρ := by linarith
  set w : ℂ := exp (φ * I) with hw_def
  set z : ℂ := -w⁻¹ with hz_def
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hwn : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hz : z ∈ slitPlane := neg_inv_exp_mem_slitPlane hφ
  set α : ℝ := ρ - 1 with hα_def
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith
  have hfac : ∀ x : ℝ, 1 - (x : ℂ) * w = -w * ((x : ℂ) + z) := by
    intro x; rw [hz_def]; field_simp; ring
  have hslit : ∀ x : ℝ, 0 ≤ x → 1 - (x : ℂ) * w ∈ slitPlane :=
    fun x hx ↦ one_sub_mul_mem_slitPlane hφ hx
  have hne : ∀ x : ℝ, 0 ≤ x → (x : ℂ) * w ≠ 1 := fun x hx h ↦ by
    have := Complex.slitPlane_ne_zero (hslit x hx); rw [h, sub_self] at this; exact this rfl
  -- u and its derivative
  set L : ℝ → ℂ := fun x ↦ Complex.log (1 - (x : ℂ) * w) + (x : ℂ) * w
  have hL : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt L (-w / (1 - (x : ℂ) * w) + w) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - (t : ℂ) * w) (-w) x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const w).const_sub 1
    have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) w x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const w
    exact (h1.clog_real (hslit x (le_of_lt hx))).add h2
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y : ℝ ↦ Real.log ‖weierstrassFactor 1 (y * w)‖)
      ((-w / (1 - (x : ℂ) * w) + w).re) x := by
    intro x hx
    have hx : (0 : ℝ) < x := hx
    have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hL x hx))
    simp only [Complex.reCLM_apply, Function.comp_def] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    exact log_norm_weierstrassFactor_one_eq_re (hne y hy.le)
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y ↦ y ^ (-ρ) / (-ρ)) (x ^ (-ρ - 1)) x := by
    intro x hx
    have hx : (0 : ℝ) < x := hx
    have := (Real.hasDerivAt_rpow_const (p := -ρ) (Or.inl hx.ne')).div_const (-ρ)
    convert this using 1
    field_simp
  -- the complex kernel
  set F : ℝ → ℂ := fun x ↦ w ^ 2 * ((x ^ (1 - ρ) : ℝ) : ℂ) / (1 - (x : ℂ) * w)
  have hFk : ∀ x ∈ Ioi (0 : ℝ),
      F x = -w * ((x : ℂ) ^ (-(α : ℂ)) * ((x : ℂ) + z)⁻¹) := by
    intro x hx
    have hx : (0 : ℝ) < x := hx
    have hxz : (x : ℂ) + z ≠ 0 := by
      intro h; have := hfac x; rw [h, mul_zero] at this
      exact hne x hx.le (sub_eq_zero.1 this).symm
    simp only [F]
    rw [Complex.ofReal_cpow hx.le, hfac,
      show (((1 - ρ : ℝ)) : ℂ) = -(α : ℂ) by rw [hα_def]; push_cast; ring]
    field_simp
  have hker := Complex.integrableOn_cpow_neg_mul_inv_add hα0 hα1 hz
  have hFint : IntegrableOn F (Ioi 0) :=
    IntegrableOn.congr_fun (hker.const_mul (-w)) (fun x hx ↦ (hFk x hx).symm) measurableSet_Ioi
  have hFI : ∫ x in Ioi (0 : ℝ), F x =
      -w * (((π / Real.sin (π * α) : ℝ) : ℂ) * z ^ (-(α : ℂ))) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hFk, integral_const_mul,
      Complex.integral_cpow_neg_mul_inv_add hα0 hα1 hz]
  have hu'v : ∀ x ∈ Ioi (0 : ℝ),
      (-w / (1 - (x : ℂ) * w) + w).re * (x ^ (-ρ) / (-ρ)) = (F x).re / ρ := by
    intro x hx
    have hx : (0 : ℝ) < x := hx
    have h1 : 1 - (x : ℂ) * w ≠ 0 := sub_ne_zero.2 (hne x hx.le).symm
    have h1' : 1 - w * (x : ℂ) ≠ 0 := by rwa [mul_comm]
    have he : -w / (1 - (x : ℂ) * w) + w = -((x : ℂ) * (w ^ 2 / (1 - (x : ℂ) * w))) := by
      field_simp; ring
    have hF : F x = ((x ^ (1 - ρ) : ℝ) : ℂ) * (w ^ 2 / (1 - (x : ℂ) * w)) := by
      simp only [F]; ring
    rw [he, hF, Complex.neg_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      show 1 - ρ = -ρ + 1 by ring, Real.rpow_add_one hx.ne']
    field_simp
  -- the bound `|u x| ≤ C x² / (1 + x)`
  obtain ⟨c, hc, hcz⟩ := TauCeti.exists_pos_mul_one_add_le_norm_ofReal_add hz
  set C : ℝ := 3 / 2 + (6 + 6 * |Real.log c|)
  have hC : 0 ≤ C := by positivity
  have hubound : ∀ x : ℝ, 0 < x →
      |Real.log ‖weierstrassFactor 1 (x * w)‖| ≤ C * (x ^ 2 / (1 + x)) := by
    intro x hx
    have h1x : (0 : ℝ) < 1 + x := by linarith
    have hxw : ‖(x : ℂ) * w‖ = x := by rw [norm_mul, hwn, mul_one, Complex.norm_of_nonneg hx.le]
    have hq : 0 ≤ x ^ 2 / (1 + x) := by positivity
    rcases le_or_gt x (1 / 2) with hx2 | hx2
    · have h := abs_log_norm_weierstrassFactor_one_le_sq (q := (x : ℂ) * w) (by rw [hxw]; exact hx2)
      rw [hxw] at h
      have : x ^ 2 ≤ 3 / 2 * (x ^ 2 / (1 + x)) := by
        rw [mul_div_assoc', le_div_iff₀ h1x]; nlinarith
      calc _ ≤ x ^ 2 := h
        _ ≤ 3 / 2 * (x ^ 2 / (1 + x)) := this
        _ ≤ C * (x ^ 2 / (1 + x)) := by gcongr; simp only [C]; linarith [abs_nonneg (Real.log c)]
    · rw [Complex.log_norm_weierstrassFactor 1 (hne x hx.le)]
      simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
        div_one]
      have hn1 : ‖1 - (x : ℂ) * w‖ ≤ 1 + x := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_one, hxw]
      have hn2 : c * (1 + x) ≤ ‖1 - (x : ℂ) * w‖ := by
        rw [hfac, norm_mul, norm_neg, hwn, one_mul]; exact hcz x hx.le
      have hnpos : 0 < ‖1 - (x : ℂ) * w‖ := lt_of_lt_of_le (by positivity) hn2
      have hl1 : Real.log ‖1 - (x : ℂ) * w‖ ≤ x := by
        have := Real.log_le_log hnpos hn1
        linarith [Real.log_le_sub_one_of_pos h1x]
      have hl2 : -|Real.log c| ≤ Real.log ‖1 - (x : ℂ) * w‖ := by
        have := Real.log_le_log (by positivity) hn2
        rw [Real.log_mul hc.ne' h1x.ne'] at this
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + x)
        linarith [neg_abs_le (Real.log c)]
      have hre : |((x : ℂ) * w).re| ≤ x := (Complex.abs_re_le_norm _).trans hxw.le
      have h3 : x ≤ 3 * (x ^ 2 / (1 + x)) := by
        rw [mul_div_assoc', le_div_iff₀ h1x]; nlinarith
      have habs : |Real.log ‖1 - (x : ℂ) * w‖ + ((x : ℂ) * w).re| ≤ (2 + 2 * |Real.log c|) * x := by
        rw [abs_le] at hre ⊢
        constructor <;> nlinarith [abs_nonneg (Real.log c)]
      calc _ ≤ (2 + 2 * |Real.log c|) * x := habs
        _ ≤ (2 + 2 * |Real.log c|) * (3 * (x ^ 2 / (1 + x))) := by gcongr
        _ = (6 + 6 * |Real.log c|) * (x ^ 2 / (1 + x)) := by ring
        _ ≤ C * (x ^ 2 / (1 + x)) := by gcongr; simp only [C]; linarith
  -- integrability
  have hg := (TauCeti.integrableOn_rpow_div_add (2 - ρ) 1 (by linarith) (by linarith)
    one_pos).const_mul C
  have huv' : IntegrableOn
      (fun x : ℝ ↦ Real.log ‖weierstrassFactor 1 (x * w)‖ * x ^ (-ρ - 1)) (Ioi 0) := by
    refine hg.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall ?_))
    · refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) measurableSet_Ioi
      have hy : (0 : ℝ) < y := hy
      exact ((hu y hy).continuousAt.mul
        (Real.continuousAt_rpow_const _ _ (Or.inl hy.ne'))).continuousWithinAt
    · intro x hx
      have hx : (0 : ℝ) < x := hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _)]
      calc _ ≤ C * (x ^ 2 / (1 + x)) * x ^ (-ρ - 1) := by
            gcongr; exact hubound x hx
        _ = C * (x ^ (2 - ρ - 1) / (x + 1)) := by
            rw [show 2 - ρ - 1 = (-ρ - 1) + 2 by ring, Real.rpow_add hx,
              show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
  have hu'vI : IntegrableOn
      (fun x : ℝ ↦ (-w / (1 - (x : ℂ) * w) + w).re * (x ^ (-ρ) / (-ρ))) (Ioi 0) :=
    IntegrableOn.congr_fun ((hFint.re).div_const ρ) (fun x hx ↦ (hu'v x hx).symm)
      measurableSet_Ioi
  -- boundary terms
  have huvb : ∀ x : ℝ, 0 < x →
      ‖Real.log ‖weierstrassFactor 1 (x * w)‖ * (x ^ (-ρ) / (-ρ))‖ ≤
        C / ρ * (x ^ 2 / (1 + x) * x ^ (-ρ)) := by
    intro x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hρ0,
      abs_of_pos (Real.rpow_pos_of_pos hx _)]
    have := hubound x hx
    have hp := Real.rpow_pos_of_pos hx (-ρ)
    calc _ = |Real.log ‖weierstrassFactor 1 (x * w)‖| * x ^ (-ρ) / ρ := by ring
      _ ≤ C * (x ^ 2 / (1 + x)) * x ^ (-ρ) / ρ := by gcongr
      _ = _ := by ring
  have h_zero : Tendsto ((fun y : ℝ ↦ Real.log ‖weierstrassFactor 1 (y * w)‖) *
      fun y ↦ y ^ (-ρ) / (-ρ)) (𝓝[>] 0) (𝓝 0) := by
    have hc0 : Tendsto (fun y : ℝ ↦ C / ρ * y ^ (2 - ρ)) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (2 - ρ) (Or.inr (by linarith))).const_mul (C / ρ))
      rw [ContinuousAt, Real.zero_rpow (by linarith), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hc0
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : (0 : ℝ) < y := hy
    refine (huvb y hy).trans ?_
    gcongr
    rw [show 2 - ρ = -ρ + 2 by ring, Real.rpow_add hy,
      show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm]
    gcongr
    exact div_le_self (by positivity) (by linarith)
  have h_infty : Tendsto ((fun y : ℝ ↦ Real.log ‖weierstrassFactor 1 (y * w)‖) *
      fun y ↦ y ^ (-ρ) / (-ρ)) atTop (𝓝 0) := by
    have hc0 : Tendsto (fun y : ℝ ↦ C / ρ * y ^ (-(ρ - 1))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (y := ρ - 1) (by linarith)).const_mul (C / ρ)
    refine squeeze_zero_norm' ?_ hc0
    filter_upwards [eventually_gt_atTop 0] with y hy
    refine (huvb y hy).trans ?_
    have h1y : (0 : ℝ) < 1 + y := by linarith
    gcongr
    rw [show -(ρ - 1) = -ρ + 1 by ring, Real.rpow_add_one hy.ne', mul_comm (y ^ (-ρ))]
    gcongr
    rw [div_le_iff₀ h1y]; nlinarith
  -- integrate by parts and evaluate
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'vI h_zero h_infty
  rw [key, setIntegral_congr_fun measurableSet_Ioi hu'v, integral_div]
  have hre : ∫ x in Ioi (0 : ℝ), (F x).re = (∫ x in Ioi (0 : ℝ), F x).re := by
    have := integral_re hFint
    simpa using this
  rw [hre, hFI]
  have hzexp : z = exp (((π - φ : ℝ)) * I) := by
    rw [hz_def, hw_def, ← Complex.exp_neg,
      show ((π - φ : ℝ) : ℂ) * I = π * I + -(φ * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hzpow : z ^ (-(α : ℂ)) = exp (((-(α * (π - φ)) : ℝ)) * I) := by
    rw [hzexp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp; linarith [hφ.2]) (by simp; linarith [hφ.1])]
    congr 1; push_cast; ring
  have hprod : -w * (((π / Real.sin (π * α) : ℝ) : ℂ) * z ^ (-(α : ℂ))) =
      ((-(π / Real.sin (π * α)) : ℝ) : ℂ) * exp (((φ - α * (π - φ)) : ℝ) * I) := by
    rw [hzpow, hw_def, show ∀ a b c : ℂ, -a * (b * c) = -b * (a * c) by intros; ring,
      ← Complex.exp_add]
    push_cast; ring_nf
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    show φ - α * (π - φ) = ρ * (φ - π) + π by rw [hα_def]; ring, Real.cos_add_pi,
    show π * α = π * ρ - π by rw [hα_def]; ring, Real.sin_sub_pi]
  have : Real.sin (π * ρ) ≠ 0 := by
    have : Real.sin (π * ρ) < 0 := by
      rw [show π * ρ = (π * ρ - π) + π by ring, Real.sin_add_pi, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    exact this.ne
  field_simp
  ring

end K3Atoms.LevinIntegrals
