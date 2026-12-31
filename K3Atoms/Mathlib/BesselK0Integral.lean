/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Raugas
-/
module

public import Mathlib
public import K3Atoms.Mathlib.BesselK0

/-!
# The integral representation of the modified Bessel function `K₀`

For `0 < re z`, `K₀(z) = ∫ t in (0, ∞), exp (-z cosh t)` (DLMF 10.32.9 with `ν = 0`).
We study the integral on the right and its moments
`∫ t in (0, ∞), cosh t ^ n * exp (-z cosh t)`: integrability, differentiation under the integral
sign, the modified Bessel equation, positivity on the positive real axis and a decay bound.

**Provenance (Mathlib candidate).** This file is the Mathlib candidate
`Mathlib/Analysis/SpecialFunctions/BesselK0Integral.lean` (prepared 2026-12-25, not yet submitted),
with only the module-system header replaced; declarations keep their Mathlib names (namespaces
`Real` and `Complex`). Used by `K3Atoms.BesselK0Input`.

## Main definitions

* `Complex.besselK₀IntegralAux`: the moments `∫ t in (0, ∞), cosh t ^ n * exp (-z cosh t)`.

## Main results

* `Complex.besselK₀_eq_integral`: for `0 < re z`, the series definition `Complex.besselK₀`
  equals `∫ t in Ioi 0, exp (-z cosh t)` (DLMF 10.32.9).
* `Complex.besselK₀_ofReal_pos`: `K₀(x) > 0` for `x > 0`.
* `Complex.norm_besselK₀_le_exp`: `‖K₀(z)‖ ≤ e^{-re z} √(π / (2 re z))` for `0 < re z`.
* `Complex.besselK₀_ne_zero_of_re_pos`: `K₀` has no zeros in `0 < re z`.
* `Complex.isEquivalent_besselK₀_ofReal`, `Complex.tendsto_cpow_mul_cexp_mul_besselK₀`:
  `K₀(z) ~ √(π / (2z)) e^{-z}` on the positive axis and in closed sectors `|arg z| ≤ θ < π / 2`.

## Implementation notes

### Small-argument behaviour of the integral `∫₀^∞ exp (-x cosh t) dt`

The integral `∫ t in Ioi 0, exp (-x * cosh t)` is the standard integral representation of the
modified Bessel function `K₀ x` for `x > 0` (DLMF 10.32.9). We show that

`∫ t in Ioi 0, exp (-x * cosh t) = -log (x / 2) - γ + o(1)` as `x → 0⁺`,

which is the leading term of DLMF 10.31.2 (see also DLMF 10.30.3).

The proof compares the integral with `∫ t in Ioi 0, exp (-(x / 2) * exp t)`, which after the
substitution `v = (x / 2) * exp t` is the exponential integral `∫ v in Ioi (x / 2), exp (-v) / v`.

## References

* DLMF 10.25.3, 10.30.3, 10.31.2, 10.32.9, 10.40.2
* Watson, *Treatise*, §15.7
-/

@[expose] public section

noncomputable section

section SmallArgument

open MeasureTheory Set Filter
open scoped Topology

namespace Real

/-! ## Integrability -/

/-- The function `t ↦ exp (-y * f t)` is integrable on `(0, ∞)` if `y > 0` and `f t ≥ t`. -/
private lemma integrableOn_exp_neg_mul_of_le {y : ℝ} (hy : 0 < y) {f : ℝ → ℝ}
    (hf : Continuous f) (h : ∀ t, 0 < t → t ≤ f t) :
    IntegrableOn (fun t ↦ exp (-y * f t)) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 hy).mono'
    (by fun_prop : Continuous fun t ↦ exp (-y * f t)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_of_nonneg (exp_pos _).le, exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (h t ht) hy.le

lemma integrableOn_exp_neg_mul_exp {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t ↦ exp (-y * exp t)) (Ioi 0) :=
  integrableOn_exp_neg_mul_of_le hy continuous_exp fun t _ ↦ by linarith [add_one_le_exp t]

/-- The integrand of the integral representation of `K₀` is integrable. -/
theorem integrableOn_exp_neg_mul_cosh {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t ↦ exp (-x * cosh t)) (Ioi 0) :=
  integrableOn_exp_neg_mul_of_le hx continuous_cosh fun _ ht ↦
    ((self_le_sinh_iff.2 ht.le).trans_lt (sinh_lt_cosh _)).le

lemma integrableOn_log_mul_exp_neg : IntegrableOn (fun v ↦ log v * exp (-v)) (Ioi 0) := by
  have h₁ := GammaIntegral_convergent (s := 1 / 2) (by norm_num)
  have h₂ := GammaIntegral_convergent (s := 2) (by norm_num)
  refine ((h₁.const_mul 2).add h₂).mono'
    (by fun_prop : Measurable fun v ↦ log v * exp (-v)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  have hlog : |log v| ≤ 2 * v ^ (1 / 2 - 1 : ℝ) + v ^ (2 - 1 : ℝ) := by
    have hupper : log v ≤ v := log_le_self hv.le
    have hlower : -log v ≤ 2 * v ^ (1 / 2 - 1 : ℝ) := by
      have h := log_le_rpow_div (inv_nonneg.2 hv.le) (one_half_pos (α := ℝ))
      rw [log_inv, inv_rpow hv.le, ← rpow_neg hv.le] at h
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num]
      linarith
    have : 0 ≤ v ^ (1 / 2 - 1 : ℝ) := rpow_nonneg hv.le _
    rw [show (2 - 1 : ℝ) = 1 by norm_num, rpow_one, abs_le]
    constructor <;> linarith
  calc ‖log v * exp (-v)‖ = |log v| * exp (-v) := by
        rw [norm_mul, norm_eq_abs, norm_of_nonneg (exp_pos _).le]
    _ ≤ (2 * v ^ (1 / 2 - 1 : ℝ) + v ^ (2 - 1 : ℝ)) * exp (-v) := by gcongr
    _ = 2 * (exp (-v) * v ^ (1 / 2 - 1 : ℝ)) + exp (-v) * v ^ (2 - 1 : ℝ) := by ring

/-! ## The comparison integral `∫ t in Ioi 0, exp (-y * exp t)` -/

/-- Substituting `v = y * exp t` turns the comparison integral into an exponential integral. -/
lemma integral_exp_neg_mul_exp_eq_integral_exp_neg_div {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi 0, exp (-y * exp t) = ∫ v in Ioi y, exp (-v) / v := by
  have himage : (fun t ↦ y * exp t) '' Ioi 0 = Ioi y := by
    rw [← image_image (y * ·) exp, image_exp_Ioi, exp_zero, image_mul_left_Ioi hy, mul_one]
  have hsubst := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun t ↦ y * exp t) (f' := fun t ↦ y * exp t) measurableSet_Ioi
    (fun t _ ↦ ((hasDerivAt_exp t).const_mul y).hasDerivWithinAt)
    ((mul_right_injective₀ hy.ne').comp exp_injective).injOn (fun v ↦ exp (-v) / v)
  rw [himage] at hsubst
  rw [hsubst]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hpos : 0 < y * exp t := mul_pos hy (exp_pos t)
  rw [smul_eq_mul, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne', neg_mul]

/-- Integration by parts relating the comparison integral to `∫ v in Ioi y, log v * exp (-v)`. -/
lemma integral_exp_neg_mul_exp_add_log {y : ℝ} (hy : 0 < y) :
    (∫ t in Ioi 0, exp (-y * exp t)) + log y =
      (1 - exp (-y)) * log y + ∫ v in Ioi y, log v * exp (-v) := by
  have hdiv : IntegrableOn (fun v ↦ exp (-v) / v) (Ioi y) := by
    refine ((exp_neg_integrableOn_Ioi y one_pos).div_const y).mono'
      (by fun_prop : Measurable fun v : ℝ ↦ exp (-v) / v).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : y < v)
    rw [norm_of_nonneg (div_nonneg (exp_pos _).le (hy.trans hv).le), neg_one_mul]
    gcongr
  have hlog : IntegrableOn (fun v ↦ log v * exp (-v)) (Ioi y) :=
    integrableOn_log_mul_exp_neg.mono_set (Ioi_subset_Ioi hy.le)
  have hparts : ∫ v in Ioi y, log v * exp (-v) =
      0 - log y * -exp (-y) - ∫ v in Ioi y, v⁻¹ * -exp (-v) := by
    refine integral_Ioi_mul_deriv_eq_deriv_mul (u := log) (v := fun v ↦ -exp (-v))
      (u' := fun v ↦ v⁻¹) (v' := fun v ↦ exp (-v))
      (fun v hv ↦ hasDerivAt_log (hy.trans hv).ne')
      (fun v _ ↦ by simpa using (hasDerivAt_neg v).exp.fun_neg)
      hlog (hdiv.neg.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi) ?_ ?_
    · simp [div_eq_inv_mul]
    · -- the boundary term at `y`
      exact ((continuousAt_log hy.ne').mul
        (by fun_prop : Continuous fun v ↦ -exp (-v)).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
    · -- the boundary term at `∞`
      have hlim : Tendsto (fun v : ℝ ↦ v * exp (-v)) atTop (𝓝 0) := by
        simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop 1] with v hv
      rw [Pi.mul_apply, mul_neg, norm_neg, norm_mul, norm_of_nonneg (log_nonneg hv),
        norm_of_nonneg (exp_pos _).le]
      gcongr
      exact log_le_self (zero_le_one.trans hv)
  have hneg : ∫ v in Ioi y, v⁻¹ * -exp (-v) = -∫ v in Ioi y, exp (-v) / v := by
    rw [← integral_neg]
    simp_rw [mul_neg, div_eq_inv_mul]
  rw [integral_exp_neg_mul_exp_eq_integral_exp_neg_div hy, hparts, hneg]
  ring

/-- `∫ t in Ioi 0, exp (-y * exp t) = -log y - γ + o(1)` as `y → 0⁺`. -/
theorem tendsto_integral_exp_neg_mul_exp_add_log :
    Tendsto (fun y ↦ (∫ t in Ioi 0, exp (-y * exp t)) + log y) (𝓝[>] 0)
      (𝓝 (-eulerMascheroniConstant)) := by
  have hboundary : Tendsto (fun y ↦ (1 - exp (-y)) * log y) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun y ↦ ‖y * log y‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_mul_log.tendsto 0).norm.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [norm_mul, norm_mul]
    gcongr
    have h₁ : exp (-y) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hy.le)
    rw [norm_of_nonneg (sub_nonneg.2 h₁), norm_of_nonneg hy.le]
    linarith [one_sub_le_exp_neg y]
  have htail : Tendsto (fun y ↦ ∫ v in Ioi y, log v * exp (-v)) (𝓝[>] 0)
      (𝓝 (-eulerMascheroniConstant)) := by
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun v ↦ log v * exp (-v)) volume a b :=
      fun a b ↦ intervalIntegral.intervalIntegrable_log'.mul_continuousOn
        (by fun_prop : Continuous fun v ↦ exp (-v)).continuousOn
    have hprim : Tendsto (fun y ↦ ∫ v in (0 : ℝ)..y, log v * exp (-v)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((intervalIntegral.continuous_primitive hint 0).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hlim := hprim.const_sub (∫ v in Ioi 0, log v * exp (-v))
    rw [sub_zero, show ∫ v in Ioi 0, log v * exp (-v) = -eulerMascheroniConstant by
      rw [eulerMascheroniConstant_eq_neg_integral_log, neg_neg]] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [eulerMascheroniConstant_eq_neg_integral_log, neg_neg, sub_eq_iff_eq_add',
      intervalIntegral.integral_interval_add_Ioi integrableOn_log_mul_exp_neg
        (integrableOn_log_mul_exp_neg.mono_set (Ioi_subset_Ioi hy.le))]
  have hsum := hboundary.add htail
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (integral_exp_neg_mul_exp_add_log hy).symm

/-! ## The integral representation of `K₀` -/

/-- Replacing `cosh t` by `exp t / 2` changes the integral by `o(1)` as `x → 0⁺`. -/
lemma tendsto_integral_exp_neg_mul_cosh_sub :
    Tendsto (fun x ↦ ∫ t in Ioi 0, (exp (-x * cosh t) - exp (-(x / 2) * exp t)))
      (𝓝[>] 0) (𝓝 0) := by
  have hdct : Tendsto (fun x ↦ ∫ t in Ioi 0, (exp (-x * cosh t) - exp (-(x / 2) * exp t)))
      (𝓝[>] 0) (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ exp (-t)) ?_ ?_
      (by simpa only [IntegrableOn, neg_one_mul] using exp_neg_integrableOn_Ioi 0 one_pos) ?_
    · exact Eventually.of_forall fun x ↦ (by fun_prop : Continuous fun t ↦
        exp (-x * cosh t) - exp (-(x / 2) * exp t)).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with x ⟨hx₀, hx₁⟩
      refine Eventually.of_forall fun t ↦ ?_
      -- factor out `exp (-(x / 2) * exp t)`
      set a := exp (-(x / 2) * exp t) with ha
      set u := x / 2 * exp (-t) with hu
      have hfactor : exp (-x * cosh t) = a * exp (-u) := by
        rw [ha, hu, ← exp_add, cosh_eq]
        ring_nf
      have ha₁ : a ≤ 1 := by
        rw [ha, exp_le_one_iff, neg_mul, neg_nonpos]
        positivity
      have hu₁ : exp (-u) ≤ 1 := by
        rw [exp_le_one_iff, neg_nonpos]
        positivity
      calc ‖exp (-x * cosh t) - a‖ = a * (1 - exp (-u)) := by
            rw [hfactor, norm_sub_rev, ← mul_one_sub,
              norm_of_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.2 hu₁))]
        _ ≤ 1 * u :=
            mul_le_mul ha₁ (by linarith [one_sub_le_exp_neg u]) (sub_nonneg.2 hu₁) zero_le_one
        _ ≤ exp (-t) := by
            rw [one_mul, hu]
            exact mul_le_of_le_one_left (exp_pos _).le (by linarith)
    · refine Eventually.of_forall fun t ↦ ?_
      have hcont : Continuous fun x ↦ exp (-x * cosh t) - exp (-(x / 2) * exp t) := by
        fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using hdct

/-- **Small-argument behaviour of `K₀`** (DLMF 10.31.2, leading term): the integral
`∫₀^∞ exp (-x cosh t) dt` equals `-log (x / 2) - γ + o(1)` as `x → 0⁺`. -/
theorem tendsto_integral_exp_neg_mul_cosh_add_log :
    Tendsto
      (fun x : ℝ ↦ (∫ t in Ioi (0 : ℝ), exp (-x * cosh t)) + log (x / 2) +
        eulerMascheroniConstant)
      (𝓝[>] 0) (𝓝 0) := by
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact half_pos hx
  have hsum := ((tendsto_integral_exp_neg_mul_exp_add_log.comp hhalf).add_const
    eulerMascheroniConstant).add tendsto_integral_exp_neg_mul_cosh_sub
  rw [neg_add_cancel, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Function.comp_apply, integral_sub (integrableOn_exp_neg_mul_cosh hx)
    (integrableOn_exp_neg_mul_exp (half_pos hx))]
  ring

/-- The integral representation of `K₀ x` tends to `+∞` as `x → 0⁺`. -/
theorem tendsto_integral_exp_neg_mul_cosh_atTop :
    Tendsto (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), exp (-x * cosh t)) (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun x : ℝ ↦ -log (x / 2) - eulerMascheroniConstant) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_add_const_right _ _ (tendsto_neg_atBot_atTop.comp ?_)
    refine tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact half_pos hx
  refine (tendsto_integral_exp_neg_mul_cosh_add_log.add_atTop hlog).congr fun x ↦ ?_
  ring

end Real

end SmallArgument

section Basic

open Real Complex MeasureTheory Set Filter Topology

namespace Real

lemma one_add_sq_div_two_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ cosh t := by
  have h : |t / 2| ≤ |sinh (t / 2)| := by
    rw [abs_sinh]
    exact self_le_sinh_iff.2 (abs_nonneg _)
  have h_sq := sq_le_sq.2 h
  have h_cosh : cosh t = 1 + 2 * sinh (t / 2) ^ 2 := by
    conv_lhs => rw [show t = 2 * (t / 2) by ring, cosh_two_mul, cosh_sq]
    ring
  linarith

lemma self_le_cosh (t : ℝ) : t ≤ cosh t := by
  nlinarith [one_add_sq_div_two_le_cosh t, sq_nonneg (t - 1)]

/-- `cosh t ^ n * exp (-a cosh t)` is integrable on `(0, ∞)` for `0 < a`. -/
theorem integrableOn_cosh_pow_mul_exp_neg_mul_cosh {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun t ↦ cosh t ^ n * rexp (-a * cosh t)) (Ioi 0) := by
  -- Half of the exponential decay absorbs the power of `cosh`, the other half gives integrability.
  set C : ℝ := n.factorial * (2 / a) ^ n
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (half_pos ha)).const_mul C)
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t ↦ ?_)
  have h_pow : cosh t ^ n ≤ C * rexp (a / 2 * cosh t) := by
    have h := pow_div_factorial_le_exp (a / 2 * cosh t)
      (mul_nonneg (half_pos ha).le (cosh_pos t).le) n
    rw [div_le_iff₀ (by positivity)] at h
    calc cosh t ^ n = (2 / a) ^ n * (a / 2 * cosh t) ^ n := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ (2 / a) ^ n * (rexp (a / 2 * cosh t) * n.factorial) := by gcongr
      _ = C * rexp (a / 2 * cosh t) := by ring
  rw [Real.norm_of_nonneg (by positivity)]
  calc cosh t ^ n * rexp (-a * cosh t)
      ≤ C * rexp (a / 2 * cosh t) * rexp (-a * cosh t) := by gcongr
    _ = C * rexp (-(a / 2) * cosh t) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ C * rexp (-(a / 2) * t) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        exact mul_le_mul_of_nonpos_left (self_le_cosh t) (by linarith)

/-- `exp (-x cosh t)` is integrable on `(0, ∞)` for `0 < x`. -/
theorem integral_exp_neg_mul_cosh_pos {x : ℝ} (hx : 0 < x) :
    0 < ∫ t in Ioi 0, rexp (-x * cosh t) := by
  have : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨by simp⟩
  exact integral_exp_pos (integrableOn_exp_neg_mul_cosh hx)

theorem strictAntiOn_integral_exp_neg_mul_cosh :
    StrictAntiOn (fun x ↦ ∫ t in Ioi 0, rexp (-x * cosh t)) (Ioi 0) := by
  intro x hx y hy hxy
  have h_lt (t : ℝ) : rexp (-y * cosh t) < rexp (-x * cosh t) :=
    Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (neg_lt_neg hxy) (cosh_pos t))
  have h_int := (integrableOn_exp_neg_mul_cosh hx).sub (integrableOn_exp_neg_mul_cosh hy)
  have h_pos : 0 < ∫ t in Ioi 0, (rexp (-x * cosh t) - rexp (-y * cosh t)) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t ↦ sub_nonneg.2 (h_lt t).le) h_int).2 ?_
    have h_supp : Function.support (fun t ↦ rexp (-x * cosh t) - rexp (-y * cosh t)) = univ :=
      eq_univ_of_forall fun t ↦ (sub_pos.2 (h_lt t)).ne'
    rw [h_supp, univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [integral_sub (integrableOn_exp_neg_mul_cosh hx) (integrableOn_exp_neg_mul_cosh hy)] at h_pos
  exact sub_pos.1 h_pos

/-- Exponential decay: `∫ t in (0, ∞), exp (-x cosh t) ≤ exp (-x) * √(π / (2 x))`. -/
theorem integral_exp_neg_mul_cosh_le {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi 0, rexp (-x * cosh t) ≤ rexp (-x) * √(π / (2 * x)) := by
  have h_gauss : ∫ t in Ioi (0 : ℝ), rexp (-x) * rexp (-(x / 2) * t ^ 2)
      = rexp (-x) * √(π / (2 * x)) := by
    have h_sqrt : √(π / (x / 2)) = √(π / (2 * x)) * 2 := by
      rw [show π / (x / 2) = π / (2 * x) * 2 ^ 2 by field_simp,
        sqrt_mul' _ (by positivity), sqrt_sq (by positivity)]
    rw [MeasureTheory.integral_const_mul, integral_gaussian_Ioi, h_sqrt]
    ring
  rw [← h_gauss]
  refine setIntegral_mono (integrableOn_exp_neg_mul_cosh hx)
    ((integrable_exp_neg_mul_sq (half_pos hx)).integrableOn.const_mul _) fun t ↦ ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (one_add_sq_div_two_le_cosh t) hx.le]

end Real

namespace Complex

/-- The moments `∫ t in (0, ∞), cosh t ^ n * exp (-z cosh t)`. For `0 < re z`, the case `n = 0`
is the integral representation of the modified Bessel function `K₀`. -/
noncomputable def besselK₀IntegralAux (n : ℕ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (Real.cosh t : ℂ) ^ n * cexp (-z * Real.cosh t)

lemma norm_cosh_pow_mul_cexp_neg_mul_cosh (n : ℕ) (z : ℂ) (t : ℝ) :
    ‖(Real.cosh t : ℂ) ^ n * cexp (-z * Real.cosh t)‖
      = Real.cosh t ^ n * rexp (-z.re * Real.cosh t) := by
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg (Real.cosh_pos t).le, norm_exp, re_mul_ofReal,
    neg_re]

theorem integrableOn_cosh_pow_mul_cexp_neg_mul_cosh {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (Real.cosh t : ℂ) ^ n * cexp (-z * Real.cosh t)) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_cosh_pow_mul_exp_neg_mul_cosh hz n)
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t ↦ ?_)
  rw [norm_cosh_pow_mul_cexp_neg_mul_cosh]

/-- Differentiation under the integral sign: each moment has derivative minus the next one. -/
theorem hasDerivAt_besselK₀IntegralAux (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (besselK₀IntegralAux n) (-besselK₀IntegralAux (n + 1) z) z := by
  let F (m : ℕ) (w : ℂ) (t : ℝ) : ℂ := (Real.cosh t : ℂ) ^ m * cexp (-w * Real.cosh t)
  have h_meas (m : ℕ) (w : ℂ) : AEStronglyMeasurable (F m w) (volume.restrict (Ioi 0)) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  -- On the ball of radius `re z / 2` around `z`, the real part stays above `re z / 2`.
  have h_re : ∀ w ∈ Metric.ball z (z.re / 2), z.re / 2 ≤ w.re := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h := (abs_re_le_norm (w - z)).trans_lt hw
    rw [sub_re, abs_lt] at h
    linarith [h.1]
  have h_bound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ Metric.ball z (z.re / 2),
      ‖-F (n + 1) w t‖ ≤ Real.cosh t ^ (n + 1) * rexp (-(z.re / 2) * Real.cosh t) := by
    refine ae_of_all _ fun t w hw ↦ ?_
    rw [norm_neg, norm_cosh_pow_mul_cexp_neg_mul_cosh]
    have := Real.cosh_pos t
    gcongr
    exact h_re w hw
  have h_diff : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ Metric.ball z (z.re / 2),
      HasDerivAt (F n · t) (-F (n + 1) w t) w := by
    refine ae_of_all _ fun t w _ ↦ ?_
    have h := (((hasDerivAt_id w).neg.mul_const (Real.cosh t : ℂ)).cexp).const_mul
      ((Real.cosh t : ℂ) ^ n)
    exact h.congr_deriv (by simp only [F, Pi.neg_apply, id_eq]; ring)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun w t ↦ -F (n + 1) w t)
    (Metric.ball_mem_nhds z (half_pos hz)) (Eventually.of_forall (h_meas n))
    (integrableOn_cosh_pow_mul_cexp_neg_mul_cosh hz n) (h_meas (n + 1) z).neg h_bound
    (integrableOn_cosh_pow_mul_exp_neg_mul_cosh (half_pos hz) (n + 1)) h_diff).2
  rw [integral_neg] at key
  exact key

/-- The integral representation of `K₀` is holomorphic on the right half-plane. -/
theorem differentiableOn_besselK₀IntegralAux (n : ℕ) :
    DifferentiableOn ℂ (besselK₀IntegralAux n) {z | 0 < z.re} :=
  fun _ hz ↦ (hasDerivAt_besselK₀IntegralAux n hz).differentiableAt.differentiableWithinAt

/-- The modified Bessel equation `z² w'' + z w' - z² w = 0` (DLMF 10.25.1 with `ν = 0`), written
in terms of the moments: `w' = -Aux 1` and `w'' = Aux 2`. -/
theorem besselK₀IntegralAux_ode {z : ℂ} (hz : 0 < z.re) :
    z ^ 2 * besselK₀IntegralAux 2 z - z * besselK₀IntegralAux 1 z
      - z ^ 2 * besselK₀IntegralAux 0 z = 0 := by
  -- Integrate the derivative of `g t = sinh t * exp (-z cosh t)` over `(0, ∞)`.
  let g (t : ℝ) : ℂ := (Real.sinh t : ℂ) * cexp (-z * Real.cosh t)
  let F (n : ℕ) (t : ℝ) : ℂ := (Real.cosh t : ℂ) ^ n * cexp (-z * Real.cosh t)
  have hF (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    integrableOn_cosh_pow_mul_cexp_neg_mul_cosh hz n
  have h_deriv (t : ℝ) : HasDerivAt g (F 1 t - z * F 2 t + z * F 0 t) t := by
    have h_sinh := (Real.hasDerivAt_sinh t).ofReal_comp
    have h_exp := ((Real.hasDerivAt_cosh t).ofReal_comp.const_mul (-z)).cexp
    refine (h_sinh.mul h_exp).congr_deriv ?_
    have h_sq : (Real.sinh t : ℂ) ^ 2 = (Real.cosh t : ℂ) ^ 2 - 1 := by
      exact_mod_cast Real.sinh_sq t
    simp only [F]
    linear_combination (-z * cexp (-z * Real.cosh t)) * h_sq
  have h_lim : Tendsto g atTop (𝓝 0) := by
    have h_cosh : Tendsto Real.cosh atTop atTop :=
      tendsto_atTop_mono Real.self_le_cosh tendsto_id
    have h_maj := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 z.re hz).comp h_cosh
    refine squeeze_zero_norm (fun t ↦ ?_) h_maj
    simp only [g, Function.comp_apply, Real.rpow_one]
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_exp, re_mul_ofReal, neg_re]
    gcongr
    rw [Real.abs_sinh]
    exact (Real.sinh_lt_cosh _).le.trans_eq (Real.cosh_abs t)
  have h12 : IntegrableOn (fun t ↦ F 1 t - z * F 2 t) (Ioi 0) :=
    (hF 1).sub ((hF 2).const_mul z)
  have h0 : IntegrableOn (fun t ↦ z * F 0 t) (Ioi 0) := (hF 0).const_mul z
  have h_ftc : ∫ t in Ioi 0, (F 1 t - z * F 2 t + z * F 0 t) = 0 - g 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ h_deriv t) (h12.add h0) h_lim
  rw [integral_add h12 h0, integral_sub (hF 1) ((hF 2).const_mul z),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h_ftc
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at h_ftc
  change besselK₀IntegralAux 1 z - z * besselK₀IntegralAux 2 z
    + z * besselK₀IntegralAux 0 z = 0 at h_ftc
  linear_combination (-z) * h_ftc

/-- The modified Bessel equation of order zero for the integral representation of `K₀`,
stated with `deriv`. -/
theorem besselK₀IntegralAux_zero_deriv_ode {z : ℂ} (hz : 0 < z.re) :
    z ^ 2 * deriv (deriv (besselK₀IntegralAux 0)) z + z * deriv (besselK₀IntegralAux 0) z
      - z ^ 2 * besselK₀IntegralAux 0 z = 0 := by
  have h_nhds : {w : ℂ | 0 < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_re).mem_nhds hz
  have h_eq : deriv (besselK₀IntegralAux 0) =ᶠ[𝓝 z] fun w ↦ -besselK₀IntegralAux 1 w := by
    filter_upwards [h_nhds] with w hw
    exact (hasDerivAt_besselK₀IntegralAux 0 hw).deriv
  have h2 : deriv (deriv (besselK₀IntegralAux 0)) z = besselK₀IntegralAux 2 z := by
    rw [h_eq.deriv_eq, deriv.fun_neg, (hasDerivAt_besselK₀IntegralAux 1 hz).deriv, neg_neg]
  rw [h2, (hasDerivAt_besselK₀IntegralAux 0 hz).deriv]
  linear_combination besselK₀IntegralAux_ode hz

lemma besselK₀IntegralAux_zero (z : ℂ) :
    besselK₀IntegralAux 0 z = ∫ t in Ioi (0 : ℝ), cexp (-z * Real.cosh t) := by
  simp [besselK₀IntegralAux]

/-- On the real axis the integral representation of `K₀` is real. -/
theorem besselK₀IntegralAux_zero_ofReal (x : ℝ) :
    besselK₀IntegralAux 0 x = ((∫ t in Ioi 0, rexp (-x * Real.cosh t) : ℝ) : ℂ) := by
  rw [besselK₀IntegralAux_zero, ← integral_complex_ofReal]
  simp

theorem norm_besselK₀IntegralAux_zero_le (z : ℂ) :
    ‖besselK₀IntegralAux 0 z‖ ≤ ∫ t in Ioi 0, rexp (-z.re * Real.cosh t) := by
  rw [besselK₀IntegralAux_zero]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_exp, re_mul_ofReal, neg_re]

/-- Exponential decay of the integral representation of `K₀` in the right half-plane. -/
theorem norm_besselK₀IntegralAux_zero_le_exp {z : ℂ} (hz : 0 < z.re) :
    ‖besselK₀IntegralAux 0 z‖ ≤ rexp (-z.re) * √(π / (2 * z.re)) :=
  (norm_besselK₀IntegralAux_zero_le z).trans (integral_exp_neg_mul_cosh_le hz)

end Complex

end Basic

section Identification

/-! ## Identification of the series with the integral (DLMF 10.32.9) -/

open MeasureTheory Set Filter
open scoped Real Topology


namespace Complex

local notation "γ" => Real.eulerMascheroniConstant
local notation "H" => Set.ofPred fun z : ℂ ↦ 0 < Complex.re z

private theorem isOpen_rightHalfPlane : IsOpen H := isOpen_lt continuous_const continuous_re

private theorem rightHalfPlane_subset_slitPlane : H ⊆ slitPlane := fun _ hz ↦ Or.inl hz

/-- For solutions `f`, `g` of the modified Bessel equation of order zero on the right half-plane,
`z (f g' - f' g)` is constant there. -/
private theorem mul_wronskian_eq_of_besselODE {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f H) (hg : AnalyticOnNhd ℂ g H)
    (hf' : ∀ z ∈ H, z ^ 2 * deriv (deriv f) z + z * deriv f z - z ^ 2 * f z = 0)
    (hg' : ∀ z ∈ H, z ^ 2 * deriv (deriv g) z + z * deriv g z - z ^ 2 * g z = 0)
    {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) :
    z * (f z * deriv g z - deriv f z * g z) = w * (f w * deriv g w - deriv f w * g w) := by
  have hderiv : ∀ y ∈ H,
      HasDerivAt (fun y ↦ y * (f y * deriv g y - deriv f y * g y)) 0 y := fun y hy ↦ by
    have hy0 : y ≠ 0 := slitPlane_ne_zero (rightHalfPlane_subset_slitPlane hy)
    have h := (hasDerivAt_id' y).fun_mul
      (((hf y hy).differentiableAt.hasDerivAt.fun_mul
          (hg y hy).deriv.differentiableAt.hasDerivAt).fun_sub
        ((hf y hy).deriv.differentiableAt.hasDerivAt.fun_mul
          (hg y hy).differentiableAt.hasDerivAt))
    refine h.congr_deriv (mul_left_cancel₀ hy0 ?_)
    linear_combination f y * hg' y hy - g y * hf' y hy
  exact isOpen_rightHalfPlane.is_const_of_deriv_eq_zero
    (convex_halfSpace_re_gt 0).isPreconnected
    (fun y hy ↦ (hderiv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hderiv y hy).deriv) hz hw

/-- The integral solution is a linear combination of `I₀` and `K₀` on the right half-plane. -/
private theorem exists_besselK₀IntegralAux_zero_eq :
    ∃ α β : ℂ, ∀ z ∈ H, besselK₀IntegralAux 0 z = α * besselI 0 z + β * besselK₀ z := by
  have hu : AnalyticOnNhd ℂ (besselI 0) H :=
    fun z _ ↦ differentiable_besselI_zero.analyticAt z
  have hv : AnalyticOnNhd ℂ besselK₀ H :=
    analyticOnNhd_besselK₀.mono rightHalfPlane_subset_slitPlane
  have hw : AnalyticOnNhd ℂ (besselK₀IntegralAux 0) H :=
    (differentiableOn_besselK₀IntegralAux 0).analyticOnNhd isOpen_rightHalfPlane
  have hu' : ∀ z ∈ H, z ^ 2 * deriv (deriv (besselI 0)) z + z * deriv (besselI 0) z
      - z ^ 2 * besselI 0 z = 0 := fun z _ ↦ besselI_zero_differential_equation z
  have hv' : ∀ z ∈ H, z ^ 2 * deriv (deriv besselK₀) z + z * deriv besselK₀ z
      - z ^ 2 * besselK₀ z = 0 :=
    fun z hz ↦ besselK₀_differential_equation (rightHalfPlane_subset_slitPlane hz)
  have hw' : ∀ z ∈ H, z ^ 2 * deriv (deriv (besselK₀IntegralAux 0)) z
      + z * deriv (besselK₀IntegralAux 0) z - z ^ 2 * besselK₀IntegralAux 0 z = 0 :=
    fun z hz ↦ besselK₀IntegralAux_zero_deriv_ode hz
  have h1 : (1 : ℂ) ∈ H := show 0 < (1 : ℂ).re by simp
  -- the constant values of `z W(w, K₀)` and `z W(I₀, w)`
  set A : ℂ := 1 * (besselK₀IntegralAux 0 1 * deriv besselK₀ 1
    - deriv (besselK₀IntegralAux 0) 1 * besselK₀ 1) with hA
  set B : ℂ := 1 * (besselI 0 1 * deriv (besselK₀IntegralAux 0) 1
    - deriv (besselI 0) 1 * besselK₀IntegralAux 0 1) with hB
  refine ⟨-A, -B, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := slitPlane_ne_zero (rightHalfPlane_subset_slitPlane hz)
  have hAz := mul_wronskian_eq_of_besselODE hw hv hw' hv' hz h1
  have hBz := mul_wronskian_eq_of_besselODE hu hw hu' hw' hz h1
  rw [← hA] at hAz
  rw [← hB] at hBz
  have hW : z * (besselI 0 z * deriv besselK₀ z - deriv (besselI 0) z * besselK₀ z) = -1 := by
    have h := besselI_zero_besselK₀_wronskian (rightHalfPlane_subset_slitPlane hz)
    rw [eq_div_iff hz0] at h
    linear_combination -h
  linear_combination besselK₀IntegralAux 0 z * hW - besselI 0 z * hAz - besselK₀ z * hBz

/-- **Integral representation** of `K₀` (DLMF 10.32.9 with `ν = 0`):
`K₀ z = ∫ t in (0, ∞), exp (-z cosh t)` for `0 < re z`. -/
theorem besselK₀_eq_integral {z : ℂ} (hz : 0 < z.re) :
    besselK₀ z = ∫ t in Ioi (0 : ℝ), cexp (-z * Real.cosh t) := by
  obtain ⟨α, β, h⟩ := exists_besselK₀IntegralAux_zero_eq
  -- the constants are determined by the behaviour as `x → 0⁺` along the real axis
  have hu : Tendsto (fun x : ℝ ↦ besselI 0 x) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun x : ℝ ↦ besselI 0 x :=
      differentiable_besselI_zero.continuous.comp continuous_ofReal
    exact (hc.tendsto' 0 1 (by simp [besselI_zero_zero])).mono_left nhdsWithin_le_nhds
  have hv : Tendsto (fun x : ℝ ↦ ‖besselK₀ x‖) (𝓝[>] 0) atTop := by
    have hlog : Tendsto (fun x : ℝ ↦ ‖((Real.log (x / 2) + γ : ℝ) : ℂ)‖) (𝓝[>] 0) atTop := by
      have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact ((continuous_id.div_const (2 : ℝ)).tendsto' 0 0 (by simp)).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using half_pos hx
      simp only [norm_real, Real.norm_eq_abs]
      exact tendsto_abs_atBot_atTop.comp
        (tendsto_atBot_add_const_right _ _ (Real.tendsto_log_nhdsGT_zero.comp hhalf))
    have hsum := tendsto_besselK₀_ofReal_add_log.norm
    rw [norm_zero] at hsum
    -- `‖K₀ x‖ ≥ ‖log (x / 2) + γ‖ - 1` near `0`
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1) hlog)
    filter_upwards [hsum.eventually_le_const zero_lt_one] with x hx
    have h := norm_sub_le (besselK₀ x + (Real.log (x / 2) + γ)) (besselK₀ x)
    rw [add_sub_cancel_left, ← ofReal_add] at h
    rw [← ofReal_add] at hx
    linarith
  have hdiff : Tendsto (fun x : ℝ ↦ (β - 1) * besselK₀ x + α * besselI 0 x) (𝓝[>] 0) (𝓝 0) := by
    have hw : Tendsto (fun x : ℝ ↦ besselK₀IntegralAux 0 x + (Real.log (x / 2) + γ))
        (𝓝[>] 0) (𝓝 0) := by
      have hr := (continuous_ofReal.tendsto' 0 0 ofReal_zero).comp
        Real.tendsto_integral_exp_neg_mul_cosh_add_log
      refine hr.congr fun x ↦ ?_
      simp [besselK₀IntegralAux_zero_ofReal, add_assoc]
    have hsub := hw.sub tendsto_besselK₀_ofReal_add_log
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [h x (show 0 < (x : ℂ).re by simpa using hx)]
    ring
  have hβ : β = 1 := by
    by_contra hne
    have hlim : Tendsto (fun x : ℝ ↦ (β - 1) * besselK₀ x) (𝓝[>] 0) (𝓝 (0 - α * 1)) :=
      (hdiff.sub (hu.const_mul α)).congr fun x ↦ by ring
    have htop : Tendsto (fun x : ℝ ↦ ‖(β - 1) * besselK₀ x‖) (𝓝[>] 0) atTop := by
      simp only [norm_mul]
      exact hv.const_mul_atTop (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    exact not_tendsto_nhds_of_tendsto_atTop htop _ hlim.norm
  have hα : α = 0 := by
    have h0 : Tendsto (fun x : ℝ ↦ α * besselI 0 x) (𝓝[>] 0) (𝓝 0) :=
      hdiff.congr fun x ↦ by rw [hβ]; ring
    simpa using tendsto_nhds_unique (hu.const_mul α) h0
  rw [← besselK₀IntegralAux_zero, h z hz, hα, hβ]
  ring

/-- `K₀` agrees with the zeroth moment integral on the right half-plane. -/
theorem besselK₀_eq_besselK₀IntegralAux {z : ℂ} (hz : 0 < z.re) :
    besselK₀ z = besselK₀IntegralAux 0 z := by
  rw [besselK₀_eq_integral hz, besselK₀IntegralAux_zero]

/-- DLMF 10.32.9 on the positive real axis, as a real integral. -/
theorem besselK₀_ofReal_eq_integral {x : ℝ} (hx : 0 < x) :
    besselK₀ x = ((∫ t in Ioi 0, Real.exp (-x * Real.cosh t) : ℝ) : ℂ) := by
  rw [besselK₀_eq_besselK₀IntegralAux (by simpa using hx), besselK₀IntegralAux_zero_ofReal]

/-- `K₀` is positive on the positive real axis. -/
theorem besselK₀_ofReal_pos {x : ℝ} (hx : 0 < x) : 0 < (besselK₀ x).re := by
  rw [besselK₀_ofReal_eq_integral hx, ofReal_re]
  exact Real.integral_exp_neg_mul_cosh_pos hx

/-- `|K₀ z| ≤ K₀ (re z)` on the right half-plane. -/
theorem norm_besselK₀_le_re {z : ℂ} (hz : 0 < z.re) : ‖besselK₀ z‖ ≤ (besselK₀ z.re).re := by
  rw [besselK₀_eq_besselK₀IntegralAux hz, besselK₀_ofReal_eq_integral hz, ofReal_re]
  exact norm_besselK₀IntegralAux_zero_le z

/-- Exponential decay of `K₀` on the right half-plane. -/
theorem norm_besselK₀_le_exp {z : ℂ} (hz : 0 < z.re) :
    ‖besselK₀ z‖ ≤ Real.exp (-z.re) * √(π / (2 * z.re)) := by
  rw [besselK₀_eq_besselK₀IntegralAux hz]
  exact norm_besselK₀IntegralAux_zero_le_exp hz

/-- `K₀' z = -∫ t in (0, ∞), cosh t * exp (-z cosh t)` for `0 < re z`. -/
theorem hasDerivAt_besselK₀_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt besselK₀ (-besselK₀IntegralAux 1 z) z :=
  (hasDerivAt_besselK₀IntegralAux 0 hz).congr_of_eventuallyEq <|
    eventually_of_mem (isOpen_rightHalfPlane.mem_nhds hz)
      fun _ hy ↦ besselK₀_eq_besselK₀IntegralAux hy

theorem deriv_besselK₀_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    deriv besselK₀ z = -besselK₀IntegralAux 1 z :=
  (hasDerivAt_besselK₀_of_re_pos hz).deriv

end Complex

end Identification

section NoZeros

/-!
## `K₀` has no zeros in the right half-plane

We show that the integral representation `∫ t in (0, ∞), exp (-z cosh t)` of the modified
Bessel function `K₀` does not vanish for `0 < re z` (Watson, *Treatise*, §15.7).

For `z = a` with `im a ≠ 0` and `f s = K₀ (a s)`, the modified Bessel equation gives
`(s f')' = a² s f`. Hence `im (s f' conj f)` has derivative `im (a²) s |f|²`. If `f 1 = 0`, then,
as `s f' conj f` tends to `0` at infinity, the integral of `s |f|²` over `(1, ∞)` vanishes.
-/

open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate

namespace Complex

/-- The moments are bounded on each half-plane `x ≤ re z`, `0 < x`. -/
lemma norm_besselK₀IntegralAux_le_of_le_re (n : ℕ) {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : x ≤ z.re) :
    ‖besselK₀IntegralAux n z‖ ≤ ∫ t in Ioi 0, Real.cosh t ^ n * rexp (-x * Real.cosh t) := by
  refine norm_integral_le_of_norm_le (integrableOn_cosh_pow_mul_exp_neg_mul_cosh hx n)
    (ae_of_all _ fun t ↦ ?_)
  rw [norm_cosh_pow_mul_cexp_neg_mul_cosh]
  have := Real.cosh_pos t
  gcongr

/-- The derivative of a moment along the ray `s ↦ a * s`. -/
lemma hasDerivAt_besselK₀IntegralAux_ray (n : ℕ) {a : ℂ} {s : ℝ} (h : 0 < (a * s).re) :
    HasDerivAt (fun r : ℝ ↦ besselK₀IntegralAux n (a * r))
      (-besselK₀IntegralAux (n + 1) (a * s) * a) s := by
  simpa using ((hasDerivAt_besselK₀IntegralAux n h).comp (s : ℂ)
    ((hasDerivAt_id (s : ℂ)).const_mul a)).comp_ofReal

/-- The boundary term `s f' s * conj (f s)`, where `f s = Aux 0 (a * s)`. -/
private noncomputable def boundaryTerm (a : ℂ) (s : ℝ) : ℂ :=
  s * (-besselK₀IntegralAux 1 (a * s) * a) * conj (besselK₀IntegralAux 0 (a * s))

/-- The modified Bessel equation along a ray, in the form used for integration by parts. -/
private lemma hasDerivAt_boundaryTerm_im {a : ℂ} (ha : 0 < a.re) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ (boundaryTerm a r).im)
      ((a ^ 2).im * (s * ‖besselK₀IntegralAux 0 (a * s)‖ ^ 2)) s := by
  have h_re : 0 < (a * s).re := by
    rw [re_mul_ofReal]
    exact mul_pos ha hs
  have h_ne : a * s ≠ 0 := fun h ↦ by simp [h] at h_re
  have h := (((hasDerivAt_id s).ofReal_comp.mul
    ((hasDerivAt_besselK₀IntegralAux_ray 1 h_re).neg.mul_const a)).mul
    (HasDerivAt.star (hasDerivAt_besselK₀IntegralAux_ray 0 h_re)))
  refine (imCLM.hasFDerivAt.comp_hasDerivAt s h).congr_deriv ?_
  have h_ode : (a * s) * besselK₀IntegralAux 2 (a * s) - besselK₀IntegralAux 1 (a * s)
      - (a * s) * besselK₀IntegralAux 0 (a * s) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left h_ne
    linear_combination besselK₀IntegralAux_ode h_re
  set A := besselK₀IntegralAux 0 (a * s)
  set B := besselK₀IntegralAux 1 (a * s)
  set C := besselK₀IntegralAux 2 (a * s)
  have key : (1 * (-B * a) + s * (- (-C * a) * a)) * conj A + s * (-B * a) * conj (-B * a)
      = a ^ 2 * (s * (‖A‖ ^ 2 : ℝ)) + (s * normSq (B * a) : ℝ) := by
    push_cast
    rw [← mul_conj', ← mul_conj (B * a), neg_mul B a, map_neg]
    linear_combination (a * conj A) * h_ode
  simp only [id_eq, ofReal_one, Pi.mul_apply, Pi.neg_apply, imCLM_apply, ← starRingEnd_apply]
  rw [key, add_im, ofReal_im, add_zero, ← ofReal_mul, im_mul_ofReal]

/-- The boundary term tends to `0` along any ray in the right half-plane. -/
private lemma tendsto_boundaryTerm {a : ℂ} (ha : 0 < a.re) :
    Tendsto (boundaryTerm a) atTop (𝓝 0) := by
  set M := ∫ t in Ioi 0, Real.cosh t ^ 1 * rexp (-a.re * Real.cosh t)
  set C := √(π / (2 * a.re))
  have h_lim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a.re ha).const_mul (M * ‖a‖ * C)
  rw [mul_zero] at h_lim
  refine squeeze_zero_norm' ?_ h_lim
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs₀ : 0 < s := one_pos.trans_le hs
  have h_re : a.re ≤ (a * s).re := by
    rw [re_mul_ofReal]
    exact le_mul_of_one_le_right ha.le hs
  have h₁ : ‖besselK₀IntegralAux 1 (a * s)‖ ≤ M := norm_besselK₀IntegralAux_le_of_le_re 1 ha h_re
  have h₀ : ‖besselK₀IntegralAux 0 (a * s)‖ ≤ rexp (-a.re * s) * C := by
    refine (norm_besselK₀IntegralAux_zero_le_exp (ha.trans_le h_re)).trans ?_
    rw [neg_mul, ← re_mul_ofReal]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by gcongr)) (Real.exp_pos _).le
  have hM : 0 ≤ M := (norm_nonneg _).trans h₁
  rw [boundaryTerm, norm_mul, norm_mul, norm_mul, norm_neg, norm_conj, norm_real,
    Real.norm_of_nonneg hs₀.le, Real.rpow_one]
  calc s * (‖besselK₀IntegralAux 1 (a * s)‖ * ‖a‖) * ‖besselK₀IntegralAux 0 (a * s)‖
      ≤ s * (M * ‖a‖) * (rexp (-a.re * s) * C) := by gcongr
    _ = M * ‖a‖ * C * (s * rexp (-a.re * s)) := by ring

/-- The integral representation of `K₀` does not vanish identically on any segment of a ray. -/
private lemma exists_besselK₀IntegralAux_zero_ray_ne_zero {a : ℂ} (ha : 0 < a.re) :
    ∃ s ∈ Ioo (1 : ℝ) 2, besselK₀IntegralAux 0 (a * s) ≠ 0 := by
  by_contra! h
  have h_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have h_an := (differentiableOn_besselK₀IntegralAux 0).analyticOnNhd h_open
  -- The zeros of `Aux 0` accumulate at `a * (3 / 2)`.
  have h_freq : ∃ᶠ z in 𝓝[≠] (a * (3 / 2 : ℝ)), besselK₀IntegralAux 0 z = 0 := by
    have h_tendsto : Tendsto (fun s : ℝ ↦ a * s) (𝓝[≠] (3 / 2)) (𝓝[≠] (a * (3 / 2 : ℝ))) := by
      have ha₀ : a ≠ 0 := fun h ↦ by simp [h] at ha
      refine ContinuousWithinAt.tendsto_nhdsWithin (Continuous.continuousWithinAt (by fun_prop))
        fun s hs ↦ ?_
      simpa [ha₀, ← ofReal_inj] using hs
    refine h_tendsto.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (a := (1 : ℝ)) (b := 2) (by norm_num)
      (by norm_num))] with s hs
    exact h s hs
  have h_mem : a * (3 / 2 : ℝ) ∈ {z : ℂ | 0 < z.re} := by
    rw [mem_ofPred_eq, re_mul_ofReal]
    positivity
  have h_zero := h_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_re_gt 0).isPreconnected h_mem h_freq
    (show (1 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
  rw [← ofReal_one, besselK₀IntegralAux_zero_ofReal, Pi.zero_apply, ofReal_eq_zero] at h_zero
  exact (integral_exp_neg_mul_cosh_pos one_pos).ne' h_zero

/-- **`K₀` has no zeros in the right half-plane**: the integral representation
`∫ t in (0, ∞), exp (-z cosh t)` does not vanish for `0 < re z`. -/
theorem besselK₀IntegralAux_zero_ne_zero {z : ℂ} (hz : 0 < z.re) :
    besselK₀IntegralAux 0 z ≠ 0 := by
  intro h_zero
  -- On the positive real axis the integral is positive.
  rcases eq_or_ne z.im 0 with h_im | h_im
  · rw [show z = (z.re : ℂ) from Complex.ext rfl h_im, besselK₀IntegralAux_zero_ofReal,
      ofReal_eq_zero] at h_zero
    exact (integral_exp_neg_mul_cosh_pos hz).ne' h_zero
  -- Off the real axis, `im (z ^ 2) ≠ 0`.
  have h_sq : (z ^ 2).im ≠ 0 := by
    rw [sq, mul_im, mul_comm z.im, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hz.ne' h_im)
  set w : ℝ → ℝ := fun s ↦ s * ‖besselK₀IntegralAux 0 (z * s)‖ ^ 2
  have h_re {s : ℝ} (hs : 0 < s) : 0 < (z * s).re := by
    rw [re_mul_ofReal]
    exact mul_pos hz hs
  have h_cont : ContinuousOn w (Ici 1) := fun s hs ↦ by
    have := (hasDerivAt_besselK₀IntegralAux_ray 0 (h_re (one_pos.trans_le hs))).continuousAt
    exact (continuousAt_id.mul (this.norm.pow 2)).continuousWithinAt
  have h_int {b c : ℝ} (hb : 1 ≤ b) (hc : 1 ≤ c) : IntervalIntegrable w volume b c :=
    (h_cont.mono fun s (hs : s ∈ uIcc b c) ↦ (le_min hb hc).trans hs.1).intervalIntegrable
  have h_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ w s :=
    mul_nonneg (zero_le_one.trans hs) (sq_nonneg _)
  -- Integration by parts over `[1, R]`; the boundary term at `1` vanishes.
  have h_parts {R : ℝ} (hR : 1 ≤ R) :
      (boundaryTerm z R).im = (z ^ 2).im * ∫ s in (1 : ℝ)..R, w s := by
    have h_one : boundaryTerm z 1 = 0 := by simp [boundaryTerm, h_zero]
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ (boundaryTerm z s).im)
        (fun s hs ↦ hasDerivAt_boundaryTerm_im hz
          (one_pos.trans_le ((le_min le_rfl hR).trans hs.1)))
        ((h_int le_rfl hR).const_mul _), h_one, zero_im, sub_zero]
  -- Letting `R → ∞`, the integral over `[1, 2]` must vanish.
  have h_le : ∫ s in (1 : ℝ)..2, w s ≤ 0 := by
    have h_lim : Tendsto (fun R ↦ (boundaryTerm z R).im / (z ^ 2).im) atTop (𝓝 0) := by
      simpa using ((continuous_im.tendsto 0).comp (tendsto_boundaryTerm hz)).div_const (z ^ 2).im
    refine ge_of_tendsto h_lim ?_
    filter_upwards [eventually_ge_atTop 2] with R hR
    have h_one_le : (1 : ℝ) ≤ R := one_le_two.trans hR
    rw [h_parts h_one_le, mul_div_cancel_left₀ _ h_sq,
      ← intervalIntegral.integral_add_adjacent_intervals (h_int le_rfl one_le_two)
        (h_int one_le_two h_one_le)]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg hR fun s hs ↦ h_nonneg (one_le_two.trans hs.1))
  -- But `w` is nonnegative on `[1, 2]` and not identically zero there.
  obtain ⟨s, hs, hs_ne⟩ := exists_besselK₀IntegralAux_zero_ray_ne_zero hz
  refine h_le.not_gt (intervalIntegral.integral_pos one_lt_two
    (h_cont.mono Icc_subset_Ici_self) (fun r hr ↦ h_nonneg hr.1.le)
    ⟨s, Ioo_subset_Icc_self hs, mul_pos (one_pos.trans hs.1) ?_⟩)
  exact pow_pos (norm_pos_iff.2 hs_ne) 2

end Complex

end NoZeros

section Asymptotics

/-!
## Large-argument behaviour of the integral representation of `K₀`

Leading term of DLMF 10.40.2 with `ν = 0` (see also DLMF 10.25.3), for the integral
representation `∫ t in (0, ∞), exp (-z cosh t)` of DLMF 10.32.9.
-/

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace Real

/-- After the substitution `s = √x t`, the exponent `x (cosh t - 1)` tends to `s ^ 2 / 2`. -/
lemma tendsto_mul_cosh_div_sqrt_sub_one {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x ↦ x * (cosh (s / √x) - 1)) atTop (𝓝 (s ^ 2 / 2)) := by
  have hu : Tendsto (fun x ↦ s / 2 / √x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_sqrt_atTop) ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_pos (half_pos hs) (sqrt_pos.2 hx)
  have h_slope : Tendsto (fun u ↦ u⁻¹ * sinh u) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hasDerivAt_sinh 0).tendsto_slope_zero_right
  have h := ((h_slope.comp hu).pow 2).const_mul (s ^ 2 / 2)
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h_cosh : cosh (s / √x) = 1 + 2 * sinh (s / 2 / √x) ^ 2 := by
    rw [show s / √x = 2 * (s / 2 / √x) by ring, cosh_two_mul, cosh_sq]
    ring
  have h_sq : √x ^ 2 = x := sq_sqrt hx.le
  have : √x ≠ 0 := (sqrt_pos.2 hx).ne'
  rw [Function.comp_apply, h_cosh]
  field_simp
  rw [h_sq]
  ring

/-- The rescaled exponent dominates the Gaussian exponent. -/
lemma sq_div_two_le_mul_cosh_div_sqrt_sub_one {x : ℝ} (hx : 0 < x) (s : ℝ) :
    s ^ 2 / 2 ≤ x * (cosh (s / √x) - 1) := by
  have h := mul_le_mul_of_nonneg_left (one_add_sq_div_two_le_cosh (s / √x)) hx.le
  rw [div_pow, sq_sqrt hx.le] at h
  have : x * (1 + s ^ 2 / x / 2) = x + s ^ 2 / 2 := by field_simp
  linarith

/-- **Large-argument behaviour of `K₀`** (DLMF 10.40.2, leading term):
`√x * exp x * ∫₀^∞ exp (-x cosh t) dt → √(π / 2)` as `x → ∞`. -/
theorem tendsto_sqrt_mul_exp_mul_integral_exp_neg_mul_cosh :
    Tendsto (fun x : ℝ ↦ √x * exp x * ∫ t in Ioi (0 : ℝ), exp (-x * cosh t)) atTop
      (𝓝 √(π / 2)) := by
  have h_lim : ∫ s in Ioi (0 : ℝ), exp (-(1 / 2) * s ^ 2) = √(π / 2) := by
    rw [integral_gaussian_Ioi, show π / (1 / 2) = π / 2 * 2 ^ 2 by ring,
      sqrt_mul' _ (by positivity), sqrt_sq zero_le_two]
    ring
  have h_dct : Tendsto (fun x ↦ ∫ s in Ioi (0 : ℝ), exp (-(x * (cosh (s / √x) - 1)))) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), exp (-(1 / 2) * s ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ exp (-(1 / 2) * s ^ 2))
      (Eventually.of_forall fun x ↦ (by fun_prop : Continuous fun s ↦
        exp (-(x * (cosh (s / √x) - 1)))).aestronglyMeasurable) ?_
      (integrable_exp_neg_mul_sq one_half_pos).integrableOn ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx
      refine Eventually.of_forall fun s ↦ ?_
      rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
      linarith [sq_div_two_le_mul_cosh_div_sqrt_sub_one hx s]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [show -(1 / 2) * s ^ 2 = -(s ^ 2 / 2) by ring]
      exact (tendsto_mul_cosh_div_sqrt_sub_one hs).neg.rexp
  rw [h_lim] at h_dct
  refine h_dct.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h_sqrt : 0 < √x := sqrt_pos.2 hx
  have h_subst := integral_comp_mul_right_Ioi (fun t ↦ exp (-x * cosh t)) 0 (inv_pos.2 h_sqrt)
  rw [inv_inv, zero_mul, smul_eq_mul] at h_subst
  rw [mul_right_comm, ← h_subst, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [← exp_add, div_eq_mul_inv]
  ring_nf

/-- DLMF 10.25.3 with `ν = 0`: `∫₀^∞ exp (-x cosh t) dt ~ √(π / (2 x)) * exp (-x)`. -/
theorem isEquivalent_integral_exp_neg_mul_cosh :
    (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), exp (-x * cosh t)) ~[atTop]
      fun x ↦ √(π / (2 * x)) * exp (-x) := by
  refine isEquivalent_of_tendsto_one ?_
  have h := tendsto_sqrt_mul_exp_mul_integral_exp_neg_mul_cosh.div_const √(π / 2)
  rw [div_self (by positivity)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h_sqrt : √(π / (2 * x)) = √(π / 2) / √x := by
    rw [← div_div, sqrt_div' _ hx.le]
  have : √x ≠ 0 := (sqrt_pos.2 hx).ne'
  have : √(π / 2) ≠ 0 := by positivity
  rw [Pi.div_apply, h_sqrt, exp_neg]
  field_simp

end Real

namespace Complex

open Bornology

/-- **Large-argument behaviour of `K₀` in a sector** (DLMF 10.40.2, leading term): for `0 < c`,
`z ^ (1 / 2) * exp z * ∫₀^∞ exp (-z cosh t) dt → √(π / 2)` as `z → ∞` with `c * ‖z‖ ≤ re z`,
that is, in any closed sector `|arg z| ≤ θ < π / 2`. -/
theorem tendsto_cpow_mul_cexp_mul_besselK₀IntegralAux_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ℂ ↦ z ^ (1 / 2 : ℂ) * cexp z * besselK₀IntegralAux 0 z)
      (cobounded ℂ ⊓ 𝓟 {z | c * ‖z‖ ≤ z.re}) (𝓝 (√(Real.pi / 2) : ℂ)) := by
  set l : Filter ℂ := cobounded ℂ ⊓ 𝓟 {z | c * ‖z‖ ≤ z.re}
  have h_norm : Tendsto (fun z : ℂ ↦ ‖z‖) l atTop := tendsto_norm_cobounded_atTop.mono_left
    inf_le_left
  have h_sector : ∀ᶠ z : ℂ in l, 0 < ‖z‖ ∧ c ≤ (z / (‖z‖ : ℂ)).re := by
    filter_upwards [h_norm.eventually_gt_atTop 0,
      (mem_inf_of_right (mem_principal_self _) : {z : ℂ | c * ‖z‖ ≤ z.re} ∈ l)] with z hz hz'
    exact ⟨hz, by rwa [div_ofReal_re, le_div_iff₀ hz]⟩
  -- The rescaled integral, and its Gaussian approximation in the direction of `z`.
  let f (z : ℂ) (s : ℝ) : ℂ := cexp (-z * (Real.cosh (s / √‖z‖) - 1 : ℝ))
  let g (z : ℂ) (s : ℝ) : ℂ := cexp (-(z / ‖z‖ / 2) * (s : ℂ) ^ 2)
  have h_bound : ∀ᶠ z : ℂ in l, ∀ s : ℝ,
      ‖f z s‖ ≤ Real.exp (-(c / 2) * s ^ 2) ∧ ‖g z s‖ ≤ Real.exp (-(c / 2) * s ^ 2) := by
    filter_upwards [h_sector] with z ⟨hz, hw⟩ s
    have h_cosh := Real.sq_div_two_le_mul_cosh_div_sqrt_sub_one hz s
    rw [div_ofReal_re] at hw
    constructor
    · simp only [f, norm_exp, re_mul_ofReal, neg_re, Real.exp_le_exp]
      have h := mul_le_mul hw h_cosh (by positivity) (hc.le.trans hw)
      rw [← mul_assoc, div_mul_cancel₀ _ hz.ne'] at h
      linarith
    · simp only [g, ← ofReal_pow, norm_exp, re_mul_ofReal, neg_re, div_ofNat_re, div_ofReal_re,
        Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg s)]
  have h_int : Integrable (fun s ↦ Real.exp (-(c / 2) * s ^ 2)) (volume.restrict (Ioi 0)) :=
    (integrable_exp_neg_mul_sq (half_pos hc)).integrableOn
  have h_dct : Tendsto (fun z ↦ ∫ s in Ioi (0 : ℝ), (f z s - g z s)) l
      (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ 2 * Real.exp (-(c / 2) * s ^ 2))
      (Eventually.of_forall fun z ↦ (by fun_prop : Continuous fun s ↦
        f z s - g z s).aestronglyMeasurable) ?_ (h_int.const_mul 2) ?_
    · filter_upwards [h_bound] with z hz
      refine Eventually.of_forall fun s ↦ (norm_sub_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add (hz s).1 (hz s).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      let δ (z : ℂ) : ℝ := ‖z‖ * (Real.cosh (s / √‖z‖) - 1) - s ^ 2 / 2
      have hδ : Tendsto δ l (𝓝 0) := by
        have h := ((Real.tendsto_mul_cosh_div_sqrt_sub_one hs).comp h_norm).sub_const (s ^ 2 / 2)
        rwa [sub_self] at h
      have h_err : Tendsto (fun z : ℂ ↦ cexp (-(z / ‖z‖) * δ z) - 1) l (𝓝 0) := by
        have h : Tendsto (fun z : ℂ ↦ -(z / ‖z‖) * δ z) l (𝓝 0) := by
          refine squeeze_zero_norm (fun z ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hδ)
          rw [norm_mul, norm_neg, norm_div, norm_real, norm_norm, norm_real]
          exact mul_le_of_le_one_left (_root_.norm_nonneg _) (div_self_le_one _)
        simpa using h.cexp.sub_const 1
      refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 h_err)
      filter_upwards [h_sector] with z ⟨hz, hw⟩
      have h_factor : f z s - g z s = g z s * (cexp (-(z / ‖z‖) * δ z) - 1) := by
        have : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hz.ne'
        rw [mul_sub_one]
        simp only [f, g, δ, ← Complex.exp_add]
        congr 2
        push_cast
        field_simp
        ring_nf
      rw [h_factor, norm_mul]
      refine mul_le_of_le_one_left (_root_.norm_nonneg _) ?_
      simp only [g, ← ofReal_pow, norm_exp, re_mul_ofReal, neg_re, div_ofNat_re,
        Real.exp_le_one_iff]
      nlinarith [mul_nonneg (hc.le.trans hw) (sq_nonneg s)]
  rw [integral_zero] at h_dct
  -- Multiply by the square root of the direction, which has norm one.
  have h_mul : Tendsto (fun z : ℂ ↦ (z / ‖z‖) ^ (1 / 2 : ℂ) *
      ∫ s in Ioi (0 : ℝ), (f z s - g z s)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 h_dct)
    filter_upwards [h_sector] with z ⟨hz, _⟩
    have h_one : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_real, norm_norm, div_self hz.ne']
    rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_cpow_real, h_one,
      Real.one_rpow, one_mul]
  have h_add := h_mul.add_const (√(Real.pi / 2) : ℂ)
  rw [zero_add] at h_add
  refine h_add.congr' ?_
  filter_upwards [h_sector, h_bound] with z ⟨hz, hw⟩ hb
  set w : ℂ := z / ‖z‖ with hw_def
  have hw_re : 0 < w.re := hc.trans_le hw
  have h_arg : |w.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hw_re)
  rw [abs_lt] at h_arg
  have h_arg_ne : w.arg ≠ Real.pi := by linarith [h_arg.2, Real.pi_pos]
  have h_sqrt : 0 < √‖z‖ := Real.sqrt_pos.2 hz
  have h_half (x : ℝ) (hx : 0 ≤ x) : (x : ℂ) ^ (1 / 2 : ℂ) = (√x : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hx]
    norm_num
  -- The Gaussian integral.
  have h_gauss : w ^ (1 / 2 : ℂ) * ∫ s in Ioi (0 : ℝ), g z s = √(Real.pi / 2) := by
    have h_two : (Real.pi : ℂ) / (w / 2) = ((2 * Real.pi : ℝ) : ℂ) * w⁻¹ := by
      push_cast
      ring
    have h_val : √(2 * Real.pi) = √(Real.pi / 2) * 2 := by
      rw [show 2 * Real.pi = Real.pi / 2 * 2 ^ 2 by ring, Real.sqrt_mul' _ (by positivity),
        Real.sqrt_sq zero_le_two]
    have h_ne : w ^ (1 / 2 : ℂ) ≠ 0 := by
      have : w ≠ 0 := fun h ↦ by simp [h] at hw_re
      simp [cpow_eq_zero_iff, this]
    simp only [g, ← hw_def]
    rw [integral_gaussian_complex_Ioi (by rw [div_ofNat_re]; positivity), h_two,
      mul_cpow, inv_cpow _ _ h_arg_ne, h_half _ (by positivity), h_val]
    · push_cast
      field_simp
    · rw [arg_ofReal_of_nonneg (by positivity), zero_add, arg_inv, ite_eq_right h_arg_ne]
      constructor <;> linarith [h_arg.1, h_arg.2, Real.pi_pos]
  have h_cpow : z ^ (1 / 2 : ℂ) = √‖z‖ * w ^ (1 / 2 : ℂ) := by
    have h_eq : z = (‖z‖ : ℂ) * w := by
      rw [hw_def, mul_div_cancel₀ _ (ofReal_ne_zero.2 hz.ne')]
    conv_lhs => rw [h_eq]
    rw [mul_cpow, h_half _ (_root_.norm_nonneg z)]
    rw [arg_ofReal_of_nonneg (_root_.norm_nonneg z), zero_add]
    exact arg_mem_Ioc w
  -- The substitution `s = √‖z‖ * t`.
  have h_subst : (√‖z‖ : ℂ) * cexp z * besselK₀IntegralAux 0 z = ∫ s in Ioi (0 : ℝ), f z s := by
    have h := integral_comp_mul_right_Ioi (fun t : ℝ ↦ cexp (-z * Real.cosh t)) 0
      (inv_pos.2 h_sqrt)
    rw [inv_inv, zero_mul, real_smul] at h
    rw [besselK₀IntegralAux_zero, mul_right_comm, ← h, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    simp only [f, ← Complex.exp_add, div_eq_mul_inv]
    congr 1
    push_cast
    ring
  have hf : Integrable (f z) (volume.restrict (Ioi 0)) :=
    h_int.mono' (by fun_prop : Continuous (f z)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ (hb s).1)
  have hg : Integrable (g z) (volume.restrict (Ioi 0)) :=
    h_int.mono' (by fun_prop : Continuous (g z)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ (hb s).2)
  rw [integral_sub hf hg, mul_sub, h_gauss, sub_add_cancel, ← h_subst, h_cpow]
  ring

end Complex

end Asymptotics

section Consequences

/-! ## Consequences for `besselK₀` -/

namespace Complex

open Filter Asymptotics Bornology
open scoped Topology Real

/-- `K₀` has no zeros in the right half-plane `0 < re z` (Watson, *Treatise*, §15.7). -/
theorem besselK₀_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : besselK₀ z ≠ 0 := by
  rw [besselK₀_eq_besselK₀IntegralAux hz]
  exact besselK₀IntegralAux_zero_ne_zero hz

/-- Large-argument behaviour on the positive real axis: `K₀(x) ~ √(π / (2x)) e^{-x}`
(leading term of DLMF 10.40.2). -/
theorem isEquivalent_besselK₀_ofReal :
    (fun x : ℝ ↦ (besselK₀ x).re) ~[atTop] fun x ↦ √(π / (2 * x)) * Real.exp (-x) := by
  refine Real.isEquivalent_integral_exp_neg_mul_cosh.congr_left ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [besselK₀_ofReal_eq_integral hx, ofReal_re]

/-- Large-argument behaviour in a closed sector `|arg z| ≤ θ < π / 2`, written as
`c ‖z‖ ≤ re z` with `0 < c`: `z ^ (1 / 2) e^z K₀(z) → √(π / 2)` (leading term of DLMF 10.40.2). -/
theorem tendsto_cpow_mul_cexp_mul_besselK₀ {c : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ℂ ↦ z ^ (1 / 2 : ℂ) * cexp z * besselK₀ z)
      (cobounded ℂ ⊓ 𝓟 {z | c * ‖z‖ ≤ z.re}) (𝓝 (√(π / 2) : ℂ)) := by
  refine (tendsto_cpow_mul_cexp_mul_besselK₀IntegralAux_zero hc).congr' ?_
  filter_upwards [inf_le_left (a := cobounded ℂ) (eventually_ne_cobounded 0),
    inf_le_right (a := cobounded ℂ) (mem_principal_self {z : ℂ | c * ‖z‖ ≤ z.re})] with z hz0 hz
  have hre : 0 < z.re := lt_of_lt_of_le (mul_pos hc (norm_pos_iff.2 hz0)) hz
  rw [besselK₀_eq_besselK₀IntegralAux hre]

end Complex

end Consequences
