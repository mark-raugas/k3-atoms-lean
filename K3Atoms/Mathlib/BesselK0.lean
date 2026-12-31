/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Raugas
-/
module

public import Mathlib
public import K3Atoms.Mathlib.BesselI

/-!
# The modified Bessel functions `I₀` and `K₀`

**Provenance (Mathlib candidate).** This file is the Mathlib candidate
`Mathlib/Analysis/SpecialFunctions/BesselK0.lean` (prepared 2026-12-25, not yet submitted), with
only the module-system header replaced. Declarations keep their Mathlib names (namespace
`Complex`) so that the two copies can be compared directly; it builds on `Complex.besselI` from
`K3Atoms.Mathlib.BesselI` (open Mathlib PR #46596, Weiyi Wang). Used by `K3Atoms.BesselK0Input`.

## Main definitions

* `Complex.besselK₀`: the modified Bessel function `K₀`, principal branch;
* `Complex.besselK₀Series`: the entire harmonic-number series in its definition.

## Main statements

* `Complex.analyticOnNhd_besselK₀`: `K₀` is analytic on the slit plane;
* `Complex.besselK₀_differential_equation`: the modified Bessel equation of order `0`;
* `Complex.besselK₀_neg_of_im_pos`, `Complex.besselK₀_neg_of_im_neg`: analytic continuation
  `z ↦ −z`;
* `Complex.besselI_zero_besselK₀_wronskian`: the Wronskian of `I₀` and `K₀`;
* `Complex.tendsto_besselK₀_add_log`: the logarithmic singularity at `0`.

## Implementation notes

`I₀` is `Complex.besselI 0`. We define `K₀` by its ascending series (DLMF 10.31.2)
$$`K_0(z) = -(\log (z / 2) + γ) I_0(z) + \sum_{k} H_k \frac{(z/2)^{2k}}{(k!)^2},`
with the principal branch of the logarithm, so that `K₀` is analytic on `Complex.slitPlane`.

All series are power series in the variable `w = (z / 2) ^ 2`, exactly as in the definition of
`Complex.besselI` through `regularizedHGFun`. Every differential equation below then reduces to one
of two identities in `w`:

* `F₁ = F₂ + w F₃`, where `Fᵤ` is the regularized `₀F₁(; u; w)` (so that `Fᵤ' = Fᵤ₊₁`);
* `w G'' + G' = G + F₂`, where `G w = ∑ Hₖ wᵏ / (k!)²`.

## References

* DLMF 10.31.2.
-/

@[expose] public section

noncomputable section

open Filter FormalMultilinearSeries
open scoped Nat Real Topology ComplexConjugate

namespace Complex

local notation "F₀₁(" a ")" => regularizedHGFun 0 {(a : ℂ)}
local notation "γ" => Real.eulerMascheroniConstant

/-! ### Entire power series with coefficients bounded by `1 / n!` -/

/-- A sufficient condition for a scalar power series to be entire, adapted to the series below. -/
private theorem radius_ofScalars_eq_top {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ (n ! : ℝ)⁻¹) :
    (ofScalars ℂ c).radius = ⊤ := by
  refine radius_eq_top_of_summable_norm _ fun r ↦ ?_
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial r)
  rw [ofScalars_norm, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (hc n) (by positivity)

private theorem hasSum_ofScalarsSum {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ (n ! : ℝ)⁻¹) (w : ℂ) :
    HasSum (fun n ↦ c n * w ^ n) (ofScalarsSum c w) := by
  have h := (ofScalars ℂ c).hasSum (x := w) (by simp [radius_ofScalars_eq_top hc])
  simp only [ofScalars_apply_eq, smul_eq_mul] at h
  exact h

/-- Term-by-term differentiation. -/
private theorem hasDerivAt_ofScalarsSum {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ (n ! : ℝ)⁻¹) (w : ℂ) :
    HasDerivAt (ofScalarsSum c) (ofScalarsSum (fun n ↦ (n + 1) * c (n + 1)) w) w := by
  refine ((ofScalars ℂ c).hasDerivAt_sum (x := w)
    (by simp [radius_ofScalars_eq_top hc])).congr_deriv ?_
  rw [ofScalars_sum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [coeff_ofScalars, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-! ### The harmonic series `G w = ∑ Hₖ wᵏ / (k!)²` and its derivatives -/

/-- The coefficients `Hₖ / (k!)²`. -/
def besselK₀SeriesCoeff (k : ℕ) : ℂ := harmonic k / (k ! : ℂ) ^ 2

/-- The coefficients of the first derivative. -/
private def harmonicCoeff₁ (k : ℕ) : ℂ := (k + 1) * besselK₀SeriesCoeff (k + 1)

/-- The coefficients of the second derivative. -/
private def harmonicCoeff₂ (k : ℕ) : ℂ := (k + 1) * harmonicCoeff₁ (k + 1)

private theorem harmonic_le_self (k : ℕ) : harmonic k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [harmonic_succ, Nat.cast_add_one k]
    gcongr
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 k)

private theorem norm_besselK₀SeriesCoeff_le (k : ℕ) :
    ‖besselK₀SeriesCoeff k‖ ≤ k / (k ! : ℝ) ^ 2 := by
  have h0 : (0 : ℝ) ≤ harmonic k := by
    exact_mod_cast Finset.sum_nonneg fun i _ ↦ by positivity
  have h1 : (harmonic k : ℝ) ≤ k := by exact_mod_cast harmonic_le_self k
  rw [besselK₀SeriesCoeff, norm_div, norm_pow, norm_natCast, ← ofReal_ratCast, norm_real,
    Real.norm_of_nonneg h0]
  gcongr

private theorem norm_besselK₀SeriesCoeff_le_inv_factorial (k : ℕ) :
    ‖besselK₀SeriesCoeff k‖ ≤ (k ! : ℝ)⁻¹ := by
  refine (norm_besselK₀SeriesCoeff_le k).trans ?_
  have h : (k : ℝ) ≤ k ! := by exact_mod_cast Nat.self_le_factorial k
  rw [div_le_iff₀ (by positivity), sq, inv_mul_cancel_left₀ (by positivity)]
  exact h

private theorem norm_harmonicCoeff₁_le (k : ℕ) : ‖harmonicCoeff₁ k‖ ≤ (k ! : ℝ)⁻¹ ^ 2 := by
  rw [harmonicCoeff₁, norm_mul, ← Nat.cast_add_one, norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_besselK₀SeriesCoeff_le (k + 1))
    (by positivity)).trans_eq ?_
  rw [Nat.factorial_succ]
  push_cast
  field_simp

private theorem norm_harmonicCoeff₁_le_inv_factorial (k : ℕ) :
    ‖harmonicCoeff₁ k‖ ≤ (k ! : ℝ)⁻¹ := by
  refine (norm_harmonicCoeff₁_le k).trans (pow_le_of_le_one (by positivity) ?_ two_ne_zero)
  exact inv_le_one_of_one_le₀ (by exact_mod_cast k.factorial_pos)

private theorem norm_harmonicCoeff₂_le_inv_factorial (k : ℕ) :
    ‖harmonicCoeff₂ k‖ ≤ (k ! : ℝ)⁻¹ := by
  rw [harmonicCoeff₂, norm_mul, ← Nat.cast_add_one, norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_harmonicCoeff₁_le (k + 1)) (by positivity)).trans ?_
  have h : ((k + 1 : ℕ) : ℝ) * ((k + 1)! : ℝ)⁻¹ ^ 2 = (k ! : ℝ)⁻¹ * ((k + 1)! : ℝ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [h]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (k + 1).factorial_pos)

local notation "G" => ofScalarsSum (E := ℂ) besselK₀SeriesCoeff
local notation "G₁" => ofScalarsSum (E := ℂ) harmonicCoeff₁
local notation "G₂" => ofScalarsSum (E := ℂ) harmonicCoeff₂

private theorem hasDerivAt_G (w : ℂ) : HasDerivAt G (G₁ w) w :=
  hasDerivAt_ofScalarsSum norm_besselK₀SeriesCoeff_le_inv_factorial w

private theorem hasDerivAt_G₁ (w : ℂ) : HasDerivAt G₁ (G₂ w) w :=
  hasDerivAt_ofScalarsSum norm_harmonicCoeff₁_le_inv_factorial w

/-! ### The functions `Fᵤ` -/

private theorem hasDerivAt_F (u w : ℂ) : HasDerivAt F₀₁(u) (F₀₁(u + 1) w) w := by
  have h := hasDerivAt_regularizedHGFun (a := 0) (b := {u}) (z := w) (by simp)
  simpa using h

/-- The contiguity relation `F₁ = F₂ + w F₃`, i.e. the differential equation of `F₁`. -/
private theorem F_one_eq (w : ℂ) : F₀₁(1) w = F₀₁(2) w + w * F₀₁(3) w := by
  have h := regularizedHGFun_zero_singleton_eq_mul_add_mul 1 w
  norm_num at h
  exact h

private theorem F_coeff (m k : ℕ) :
    regularizedHGFunCoeff 0 {(m : ℂ) + 1} k = ((k ! : ℂ) * ((m + k)! : ℂ))⁻¹ := by
  have h : (m : ℂ) + 1 + k = ((m + k : ℕ) : ℂ) + 1 := by push_cast; ring
  simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton, h, Gamma_nat_eq_factorial, one_div]

private theorem hasSum_F (u w : ℂ) :
    HasSum (fun k ↦ regularizedHGFunCoeff 0 {u} k * w ^ k) (F₀₁(u) w) := by
  have h := (regularizedHGFunSeries 0 {u}).hasSum (x := w) (by simp)
  simp only [regularizedHGFunSeries, ofScalars_apply_eq, smul_eq_mul] at h
  exact h

private theorem F_apply_zero : F₀₁(1) 0 = 1 := by
  simp [regularizedHGFunCoeff]

/-- The inhomogeneous equation `w G'' + G' = G + F₂`, from `k² (Hₖ - Hₖ₋₁) = k`. -/
private theorem G_ode (w : ℂ) : w * G₂ w + G₁ w = G w + F₀₁(2) w := by
  have h₁ := hasSum_ofScalarsSum norm_harmonicCoeff₁_le_inv_factorial w
  -- the series of `w * G₂ w`, shifted so that it has the powers `w ^ k`
  have h₂ : HasSum (fun k : ℕ ↦ (k : ℂ) * harmonicCoeff₁ k * w ^ k) (w * G₂ w) := by
    have h := (hasSum_ofScalarsSum norm_harmonicCoeff₂_le_inv_factorial w).mul_left w
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine h.congr_fun fun k ↦ ?_
    rw [harmonicCoeff₂]
    push_cast
    ring
  have h₃ := (hasSum_ofScalarsSum norm_besselK₀SeriesCoeff_le_inv_factorial w).add (hasSum_F 2 w)
  refine (h₂.add h₁).unique (h₃.congr_fun fun k ↦ ?_)
  have hF := F_coeff 1 k
  rw [Nat.cast_one, one_add_one_eq_two, add_comm 1 k] at hF
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hk! : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [hF, harmonicCoeff₁, besselK₀SeriesCoeff, besselK₀SeriesCoeff, harmonic_succ,
    Nat.factorial_succ]
  push_cast
  field_simp

/-! ### `I₀` and `I₁` -/

private theorem besselI_zero_eq_F (z : ℂ) : besselI 0 z = F₀₁(1) ((z / 2) ^ 2) := by
  simp [besselI_def]

private theorem besselI_one_eq_F (z : ℂ) : besselI 1 z = z / 2 * F₀₁(2) ((z / 2) ^ 2) := by
  simp [besselI_def, one_add_one_eq_two]

@[dlmf 10.25.E2]
theorem besselI_zero_eq_tsum (z : ℂ) :
    besselI 0 z = ∑' k : ℕ, (z / 2) ^ (2 * k) / (k ! : ℂ) ^ 2 := by
  rw [besselI_zero_eq_F, ← (hasSum_F 1 _).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have h := F_coeff 0 k
  rw [Nat.cast_zero, zero_add, zero_add] at h
  rw [h, ← pow_mul, ← sq, inv_mul_eq_div]

theorem besselI_zero_zero : besselI 0 0 = 1 := by
  simp [besselI_zero]

theorem besselI_zero_neg (z : ℂ) : besselI 0 (-z) = besselI 0 z := by
  simp [besselI_zero_eq_F, neg_div]

/-- `I₀` takes real values on the real line, given by the real series. -/
theorem besselI_zero_ofReal (x : ℝ) :
    besselI 0 x = ((∑' k : ℕ, (x / 2) ^ (2 * k) / (k ! : ℝ) ^ 2 : ℝ) : ℂ) := by
  rw [besselI_zero_eq_tsum, ofReal_tsum]
  push_cast
  rfl

theorem besselI_zero_ofReal_im (x : ℝ) : (besselI 0 x).im = 0 := by
  rw [besselI_zero_ofReal, ofReal_im]

theorem one_le_besselI_zero_ofReal_re (x : ℝ) : 1 ≤ (besselI 0 x).re := by
  rw [besselI_zero_ofReal, ofReal_re]
  have hsum : Summable fun k : ℕ ↦ (x / 2) ^ (2 * k) / (k ! : ℝ) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial ((x / 2) ^ 2))
    · rw [pow_mul]; positivity
    · rw [pow_mul]
      gcongr
      exact le_self_pow₀ (by exact_mod_cast k.factorial_pos) two_ne_zero
  refine le_of_eq_of_le ?_ (hsum.le_tsum 0 fun k _ ↦ ?_)
  · simp
  · rw [pow_mul]; positivity

theorem besselI_zero_conj (z : ℂ) : besselI 0 (conj z) = conj (besselI 0 z) := by
  simp only [besselI_zero_eq_tsum, conj_tsum, map_div₀, map_pow, map_natCast, map_ofNat]

private theorem hasDerivAt_sq_half (z : ℂ) : HasDerivAt (fun z : ℂ ↦ (z / 2) ^ 2) (z / 2) z :=
  (((hasDerivAt_id' z).div_const 2).fun_pow 2).congr_deriv (by push_cast; ring)

/-- `I₀' = I₁`. -/
@[dlmf 10.29.E3]
theorem hasDerivAt_besselI_zero (z : ℂ) : HasDerivAt (besselI 0) (besselI 1 z) z := by
  rw [funext besselI_zero_eq_F, besselI_one_eq_F]
  refine ((hasDerivAt_F 1 _).comp z (hasDerivAt_sq_half z)).congr_deriv ?_
  rw [one_add_one_eq_two, mul_comm]

theorem differentiable_besselI_zero : Differentiable ℂ (besselI 0) :=
  fun z ↦ (hasDerivAt_besselI_zero z).differentiableAt

/-- `(z I₁)' = z I₀`. -/
@[dlmf 10.29.E2]
theorem hasDerivAt_mul_besselI_one (z : ℂ) :
    HasDerivAt (fun z ↦ z * besselI 1 z) (z * besselI 0 z) z := by
  simp_rw [besselI_one_eq_F, besselI_zero_eq_F]
  have hF := (hasDerivAt_F 2 _).comp z (hasDerivAt_sq_half z)
  refine ((hasDerivAt_id' z).fun_mul
    (((hasDerivAt_id' z).div_const 2).fun_mul hF)).congr_deriv ?_
  rw [F_one_eq, show (2 : ℂ) + 1 = 3 by norm_num, Function.comp_apply]
  ring

/-- The derivative of `I₁`, in the variable `w = (z / 2) ^ 2`. -/
private theorem hasDerivAt_besselI_one (z : ℂ) :
    HasDerivAt (besselI 1)
      (F₀₁(2) ((z / 2) ^ 2) / 2 + (z / 2) ^ 2 * F₀₁(3) ((z / 2) ^ 2)) z := by
  rw [funext besselI_one_eq_F]
  have hF := (hasDerivAt_F 2 _).comp z (hasDerivAt_sq_half z)
  refine (((hasDerivAt_id' z).div_const 2).fun_mul hF).congr_deriv ?_
  rw [show (2 : ℂ) + 1 = 3 by norm_num, Function.comp_apply]
  ring

@[dlmf 10.29.E1]
theorem two_mul_deriv_besselI_int (a : ℤ) (x : ℂ) :
    2 * deriv (besselI a) x = besselI (a - 1) x + besselI (a + 1) x := by
  have hd : deriv (besselI a) x = (-I) ^ a * (deriv (besselJ a) (x * I) * I) := by
    have hJ : HasDerivAt (besselJ a) (deriv (besselJ a) (x * I)) (x * I) :=
      (analyticAt_besselJ_int a _).differentiableAt.hasDerivAt
    have hcomp := (hJ.comp x (hasDerivAt_mul_const I)).const_mul ((-I) ^ (a : ℂ))
    rw [← cpow_intCast]
    exact (hcomp.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [besselI_int_eq_mul_besselJ, cpow_intCast])).deriv
  have h₁ : besselI (a - 1) x = (-I) ^ a * I * besselJ (a - 1) (x * I) := by
    rw [← Int.cast_one, ← Int.cast_sub, besselI_int_eq_mul_besselJ,
      zpow_sub_one₀ (neg_ne_zero.mpr I_ne_zero), inv_neg, inv_I, neg_neg]
  have h₂ : besselI (a + 1) x = (-I) ^ a * (-I) * besselJ (a + 1) (x * I) := by
    rw [← Int.cast_one, ← Int.cast_add, besselI_int_eq_mul_besselJ,
      zpow_add_one₀ (neg_ne_zero.mpr I_ne_zero)]
  rw [hd, h₁, h₂]
  linear_combination (-I) ^ a * I * two_mul_deriv_besselJ_int a (x * I)

/-- `I₀` satisfies the modified Bessel equation of order zero on the whole plane. -/
@[dlmf 10.25.E1]
theorem besselI_zero_differential_equation (z : ℂ) :
    z ^ 2 * deriv (deriv (besselI 0)) z + z * deriv (besselI 0) z - z ^ 2 * besselI 0 z = 0 := by
  have h₁ : deriv (besselI 0) = besselI 1 := funext fun z ↦ (hasDerivAt_besselI_zero z).deriv
  rw [h₁, (hasDerivAt_besselI_one z).deriv, besselI_one_eq_F, besselI_zero_eq_F, F_one_eq]
  ring

/-! ### The harmonic series in the variable `z` -/

/-- The series `∑ Hₖ (z / 2) ^ (2 k) / (k!)²` appearing in `K₀`. -/
def besselK₀Series (z : ℂ) : ℂ := ofScalarsSum (E := ℂ) besselK₀SeriesCoeff ((z / 2) ^ 2)

private theorem besselK₀Series_eq (z : ℂ) : besselK₀Series z = G ((z / 2) ^ 2) := rfl

theorem besselK₀Series_eq_tsum (z : ℂ) :
    besselK₀Series z = ∑' k : ℕ, (harmonic k : ℂ) * (z / 2) ^ (2 * k) / (k ! : ℂ) ^ 2 := by
  rw [besselK₀Series_eq,
    ← (hasSum_ofScalarsSum norm_besselK₀SeriesCoeff_le_inv_factorial _).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [besselK₀SeriesCoeff, pow_mul, div_mul_eq_mul_div]

theorem besselK₀Series_zero : besselK₀Series 0 = 0 := by
  simp [besselK₀Series_eq, besselK₀SeriesCoeff]

theorem besselK₀Series_neg (z : ℂ) : besselK₀Series (-z) = besselK₀Series z := by
  simp [besselK₀Series_eq, neg_div]

theorem besselK₀Series_ofReal (x : ℝ) : besselK₀Series x =
    ((∑' k : ℕ, (harmonic k : ℝ) * (x / 2) ^ (2 * k) / (k ! : ℝ) ^ 2 : ℝ) : ℂ) := by
  rw [besselK₀Series_eq_tsum, ofReal_tsum]
  push_cast
  rfl

theorem besselK₀Series_conj (z : ℂ) : besselK₀Series (conj z) = conj (besselK₀Series z) := by
  simp only [besselK₀Series_eq_tsum, conj_tsum, map_div₀, map_mul, map_pow, map_natCast,
    map_ofNat, map_ratCast]

private theorem hasDerivAt_besselK₀Series (z : ℂ) :
    HasDerivAt besselK₀Series (z / 2 * G₁ ((z / 2) ^ 2)) z := by
  refine ((hasDerivAt_G _).comp z (hasDerivAt_sq_half z)).congr_deriv ?_
  rw [mul_comm]

theorem differentiable_besselK₀Series : Differentiable ℂ besselK₀Series :=
  fun z ↦ (hasDerivAt_besselK₀Series z).differentiableAt

theorem analyticAt_besselK₀Series (z : ℂ) : AnalyticAt ℂ besselK₀Series z :=
  differentiable_besselK₀Series.analyticAt z

private theorem deriv_besselK₀Series :
    deriv besselK₀Series = fun z ↦ z / 2 * G₁ ((z / 2) ^ 2) :=
  funext fun z ↦ (hasDerivAt_besselK₀Series z).deriv

private theorem hasDerivAt_deriv_besselK₀Series (z : ℂ) :
    HasDerivAt (deriv besselK₀Series)
      (G₁ ((z / 2) ^ 2) / 2 + (z / 2) ^ 2 * G₂ ((z / 2) ^ 2)) z := by
  rw [deriv_besselK₀Series]
  have hG := (hasDerivAt_G₁ _).comp z (hasDerivAt_sq_half z)
  refine (((hasDerivAt_id' z).div_const 2).fun_mul hG).congr_deriv ?_
  rw [Function.comp_apply]
  ring

/-- `(z S')' - z S = 2 I₁`, where `S` is `besselK₀Series`. -/
theorem hasDerivAt_mul_deriv_besselK₀Series (z : ℂ) :
    HasDerivAt (fun z ↦ z * deriv besselK₀Series z)
      (z * besselK₀Series z + 2 * besselI 1 z) z := by
  refine ((hasDerivAt_id' z).fun_mul (hasDerivAt_deriv_besselK₀Series z)).congr_deriv ?_
  rw [deriv_besselK₀Series, besselI_one_eq_F, besselK₀Series_eq]
  linear_combination z * G_ode ((z / 2) ^ 2)

theorem besselK₀Series_differential_equation (z : ℂ) :
    z ^ 2 * deriv (deriv besselK₀Series) z + z * deriv besselK₀Series z -
      z ^ 2 * besselK₀Series z = 2 * z * besselI 1 z := by
  rw [(hasDerivAt_deriv_besselK₀Series z).deriv, deriv_besselK₀Series, besselI_one_eq_F,
    besselK₀Series_eq]
  linear_combination z ^ 2 * G_ode ((z / 2) ^ 2)

/-! ### `K₀` -/

/-- The modified Bessel function of the second kind `K₀`, with the principal branch. -/
@[dlmf 10.31.E2]
def besselK₀ (z : ℂ) : ℂ := -(log (z / 2) + γ) * besselI 0 z + besselK₀Series z

private theorem half_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : z / 2 ∈ slitPlane := by
  simpa [slitPlane] using hz

theorem analyticAt_besselK₀ {z : ℂ} (hz : z ∈ slitPlane) : AnalyticAt ℂ besselK₀ z := by
  have hlog : AnalyticAt ℂ (fun z : ℂ ↦ log (z / 2)) z :=
    (analyticAt_id.div_const).clog (half_mem_slitPlane hz)
  exact ((hlog.add analyticAt_const).neg.mul (differentiable_besselI_zero.analyticAt z)).add
    (analyticAt_besselK₀Series z)

/-- `K₀` is analytic on the slit plane. -/
theorem analyticOnNhd_besselK₀ : AnalyticOnNhd ℂ besselK₀ slitPlane :=
  fun _ hz ↦ analyticAt_besselK₀ hz

theorem differentiableOn_besselK₀ : DifferentiableOn ℂ besselK₀ slitPlane :=
  analyticOnNhd_besselK₀.differentiableOn

private theorem hasDerivAt_log_half_add {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z : ℂ ↦ log (z / 2) + γ) z⁻¹ z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  refine ((((hasDerivAt_id' z).div_const 2).clog (half_mem_slitPlane hz)).add_const
    (γ : ℂ)).congr_deriv ?_
  field_simp

theorem hasDerivAt_besselK₀ {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt besselK₀
      (-(besselI 0 z / z) - (log (z / 2) + γ) * besselI 1 z + deriv besselK₀Series z) z := by
  refine (((hasDerivAt_log_half_add hz).fun_neg.fun_mul (hasDerivAt_besselI_zero z)).fun_add
    (differentiable_besselK₀Series z).hasDerivAt).congr_deriv ?_
  ring

/-- `K₀` satisfies the modified Bessel equation of order zero on the slit plane. -/
@[dlmf 10.25.E1]
theorem besselK₀_differential_equation {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv besselK₀) z + z * deriv besselK₀ z - z ^ 2 * besselK₀ z = 0 := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have heq : deriv besselK₀ =ᶠ[𝓝 z] fun z ↦
      -(besselI 0 z * z⁻¹) - (log (z / 2) + γ) * besselI 1 z + deriv besselK₀Series z := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with y hy
    rw [(hasDerivAt_besselK₀ hy).deriv, div_eq_mul_inv]
  have h₂ := (((hasDerivAt_besselI_zero z).fun_mul (hasDerivAt_inv hz0)).fun_neg.fun_sub
    ((hasDerivAt_log_half_add hz).fun_mul (hasDerivAt_besselI_one z))).fun_add
    (hasDerivAt_deriv_besselK₀Series z)
  rw [heq.deriv_eq, h₂.deriv, heq.eq_of_nhds, deriv_besselK₀Series, besselK₀,
    besselK₀Series_eq, besselI_one_eq_F, besselI_zero_eq_F, F_one_eq]
  have hG := G_ode ((z / 2) ^ 2)
  dsimp only
  -- name the values of the series, so that `field_simp` leaves their arguments alone
  generalize F₀₁(2) ((z / 2) ^ 2) = f₂ at hG ⊢
  generalize F₀₁(3) ((z / 2) ^ 2) = f₃
  generalize G ((z / 2) ^ 2) = g at hG ⊢
  generalize G₁ ((z / 2) ^ 2) = g₁ at hG ⊢
  generalize G₂ ((z / 2) ^ 2) = g₂ at hG ⊢
  field_simp
  linear_combination 4 * z ^ 2 * hG

/-! ### Reality -/

/-- `K₀` takes real values on the positive real axis. -/
theorem besselK₀_ofReal {x : ℝ} (hx : 0 < x) : besselK₀ x =
    ((-(Real.log (x / 2) + γ) * (∑' k : ℕ, (x / 2) ^ (2 * k) / (k ! : ℝ) ^ 2) +
      ∑' k : ℕ, (harmonic k : ℝ) * (x / 2) ^ (2 * k) / (k ! : ℝ) ^ 2 : ℝ) : ℂ) := by
  have hlog : log ((x : ℂ) / 2) = (Real.log (x / 2) : ℂ) := by
    rw [ofReal_log (by positivity)]
    push_cast
    rfl
  rw [besselK₀, hlog, besselI_zero_ofReal, besselK₀Series_ofReal]
  push_cast
  rfl

theorem besselK₀_ofReal_im {x : ℝ} (hx : 0 < x) : (besselK₀ x).im = 0 := by
  rw [besselK₀_ofReal hx, ofReal_im]

theorem besselK₀_conj {z : ℂ} (hz : z ∈ slitPlane) : besselK₀ (conj z) = conj (besselK₀ z) := by
  have harg : (z / 2).arg ≠ π := slitPlane_arg_ne_pi (half_mem_slitPlane hz)
  have hlog : log (conj z / 2) = conj (log (z / 2)) := by
    rw [← log_conj _ harg, map_div₀, map_ofNat]
  simp only [besselK₀, hlog, besselI_zero_conj, besselK₀Series_conj, map_add, map_mul, map_neg,
    conj_ofReal]

/-! ### Analytic continuation -/

private theorem besselK₀_neg_eq {w c : ℂ} (h : log (-w / 2) = log (w / 2) + c) :
    besselK₀ (-w) = besselK₀ w - c * besselI 0 w := by
  rw [besselK₀, besselK₀, h, besselI_zero_neg, besselK₀Series_neg]
  ring

/-- Analytic continuation from the upper half-plane: `K₀(−w) = K₀(w) + πi I₀(w)` for `im w > 0`.
-/
@[dlmf 10.34.E2]
theorem besselK₀_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    besselK₀ (-w) = besselK₀ w + π * I * besselI 0 w := by
  have h : log (-w / 2) = log (w / 2) + -(π * I) := by
    have him : 0 < (w / 2).im := by simpa using hw
    rw [neg_div, log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos him]
    push_cast
    ring
  rw [besselK₀_neg_eq h]
  ring

/-- Analytic continuation from the lower half-plane: `K₀(−w) = K₀(w) − πi I₀(w)` for `im w < 0`.
-/
@[dlmf 10.34.E2]
theorem besselK₀_neg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    besselK₀ (-w) = besselK₀ w - π * I * besselI 0 w := by
  have h : log (-w / 2) = log (w / 2) + π * I := by
    have him : (w / 2).im < 0 := by
      rw [div_ofNat_im]
      exact div_neg_of_neg_of_pos hw two_pos
    rw [neg_div, log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg him]
    push_cast
    ring
  exact besselK₀_neg_eq h

/-! ### The Wronskian -/

/-- The entire function `I₀² + z (I₀' S - I₀ S')`, written in `w = (z / 2) ^ 2`, is `1`. -/
private theorem wronskian_aux (w : ℂ) :
    F₀₁(1) w ^ 2 + 2 * w * (F₀₁(2) w * G w - F₀₁(1) w * G₁ w) = 1 := by
  set E : ℂ → ℂ := fun w ↦ F₀₁(1) w ^ 2 + 2 * w * (F₀₁(2) w * G w - F₀₁(1) w * G₁ w)
    with hE
  have hderiv (w : ℂ) : HasDerivAt E 0 w := by
    have h₁ : HasDerivAt F₀₁(1) (F₀₁(2) w) w := by
      simpa [one_add_one_eq_two] using hasDerivAt_F 1 w
    have h₂ : HasDerivAt F₀₁(2) (F₀₁(3) w) w := by
      simpa [show (2 : ℂ) + 1 = 3 by norm_num] using hasDerivAt_F 2 w
    refine ((h₁.fun_pow 2).fun_add (((hasDerivAt_id' w).const_mul 2).fun_mul
      ((h₂.fun_mul (hasDerivAt_G w)).fun_sub (h₁.fun_mul (hasDerivAt_G₁ w))))).congr_deriv ?_
    push_cast
    linear_combination (-2 * G w) * F_one_eq w - 2 * F₀₁(1) w * G_ode w
  have h0 : E 0 = 1 := by simp only [hE, F_apply_zero, mul_zero, zero_mul, add_zero, one_pow]
  exact (is_const_of_deriv_eq_zero (fun w ↦ (hderiv w).differentiableAt)
    (fun w ↦ (hderiv w).deriv) w 0).trans h0

/-- The Wronskian `I₀' K₀ - I₀ K₀' = 1 / z`. -/
@[dlmf 10.28.E2]
theorem besselI_zero_besselK₀_wronskian {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselI 0) z * besselK₀ z - besselI 0 z * deriv besselK₀ z = 1 / z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  rw [(hasDerivAt_besselI_zero z).deriv, (hasDerivAt_besselK₀ hz).deriv, deriv_besselK₀Series,
    besselK₀, besselK₀Series_eq, besselI_one_eq_F, besselI_zero_eq_F]
  have hW := wronskian_aux ((z / 2) ^ 2)
  dsimp only
  rw [show 2 * (z / 2) ^ 2 = z ^ 2 / 2 by ring] at hW
  generalize F₀₁(1) ((z / 2) ^ 2) = f₁ at hW ⊢
  generalize F₀₁(2) ((z / 2) ^ 2) = f₂ at hW ⊢
  generalize G ((z / 2) ^ 2) = g at hW ⊢
  generalize G₁ ((z / 2) ^ 2) = g₁ at hW ⊢
  field_simp
  linear_combination 2 * hW

/-! ### Behaviour at the origin -/

private theorem tendsto_log_mul_self : Tendsto (fun z : ℂ ↦ log z * z) (𝓝 0) (𝓝 0) := by
  have hbound (z : ℂ) : ‖log z * z‖ ≤ |‖z‖ * Real.log ‖z‖| + π * ‖z‖ := by
    have hlog : ‖log z‖ ≤ |Real.log ‖z‖| + π := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [log_re, log_im]
      gcongr
      exact abs_arg_le_pi z
    rw [norm_mul, abs_mul, abs_norm, mul_comm ‖z‖, ← add_mul]
    exact mul_le_mul_of_nonneg_right hlog (norm_nonneg z)
  refine squeeze_zero_norm hbound ?_
  have h : Continuous fun z : ℂ ↦ |‖z‖ * Real.log ‖z‖| + π * ‖z‖ :=
    ((Real.continuous_mul_log.comp continuous_norm).abs).add (continuous_norm.const_mul π)
  simpa using h.tendsto 0

/-- `K₀ z = -(log (z / 2) + γ) + o(1)` as `z → 0`. -/
@[dlmf 10.30.E3]
theorem tendsto_besselK₀_add_log :
    Tendsto (fun z ↦ besselK₀ z + (log (z / 2) + γ)) (𝓝[slitPlane] 0) (𝓝 0) := by
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  -- `F₁ w - 1 = w * h w` with `h` continuous at `0`
  set h : ℂ → ℂ := dslope F₀₁(1) 0 with hh
  have hFh (w : ℂ) : F₀₁(1) w = 1 + w * h w := by
    have := sub_smul_dslope F₀₁(1) 0 w
    rw [sub_zero, smul_eq_mul, F_apply_zero, ← hh] at this
    rw [this]
    ring
  have hcont : ContinuousAt h 0 :=
    continuousAt_dslope_same.mpr (hasDerivAt_F 1 0).differentiableAt
  have heq (z : ℂ) : besselK₀ z + (log (z / 2) + γ) =
      -((log (z / 2) + γ) * (z / 2)) * (z / 2 * h ((z / 2) ^ 2)) + besselK₀Series z := by
    rw [besselK₀, besselI_zero_eq_F, hFh]
    ring
  simp only [heq]
  have hhalf : Tendsto (fun z : ℂ ↦ z / 2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).div_const 2
  have h₁ : Tendsto (fun z : ℂ ↦ (log (z / 2) + γ) * (z / 2)) (𝓝 0) (𝓝 0) := by
    simpa [add_mul, Function.comp_def] using
      (tendsto_log_mul_self.comp hhalf).add (hhalf.const_mul (γ : ℂ))
  have h₂ : Tendsto (fun z : ℂ ↦ z / 2 * h ((z / 2) ^ 2)) (𝓝 0) (𝓝 0) := by
    have hw : Tendsto (fun z : ℂ ↦ (z / 2) ^ 2) (𝓝 0) (𝓝 0) := by simpa using hhalf.pow 2
    simpa [Function.comp_def] using hhalf.mul (hcont.tendsto.comp hw)
  have h₃ : Tendsto besselK₀Series (𝓝 0) (𝓝 0) := by
    simpa [besselK₀Series_zero] using (differentiable_besselK₀Series 0).continuousAt.tendsto
  simpa using (h₁.neg.mul h₂).add h₃

theorem tendsto_besselK₀_ofReal_add_log :
    Tendsto (fun x : ℝ ↦ besselK₀ x + (Real.log (x / 2) + γ)) (𝓝[>] 0) (𝓝 0) := by
  have hmap : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (𝓝[slitPlane] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using ofReal_mem_slitPlane.mpr hx
  refine (tendsto_besselK₀_add_log.comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Function.comp_apply, ofReal_log (by positivity : 0 ≤ x / 2), ofReal_div, ofReal_ofNat]

end Complex
