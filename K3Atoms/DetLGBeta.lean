module

public import Mathlib
public import K3Atoms.SliceBetaPeriods

/-!
# The constant `C` as a Beta period (Step 5 of Theorem `thm:det-lg`)

Step 5 of the proof of Theorem `thm:det-lg` (v3, App. `app:det-lg`) closes the
trajectory of the strip at infinity and shrinks the closed curve onto `[−i, 0]`; on the right-hand
side, `ξ = −it`, the branch of `√f` is `e^{−iπ/4} √(t(1 − t²))`, both sides contribute equally,
and
`−C = 2∫₀¹ e^{−iπ/4} √(t(1 − t²)) (−i) dt = e^{−3iπ/4} β`, `β = B(3/4, 3/2)`,
so that `−uC = Z₀(γ₋)(a) = −β e^{iπ/4} a^{5/4}` (eq. `eq:det-singlecycle`). The contour
deformation is geometric; the evaluation of the shrunk integral is proved here, from the Beta
integral `2∫₀¹ √(t(1 − t²)) dt = B(3/4, 3/2)` (eq. `eq:beta-period`;
`K3Atoms.SliceBetaPeriods.integral_beta_sqrt`).

## Main results

* `exp_neg_pi_div_four_mul_neg_I`: `e^{−iπ/4}(−i) = e^{−3iπ/4}`;
* `two_integral_beta_sqrt`: `2∫₀¹ √(t(1 − t²)) dt = B(3/4, 3/2)`;
* `contour_beta`: `2∫₀¹ e^{−iπ/4} √(t(1 − t²)) (−i) dt = e^{−3iπ/4} B(3/4, 3/2)`;
* `exp_neg_three_pi_div_four_mul`: `e^{−3iπ/4} β = −β e^{iπ/4}` (the printed form of `Z₀(γ₋)`).

## References

* arXiv:2608.12191 (v3), eqs. `eq:beta-period`, `eq:det-singlecycle`; App. `app:det-lg` (Theorem
  `thm:det-lg`, Step 5)
-/

@[expose] public section

namespace K3Atoms.DetLG

open Complex

/-- The phase of Step 5: `e^{−iπ/4}(−i) = e^{−3iπ/4}`.

v3: beyond (cf. eq:det-singlecycle, l. 5339) -/
theorem exp_neg_pi_div_four_mul_neg_I :
    exp (-(Real.pi / 4) * I) * (-I) = exp (-(3 * Real.pi / 4) * I) := by
  have h : exp (-(3 * Real.pi / 4) * I) = exp (-(Real.pi / 4) * I) * exp (-(Real.pi / 2 * I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

/-- **The Beta integral** (eq. `eq:beta-period` at `s = 1`): `2∫₀¹ √(t(1 − t²)) dt = B(3/4, 3/2)`.

v3: eq:beta-period, l. 4305 -/
theorem two_integral_beta_sqrt :
    2 * ((∫ t in (0 : ℝ)..1, √(t * (1 - t ^ 2)) : ℝ) : ℂ) = betaIntegral (3 / 4) (3 / 2) := by
  rw [SliceBetaPeriods.integral_beta_sqrt]; ring

/-- **The shrunk contour integral of Step 5**:
`2∫₀¹ e^{−iπ/4} √(t(1 − t²)) (−i) dt = e^{−3iπ/4} β`, `β = B(3/4, 3/2)`.

v3: beyond (cf. eq:beta-period, l. 4305; eq:det-singlecycle, l. 5339) -/
theorem contour_beta :
    2 * ∫ t in (0 : ℝ)..1, exp (-(Real.pi / 4) * I) * (√(t * (1 - t ^ 2)) : ℂ) * (-I) =
      exp (-(3 * Real.pi / 4) * I) * betaIntegral (3 / 4) (3 / 2) := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, ← two_integral_beta_sqrt,
    ← exp_neg_pi_div_four_mul_neg_I]
  ring

/-- `e^{−3iπ/4} β = −β e^{iπ/4}`: the value of Step 5 is the printed `Z₀(γ₋)/a^{5/4}`
(eq. `eq:det-singlecycle`).

v3: beyond (cf. eq:det-singlecycle, l. 5339) -/
theorem exp_neg_three_pi_div_four_mul (β : ℂ) :
    exp (-(3 * Real.pi / 4) * I) * β = -(β * exp (Real.pi / 4 * I)) := by
  have h : exp (-(3 * Real.pi / 4) * I) = exp (Real.pi / 4 * I) * exp (-(Real.pi * I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

end K3Atoms.DetLG
