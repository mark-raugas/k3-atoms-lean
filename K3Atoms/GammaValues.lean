module

public import Mathlib
public import K3Atoms.SpecialValues

/-!
# Beta and Gamma special values

Supports the determinant computations of arXiv:2608.12191 (v3) with special values of the Beta and
Gamma functions.

## Main definitions

* `y00`, `y01`: the Gamma-function values of `y₀(0)` and `y₀′(0)`.

## Main results

* the Beta identity `B(1/4, 1/2) B(3/4, 1/2) = 4π` in the check of eq. `eq:app-symp` at the
  lemniscatic point `b = 0` (`app:det`, "the Beta identity is the Legendre relation at this point"):
  `beta_quarter_mul_beta_three_quarter`;
* the closed form at `a = 0` used in §`subsec:det-numerics` (`y₀(0) = Γ(1/5) 5^{1/5}/√(5π)`,
  `y₀′(0) = Γ(−1/5) 5^{−1/5}/√(5π)`), and the value of eq. `eq:det-D0` (§`subsec:det-zeta`):
  `y00_mul_y01` gives `y₀(0) y₀′(0) = −1/sin(π/5)` (reflection formula and
  `Γ(4/5) = −(1/5)Γ(−1/5)`), and `D0_from_gamma` gives
  `(ω^{−2} − 1) y₀(0) y₀′(0) = (1 − ω^{−2})/sin(π/5) = 4cos(π/5) e^{iπ/10}`, whose modulus `2φ`,
  imaginary part `1` and argument `π/10` are `SpecialValues.norm_D00_eq_two_goldenRatio`,
  `im_D00`, `arg_D00`.

## Implementation notes

What is not formalised: that `y₀(0)`, `y₀′(0)` are these Gamma values (Sibuya's subdominant
solution `y₀ ∝ x^{1/2} K_{1/5}(2x^{5/2}/5)`); they enter as the definitions `y00`, `y01`.

## References

* arXiv:2608.12191 (v3), eqs. `eq:app-symp`, `eq:det-D0`; §§`subsec:det-numerics`,
  `subsec:det-zeta`; `app:det`
* Sibuya (the subdominant solution `y₀`)
-/

@[expose] public section

namespace K3Atoms.GammaValues

open Complex
open scoped Real

theorem Gamma_quarter_ne_zero : Gamma (1 / 4 : ℂ) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by norm_num)

theorem Gamma_three_quarter_ne_zero : Gamma (3 / 4 : ℂ) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by norm_num)

theorem Gamma_one_half_sq : Gamma (1 / 2 : ℂ) ^ 2 = π := by
  rw [Gamma_one_half_eq, ← cpow_natCast, ← cpow_mul]
  · norm_num
  · simp [Complex.log_im, Complex.arg_ofReal_of_nonneg Real.pi_pos.le, Real.pi_pos]
  · simp [Complex.log_im, Complex.arg_ofReal_of_nonneg Real.pi_pos.le, Real.pi_pos.le]

/-- **The Beta identity**: `B(1/4, 1/2) · B(3/4, 1/2) = 4π`.

v3: eq:app-symp, l. 6849; l. 6882–6885 -/
theorem beta_quarter_mul_beta_three_quarter :
    betaIntegral (1 / 4) (1 / 2) * betaIntegral (3 / 4) (1 / 2) = 4 * π := by
  have h1 := Gamma_mul_Gamma_eq_betaIntegral (s := 1 / 4) (t := 1 / 2) (by norm_num) (by norm_num)
  have h2 := Gamma_mul_Gamma_eq_betaIntegral (s := 3 / 4) (t := 1 / 2) (by norm_num) (by norm_num)
  have h5 : Gamma (5 / 4 : ℂ) = 1 / 4 * Gamma (1 / 4) := by
    have := Gamma_add_one (1 / 4 : ℂ) (by norm_num)
    rw [show (1 / 4 : ℂ) + 1 = 5 / 4 by norm_num] at this
    exact this
  have e1 : (1 / 4 : ℂ) + 1 / 2 = 3 / 4 := by norm_num
  have e2 : (3 / 4 : ℂ) + 1 / 2 = 5 / 4 := by norm_num
  rw [e1] at h1
  rw [e2, h5] at h2
  have hq := Gamma_quarter_ne_zero
  have h3q := Gamma_three_quarter_ne_zero
  have hB1 : betaIntegral (1 / 4) (1 / 2) = Gamma (1 / 4) * Gamma (1 / 2) / Gamma (3 / 4) := by
    rw [eq_div_iff h3q]; linear_combination -h1
  have hB2 : betaIntegral (3 / 4) (1 / 2) = 4 * Gamma (3 / 4) * Gamma (1 / 2) / Gamma (1 / 4) := by
    rw [eq_div_iff hq]; linear_combination -4 * h2
  rw [hB1, hB2]
  field_simp
  exact Gamma_one_half_sq

/-- `y₀(0) = Γ(1/5) 5^{1/5}/√(5π)`.

v3: l. 5142–5144 -/
noncomputable def y00 : ℂ := Gamma (1 / 5) * ((5 : ℝ) ^ (1 / 5 : ℝ) : ℝ) / (√(5 * π) : ℝ)

/-- `y₀′(0) = Γ(−1/5) 5^{−1/5}/√(5π)`.

v3: l. 5142–5144 -/
noncomputable def y01 : ℂ := Gamma (-1 / 5) * ((5 : ℝ) ^ (-1 / 5 : ℝ) : ℝ) / (√(5 * π) : ℝ)

theorem Gamma_neg_fifth : Gamma (-1 / 5 : ℂ) = -5 * Gamma (4 / 5) := by
  have := Gamma_add_one (-1 / 5 : ℂ) (by norm_num)
  rw [show (-1 / 5 : ℂ) + 1 = 4 / 5 by norm_num] at this
  rw [this]; ring

theorem sin_pi_div_five_ne_zero : (Real.sin (π / 5) : ℂ) ≠ 0 := by
  have : 0 < Real.sin (π / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  exact_mod_cast this.ne'

/-- `y₀(0) y₀′(0) = −1/sin(π/5)`.

v3: l. 5667–5669 -/
theorem y00_mul_y01 : y00 * y01 = -1 / (Real.sin (π / 5) : ℂ) := by
  have hrefl := Gamma_mul_Gamma_one_sub (1 / 5 : ℂ)
  rw [show (1 : ℂ) - 1 / 5 = 4 / 5 by norm_num] at hrefl
  have hsin : Complex.sin (π * (1 / 5)) = (Real.sin (π / 5) : ℂ) := by
    rw [ofReal_sin]; push_cast; ring_nf
  rw [hsin] at hrefl
  have hpow : ((5 : ℝ) ^ (1 / 5 : ℝ)) * ((5 : ℝ) ^ (-1 / 5 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hsq : (√(5 * π)) ^ 2 = 5 * π := Real.sq_sqrt (by positivity)
  have hsqC : ((√(5 * π) : ℝ) : ℂ) ^ 2 = 5 * π := by exact_mod_cast hsq
  have hsqne : ((√(5 * π) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < √(5 * π) := Real.sqrt_pos.mpr (by positivity)
    exact_mod_cast this.ne'
  have hpowC : (((5 : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ) * (((5 : ℝ) ^ (-(1 / 5) : ℝ) : ℝ) : ℂ) = 1 := by
    rw [show (-(1 / 5) : ℝ) = -1 / 5 by norm_num]; exact_mod_cast hpow
  have hs := sin_pi_div_five_ne_zero
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold y00 y01
  rw [Gamma_neg_fifth]
  field_simp
  have hrefl' : Gamma (1 / 5) * Gamma (4 / 5) * (Real.sin (π / 5) : ℂ) = π := by
    rw [hrefl]; field_simp
  linear_combination (-5 * (((5 : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ) * (((5 : ℝ) ^ (-(1 / 5) : ℝ) : ℝ) : ℂ))
    * hrefl' + (-5 * (π : ℂ)) * hpowC + hsqC

/-- `(ω^{−2} − 1) y₀(0) y₀′(0) = 4cos(π/5) e^{iπ/10}` (`= D00`, eq. `eq:det-D0`).

v3: eq:det-D0, l. 5658 -/
theorem D0_from_gamma : (SpecialValues.ω ^ (-2 : ℤ) - 1) * (y00 * y01) = SpecialValues.D00 := by
  rw [y00_mul_y01, ← SpecialValues.bessel_form]
  field_simp
  ring

end K3Atoms.GammaValues
