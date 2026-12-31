module

public import Mathlib

/-!
# Circle integrals under the point reflection `z ↦ 2c − z` (Mathlib candidate)

The point reflection through the centre maps the circle `C(c, R)` onto itself, preserving the
orientation (it is the rotation by `π`); since `d(2c − z) = −dz`,
`∮ z in C(c, R), f (2c − z) = −∮ z in C(c, R), f z`.

Used in arXiv:2608.12191 (v3), App. `app:det` (v3: beyond (cf. eq:app-symp, l. 6849)), through
`K3Atoms.LegendreMonodromy` (reversing the orientation label of a pair of roots).

## Main results

* `integral_comp_reflect`: `∮ z in C(c, R), f (2c − z) = −∮ z in C(c, R), f z`;
* `integral_comp_neg`: for `c = 0`, `∮ f(−z) dz = −∮ f(z) dz`;
* `integral_neg`: `∮ (−f) = −∮ f`.

## Implementation notes

Intended Mathlib names: `circleIntegral.integral_comp_reflect`,
`circleIntegral.integral_comp_neg`, `circleIntegral.integral_neg`. No integrability hypothesis is
needed: both sides are interval integrals over a period of the same periodic integrand, shifted by
`π`.

## References

* arXiv:2608.12191 (v3), App. `app:det`
-/

@[expose] public section

open Complex Set MeasureTheory intervalIntegral
open scoped Real

namespace K3Atoms.CircleReflect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `∮ (−f) = −∮ f` (not in Mathlib, which has `integral_const_mul`, `integral_smul_const`).

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem integral_neg (f : ℂ → E) (c : ℂ) (R : ℝ) :
    (∮ z in C(c, R), -f z) = -∮ z in C(c, R), f z := by
  simp only [circleIntegral, smul_neg, intervalIntegral.integral_neg]

/-- `circleMap c R (θ + π) = 2c − circleMap c R θ`. -/
theorem circleMap_add_pi (c : ℂ) (R θ : ℝ) : circleMap c R (θ + π) = 2 * c - circleMap c R θ := by
  simp only [circleMap, ofReal_add, add_mul, Complex.exp_add, exp_pi_mul_I]
  ring

/-- **Point reflection in a circle integral**: `∮ z in C(c, R), f (2c − z) = −∮ z in C(c, R), f z`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem integral_comp_reflect (f : ℂ → E) (c : ℂ) (R : ℝ) :
    (∮ z in C(c, R), f (2 * c - z)) = -∮ z in C(c, R), f z := by
  set h : ℝ → E := fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ) with hh
  have hper : Function.Periodic h (2 * π) := fun θ ↦ by
    simp only [hh, deriv_circleMap, periodic_circleMap c R θ, periodic_circleMap 0 R θ]
  have hpt : ∀ θ : ℝ, deriv (circleMap c R) θ • f (2 * c - circleMap c R θ) = -h (θ + π) := by
    intro θ
    simp only [hh, deriv_circleMap, ← circleMap_add_pi]
    rw [show circleMap 0 R (θ + π) = -circleMap 0 R θ by
      rw [circleMap_add_pi]; simp [circleMap]]
    rw [← neg_smul]
    congr 1
    ring
  simp only [circleIntegral]
  rw [intervalIntegral.integral_congr (g := fun θ ↦ -h (θ + π)) (fun θ _ ↦ hpt θ),
    intervalIntegral.integral_neg, intervalIntegral.integral_comp_add_right h π, zero_add,
    show 2 * π + π = π + 2 * π by ring, hper.intervalIntegral_add_eq π 0, zero_add]

/-- **`∮ f(−z) dz = −∮ f(z) dz`** over a circle centred at `0`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem integral_comp_neg (f : ℂ → E) (R : ℝ) :
    (∮ z in C(0, R), f (-z)) = -∮ z in C(0, R), f z := by
  have := integral_comp_reflect f 0 R
  simp only [mul_zero, zero_sub] at this
  exact this

end K3Atoms.CircleReflect
