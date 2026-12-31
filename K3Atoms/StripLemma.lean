module

public import Mathlib

/-!
# Lemma `lem:det-strip`: the arithmetic core of the proof

Supports, in arXiv:2608.12191 (v3), the proof of Lemma `lem:det-strip`
(v3: lem:det-strip, l. 5717). Excluding phase-0 saddle connections between `±i√a` needs more than
a single relative period, since relative periods depend on the path (the path crossing the negative
axis has a *real* period). The proof uses two facts, whose real-variable cores are proved here.

## Main results

* between `0` and `±i√a`, every relative period has imaginary part
  `(β a^{5/4}/√2)(±½ + k)`, `k ∈ ℤ`, never zero (`im_period_ne_zero`);
* for `x₀ < 0`, `Im ∫_{i√a}^{x₀} √Q₀ dx = ∓(β a^{5/4}/(2√2) + ∫_{x₀}^0 √|Q₀| dx)`, which never
  vanishes because it is a positive constant plus the integral of a nonnegative function
  (`strip_im_ne_zero`).

## Implementation notes

The contour computations that produce these two expressions (the branch of `√Q₀`, the complex
line integrals, `β = B(3/4, 3/2)`) are in `K3Atoms.StripContour`, which applies both results to
actual integrals: along every edge walk between `0` and `±i√a` (a lift of a path through the
edges `[0, ±i√a]`, on either sheet), and along the path `i√a → 0 → x₀` with the branch continued
through the upper half-plane (and its conjugate).

Not formalized: that every path on the Riemann surface is homotopic to such an edge walk and that
a phase-0 trajectory gives the same integral as the model path (homotopy invariance, Cauchy's
theorem), and the trajectory topology (where the Stokes curves end, existence of the strip domain,
the hypotheses of the cited existence theorem). Those stay in the paper, with a numerical check
of the configuration that is not part of this library.

## References

* arXiv:2608.12191 (v3), Lemma `lem:det-strip`
-/

@[expose] public section

namespace K3Atoms.StripLemma

/-- `±½ + k ≠ 0` for every integer `k`. -/
theorem half_add_int_ne_zero (k : ℤ) (s : ℝ) (hs : s = 1 / 2 ∨ s = -1 / 2) : s + k ≠ 0 := by
  intro h
  have h2 : (2 * s) + 2 * (k : ℝ) = 0 := by linarith
  rcases hs with rfl | rfl
  · have : ((1 + 2 * k : ℤ) : ℝ) = 0 := by push_cast; linarith
    have := Int.cast_eq_zero.mp this
    omega
  · have : ((-1 + 2 * k : ℤ) : ℝ) = 0 := by push_cast; linarith
    have := Int.cast_eq_zero.mp this
    omega

/-- Relative periods between `0` and `±i√a` have nonzero imaginary part
`(β a^{5/4}/√2)(±½ + k)` when `β > 0`, `a > 0`.

v3: l. 5736–5740 -/
theorem im_period_ne_zero (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) (k : ℤ) (s : ℝ)
    (hs : s = 1 / 2 ∨ s = -1 / 2) :
    β * a ^ ((5 : ℝ) / 4) / √2 * (s + k) ≠ 0 := by
  have hc : 0 < β * a ^ ((5 : ℝ) / 4) / √2 := by positivity
  exact mul_ne_zero hc.ne' (half_add_int_ne_zero k s hs)

/-- For `x₀ ≤ 0`, `c > 0` and any `f` (Bochner integral; no integrability needed),
`c + ∫_{x₀}^0 √|f x| dx > 0`; so `∓(c + ∫ …) ≠ 0`.

v3: l. 5743–5748 -/
theorem strip_im_ne_zero (c x₀ : ℝ) (f : ℝ → ℝ) (hc : 0 < c) (hx₀ : x₀ ≤ 0) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    s * (c + ∫ x in x₀..0, √|f x|) ≠ 0 := by
  have hI : 0 ≤ ∫ x in x₀..0, √|f x| :=
    intervalIntegral.integral_nonneg hx₀ fun x _ ↦ Real.sqrt_nonneg _
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  exact mul_ne_zero hs0 (by linarith)

end K3Atoms.StripLemma
