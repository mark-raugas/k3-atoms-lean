module

public import Mathlib

/-!
# Complete elliptic integrals and Legendre's relation (Mathlib candidate)

Complete elliptic integrals of the first and second kind and Legendre's relation between them.

## Main definitions

For the parameter `m < 1` (Abramowitz–Stegun 17.3.1, 17.3.3):

* `ellipticK m = ∫₀^{π/2} dθ / √(1 − m sin²θ)` (first kind),
* `ellipticE m = ∫₀^{π/2} √(1 − m sin²θ) dθ` (second kind).

## Main results

* `hasDerivAt_ellipticK_aux`, `hasDerivAt_ellipticE_aux`: differentiation under the integral sign
  for every `m < 1`, from the general `hasDerivAt_integral_comp_radicand`;
* `integral_inv_radicand_three_halves`: `∫₀^{π/2} (1 − m sin²θ)^{−3/2} dθ = E(m)/(1 − m)` for
  `0 < m < 1` (integration by parts against `sin θ cos θ / √(1 − m sin²θ)`);
* `hasDerivAt_ellipticE`: `E′(m) = (E − K)/(2m)`; `hasDerivAt_ellipticK`:
  `K′(m) = (E − (1 − m)K)/(2m(1 − m))`, for `0 < m < 1`;
* **`legendre_relation`**: for `0 < m < 1`, with `K′ = K(1 − m)`, `E′ = E(1 − m)`,
  `E K′ + E′ K − K K′ = π/2` (Legendre 1825).

## Implementation notes

The proof is the classical one: the left side has derivative `0` on `(0, 1)`, and its limit as
`m → 0⁺` is `π/2`. The limit uses only the elementary bounds `0 ≤ K(m) − E(m) ≤ m K(m)` and
`K(1 − m) ≤ (π/2)/√m`, so that `(E − K)K′ = O(√m)`.

Used in arXiv:2608.12191 (v3), App. `app:det`, eq. `eq:app-symp` (v3: eq:app-symp, l. 6849), through
`K3Atoms.LegendrePeriods`. Physlib (`Physlib/Mathematics/SpecialFunctions/EllipticIntegral.lean`,
A. Agarwal) defines `completeEllipticK` with the real power `(1 − m sin²φ)^{−1/2}`; for `m < 1`
it agrees with `ellipticK` here. Physlib has no `E` and no Legendre relation; nothing is imported
from it.

## References

* Abramowitz–Stegun, 17.3.1, 17.3.3
* Legendre (1825)
* arXiv:2608.12191 (v3), App. `app:det`, eq. `eq:app-symp`
* Physlib, `Physlib/Mathematics/SpecialFunctions/EllipticIntegral.lean` (A. Agarwal)
-/

@[expose] public section

namespace K3Atoms.EllipticLegendre

open Real Set MeasureTheory intervalIntegral Filter Topology
open scoped Interval

/-! ### The radicand `1 − m sin²θ` -/

theorem radicand_pos {m : ℝ} (hm : m < 1) (θ : ℝ) : 0 < 1 - m * sin θ ^ 2 := by
  have h1 := sin_sq_le_one θ
  have h0 := sq_nonneg (sin θ)
  rcases le_or_gt m 0 with h | h <;> nlinarith

/-- For `t ≤ 1`: `t ≤ 1 − (1 − t) sin²θ`. -/
theorem le_radicand_one_sub {t : ℝ} (ht : t ≤ 1) (θ : ℝ) : t ≤ 1 - (1 - t) * sin θ ^ 2 := by
  have h1 := sin_sq_le_one θ
  nlinarith

theorem radicand_le_one {m : ℝ} (hm : 0 ≤ m) (θ : ℝ) : 1 - m * sin θ ^ 2 ≤ 1 := by
  have h0 := sq_nonneg (sin θ)
  nlinarith

/-- `θ ↦ g(1 − m sin²θ)` is continuous for `g` continuous on `(0, ∞)` and `m < 1`. -/
theorem continuous_comp_radicand {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) {m : ℝ} (hm : m < 1) :
    Continuous fun θ ↦ g (1 - m * sin θ ^ 2) :=
  hg.comp_continuous (by fun_prop) (fun θ ↦ radicand_pos hm θ)

theorem continuousOn_sqrt_Ioi : ContinuousOn (fun u : ℝ ↦ √u) (Ioi 0) :=
  continuous_sqrt.continuousOn

theorem continuousOn_inv_sqrt : ContinuousOn (fun u : ℝ ↦ 1 / √u) (Ioi 0) :=
  continuousOn_const.div continuous_sqrt.continuousOn (fun _ hu ↦ (sqrt_pos.mpr hu).ne')

theorem continuousOn_inv_mul_sqrt : ContinuousOn (fun u : ℝ ↦ 1 / (u * √u)) (Ioi 0) :=
  continuousOn_const.div (continuousOn_id.mul continuous_sqrt.continuousOn)
    (fun u hu ↦ (mul_pos hu (sqrt_pos.mpr (show (0 : ℝ) < u from hu))).ne')

/-! ### Differentiation under the integral sign -/

/-- **Differentiation in `m` of `∫₀^{π/2} g(1 − m sin²θ) dθ`** for `g` differentiable on `(0, ∞)`
with continuous derivative, at every `m < 1`. -/
theorem hasDerivAt_integral_comp_radicand {g g' : ℝ → ℝ}
    (hg : ∀ u, 0 < u → HasDerivAt g (g' u) u) (hg' : ContinuousOn g' (Ioi 0)) {m : ℝ}
    (hm : m < 1) :
    HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..π / 2, g (1 - x * sin θ ^ 2))
      (∫ θ in (0 : ℝ)..π / 2, -(sin θ ^ 2) * g' (1 - m * sin θ ^ 2)) m := by
  have hgc : ContinuousOn g (Ioi 0) := fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
  set δ := (1 - m) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set c₀ := min 1 δ
  set C₀ := 1 + |m| + δ
  have hc₀ : 0 < c₀ := lt_min one_pos hδ0
  -- the radicand stays in `[c₀, C₀]` on the ball
  have hlt : ∀ x ∈ Metric.ball m δ, x < 1 := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have := (abs_lt.mp hx).2
    linarith
  have hrad : ∀ x ∈ Metric.ball m δ, ∀ θ : ℝ, 1 - x * sin θ ^ 2 ∈ Icc c₀ C₀ := by
    intro x hx θ
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hx' := abs_lt.mp hx
    have h1 := sin_sq_le_one θ
    have h0 := sq_nonneg (sin θ)
    constructor
    · rcases le_or_gt x 0 with h | h
      · exact (min_le_left _ _).trans (by nlinarith)
      · refine (min_le_right _ _).trans ?_
        nlinarith
    · have : -x * sin θ ^ 2 ≤ |x| := by
        have := neg_abs_le x
        nlinarith [abs_nonneg x]
      have hxm : |x| ≤ |m| + δ := by
        have := abs_sub_abs_le_abs_sub x m
        linarith [abs_lt.mpr hx']
      linarith
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg'.mono (fun u hu ↦ lt_of_lt_of_le hc₀ hu.1) : ContinuousOn g' (Icc c₀ C₀))
  have hball : Metric.ball m δ ∈ 𝓝 m := Metric.ball_mem_nhds m hδ0
  have hcont : ∀ x, x < 1 → Continuous fun θ ↦ g (1 - x * sin θ ^ 2) :=
    fun x hx ↦ continuous_comp_radicand hgc hx
  have hcont' : Continuous fun θ ↦ -(sin θ ^ 2) * g' (1 - m * sin θ ^ 2) :=
    (by fun_prop : Continuous fun θ ↦ -(sin θ ^ 2)).mul (continuous_comp_radicand hg' hm)
  have hmeas : ∀ᶠ x in 𝓝 m, AEStronglyMeasurable (fun θ ↦ g (1 - x * sin θ ^ 2))
      (volume.restrict (Ι (0 : ℝ) (π / 2))) :=
    Filter.eventually_of_mem hball (fun x hx ↦ (hcont x (hlt x hx)).aestronglyMeasurable)
  have hbd : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Ι (0 : ℝ) (π / 2) → ∀ x ∈ Metric.ball m δ,
      ‖-(sin θ ^ 2) * g' (1 - x * sin θ ^ 2)‖ ≤ B := by
    refine Eventually.of_forall (fun θ _ x hx ↦ ?_)
    have hb := hB _ (hrad x hx θ)
    rw [norm_mul, norm_neg, Real.norm_eq_abs (sin θ ^ 2), abs_of_nonneg (sq_nonneg _)]
    have h1 := sin_sq_le_one θ
    have := norm_nonneg (g' (1 - x * sin θ ^ 2))
    nlinarith
  have hdiff : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Ι (0 : ℝ) (π / 2) → ∀ x ∈ Metric.ball m δ,
      HasDerivAt (fun x ↦ g (1 - x * sin θ ^ 2)) (-(sin θ ^ 2) * g' (1 - x * sin θ ^ 2)) x := by
    refine Eventually.of_forall (fun θ _ x hx ↦ ?_)
    have hu := lt_of_lt_of_le hc₀ (hrad x hx θ).1
    have hl : HasDerivAt (fun x ↦ 1 - x * sin θ ^ 2) (-(1 * sin θ ^ 2)) x :=
      ((hasDerivAt_id' x).mul_const (sin θ ^ 2)).const_sub 1
    have h2 : HasDerivAt g (g' (1 - x * sin θ ^ 2)) (1 - x * sin θ ^ 2) := hg _ hu
    have := HasDerivAt.comp (h := fun x ↦ 1 - x * sin θ ^ 2) x h2 hl
    exact this.congr_deriv (by ring)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ ↦ B) hball hmeas ((hcont m hm).intervalIntegrable _ _)
    hcont'.aestronglyMeasurable hbd intervalIntegrable_const hdiff
  exact h.2


theorem hasDerivAt_sqrt_of_pos {u : ℝ} (hu : 0 < u) : HasDerivAt (fun u ↦ √u) (1 / (2 * √u)) u :=
  Real.hasDerivAt_sqrt hu.ne'

theorem hasDerivAt_inv_sqrt {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u ↦ 1 / √u) (-(1 / (2 * (u * √u)))) u := by
  have hs : √u ≠ 0 := (sqrt_pos.mpr hu).ne'
  have := (hasDerivAt_const u (1 : ℝ)).div (Real.hasDerivAt_sqrt hu.ne') hs
  refine this.congr_deriv ?_
  have h2 : √u ^ 2 = u := sq_sqrt hu.le
  field_simp
  rw [h2]
  ring

/-! ### The complete elliptic integrals -/

/-- The complete elliptic integral of the first kind, `K(m) = ∫₀^{π/2} dθ/√(1 − m sin²θ)`
(meaningful for `m < 1`). -/
noncomputable def ellipticK (m : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π / 2, 1 / √(1 - m * sin θ ^ 2)

/-- The complete elliptic integral of the second kind, `E(m) = ∫₀^{π/2} √(1 − m sin²θ) dθ`. -/
noncomputable def ellipticE (m : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π / 2, √(1 - m * sin θ ^ 2)

theorem ellipticK_zero : ellipticK 0 = π / 2 := by simp [ellipticK]

theorem ellipticE_zero : ellipticE 0 = π / 2 := by simp [ellipticE]

/-- `E(1) = 1`. -/
theorem ellipticE_one : ellipticE 1 = 1 := by
  unfold ellipticE
  rw [intervalIntegral.integral_congr (g := cos)]
  · simp
  intro θ hθ
  rw [uIcc_of_le (by positivity)] at hθ
  simp only [one_mul]
  rw [← cos_sq', sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)]

theorem continuous_ellipticE : Continuous ellipticE := by
  unfold ellipticE
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun m θ ↦ √(1 - m * sin θ ^ 2)) (by fun_prop) _ _

theorem intervalIntegrable_inv_sqrt {m : ℝ} (hm : m < 1) :
    IntervalIntegrable (fun θ ↦ 1 / √(1 - m * sin θ ^ 2)) volume 0 (π / 2) :=
  (continuous_comp_radicand continuousOn_inv_sqrt hm).intervalIntegrable _ _

theorem intervalIntegrable_sqrt (m : ℝ) :
    IntervalIntegrable (fun θ ↦ √(1 - m * sin θ ^ 2)) volume 0 (π / 2) :=
  (by fun_prop : Continuous fun θ ↦ √(1 - m * sin θ ^ 2)).intervalIntegrable _ _

theorem intervalIntegrable_inv_three_halves {m : ℝ} (hm : m < 1) :
    IntervalIntegrable (fun θ ↦ 1 / ((1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2))) volume 0
      (π / 2) :=
  (continuous_comp_radicand continuousOn_inv_mul_sqrt hm).intervalIntegrable _ _

/-- Derivative of `ellipticE` at `m < 1`, as an integral (differentiation under the integral
sign). -/
theorem hasDerivAt_ellipticE_aux {m : ℝ} (hm : m < 1) :
    HasDerivAt ellipticE
      (∫ θ in (0 : ℝ)..π / 2, -(sin θ ^ 2) * (1 / (2 * √(1 - m * sin θ ^ 2)))) m :=
  hasDerivAt_integral_comp_radicand (g := fun u ↦ √u) (fun _ hu ↦ hasDerivAt_sqrt_of_pos hu)
    (continuousOn_const.div (continuousOn_const.mul continuous_sqrt.continuousOn)
      (fun _ hu ↦ (mul_pos two_pos (sqrt_pos.mpr hu)).ne')) hm

/-- Derivative of `ellipticK` at `m < 1`, as an integral (differentiation under the integral
sign). -/
theorem hasDerivAt_ellipticK_aux {m : ℝ} (hm : m < 1) :
    HasDerivAt ellipticK
      (∫ θ in (0 : ℝ)..π / 2, -(sin θ ^ 2) *
        -(1 / (2 * ((1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2))))) m :=
  hasDerivAt_integral_comp_radicand (g := fun u ↦ 1 / √u) (fun _ hu ↦ hasDerivAt_inv_sqrt hu)
    ((continuousOn_const.div
      (continuousOn_const.mul (continuousOn_id.mul continuous_sqrt.continuousOn))
      (fun _ hu ↦ (mul_pos two_pos (mul_pos hu (sqrt_pos.mpr hu))).ne')).neg) hm

theorem ellipticK_continuousAt {m : ℝ} (hm : m < 1) : ContinuousAt ellipticK m :=
  (hasDerivAt_ellipticK_aux hm).continuousAt

/-! ### Closed forms of the derivatives -/

/-- `E(m) − K(m) = −m ∫₀^{π/2} sin²θ/√(1 − m sin²θ) dθ`, pointwise form. -/
theorem sqrt_sub_inv_sqrt {m θ : ℝ} (hm : m < 1) :
    √(1 - m * sin θ ^ 2) - 1 / √(1 - m * sin θ ^ 2) = -m * (sin θ ^ 2 / √(1 - m * sin θ ^ 2)) := by
  have hu := radicand_pos hm θ
  have hs : √(1 - m * sin θ ^ 2) ≠ 0 := (sqrt_pos.mpr hu).ne'
  have h2 : √(1 - m * sin θ ^ 2) ^ 2 = 1 - m * sin θ ^ 2 := sq_sqrt hu.le
  field_simp
  linear_combination h2

/-- **`E′(m) = (E(m) − K(m))/(2m)`** for `0 < m < 1`. -/
theorem hasDerivAt_ellipticE {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    HasDerivAt ellipticE ((ellipticE m - ellipticK m) / (2 * m)) m := by
  refine (hasDerivAt_ellipticE_aux h1).congr_deriv ?_
  have hpt : ∀ θ, -(sin θ ^ 2) * (1 / (2 * √(1 - m * sin θ ^ 2)))
      = (1 / (2 * m)) * (√(1 - m * sin θ ^ 2) - 1 / √(1 - m * sin θ ^ 2)) := by
    intro θ
    rw [sqrt_sub_inv_sqrt h1]
    have hs : √(1 - m * sin θ ^ 2) ≠ 0 := (sqrt_pos.mpr (radicand_pos h1 θ)).ne'
    field_simp
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (intervalIntegrable_sqrt m) (intervalIntegrable_inv_sqrt h1)]
  unfold ellipticE ellipticK
  field_simp

/-- The integration-by-parts primitive `F(θ) = sin θ cos θ / √(1 − m sin²θ)`. -/
theorem hasDerivAt_ibp {m : ℝ} (h0 : 0 < m) (h1 : m < 1) (θ : ℝ) :
    HasDerivAt (fun θ ↦ sin θ * cos θ / √(1 - m * sin θ ^ 2))
      (((m - 1) * (1 / ((1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2)))
        + √(1 - m * sin θ ^ 2)) / m) θ := by
  have hu := radicand_pos h1 θ
  have hs : √(1 - m * sin θ ^ 2) ≠ 0 := (sqrt_pos.mpr hu).ne'
  have hN : HasDerivAt (fun θ ↦ sin θ * cos θ) (cos θ * cos θ + sin θ * -sin θ) θ :=
    (hasDerivAt_sin θ).mul (hasDerivAt_cos θ)
  have hR : HasDerivAt (fun θ ↦ 1 - m * sin θ ^ 2) (-(m * (2 * sin θ ^ 1 * cos θ))) θ := by
    have := ((hasDerivAt_sin θ).pow 2).const_mul m
    simpa using this.const_sub 1
  have hD := HasDerivAt.comp (h := fun θ ↦ 1 - m * sin θ ^ 2) θ (Real.hasDerivAt_sqrt hu.ne') hR
  have := hN.div hD hs
  refine this.congr_deriv ?_
  have h2 : √(1 - m * sin θ ^ 2) ^ 2 = 1 - m * sin θ ^ 2 := sq_sqrt hu.le
  have hsc := sin_sq_add_cos_sq θ
  simp only [Function.comp, pow_one]
  set D := √(1 - m * sin θ ^ 2) with hD
  rw [← h2]
  generalize sin θ = S at *
  generalize cos θ = C at *
  field_simp
  linear_combination (C ^ 2 * m - D ^ 2 - 1) * h2 + m * hsc

/-- **`∫₀^{π/2} (1 − m sin²θ)^{−3/2} dθ = E(m)/(1 − m)`** for `0 < m < 1`. -/
theorem integral_inv_radicand_three_halves {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    ∫ θ in (0 : ℝ)..π / 2, 1 / ((1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2))
      = ellipticE m / (1 - m) := by
  have hint : IntervalIntegrable (fun θ ↦ ((m - 1) * (1 / ((1 - m * sin θ ^ 2) *
      √(1 - m * sin θ ^ 2))) + √(1 - m * sin θ ^ 2)) / m) volume 0 (π / 2) :=
    (((intervalIntegrable_inv_three_halves h1).const_mul (m - 1)).add
      (intervalIntegrable_sqrt m)).div_const m
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hasDerivAt_ibp h0 h1 θ) hint
  simp only [sin_pi_div_two, cos_pi_div_two, mul_zero, zero_div, sin_zero, zero_mul, sub_zero]
    at hftc
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((intervalIntegrable_inv_three_halves h1).const_mul (m - 1)) (intervalIntegrable_sqrt m),
    intervalIntegral.integral_const_mul] at hftc
  have hm1 : (1 : ℝ) - m ≠ 0 := by linarith
  unfold ellipticE
  field_simp
  have := div_eq_zero_iff.mp hftc
  rcases this with h | h
  · linarith
  · exact absurd h h0.ne'

/-- **`K′(m) = (E(m) − (1 − m)K(m))/(2m(1 − m))`** for `0 < m < 1`. -/
theorem hasDerivAt_ellipticK {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    HasDerivAt ellipticK ((ellipticE m - (1 - m) * ellipticK m) / (2 * m * (1 - m))) m := by
  refine (hasDerivAt_ellipticK_aux h1).congr_deriv ?_
  have hpt : ∀ θ, -(sin θ ^ 2) * -(1 / (2 * ((1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2))))
      = (1 / (2 * m)) * (1 / ((1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2))
        - 1 / √(1 - m * sin θ ^ 2)) := by
    intro θ
    have hu := radicand_pos h1 θ
    have hs : √(1 - m * sin θ ^ 2) ≠ 0 := (sqrt_pos.mpr hu).ne'
    have hu' : (1 - m * sin θ ^ 2) ≠ 0 := hu.ne'
    generalize √(1 - m * sin θ ^ 2) = D at *
    generalize hU : 1 - m * sin θ ^ 2 = U at *
    have hm0 : m ≠ 0 := h0.ne'
    field_simp
    linear_combination (-(1 : ℝ)) * hU
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (intervalIntegrable_inv_three_halves h1) (intervalIntegrable_inv_sqrt h1),
    integral_inv_radicand_three_halves h0 h1]
  have hm1 : (1 : ℝ) - m ≠ 0 := by linarith
  unfold ellipticK
  field_simp

/-! ### Legendre's relation -/

/-- The Legendre combination `E K′ + E′ K − K K′`, with `K′ = K(1 − m)`, `E′ = E(1 − m)`. -/
noncomputable def legendreL (m : ℝ) : ℝ :=
  ellipticE m * ellipticK (1 - m) + ellipticE (1 - m) * ellipticK m
    - ellipticK m * ellipticK (1 - m)

theorem hasDerivAt_legendreL {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : HasDerivAt legendreL 0 m := by
  have h0' : 0 < 1 - m := by linarith
  have h1' : 1 - m < 1 := by linarith
  have hE := hasDerivAt_ellipticE h0 h1
  have hK := hasDerivAt_ellipticK h0 h1
  have hl : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) m := by
    simpa using (hasDerivAt_id' m).const_sub 1
  have hE' := (hasDerivAt_ellipticE h0' h1').comp m hl
  have hK' := (hasDerivAt_ellipticK h0' h1').comp m hl
  have := ((hE.mul hK').add (hE'.mul hK)).sub (hK.mul hK')
  refine this.congr_deriv ?_
  simp only [Function.comp_apply, sub_sub_cancel]
  have hm0 : m ≠ 0 := h0.ne'
  have hm1 : (1 : ℝ) - m ≠ 0 := h0'.ne'
  field_simp
  ring

theorem legendreL_const {m t : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    legendreL t = legendreL m := by
  refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx ↦ (hasDerivAt_legendreL hx.1 hx.2).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hasDerivAt_legendreL hx.1 hx.2).deriv) ht hm

/-- `0 ≤ K(t) − E(t) ≤ t·K(t)` for `0 ≤ t < 1`. -/
theorem ellipticK_sub_ellipticE_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    0 ≤ ellipticK t - ellipticE t ∧ ellipticK t - ellipticE t ≤ t * ellipticK t := by
  have hd : ellipticK t - ellipticE t
      = ∫ θ in (0 : ℝ)..π / 2, (1 / √(1 - t * sin θ ^ 2) - √(1 - t * sin θ ^ 2)) := by
    unfold ellipticK ellipticE
    rw [intervalIntegral.integral_sub (intervalIntegrable_inv_sqrt h1) (intervalIntegrable_sqrt t)]
  have hpt : ∀ θ, 1 / √(1 - t * sin θ ^ 2) - √(1 - t * sin θ ^ 2)
      = t * sin θ ^ 2 * (1 / √(1 - t * sin θ ^ 2)) := by
    intro θ
    have := sqrt_sub_inv_sqrt (θ := θ) h1
    have hs : √(1 - t * sin θ ^ 2) ≠ 0 := (sqrt_pos.mpr (radicand_pos h1 θ)).ne'
    field_simp at this ⊢
    linarith
  have hpos : ∀ θ, 0 ≤ 1 / √(1 - t * sin θ ^ 2) := fun θ ↦ by positivity
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  rw [hd]
  constructor
  · apply intervalIntegral.integral_nonneg hpi
    intro θ _
    rw [hpt]
    have := hpos θ
    positivity
  · unfold ellipticK
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hpi
    · exact (intervalIntegrable_inv_sqrt h1).sub (intervalIntegrable_sqrt t)
    · exact (intervalIntegrable_inv_sqrt h1).const_mul t
    intro θ _
    rw [hpt]
    have := hpos θ
    have h1' := sin_sq_le_one θ
    have : t * sin θ ^ 2 ≤ t := by nlinarith
    nlinarith

/-- `0 ≤ K(1 − t) ≤ (π/2)/√t` for `0 < t ≤ 1`. -/
theorem ellipticK_one_sub_le {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    0 ≤ ellipticK (1 - t) ∧ ellipticK (1 - t) ≤ π / 2 * (1 / √t) := by
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hlt : 1 - t < 1 := by linarith
  constructor
  · exact intervalIntegral.integral_nonneg hpi (fun θ _ ↦ by positivity)
  · have := intervalIntegral.integral_mono_on hpi (intervalIntegrable_inv_sqrt hlt)
      (intervalIntegrable_const (c := 1 / √t)) (fun θ _ ↦ by
        have hle := le_radicand_one_sub h1 θ
        have hst : 0 < √t := sqrt_pos.mpr h0
        apply one_div_le_one_div_of_le hst
        exact sqrt_le_sqrt hle)
    simpa [ellipticK] using this

/-- **The limit `m → 0⁺`**: `E K′ + E′ K − K K′ → π/2`. -/
theorem tendsto_legendreL : Tendsto legendreL (𝓝[>] 0) (𝓝 (π / 2)) := by
  -- `legendreL t = (E t − K t)·K(1 − t) + E(1 − t)·K t`
  have hform : ∀ t, legendreL t
      = (ellipticE t - ellipticK t) * ellipticK (1 - t) + ellipticE (1 - t) * ellipticK t := by
    intro t; unfold legendreL; ring
  rw [show legendreL = _ from funext hform]
  have hK0 : Tendsto ellipticK (𝓝[>] 0) (𝓝 (π / 2)) := by
    rw [← ellipticK_zero]
    exact (ellipticK_continuousAt zero_lt_one).tendsto.mono_left nhdsWithin_le_nhds
  have hE1 : Tendsto (fun t ↦ ellipticE (1 - t)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun t : ℝ ↦ ellipticE (1 - t) := continuous_ellipticE.comp (by fun_prop)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [ellipticE_one] using this
  -- the first product tends to `0`
  have hsq : Tendsto (fun t : ℝ ↦ π / 2 * √t * ellipticK t) (𝓝[>] 0) (𝓝 0) := by
    have hs : Tendsto (fun t : ℝ ↦ √t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (hs.const_mul (π / 2)).mul hK0
  have hfirst : Tendsto (fun t ↦ (ellipticE t - ellipticK t) * ellipticK (1 - t)) (𝓝[>] 0)
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsq
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    obtain ⟨hd0, hd1⟩ := ellipticK_sub_ellipticE_le ht.1.le ht.2
    obtain ⟨hk0, hk1⟩ := ellipticK_one_sub_le ht.1 ht.2.le
    have hst : 0 < √t := sqrt_pos.mpr ht.1
    have htt : t = √t * √t := (mul_self_sqrt ht.1.le).symm
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith),
      abs_of_nonneg hk0]
    calc -(ellipticE t - ellipticK t) * ellipticK (1 - t)
        ≤ (t * ellipticK t) * (π / 2 * (1 / √t)) := by
          apply mul_le_mul (by linarith) hk1 hk0
          have : 0 ≤ ellipticK t - ellipticE t := hd0
          nlinarith
      _ = π / 2 * (t / √t) * ellipticK t := by ring
      _ = π / 2 * √t * ellipticK t := by
          rw [show t / √t = √t from (div_eq_iff hst.ne').mpr htt]
  have := hfirst.add (hE1.mul hK0)
  simpa using this

/-- **Legendre's relation** (Legendre 1825): for `0 < m < 1`, with `K′ = K(1 − m)` and
`E′ = E(1 − m)`, `E K′ + E′ K − K K′ = π/2`.

v3: beyond (cf. l. 6036–6039; l. 6883–6886) -/
theorem legendre_relation {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    ellipticE m * ellipticK (1 - m) + ellipticE (1 - m) * ellipticK m
      - ellipticK m * ellipticK (1 - m) = π / 2 := by
  change legendreL m = π / 2
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), legendreL m = legendreL t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact (legendreL_const ⟨h0, h1⟩ ht).symm
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) tendsto_legendreL

end K3Atoms.EllipticLegendre
