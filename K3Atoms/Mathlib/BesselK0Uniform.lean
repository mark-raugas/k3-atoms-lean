module

public import Mathlib
public import K3Atoms.Mathlib.BesselK0Integral

/-!
# `K₀` on the whole slit plane: no zeros, uniform large-argument asymptotics (Mathlib candidate)

`K3Atoms.Mathlib.BesselK0Integral` proves that `K₀` has no zeros and the leading asymptotics only
in the right half-plane. Here both are extended to the whole slit plane `|arg z| < π`, through a
representation of `K₀` that is valid there.

## Main definitions

* `kern`, `Φ`: the Gaussian kernel and its integral `Φ(ζ, z)`;
* `rotConst`: the constant `∫₀^∞ r² e^{−3r²} dr`;
* `besselK₀Q`: `Q(z) = z^{1/2} e^z K₀(z)`.

## Main results

* `differentiableOn_integral_of_dominated`: holomorphy of `q ↦ ∫ r in s, f q r` from holomorphy
  of `f · r`, measurability and local domination (the derivative bound comes from the Cauchy
  estimate);
* `cpow_mul_besselK₀_eq`: `z^{1/2} K₀(z) = √2 e^{−z} ∫₀^∞ e^{−v²} (1 + v²/(2z))^{−1/2} dv` on the
  slit plane;
* **`besselK₀_ne_zero`**: `K₀(z) ≠ 0` for `z` in the slit plane;
* `Φ_one_eq_rot`: the rotated representation;
* **`norm_besselK₀Q_sub_le`**: `|z^{1/2} e^z K₀(z) − √(π/2)| ≤ C/|z|` for all `z` with `Im z ≠ 0`
  (uniform up to `|arg z| = π` from either side), with `C = 15√2 ∫₀^∞ r² e^{−3r²} dr`: on the
  rotated path, `|(1 + u)^{−1/2} − 1| ≤ |u|/√δ` (`norm_cpow_neg_half_sub_one_le`) and the rotated
  Gaussian integral is `√π/2` (`integral_gaussian_rot`); the lower half-plane by conjugation.

## Implementation notes

**The representation.** For `x > 0` the substitution `v = √(2x) sinh(t/2)` in
`K₀(x) = ∫₀^∞ e^{−x cosh t} dt` gives (DLMF 10.32.8 with `ν = 0`, after `t ↦ 1 + v²/x`)

`x^{1/2} K₀(x) = √2 e^{−x} ∫₀^∞ e^{−v²} (1 + v²/(2x))^{−1/2} dv`.

The right side, `√2 e^{−z} Φ(1, z)` with `Φ(ζ, z) = ∫₀^∞ e^{−(ζr)²} (1 + (ζr)²/(2z))^{−1/2} ζ dr`,
is holomorphic on the slit plane, so the identity theorem extends the formula there
(`cpow_mul_besselK₀_eq`). For `a` in the slit plane `a^{−1/2}` has positive real part, hence
`Re Φ(1, z) > 0` and `K₀(z) ≠ 0` (`besselK₀_ne_zero`).

**Rotation of the path.** For uniform asymptotics up to `|arg z| = π` the path `v ∈ (0, ∞)` is
rotated to `v ∈ (2 + i)(0, ∞)`. No contour integration is needed: for fixed `x > 0`,
`ζ ↦ Φ(ζ, x)` is holomorphic near the positive axis and constant on it (substitution `v = ζr`),
so `Φ(2 + i, x) = Φ(1, x)` (`Φ_ofReal_eq`), and then `Φ(2 + i, z) = Φ(1, z)` on
`{Re z > 0} ∪ {Im z > 0}` by the identity theorem in `z` (`Φ_one_eq_rot`). On the upper
half-plane the rotated ray `1 + r²(2 + i)²/(2z)` stays at distance `≥ 1/2` from `0`
(`rot_bound`).

## References

* DLMF 10.32.8
-/

@[expose] public section

namespace K3Atoms.BesselK0Uniform

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

/-! ### Holomorphy of parametric integrals -/

/-- **Holomorphy under the integral sign.** If `q ↦ f q r` is holomorphic on an open set `U` for
every `r ∈ s`, each `f q` (`q ∈ U`) is a.e. strongly measurable on `s`, and `f` is dominated near
every point of `U` by an integrable function, then `q ↦ ∫ r in s, f q r` is holomorphic on `U`.
The derivative bound needed for differentiation under the integral sign comes from the Cauchy
estimate. -/
theorem differentiableOn_integral_of_dominated {U : Set ℂ} (hU : IsOpen U) {s : Set ℝ}
    (hs : MeasurableSet s) {f : ℂ → ℝ → ℂ}
    (hdiff : ∀ r ∈ s, DifferentiableOn ℂ (fun q ↦ f q r) U)
    (hmeas : ∀ q ∈ U, AEStronglyMeasurable (f q) (volume.restrict s))
    (hbound : ∀ p ∈ U, ∃ g : ℝ → ℝ, IntegrableOn g s ∧ ∀ᶠ q in 𝓝 p, ∀ r ∈ s, ‖f q r‖ ≤ g r) :
    DifferentiableOn ℂ (fun q ↦ ∫ r in s, f q r) U := by
  intro p hp
  obtain ⟨g, hg, hev⟩ := hbound p hp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((hU.eventually_mem hp).and hev)
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hcl : ∀ q ∈ closedBall p ε, q ∈ U ∧ ∀ r ∈ s, ‖f q r‖ ≤ g r := fun q hq ↦
    hball (lt_of_le_of_lt (mem_closedBall.1 hq) (by linarith))
  have hε2 : 0 < ε / 2 := by positivity
  set F' : ℂ → ℝ → ℂ := fun q r ↦ deriv (fun q ↦ f q r) q
  have hdiffAt : ∀ r ∈ s, ∀ q ∈ U, HasDerivAt (fun q ↦ f q r) (F' q r) q := fun r hr q hq ↦
    ((hdiff r hr).differentiableAt (hU.mem_nhds hq)).hasDerivAt
  -- the Cauchy estimate on the balls `closedBall q (ε / 2) ⊆ closedBall p ε`
  have hsub : ∀ q ∈ ball p (ε / 2), closedBall q (ε / 2) ⊆ closedBall p ε := by
    intro q hq z hz
    rw [mem_closedBall] at hz ⊢
    rw [mem_ball] at hq
    linarith [dist_triangle z q p]
  have hF'bound : ∀ r ∈ s, ∀ q ∈ ball p (ε / 2), ‖F' q r‖ ≤ g r / (ε / 2) := by
    intro r hr q hq
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hε2 ?_ fun z hz ↦
      (hcl z (hsub q hq (sphere_subset_closedBall hz))).2 r hr
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hε2.ne']
    exact (hdiff r hr).mono fun z hz ↦ (hcl z (hsub q hq hz)).1
  -- measurability of `F' p` as a limit of difference quotients
  have hF'meas : AEStronglyMeasurable (F' p) (volume.restrict s) := by
    set h : ℕ → ℂ := fun n ↦ ((ε / (n + 1) : ℝ) : ℂ)
    have hh0 : ∀ n, h n ≠ 0 := fun n ↦ by
      simp only [h, ne_eq, ofReal_eq_zero]; positivity
    have hhU : ∀ n, p + h n ∈ U := fun n ↦ by
      refine (hcl _ ?_).1
      rw [mem_closedBall, dist_eq, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact div_le_self hε0.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    have hlim : Tendsto (fun n ↦ p + h n) atTop (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have : Tendsto (fun n : ℕ ↦ ε / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε
          rw [mul_zero] at h1
          exact h1.congr fun n ↦ by rw [mul_one_div]
        have h2 := (tendsto_const_nhds (x := p)).add ((continuous_ofReal.tendsto 0).comp this)
        rw [ofReal_zero, add_zero] at h2
        exact h2
      · simpa using hh0 n
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n r ↦ (h n)⁻¹ * (f (p + h n) r - f p r)) (fun n ↦ ?_) ?_
    · exact ((hmeas _ (hhU n)).sub (hmeas p hp)).const_mul _
    · filter_upwards [ae_restrict_mem hs] with r hr
      have := (hasDerivAt_iff_tendsto_slope.1 (hdiffAt r hr p hp)).comp hlim
      refine this.congr fun n ↦ ?_
      simp [slope_def_field, div_eq_inv_mul]
  have hint : Integrable (f p) (volume.restrict s) :=
    hg.mono' (hmeas p hp) ((ae_restrict_iff' hs).2 (Eventually.of_forall fun r hr ↦
      (hcl p (mem_closedBall_self hε0.le)).2 r hr))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict s)
    (F := f) (F' := F') (x₀ := p) (bound := fun r ↦ g r / (ε / 2))
    (ball_mem_nhds p hε2)
    (Filter.mem_of_superset (hU.mem_nhds hp) fun q hq ↦ hmeas q hq) hint hF'meas
    ((ae_restrict_iff' hs).2 (Eventually.of_forall fun r hr q hq ↦ hF'bound r hr q hq))
    (hg.div_const _)
    ((ae_restrict_iff' hs).2 (Eventually.of_forall fun r hr q hq ↦
      hdiffAt r hr q (hcl q (ball_subset_closedBall (ball_subset_ball (by linarith) hq))).1))
  exact key.2.differentiableAt.differentiableWithinAt

/-! ### Rays `1 + t w`, `t ≥ 0` -/

theorem abs_im_div_norm_le_norm_one_add_mul {w : ℂ} (hw : w ≠ 0) (t : ℝ) :
    |w.im| / ‖w‖ ≤ ‖1 + t * w‖ := by
  rw [div_le_iff₀ (norm_pos_iff.2 hw)]
  have h : ((starRingEnd ℂ) w * (1 + t * w)).im = -w.im := by
    simp only [mul_im, conj_re, conj_im, add_re, add_im, one_re, one_im, mul_re, ofReal_re,
      ofReal_im]
    ring
  calc |w.im| = |((starRingEnd ℂ) w * (1 + t * w)).im| := by rw [h, abs_neg]
    _ ≤ ‖(starRingEnd ℂ) w * (1 + t * w)‖ := abs_im_le_norm _
    _ = ‖1 + t * w‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj, mul_comm]

theorem one_le_norm_one_add_mul {w : ℂ} (hw : 0 ≤ w.re) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ ‖1 + t * w‖ :=
  calc (1 : ℝ) ≤ (1 + t * w).re := by
        simp only [add_re, one_re, re_ofReal_mul]; nlinarith
    _ ≤ ‖1 + t * w‖ := re_le_norm _

theorem one_add_mul_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    1 + t * w ∈ slitPlane := by
  rcases mem_slitPlane_iff.1 hw with h | h
  · exact mem_slitPlane_iff.2 (Or.inl (by simp only [add_re, one_re, re_ofReal_mul]; nlinarith))
  · rcases ht.lt_or_eq with ht | ht
    · exact mem_slitPlane_iff.2 (Or.inr (by simp [ht.ne', h]))
    · simp [← ht]

/-- Near a point `w₀` of the slit plane, the rays `1 + t w` (`t ≥ 0`) stay uniformly away from
`0`. -/
theorem exists_eventually_le_norm_one_add_mul {w₀ : ℂ} (hw₀ : w₀ ∈ slitPlane) :
    ∃ δ > 0, ∀ᶠ w : ℂ in 𝓝 w₀, ∀ t : ℝ, 0 ≤ t → δ ≤ ‖1 + (t : ℂ) * w‖ := by
  rcases mem_slitPlane_iff.1 hw₀ with h | h
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds h)] with w hw t ht
    exact one_le_norm_one_add_mul (le_of_lt hw) ht
  · have hw0 : w₀ ≠ 0 := fun h0 ↦ h (by simp [h0])
    have hc : 0 < |w₀.im| / ‖w₀‖ := div_pos (abs_pos.2 h) (norm_pos_iff.2 hw0)
    refine ⟨|w₀.im| / ‖w₀‖ / 2, half_pos hc, ?_⟩
    have hcont : ContinuousAt (fun w : ℂ ↦ |w.im| / ‖w‖) w₀ :=
      (continuous_im.abs.continuousAt).div continuous_norm.continuousAt (norm_ne_zero_iff.2 hw0)
    filter_upwards [hcont.eventually (lt_mem_nhds (half_lt_self hc)),
      isOpen_compl_singleton.mem_nhds hw0] with w hw hw' t _
    exact hw.le.trans (abs_im_div_norm_le_norm_one_add_mul hw' t)

/-! ### The kernel `e^{−(ζr)²} (1 + (ζr)²/(2z))^{−1/2} ζ` -/

/-- The kernel `e^{−(ζr)²} (1 + r² ζ²/(2z))^{−1/2} ζ` of the integral representation
`K₀(z) = √(2/z) e^{−z} ∫₀^∞ e^{−v²} (1 + v²/(2z))^{−1/2} dv`, with the path of integration
`v = ζ r`, `r > 0`. -/
noncomputable def kern (ζ z : ℂ) (r : ℝ) : ℂ :=
  cexp (-(ζ * r) ^ 2) * (1 + ((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z))) ^ (-(1 / 2 : ℂ)) * ζ

/-- `Φ ζ z = ∫₀^∞ kern ζ z r dr`. -/
noncomputable def Φ (ζ z : ℂ) : ℂ := ∫ r in Ioi (0 : ℝ), kern ζ z r

theorem norm_cpow_neg_half {a : ℂ} (ha : a ≠ 0) : ‖a ^ (-(1 / 2 : ℂ))‖ = ‖a‖ ^ (-(1 / 2 : ℝ)) := by
  rw [norm_cpow_of_ne_zero ha]
  simp

theorem norm_kern_le {ζ z : ℂ} {r δ c : ℝ} (hδ : 0 < δ)
    (h : δ ≤ ‖1 + ((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z))‖) (hc : c ≤ (ζ ^ 2).re) :
    ‖kern ζ z r‖ ≤ ‖ζ‖ * δ ^ (-(1 / 2 : ℝ)) * Real.exp (-c * r ^ 2) := by
  have ha : 1 + ((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; linarith
  rw [kern, norm_mul, norm_mul, norm_exp, norm_cpow_neg_half ha]
  have he : (-(ζ * (r : ℂ)) ^ 2).re = -(ζ ^ 2).re * r ^ 2 := by
    rw [neg_re, mul_pow, ← ofReal_pow, re_mul_ofReal]; ring
  rw [he]
  have h1 : Real.exp (-(ζ ^ 2).re * r ^ 2) ≤ Real.exp (-c * r ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg r])
  have h2 : ‖1 + ((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z))‖ ^ (-(1 / 2 : ℝ)) ≤ δ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hδ h (by norm_num)
  calc Real.exp (-(ζ ^ 2).re * r ^ 2) *
        ‖1 + ((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z))‖ ^ (-(1 / 2 : ℝ)) * ‖ζ‖
      ≤ Real.exp (-c * r ^ 2) * δ ^ (-(1 / 2 : ℝ)) * ‖ζ‖ := by gcongr
    _ = ‖ζ‖ * δ ^ (-(1 / 2 : ℝ)) * Real.exp (-c * r ^ 2) := by ring

theorem continuous_kern {ζ z : ℂ} (hw : ζ ^ 2 / (2 * z) ∈ slitPlane) : Continuous (kern ζ z) := by
  unfold kern
  refine (Continuous.mul ?_ ?_).mul continuous_const
  · fun_prop
  · exact (continuous_const.add ((continuous_ofReal.comp (continuous_pow 2)).mul
      continuous_const)).cpow continuous_const fun r ↦
        one_add_mul_mem_slitPlane hw (sq_nonneg r)

theorem integrableOn_kern {ζ z : ℂ} (hζ : 0 < (ζ ^ 2).re) (hw : ζ ^ 2 / (2 * z) ∈ slitPlane) :
    IntegrableOn (kern ζ z) (Ioi 0) := by
  obtain ⟨δ, hδ, hev⟩ := exists_eventually_le_norm_one_add_mul hw
  refine Integrable.mono' (((integrable_exp_neg_mul_sq hζ).const_mul
    (‖ζ‖ * δ ^ (-(1 / 2 : ℝ)))).integrableOn) (continuous_kern hw).aestronglyMeasurable ?_
  refine Eventually.of_forall fun r ↦ norm_kern_le hδ (hev.self_of_nhds _ (sq_nonneg r)) le_rfl

/-- Domination of the kernel near a point `z₀`, for fixed `ζ`. -/
theorem kern_dominated_z {ζ : ℂ} (hζ : 0 < (ζ ^ 2).re) {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hw : ζ ^ 2 / (2 * z₀) ∈ slitPlane) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ᶠ q in 𝓝 z₀, ∀ r ∈ Ioi (0 : ℝ), ‖kern ζ q r‖ ≤ g r := by
  obtain ⟨δ, hδ, hev⟩ := exists_eventually_le_norm_one_add_mul hw
  have hg : IntegrableOn (fun r : ℝ ↦ ‖ζ‖ * δ ^ (-(1 / 2 : ℝ)) * Real.exp (-(ζ ^ 2).re * r ^ 2))
      (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hζ).const_mul (‖ζ‖ * δ ^ (-(1 / 2 : ℝ)))).integrableOn
  refine ⟨_, hg, ?_⟩
  have h2 : (2 : ℂ) * z₀ ≠ 0 := mul_ne_zero two_ne_zero hz₀
  have hcont : ContinuousAt (fun q : ℂ ↦ ζ ^ 2 / (2 * q)) z₀ := by fun_prop (disch := exact h2)
  have hev' := hcont.eventually hev
  filter_upwards [hev'] with q hq r _
  exact norm_kern_le hδ (hq _ (sq_nonneg r)) le_rfl

theorem differentiableAt_kern_z {ζ q : ℂ} (hq : q ≠ 0) (hw : ζ ^ 2 / (2 * q) ∈ slitPlane) (r : ℝ) :
    DifferentiableAt ℂ (fun q ↦ kern ζ q r) q := by
  have h2 : (2 : ℂ) * q ≠ 0 := mul_ne_zero two_ne_zero hq
  have h1 : DifferentiableAt ℂ (fun q : ℂ ↦ 1 + ((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * q))) q := by
    fun_prop (disch := exact h2)
  have h2 := h1.cpow_const (c := -(1 / 2 : ℂ)) (one_add_mul_mem_slitPlane hw (sq_nonneg r))
  exact (h2.const_mul (cexp (-(ζ * r) ^ 2))).mul_const ζ

/-- `z ↦ Φ ζ z` is holomorphic on any open set on which `ζ²/(2z)` stays in the slit plane. -/
theorem differentiableOn_Φ_z {ζ : ℂ} (hζ : 0 < (ζ ^ 2).re) {U : Set ℂ} (hU : IsOpen U)
    (hU0 : ∀ z ∈ U, z ≠ 0) (hUw : ∀ z ∈ U, ζ ^ 2 / (2 * z) ∈ slitPlane) :
    DifferentiableOn ℂ (Φ ζ) U :=
  differentiableOn_integral_of_dominated hU measurableSet_Ioi
    (fun r _ q hq ↦ (differentiableAt_kern_z (hU0 q hq) (hUw q hq) r).differentiableWithinAt)
    (fun q hq ↦ (continuous_kern (hUw q hq)).aestronglyMeasurable)
    (fun p hp ↦ kern_dominated_z hζ (hU0 p hp) (hUw p hp))

/-! ### The real integral: `K₀(x) = √(2/x) e^{−x} ∫₀^∞ e^{−v²} (1 + v²/(2x))^{−1/2} dv` -/

theorem cosh_sub_one_eq (t : ℝ) : Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
  have h := Real.cosh_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h
  rw [h, Real.cosh_sq]; ring

/-- For `x > 0`: `∫₀^∞ e^{−x cosh t} dt = e^{−x} √(2/x) ∫₀^∞ e^{−v²}/√(1 + v²/(2x)) dv`, by the
substitution `v = √(2x) sinh(t/2)`. -/
theorem integral_exp_neg_mul_cosh_eq {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi 0, Real.exp (-x * Real.cosh t) =
      Real.exp (-x) * √(2 / x) * ∫ v in Ioi 0, Real.exp (-v ^ 2) / √(1 + v ^ 2 / (2 * x)) := by
  have ha0 : 0 < √(2 * x) := Real.sqrt_pos.2 (by linarith)
  have ha2 : √(2 * x) ^ 2 = 2 * x := Real.sq_sqrt (by linarith)
  have hsq (v : ℝ) : 1 ≤ √(1 + v ^ 2 / (2 * x)) := by
    rw [Real.one_le_sqrt]; have := sq_nonneg v; have : 0 ≤ v ^ 2 / (2 * x) := by positivity
    linarith
  have hgc : Continuous fun v : ℝ ↦ Real.exp (-v ^ 2) / √(1 + v ^ 2 / (2 * x)) :=
    (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-v ^ 2)).div (by fun_prop)
      fun v ↦ (lt_of_lt_of_le one_pos (hsq v)).ne'
  have hgint : Integrable fun v : ℝ ↦ Real.exp (-v ^ 2) / √(1 + v ^ 2 / (2 * x)) := by
    refine (integrable_exp_neg_mul_sq one_pos).mono' hgc.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)), neg_one_mul]
    exact div_le_self (Real.exp_pos _).le (hsq v)
  have hpt (t : ℝ) : (fun v : ℝ ↦ Real.exp (-v ^ 2) / √(1 + v ^ 2 / (2 * x)))
      (√(2 * x) * Real.sinh (t / 2)) * (√(2 * x) * Real.cosh (t / 2) / 2) =
      √(2 * x) / 2 * Real.exp x * Real.exp (-x * Real.cosh t) := by
    have hc : 0 < Real.cosh (t / 2) := Real.cosh_pos _
    have h1 : 1 + (√(2 * x) * Real.sinh (t / 2)) ^ 2 / (2 * x) = Real.cosh (t / 2) ^ 2 := by
      rw [mul_pow, ha2, Real.cosh_sq]; field_simp; ring
    have h2 : -(2 * x * Real.sinh (t / 2) ^ 2) = x + -x * Real.cosh t := by
      have := cosh_sub_one_eq t; nlinarith
    simp only
    rw [h1, Real.sqrt_sq hc.le, mul_pow, ha2, h2, Real.exp_add]
    field_simp
  have hft : Tendsto (fun t ↦ √(2 * x) * Real.sinh (t / 2)) atTop atTop := by
    have : Tendsto (fun t : ℝ ↦ √(2 * x) * (t / 2)) atTop atTop :=
      (tendsto_id.atTop_div_const two_pos).const_mul_atTop ha0
    refine tendsto_atTop_mono' _ ?_ this
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.2 (by linarith)) ha0.le
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t ↦ √(2 * x) * Real.sinh (t / 2))
      (√(2 * x) * Real.cosh (t / 2) / 2) (Ioi t) t := by
    intro t _
    have := ((Real.hasDerivAt_sinh (t / 2)).comp t ((hasDerivAt_id t).div_const 2)).const_mul
      (√(2 * x))
    refine (this.congr_deriv ?_).hasDerivWithinAt
    ring
  have hint2 : IntegrableOn (fun t ↦ ((fun v : ℝ ↦ Real.exp (-v ^ 2) / √(1 + v ^ 2 / (2 * x))) ∘
      (fun t ↦ √(2 * x) * Real.sinh (t / 2))) t * (√(2 * x) * Real.cosh (t / 2) / 2)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine IntegrableOn.congr_fun ((Real.integrableOn_exp_neg_mul_cosh hx).const_mul
      (√(2 * x) / 2 * Real.exp x)) (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Function.comp_apply]; rw [hpt t]
  have hsub := integral_comp_mul_deriv_Ioi (a := 0)
    (by fun_prop : Continuous fun t ↦ √(2 * x) * Real.sinh (t / 2)).continuousOn hft hderiv
    hgc.continuousOn hgint.integrableOn hint2
  simp only [Function.comp_apply, hpt, Real.sinh_zero, zero_div, mul_zero] at hsub
  rw [integral_const_mul] at hsub
  have h2x : √(2 / x) = 2 / √(2 * x) := by
    rw [show (2 : ℝ) / x = (2 / √(2 * x)) ^ 2 by rw [div_pow, ha2]; field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [← hsub, h2x, Real.exp_neg]
  field_simp

theorem kern_one_ofReal {x : ℝ} (hx : 0 < x) (r : ℝ) :
    kern 1 x r = ((Real.exp (-r ^ 2) / √(1 + r ^ 2 / (2 * x)) : ℝ) : ℂ) := by
  have hb : 0 < 1 + r ^ 2 / (2 * x) := by positivity
  have hbase : (1 : ℂ) + ((r ^ 2 : ℝ) : ℂ) * (1 ^ 2 / (2 * (x : ℂ))) =
      ((1 + r ^ 2 / (2 * x) : ℝ) : ℂ) := by push_cast; ring
  have hpow : (((1 + r ^ 2 / (2 * x) : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ)) =
      (((√(1 + r ^ 2 / (2 * x)))⁻¹ : ℝ) : ℂ) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow hb.le, Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
  rw [kern, hbase, hpow, div_eq_mul_inv]
  push_cast
  ring_nf

theorem Φ_one_ofReal {x : ℝ} (hx : 0 < x) :
    Φ 1 x = ((∫ v in Ioi 0, Real.exp (-v ^ 2) / √(1 + v ^ 2 / (2 * x)) : ℝ) : ℂ) := by
  unfold Φ
  simp_rw [kern_one_ofReal hx]
  exact integral_ofReal

/-- On the positive axis: `x^{1/2} K₀(x) = √2 e^{−x} Φ(1, x)`. -/
theorem cpow_mul_besselK₀_ofReal {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (1 / 2 : ℂ) * besselK₀ x = √2 * cexp (-x) * Φ 1 x := by
  rw [besselK₀_ofReal_eq_integral hx, integral_exp_neg_mul_cosh_eq hx, Φ_one_ofReal hx]
  have hx' : (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hx.le]; push_cast; ring_nf
  have key : √x * √(2 / x) = √2 := by
    rw [← Real.sqrt_mul hx.le]; congr 1; field_simp
  rw [hx', ← ofReal_neg, ← ofReal_exp]
  norm_cast
  rw [← key]; ring

/-! ### Continuation to the slit plane by the identity theorem -/

/-- Points of a real interval around `c` accumulate at `c` in `ℂ`. -/
theorem frequently_ofReal {P : ℂ → Prop} {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (h : ∀ x : ℝ, a < x → x < b → P x) : ∃ᶠ z in 𝓝[≠] (c : ℂ), P z := by
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] c, P (x : ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hac hcb)] with x hx using h x hx.1 hx.2
  have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] c) (𝓝[≠] (c : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto c).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h' ↦ hx (ofReal_injective h')
  exact ht.frequently hev.frequently

theorem div_two_mul_mem_slitPlane_one {z : ℂ} (hz : z ∈ slitPlane) :
    (1 : ℂ) ^ 2 / (2 * z) ∈ slitPlane := by
  have hz0 := slitPlane_ne_zero hz
  rw [mem_slitPlane_iff] at hz ⊢
  have hN : 0 < normSq (2 * z) := normSq_pos.2 (mul_ne_zero two_ne_zero hz0)
  simp only [one_pow, div_re, div_im, one_re, one_im, mul_re, mul_im, re_ofNat, im_ofNat] at hN ⊢
  rcases hz with h | h
  · left; simp only [zero_mul, sub_zero, zero_div, add_zero, one_mul]; positivity
  · right
    intro h0
    have h1 : (2 * z.im) / normSq (2 * z) = 0 := by
      simp only [zero_mul, zero_div, one_mul, add_zero, zero_sub, neg_eq_zero] at h0; exact h0
    rcases div_eq_zero_iff.1 h1 with h1 | h1
    · exact h (by linarith)
    · linarith

theorem differentiableOn_Φ_one : DifferentiableOn ℂ (Φ 1) slitPlane :=
  differentiableOn_Φ_z (by simp) isOpen_slitPlane (fun _ hz ↦ slitPlane_ne_zero hz)
    fun _ hz ↦ div_two_mul_mem_slitPlane_one hz

/-- **`K₀` through a Gaussian integral** (from DLMF 10.32.8 with `ν = 0`): on the slit plane,
`z^{1/2} K₀(z) = √2 e^{−z} ∫₀^∞ e^{−v²} (1 + v²/(2z))^{−1/2} dv` (principal branches). -/
theorem cpow_mul_besselK₀_eq {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ (1 / 2 : ℂ) * besselK₀ z = √2 * cexp (-z) * Φ 1 z := by
  have hL : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ (1 / 2 : ℂ) * besselK₀ z) slitPlane := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_slitPlane
    exact ((differentiableAt_id.cpow_const hz).mul
      (differentiableOn_besselK₀.differentiableAt (isOpen_slitPlane.mem_nhds hz))
      ).differentiableWithinAt
  have hR : AnalyticOnNhd ℂ (fun z : ℂ ↦ √2 * cexp (-z) * Φ 1 z) slitPlane :=
    DifferentiableOn.analyticOnNhd ((by fun_prop : Differentiable ℂ fun z : ℂ ↦ (√2 : ℂ) *
      cexp (-z)).differentiableOn.mul differentiableOn_Φ_one) isOpen_slitPlane
  refine hL.eqOn_of_preconnected_of_frequently_eq hR
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane ?_ hz
  have := frequently_ofReal (P := fun z : ℂ ↦ z ^ (1 / 2 : ℂ) * besselK₀ z =
    √2 * cexp (-z) * Φ 1 z) (a := 0) (b := 2) (c := 1) one_pos one_lt_two
    fun x hx _ ↦ cpow_mul_besselK₀_ofReal hx
  simpa using this

/-! ### Rotating the path of integration -/

theorem Φ_ofReal_eq_of_pos (x : ℝ) {s : ℝ} (hs : 0 < s) : Φ s x = Φ 1 x := by
  have hk (r : ℝ) : kern s x r = kern 1 x (s * r) * s := by
    simp only [kern]; push_cast; ring_nf
  unfold Φ
  simp_rw [hk]
  rw [integral_mul_const, integral_comp_mul_left_Ioi (fun r ↦ kern 1 x r) 0 hs, mul_zero,
    Complex.real_smul, mul_comm, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hs.ne', ofReal_one,
    one_mul]

theorem re_sq_of_mem_ball {q : ℂ} (hq : q ∈ ball (2 : ℂ) (6 / 5)) : 1 / 2 ≤ (q ^ 2).re := by
  rw [mem_ball, dist_eq] at hq
  have h := sq_lt_sq' (by linarith [norm_nonneg (q - 2)]) hq
  rw [← normSq_eq_norm_sq, normSq_apply] at h
  simp only [sub_re, sub_im, re_ofNat, im_ofNat, sub_zero] at h
  rw [sq, mul_re]
  nlinarith [sq_nonneg (q.re - 2 + 1)]

theorem norm_le_of_mem_ball {q : ℂ} (hq : q ∈ ball (2 : ℂ) (6 / 5)) : ‖q‖ ≤ 4 := by
  rw [mem_ball, dist_eq] at hq
  have := norm_le_norm_add_norm_sub' q 2
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  linarith

theorem sq_div_mem_slitPlane {q : ℂ} (hq : 0 < (q ^ 2).re) {x : ℝ} (hx : 0 < x) :
    q ^ 2 / (2 * (x : ℂ)) ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  rw [show (2 * (x : ℂ)) = ((2 * x : ℝ) : ℂ) by push_cast; ring, div_ofReal_re]
  positivity

/-- **Rotation of the path** `v ∈ (0, ∞)` to `v ∈ (2 + i)(0, ∞)` for real `x > 0`: `ζ ↦ Φ(ζ, x)` is
holomorphic near the positive axis and constant on it. -/
theorem Φ_ofReal_eq {x : ℝ} (hx : 0 < x) : Φ (2 + I) x = Φ 1 x := by
  have hdiff : DifferentiableOn ℂ (fun ζ ↦ Φ ζ x) (ball (2 : ℂ) (6 / 5)) := by
    refine differentiableOn_integral_of_dominated isOpen_ball measurableSet_Ioi
      (fun r _ q hq ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
    · have hw := sq_div_mem_slitPlane (lt_of_lt_of_le one_half_pos (re_sq_of_mem_ball hq)) hx
      have hx2 : (2 : ℂ) * x ≠ 0 := by
        exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hx.ne')
      have h1 : DifferentiableAt ℂ (fun q : ℂ ↦ 1 + ((r ^ 2 : ℝ) : ℂ) * (q ^ 2 / (2 * x))) q := by
        fun_prop (disch := exact hx2)
      have h2 := h1.cpow_const (c := -(1 / 2 : ℂ)) (one_add_mul_mem_slitPlane hw (sq_nonneg r))
      have h3 : DifferentiableAt ℂ (fun q : ℂ ↦ cexp (-(q * r) ^ 2)) q := by fun_prop
      exact ((h3.mul h2).mul differentiableAt_id).differentiableWithinAt
    · exact (continuous_kern (sq_div_mem_slitPlane
        (lt_of_lt_of_le one_half_pos (re_sq_of_mem_ball hq)) hx)).aestronglyMeasurable
    · refine ⟨fun r ↦ 4 * Real.exp (-(1 / 2) * r ^ 2),
        ((integrable_exp_neg_mul_sq one_half_pos).const_mul 4).integrableOn, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds ‹p ∈ _›] with q hq r _
      have hre := re_sq_of_mem_ball hq
      have hw : 0 ≤ (q ^ 2 / (2 * (x : ℂ))).re := by
        rw [show (2 * (x : ℂ)) = ((2 * x : ℝ) : ℂ) by push_cast; ring, div_ofReal_re]
        have : 0 < 2 * x := by positivity
        exact div_nonneg (by linarith) this.le
      have h := norm_kern_le (z := (x : ℂ)) (r := r) one_pos
        (one_le_norm_one_add_mul hw (sq_nonneg r)) hre
      rw [Real.one_rpow, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right (norm_le_of_mem_ball hq) (Real.exp_pos _).le)
  have hconst : AnalyticOnNhd ℂ (fun _ : ℂ ↦ Φ 1 x) (ball (2 : ℂ) (6 / 5)) :=
    fun _ _ ↦ analyticAt_const
  have heq := (hdiff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq hconst
    (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num))
    (by
      have := frequently_ofReal (P := fun ζ : ℂ ↦ Φ ζ x = Φ 1 x) (a := 1) (b := 3) (c := 2)
        one_lt_two (by norm_num) fun s hs _ ↦ Φ_ofReal_eq_of_pos x (by linarith)
      simpa using this)
  exact heq (by rw [mem_ball, dist_eq]; simp; norm_num)

/-! ### No zeros in the slit plane -/

/-- The principal `a^{−1/2}` has positive real part on the slit plane. -/
theorem re_cpow_neg_half_pos {a : ℂ} (ha : a ∈ slitPlane) : 0 < (a ^ (-(1 / 2 : ℂ))).re := by
  have ha0 := slitPlane_ne_zero ha
  have harg := (mem_slitPlane_iff_arg.1 ha).1
  have h1 := neg_pi_lt_arg a
  have h2 : a.arg < π := lt_of_le_of_ne (arg_le_pi a) harg
  rw [cpow_def_of_ne_zero ha0, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · simp only [mul_im, log_re, log_im, neg_re, neg_im, div_re, div_im, one_re, one_im]
    norm_num; linarith
  · simp only [mul_im, log_re, log_im, neg_re, neg_im, div_re, div_im, one_re, one_im]
    norm_num; linarith

theorem re_kern_one_pos {z : ℂ} (hz : z ∈ slitPlane) (r : ℝ) : 0 < (kern 1 z r).re := by
  have hw := div_two_mul_mem_slitPlane_one hz
  have he : cexp (-((1 : ℂ) * r) ^ 2) = ((Real.exp (-r ^ 2) : ℝ) : ℂ) := by
    rw [ofReal_exp]; push_cast; ring_nf
  rw [kern, he, mul_one, re_ofReal_mul]
  exact mul_pos (Real.exp_pos _) (re_cpow_neg_half_pos (one_add_mul_mem_slitPlane hw (sq_nonneg r)))

theorem re_Φ_one_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < (Φ 1 z).re := by
  have hint := integrableOn_kern (ζ := 1) (by simp) (div_two_mul_mem_slitPlane_one hz)
  have h := integral_re hint
  simp only [RCLike.re_to_complex] at h
  unfold Φ
  rw [← h]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun r ↦ (re_kern_one_pos hz r).le) hint.re).2 ?_
  have h_supp : Function.support (fun r ↦ (kern 1 z r).re) = univ :=
    eq_univ_of_forall fun r ↦ (re_kern_one_pos hz r).ne'
  rw [h_supp, univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- **`K₀` has no zeros in the slit plane** `|arg z| < π`. -/
theorem besselK₀_ne_zero {z : ℂ} (hz : z ∈ slitPlane) : besselK₀ z ≠ 0 := by
  intro h0
  have h := cpow_mul_besselK₀_eq hz
  rw [h0, mul_zero] at h
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hΦ : Φ 1 z = 0 := by
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact absurd h' (mul_ne_zero h2 (exp_ne_zero _))
    · exact h'
  have := re_Φ_one_pos hz
  rw [hΦ, zero_re] at this
  exact lt_irrefl _ this

/-! ### The rotated representation on `{Re z > 0} ∪ {Im z > 0}` -/

theorem rot_eq (z : ℂ) (p : ℂ) (hp : p * (2 * z) = (2 + I) ^ 2) :
    p.re * (2 * z.re) - p.im * (2 * z.im) = 3 ∧ p.re * (2 * z.im) + p.im * (2 * z.re) = 4 := by
  have h1 := congrArg re hp
  have h2 := congrArg im hp
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, sq, add_re, add_im, I_re, I_im] at h1 h2
  constructor <;> linarith

theorem rot_mul {z : ℂ} (hz : z ≠ 0) : (2 + I) ^ 2 / (2 * z) * (2 * z) = (2 + I) ^ 2 :=
  div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hz)

theorem rot_mem_slitPlane {z : ℂ} (hz : 0 < z.re ∨ 0 < z.im) :
    (2 + I) ^ 2 / (2 * z) ∈ slitPlane := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  obtain ⟨h1, h2⟩ := rot_eq z _ (rot_mul hz0)
  rw [mem_slitPlane_iff]
  by_contra hc
  simp only [not_or, not_lt, not_not] at hc
  rw [hc.2] at h1 h2
  rcases hz with h | h <;> nlinarith [hc.1]

/-- For `Im z > 0`, `p = (2 + i)²/(2z)` has `|Im p| ≥ |Re p|` whenever `Re p < 0`. -/
theorem rot_bound {z : ℂ} (hz : 0 < z.im) (t : ℝ) (ht : 0 ≤ t) :
    1 / 2 ≤ ‖1 + (t : ℂ) * ((2 + I) ^ 2 / (2 * z))‖ := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  set p := (2 + I) ^ 2 / (2 * z)
  obtain ⟨h1, h2⟩ := rot_eq z p (rot_mul hz0)
  rcases le_or_gt 0 p.re with hre | hre
  · exact le_trans (by norm_num) (one_le_norm_one_add_mul hre ht)
  · have hp0 : p ≠ 0 := by rintro h; rw [h] at h1; simp at h1
    -- `Re p · N = 3A + 4B`, `Im p · N = 4A − 3B` with `A = 2 Re z`, `B = 2 Im z`
    have hB : 0 < 2 * z.im := by positivity
    generalize 2 * z.re = A at h1 h2
    generalize 2 * z.im = B at h1 h2 hB
    have hN : 0 < A ^ 2 + B ^ 2 := by positivity
    have e1 : p.re * (A ^ 2 + B ^ 2) = 3 * A + 4 * B := by linear_combination A * h1 + B * h2
    have e2 : p.im * (A ^ 2 + B ^ 2) = 4 * A - 3 * B := by linear_combination -B * h1 + A * h2
    have hneg : 3 * A + 4 * B < 0 := by rw [← e1]; exact mul_neg_of_neg_of_pos hre hN
    have hsq : (3 * A + 4 * B) ^ 2 ≤ (4 * A - 3 * B) ^ 2 := by nlinarith
    have hsq' : p.re ^ 2 ≤ p.im ^ 2 := by
      have : (p.re * (A ^ 2 + B ^ 2)) ^ 2 ≤ (p.im * (A ^ 2 + B ^ 2)) ^ 2 := by
        rw [e1, e2]; exact hsq
      rw [mul_pow, mul_pow] at this
      exact le_of_mul_le_mul_right this (by positivity : (0 : ℝ) < (A ^ 2 + B ^ 2) ^ 2)
    have hnorm : ‖p‖ ≤ 2 * |p.im| := by
      rw [← Real.sqrt_sq (norm_nonneg p), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * |p.im|)]
      refine Real.sqrt_le_sqrt ?_
      rw [← normSq_eq_norm_sq, normSq_apply, mul_pow, sq_abs]
      nlinarith
    refine le_trans ?_ (abs_im_div_norm_le_norm_one_add_mul hp0 t)
    rw [le_div_iff₀ (norm_pos_iff.2 hp0)]
    linarith

theorem isOpen_rotDomain : IsOpen ({z : ℂ | 0 < z.re} ∪ {z | 0 < z.im}) :=
  (isOpen_lt continuous_const continuous_re).union (isOpen_lt continuous_const continuous_im)

theorem Φ_one_eq_rot {z : ℂ} (hz : 0 < z.re ∨ 0 < z.im) : Φ 1 z = Φ (2 + I) z := by
  set U := {z : ℂ | 0 < z.re} ∪ {z | 0 < z.im}
  have hU0 : ∀ z ∈ U, z ≠ 0 := by rintro z hz rfl; rcases hz with h | h <;> simp at h
  have hUs : U ⊆ slitPlane := fun z hz ↦ by
    rcases hz with h | h
    · exact mem_slitPlane_iff.2 (Or.inl h)
    · exact mem_slitPlane_iff.2 (Or.inr h.ne')
  have hre : 0 < ((2 + I) ^ 2).re := by simp [sq]; norm_num
  have h1 := (differentiableOn_Φ_one.mono hUs).analyticOnNhd isOpen_rotDomain
  have h2 := (differentiableOn_Φ_z hre isOpen_rotDomain hU0 fun z hz ↦ rot_mem_slitPlane hz
    ).analyticOnNhd isOpen_rotDomain
  have hconn : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).isPreconnected).union (1 + I) (by simp) (by simp)
      (convex_halfSpace_im_gt 0).isPreconnected
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 hconn (show (1 : ℂ) ∈ U by simp [U]) ?_ hz
  have := frequently_ofReal (P := fun z : ℂ ↦ Φ 1 z = Φ (2 + I) z) (a := 0) (b := 2) (c := 1)
    one_pos one_lt_two fun x hx _ ↦ (Φ_ofReal_eq hx).symm
  simpa using this

/-! ### Uniform large-argument asymptotics -/

/-- For `|1 + u| ≥ δ > 0`: `|(1 + u)^{−1/2} − 1| ≤ |u|/√δ` (principal branch). -/
theorem norm_cpow_neg_half_sub_one_le {u : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ ‖1 + u‖) :
    ‖(1 + u) ^ (-(1 / 2 : ℂ)) - 1‖ ≤ ‖u‖ / √δ := by
  have ha : (1 + u) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; linarith
  have hs2 : ((1 + u) ^ (2⁻¹ : ℂ)) ^ 2 = 1 + u := by
    simp
  have hsre : 0 ≤ ((1 + u) ^ (2⁻¹ : ℂ)).re := by rw [cpow_inv_two_re]; exact Real.sqrt_nonneg _
  have hsnorm : √δ ≤ ‖(1 + u) ^ (2⁻¹ : ℂ)‖ := by
    rw [norm_cpow_of_ne_zero ha]
    simp only [inv_re, re_ofNat, normSq_ofNat, inv_im, im_ofNat, neg_zero, zero_div, mul_zero,
      Real.exp_zero, div_one]
    rw [show (2 : ℝ) / (2 * 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt h
  have hpow : (1 + u) ^ (-(1 / 2 : ℂ)) = ((1 + u) ^ (2⁻¹ : ℂ))⁻¹ := by
    rw [one_div, cpow_neg]
  generalize (1 + u) ^ (2⁻¹ : ℂ) = s at hs2 hsre hsnorm hpow
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero] at hs2; exact ha hs2.symm
  have h1s : 1 ≤ ‖1 + s‖ := le_trans (by simp only [add_re, one_re]; linarith) (re_le_norm _)
  have h1s0 : 1 + s ≠ 0 := by intro h0; rw [h0, norm_zero] at h1s; linarith
  have key : s⁻¹ - 1 = -u / (s * (1 + s)) := by
    rw [eq_div_iff (mul_ne_zero hs0 h1s0)]
    field_simp
    linear_combination (-1 : ℂ) * hs2
  rw [hpow, key, norm_div, norm_neg, norm_mul]
  have hδ' : 0 < √δ := Real.sqrt_pos.2 hδ
  calc ‖u‖ / (‖s‖ * ‖1 + s‖) ≤ ‖u‖ / (√δ * 1) := by gcongr
    _ = ‖u‖ / √δ := by rw [mul_one]

/-- The Gaussian integral along the rotated ray: `∫₀^∞ e^{−((2+i)r)²} (2+i) dr = √π/2`. -/
theorem integral_gaussian_rot :
    ∫ r in Ioi (0 : ℝ), cexp (-((2 + I) * r) ^ 2) * (2 + I) = (√π / 2 : ℝ) := by
  have hb : 0 < ((2 + I) ^ 2).re := by simp [sq]; norm_num
  have hζ : (2 + I : ℂ) ≠ 0 := by
    intro h; have := congrArg re h; simp at this
  have h1 : ∀ r : ℝ, cexp (-((2 + I) * r) ^ 2) = cexp (-((2 + I) ^ 2) * (r : ℂ) ^ 2) := by
    intro r; ring_nf
  simp_rw [h1]
  rw [integral_mul_const, integral_gaussian_complex_Ioi hb]
  set y : ℂ := (√π : ℂ) / (2 + I)
  have hy : 0 < y.re := by
    simp only [y, div_re, ofReal_re, ofReal_im, add_re, add_im, re_ofNat, im_ofNat, I_re, I_im,
      zero_mul]
    have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    have : 0 < normSq (2 + I) := normSq_pos.2 hζ
    positivity
  have hy2 : (π / (2 + I) ^ 2 : ℂ) = y ^ 2 := by
    simp only [y, div_pow]
    congr 1
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [hy2, one_div, sq_cpow_two_inv hy]
  simp only [y]
  push_cast
  field_simp

/-- `C₁ = ∫₀^∞ r² e^{−3r²} dr`, the constant of the uniform bound `norm_Φ_rot_sub_le`. -/
noncomputable def rotConst : ℝ := ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-3 * r ^ 2)

theorem integrable_sq_mul_exp_neg_three_mul_sq :
    Integrable fun r : ℝ ↦ r ^ 2 * Real.exp (-3 * r ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 3) (by norm_num) (s := 2) (by norm_num)
  simp_rw [Real.rpow_two] at h
  exact h

theorem norm_two_add_I_sq : ‖(2 + I : ℂ)‖ ^ 2 = 5 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; simp; norm_num

theorem re_two_add_I_sq : ((2 + I : ℂ) ^ 2).re = 3 := by simp [sq]; norm_num

/-- **Uniform bound on the rotated integral**: for `Im z > 0`,
`|Φ(2 + i, z) − √π/2| ≤ 15 C₁/|z|`, `C₁ = ∫₀^∞ r² e^{−3r²} dr`. -/
theorem norm_Φ_rot_sub_le {z : ℂ} (hz : 0 < z.im) :
    ‖Φ (2 + I) z - ((√π / 2 : ℝ) : ℂ)‖ ≤ 15 * rotConst / ‖z‖ := by
  set ζ : ℂ := 2 + I with hζdef
  have hb : 0 < (ζ ^ 2).re := by rw [re_two_add_I_sq]; norm_num
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hw := rot_mem_slitPlane (Or.inr hz)
  have hint1 := integrableOn_kern hb hw
  have hfeq : (fun r : ℝ ↦ cexp (-(ζ * r) ^ 2) * ζ) =
      fun r : ℝ ↦ cexp (-(ζ ^ 2) * (r : ℂ) ^ 2) * ζ := by
    funext r; ring_nf
  have hint2 : IntegrableOn (fun r : ℝ ↦ cexp (-(ζ * r) ^ 2) * ζ) (Ioi 0) := by
    rw [hfeq]; exact ((integrable_cexp_neg_mul_sq hb).mul_const ζ).integrableOn
  have hζn2 : ‖ζ‖ ^ 2 = 5 := norm_two_add_I_sq
  have hζn : ‖ζ‖ ≤ 3 := by nlinarith [norm_nonneg ζ]
  have hsq : (1 / 2 : ℝ) ≤ √(1 / 2 : ℝ) := (Real.le_sqrt (by norm_num) (by norm_num)).2
    (by norm_num)
  have hpt : ∀ r : ℝ, ‖kern ζ z r - cexp (-(ζ * r) ^ 2) * ζ‖ ≤
      15 / ‖z‖ * (r ^ 2 * Real.exp (-3 * r ^ 2)) := by
    intro r
    have hsplit : kern ζ z r - cexp (-(ζ * r) ^ 2) * ζ = cexp (-(ζ * r) ^ 2) *
        ((1 + ((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z))) ^ (-(1 / 2 : ℂ)) - 1) * ζ := by
      unfold kern; ring
    have he : ‖cexp (-(ζ * r) ^ 2)‖ = Real.exp (-3 * r ^ 2) := by
      rw [norm_exp]
      congr 1
      rw [neg_re, mul_pow, ← ofReal_pow, re_mul_ofReal, re_two_add_I_sq]; ring
    have hp : ‖((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z))‖ = r ^ 2 * (5 / (2 * ‖z‖)) := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (sq_nonneg r), norm_div, norm_mul, norm_pow,
        hζn2]
      simp
    have hc := norm_cpow_neg_half_sub_one_le (by norm_num : (0 : ℝ) < 1 / 2)
      (rot_bound hz (r ^ 2) (sq_nonneg r))
    rw [hp] at hc
    have hA : 0 ≤ r ^ 2 * (5 / (2 * ‖z‖)) := by positivity
    have hc' : r ^ 2 * (5 / (2 * ‖z‖)) / √(1 / 2) ≤ r ^ 2 * (5 / (2 * ‖z‖)) / (1 / 2) :=
      div_le_div_of_nonneg_left hA (by norm_num) hsq
    rw [hsplit, norm_mul, norm_mul, he]
    calc Real.exp (-3 * r ^ 2) *
          ‖(1 + ((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z))) ^ (-(1 / 2 : ℂ)) - 1‖ * ‖ζ‖
        ≤ Real.exp (-3 * r ^ 2) * (r ^ 2 * (5 / (2 * ‖z‖)) / (1 / 2)) * 3 := by
          gcongr; exact hc.trans hc'
      _ = 15 / ‖z‖ * (r ^ 2 * Real.exp (-3 * r ^ 2)) := by field_simp; ring
  have hgauss := integral_gaussian_rot
  unfold Φ
  rw [← hgauss, ← integral_sub hint1 hint2]
  calc ‖∫ r in Ioi 0, (kern ζ z r - cexp (-(ζ * r) ^ 2) * ζ)‖
      ≤ ∫ r in Ioi 0, 15 / ‖z‖ * (r ^ 2 * Real.exp (-3 * r ^ 2)) :=
        norm_integral_le_of_norm_le
          (integrable_sq_mul_exp_neg_three_mul_sq.integrableOn.const_mul _)
          (Eventually.of_forall hpt)
    _ = 15 * rotConst / ‖z‖ := by rw [integral_const_mul, rotConst]; ring

/-- `Q(z) = z^{1/2} e^z K₀(z)` (principal branch). -/
noncomputable def besselK₀Q (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ) * cexp z * besselK₀ z

theorem besselK₀Q_conj {z : ℂ} (hz : z ∈ slitPlane) :
    besselK₀Q (conj z) = conj (besselK₀Q z) := by
  have harg : (conj z).arg ≠ π := slitPlane_arg_ne_pi (by
    rw [mem_slitPlane_iff] at hz ⊢; simpa using hz)
  have h1 : (conj z) ^ (1 / 2 : ℂ) = conj (z ^ (1 / 2 : ℂ)) := by
    have := cpow_conj (conj z) (1 / 2 : ℂ) harg
    rwa [show conj (1 / 2 : ℂ) = 1 / 2 from Complex.ext (by simp) (by simp), conj_conj] at this
  rw [besselK₀Q, besselK₀Q, h1, exp_conj, besselK₀_conj hz, map_mul, map_mul]

/-- **Uniform large-argument asymptotics of `K₀`** off the real axis (DLMF 10.40.2 with the
error bound of DLMF 10.40(ii), up to `|arg z| = π` from either side):
`|z^{1/2} e^z K₀(z) − √(π/2)| ≤ C/|z|` for `Im z ≠ 0`. -/
theorem norm_besselK₀Q_sub_le {z : ℂ} (hz : z.im ≠ 0) :
    ‖besselK₀Q z - ((√(π / 2) : ℝ) : ℂ)‖ ≤ 15 * √2 * rotConst / ‖z‖ := by
  have hc : ((√(π / 2) : ℝ) : ℂ) = (√2 : ℂ) * ((√π / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_div' π (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (0 : ℝ) < √2 := by positivity
    push_cast
    field_simp
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast; ring
  have hup : ∀ z : ℂ, 0 < z.im →
      ‖besselK₀Q z - ((√(π / 2) : ℝ) : ℂ)‖ ≤ 15 * √2 * rotConst / ‖z‖ := by
    intro z hz
    have hs : z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr hz.ne')
    have hQ : besselK₀Q z = √2 * Φ (2 + I) z := by
      rw [besselK₀Q, mul_right_comm, cpow_mul_besselK₀_eq hs, Φ_one_eq_rot (Or.inr hz),
        mul_right_comm, mul_assoc (√2 : ℂ), ← exp_add, neg_add_cancel, exp_zero, mul_one]
    rw [hQ, hc, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc √2 * ‖Φ (2 + I) z - ((√π / 2 : ℝ) : ℂ)‖ ≤ √2 * (15 * rotConst / ‖z‖) := by
          gcongr; exact norm_Φ_rot_sub_le hz
      _ = 15 * √2 * rotConst / ‖z‖ := by ring
  rcases hz.lt_or_gt with h | h
  · have hs : conj z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr (by simp; linarith))
    have h' := hup (conj z) (by simp; linarith)
    have hq := besselK₀Q_conj hs
    rw [conj_conj] at hq
    rw [hq, ← conj_ofReal, ← map_sub, Complex.norm_conj]
    simpa [Complex.norm_conj] using h'
  · exact hup z h

end K3Atoms.BesselK0Uniform
