module

public import Mathlib
public import K3Atoms.LevinGrowth

/-!
# Abel summation for a genus-one product with zeros on one ray

Layer L3 of the Levin growth theory (Abel summation), for the input of Lemma `lem:det-tworay`
(v3: lem:det-tworay, l. 5470). Let `P = rayProduct t ψ` be the genus-one canonical product with
zeros `t k e^{iψ}` of regular density, and `z = r e^{i(ψ + φ)}` with `r > 0`, `0 < φ < 2π` (off
the zero ray). With `w = e^{iφ}` and `g(x) = log |E₁(x w)|`,

## Main results

* `log_norm_rayProduct_eq_tsum`: `P(z) ≠ 0` and `log |P(z)| = ∑_k g(r / t_k)` (absolutely
  convergent, from Tau Ceti's genus-one products and `Real.rexp_tsum_eq_tprod`);
* `log_norm_eq_integral`: `g(y) = ∫₀^y g'(x) dx`, with
  `g'(x) = dLogNorm w x = −Re (x w² / (1 − x w))`;
* `log_norm_rayProduct_eq_integral` (**Abel summation**):
  `log |P(z)| = ∫₀^∞ n(r / x) g'(x) dx`, where `n` is the counting function of the moduli.

## Implementation notes

The last identity is Levin's `log |P(z)| = −∫₀^∞ n(t) ∂_t log |E₁(z / (t e^{iψ}))| dt` after the
substitution `t = r / x`; it is proved by Fubini (`integral_tsum_of_summable_integral_norm`) on
`∑_k ∫₀^{r/t_k} g'`, which converges absolutely because `|g'(x)| ≤ x / sin (φ/2)`
(`abs_dLogNorm_le`, from `‖1 − x e^{iφ}‖ ≥ sin (φ/2) (1 + x)`) and `∑ t_k^{−2} < ∞`.
A Tau Ceti module.

## References

* B. Ja. Levin, *Distribution of zeros of entire functions*, Ch. II §1.
-/

@[expose] public section

namespace K3Atoms.LevinAbel

open Real Set MeasureTheory Filter Topology
open Complex (I exp slitPlane weierstrassFactor)
open K3Atoms.DetTwoRay K3Atoms.LevinIntegrals

variable {φ : ℝ}

/-- `‖1 − x e^{iφ}‖ ≥ |sin (φ/2)| (1 + x)` for `x ≥ 0`. -/
theorem abs_sin_half_mul_le_norm_one_sub (φ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |Real.sin (φ / 2)| * (1 + x) ≤ ‖1 - (x : ℂ) * exp (φ * I)‖ := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, mul_pow, sq_abs,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.sub_im,
    Complex.one_im, Complex.mul_im, zero_mul, sub_zero, zero_sub, add_zero]
  have hφ : φ = 2 * (φ / 2) := by ring
  rw [hφ, Real.cos_two_mul, Real.sin_two_mul, ← hφ]
  have h := Real.sin_sq_add_cos_sq (φ / 2)
  set a := Real.sin (φ / 2)
  set b := Real.cos (φ / 2)
  have : (1 - x * (2 * b ^ 2 - 1)) * (1 - x * (2 * b ^ 2 - 1)) +
      -(x * (2 * a * b)) * -(x * (2 * a * b)) - a ^ 2 * (1 + x) ^ 2 = (b * (1 - x)) ^ 2 := by
    linear_combination (4 * x ^ 2 * b ^ 2 - (1 + x) ^ 2) * h
  nlinarith [sq_nonneg (b * (1 - x))]

/-- For `0 < φ < 2π`, `sin (φ/2) > 0`. -/
theorem sin_half_pos (hφ : φ ∈ Ioo 0 (2 * π)) : 0 < Real.sin (φ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])

/-- For `0 < φ < 2π` and `x ≥ 0`, `x e^{iφ} ≠ 1`. -/
theorem ofReal_mul_exp_ne_one (hφ : φ ∈ Ioo 0 (2 * π)) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) * exp (φ * I) ≠ 1 := fun h ↦
  Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hφ hx) (by rw [h, sub_self])

/-- The derivative of `x ↦ log ‖E₁(x w)‖`: `Re (−w / (1 − x w) + w) = −Re (x w² / (1 − x w))`. -/
noncomputable def dLogNorm (w : ℂ) (x : ℝ) : ℝ := (-w / (1 - (x : ℂ) * w) + w).re

/-- `g(x) = log ‖E₁(x e^{iφ})‖` has derivative `dLogNorm (e^{iφ}) x` at every `x ≥ 0`
(`0 < φ < 2π`). -/
theorem hasDerivAt_log_norm (hφ : φ ∈ Ioo 0 (2 * π)) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ ↦ Real.log ‖weierstrassFactor 1 (y * exp (φ * I))‖)
      (dLogNorm (exp (φ * I)) x) x := by
  set w := exp (φ * I)
  have hslit := one_sub_mul_mem_slitPlane hφ hx
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - (t : ℂ) * w) (-w) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const w).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) w x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const w
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((h1.clog_real hslit).add h2)
  simp only [Complex.reCLM_apply, Function.comp_def] at h
  refine h.congr_of_eventuallyEq ?_
  have hopen : IsOpen {y : ℝ | (y : ℂ) * w ≠ 1} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds (ofReal_mul_exp_ne_one hφ hx)] with y hy
  exact log_norm_weierstrassFactor_one_eq_re hy

/-- `|g'(x)| ≤ x / (sin (φ/2) (1 + x))`, in multiplied-out form. -/
theorem abs_dLogNorm_le (hφ : φ ∈ Ioo 0 (2 * π)) {x : ℝ} (hx : 0 ≤ x) :
    Real.sin (φ / 2) * (1 + x) * |dLogNorm (exp (φ * I)) x| ≤ x := by
  set w := exp (φ * I)
  have hwn : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hne : 1 - (x : ℂ) * w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hφ hx)
  have he : -w / (1 - (x : ℂ) * w) + w = -((x : ℂ) * w ^ 2 / (1 - (x : ℂ) * w)) := by
    rw [neg_div', div_add' _ _ _ hne]
    congr 1
    ring
  have hd : |dLogNorm w x| ≤ x / ‖1 - (x : ℂ) * w‖ := by
    rw [dLogNorm, he]
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_neg, norm_div, norm_mul, norm_pow, hwn, Complex.norm_of_nonneg hx]; ring
  have hpos : 0 < ‖1 - (x : ℂ) * w‖ := norm_pos_iff.2 hne
  have hs := (sin_half_pos hφ).le
  have hle := abs_sin_half_mul_le_norm_one_sub φ hx
  rw [abs_of_nonneg hs] at hle
  calc Real.sin (φ / 2) * (1 + x) * |dLogNorm w x|
      ≤ ‖1 - (x : ℂ) * w‖ * (x / ‖1 - (x : ℂ) * w‖) := by
        gcongr
    _ = x := by field_simp

/-- `|g'(x)| ≤ x / sin (φ/2)`. -/
theorem abs_dLogNorm_le_div (hφ : φ ∈ Ioo 0 (2 * π)) {x : ℝ} (hx : 0 ≤ x) :
    |dLogNorm (exp (φ * I)) x| ≤ x / Real.sin (φ / 2) := by
  have hs := sin_half_pos hφ
  have h := abs_dLogNorm_le hφ hx
  rw [le_div_iff₀ hs]
  nlinarith [abs_nonneg (dLogNorm (exp (φ * I)) x)]

/-- `g'` is continuous on `[0, ∞)`. -/
theorem continuousOn_dLogNorm (hφ : φ ∈ Ioo 0 (2 * π)) :
    ContinuousOn (dLogNorm (exp (φ * I))) (Ici 0) := by
  intro x hx
  set w := exp (φ * I)
  have hne : 1 - (x : ℂ) * w ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hφ hx)
  have hd : Continuous fun y : ℝ ↦ 1 - (y : ℂ) * w :=
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hc : ContinuousAt (fun y : ℝ ↦ -w / (1 - (y : ℂ) * w) + w) x :=
    (continuousAt_const.div hd.continuousAt hne).add continuousAt_const
  have h := ContinuousAt.comp (f := fun y : ℝ ↦ -w / (1 - (y : ℂ) * w) + w) (g := Complex.re)
    Complex.continuous_re.continuousAt hc
  change ContinuousWithinAt (fun y : ℝ ↦ (-w / (1 - (y : ℂ) * w) + w).re) (Ici 0) x
  exact h.continuousWithinAt

/-- **The fundamental theorem of calculus for `g`**: `g(y) = ∫₀^y g'` (`g(0) = log |E₁(0)| = 0`). -/
theorem log_norm_eq_integral (hφ : φ ∈ Ioo 0 (2 * π)) {y : ℝ} (hy : 0 ≤ y) :
    Real.log ‖weierstrassFactor 1 (y * exp (φ * I))‖ =
      ∫ x in Ioc 0 y, dLogNorm (exp (φ * I)) x := by
  have hd : ∀ x ∈ uIcc 0 y, HasDerivAt
      (fun y : ℝ ↦ Real.log ‖weierstrassFactor 1 (y * exp (φ * I))‖)
      (dLogNorm (exp (φ * I)) x) x := by
    intro x hx
    rw [uIcc_of_le hy] at hx
    exact hasDerivAt_log_norm hφ hx.1
  have hi : IntervalIntegrable (dLogNorm (exp (φ * I))) volume 0 y :=
    ((continuousOn_dLogNorm hφ).mono (by
      rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable
  rw [← intervalIntegral.integral_of_le hy, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [Complex.weierstrassFactor_zero]

/-- The factors of the ray product at `z = r e^{i(ψ + φ)}`. -/
theorem div_eq_ofReal_mul_exp {s : ℝ} (hs : 0 < s) (ψ φ r : ℝ) :
    (r : ℂ) * exp ((ψ + φ : ℝ) * I) / (s * exp (ψ * I)) = ((r / s : ℝ) : ℂ) * exp (φ * I) := by
  rw [show ((ψ + φ : ℝ) : ℂ) * I = ψ * I + φ * I by push_cast; ring, Complex.exp_add]
  have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have : exp (ψ * I) ≠ 0 := Complex.exp_ne_zero _
  push_cast
  field_simp

/-- **`log |P|` as a sum over the zeros**: off the zero ray, `P(z) ≠ 0` and
`log |P(r e^{i(ψ + φ)})| = ∑_k log |E₁((r / t_k) e^{iφ})|`.

v3: beyond (cf. lem:det-tworay, l. 5470; l. 5493–5499) -/
theorem log_norm_rayProduct_eq_tsum {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t)
    (hρ0 : 0 < ρ) (hρ2 : ρ < 2) (ψ : ℝ) (hφ : φ ∈ Ioo 0 (2 * π)) {r : ℝ} (hr : 0 ≤ r) :
    rayProduct t ψ (r * exp ((ψ + φ : ℝ) * I)) ≠ 0 ∧
      Real.log ‖rayProduct t ψ (r * exp ((ψ + φ : ℝ) * I))‖ =
        ∑' k, Real.log ‖weierstrassFactor 1 ((r / t k : ℝ) * exp (φ * I))‖ := by
  set z : ℂ := r * exp ((ψ + φ : ℝ) * I)
  have hfac : ∀ k, z / (t k * exp (ψ * I)) = ((r / t k : ℝ) : ℂ) * exp (φ * I) :=
    fun k ↦ div_eq_ofReal_mul_exp (h.pos k) ψ φ r
  have hsum : Summable fun k ↦ ‖weierstrassFactor 1 (z / (t k * exp (ψ * I))) - 1‖ := by
    simpa [div_eq_inv_mul] using
      Complex.summable_norm_weierstrassFactor_one_sub_one _ (summable_slopes h hρ0 hρ2 ψ) z
  have hpos : ∀ k, 0 < ‖weierstrassFactor 1 (z / (t k * exp (ψ * I)))‖ := by
    intro k
    rw [hfac, norm_pos_iff, Ne, Complex.weierstrassFactor_eq_zero_iff]
    exact ofReal_mul_exp_ne_one hφ (div_nonneg hr (h.pos k).le)
  have hlog : Summable fun k ↦ Real.log ‖weierstrassFactor 1 (z / (t k * exp (ψ * I)))‖ := by
    simpa using hsum.summable_log_norm_one_add
  have hnorm : ‖rayProduct t ψ z‖ =
      Real.exp (∑' k, Real.log ‖weierstrassFactor 1 (z / (t k * exp (ψ * I)))‖) := by
    rw [rayProduct, (multipliable_rayProduct h hρ0 hρ2 ψ z).norm_tprod,
      Real.rexp_tsum_eq_tprod hpos hlog]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [h0, norm_zero] at hnorm
    exact (Real.exp_pos _).ne' hnorm.symm
  · rw [hnorm, Real.log_exp]
    simp only [hfac]

/-- **Abel summation for `log |P|`** (Levin, Ch. II §1): off the zero ray, with `n` the counting
function of the moduli,
`log |P(r e^{i(ψ + φ)})| = ∫₀^∞ n(r / x) g'(x) dx`, `g(x) = log |E₁(x e^{iφ})|`,
i.e. Levin's `log |P(z)| = −∫₀^∞ n(t) ∂_t log |E₁(z / (t e^{iψ}))| dt` after `t = r / x`.

v3: beyond (cf. lem:det-tworay, l. 5470; l. 5493–5499) -/
theorem log_norm_rayProduct_eq_integral {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t)
    (hρ0 : 0 < ρ) (hρ2 : ρ < 2) (ψ : ℝ) (hφ : φ ∈ Ioo 0 (2 * π)) {r : ℝ} (hr : 0 < r) :
    Real.log ‖rayProduct t ψ (r * exp ((ψ + φ : ℝ) * I))‖ =
      ∫ x in Ioi (0 : ℝ), (count t (r / x) : ℝ) * dLogNorm (exp (φ * I)) x := by
  set d := dLogNorm (exp (φ * I))
  have hs := sin_half_pos hφ
  rw [(log_norm_rayProduct_eq_tsum h hρ0 hρ2 ψ hφ hr.le).2]
  set F : ℕ → ℝ → ℝ := fun k ↦ (Iic (r / t k)).indicator d
  have hrt : ∀ k, 0 ≤ r / t k := fun k ↦ (div_pos hr (h.pos k)).le
  have hrestr : ∀ k, (volume.restrict (Ioi (0 : ℝ))).restrict (Iic (r / t k)) =
      volume.restrict (Ioc 0 (r / t k)) := by
    intro k
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  have hF : ∀ k, Real.log ‖weierstrassFactor 1 ((r / t k : ℝ) * exp (φ * I))‖ =
      ∫ x in Ioi (0 : ℝ), F k x := by
    intro k
    rw [log_norm_eq_integral hφ (hrt k), setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  have hint : ∀ k, IntegrableOn d (Ioc 0 (r / t k)) :=
    fun k ↦ ((continuousOn_dLogNorm hφ).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hFint : ∀ k, Integrable (F k) (volume.restrict (Ioi 0)) := by
    intro k
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, hrestr]
    exact hint k
  have hFnorm : ∀ k, ∫ x in Ioi (0 : ℝ), ‖F k x‖ ≤ r ^ 2 / Real.sin (φ / 2) * (t k)⁻¹ ^ 2 := by
    intro k
    have h1 : ∫ x in Ioi (0 : ℝ), ‖F k x‖ = ∫ x in Ioc 0 (r / t k), ‖d x‖ := by
      simp only [F, norm_indicator_eq_indicator_norm]
      rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
    rw [h1]
    calc ∫ x in Ioc 0 (r / t k), ‖d x‖ ≤ ∫ x in Ioc 0 (r / t k), r / t k / Real.sin (φ / 2) := by
          refine setIntegral_mono_on (hint k).norm (integrableOn_const (by simp)) measurableSet_Ioc
            fun x hx ↦ ?_
          rw [Real.norm_eq_abs]
          exact (abs_dLogNorm_le_div hφ hx.1.le).trans (by gcongr; exact hx.2)
      _ = r ^ 2 / Real.sin (φ / 2) * (t k)⁻¹ ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (hrt k), sub_zero, smul_eq_mul]
          field_simp
  have hsumm : Summable fun k ↦ ∫ x in Ioi (0 : ℝ), ‖F k x‖ :=
    ((h.summable_inv_sq hρ0 hρ2).mul_left (r ^ 2 / Real.sin (φ / 2))).of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hFnorm
  simp_rw [hF]
  rw [integral_tsum_of_summable_integral_norm hFint hsumm]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx : (0 : ℝ) < x := hx
  have hS := count_finite h.tendsto (r / x)
  have hiff : ∀ k, x ≤ r / t k ↔ t k ≤ r / x := fun k ↦ by
    rw [le_div_iff₀ (h.pos k), le_div_iff₀ hx, mul_comm]
  have hFk : ∀ k, F k x = if k ∈ hS.toFinset then d x else 0 := by
    intro k
    simp only [F, Set.indicator_apply, mem_Iic, Finite.mem_toFinset, mem_ofPred_eq, hiff]
  simp only [hFk]
  rw [tsum_eq_sum (s := hS.toFinset) (fun k hk ↦ by simp [hk]),
    Finset.sum_congr rfl (g := fun _ ↦ d x) (fun k hk ↦ by simp [hk]), Finset.sum_const,
    nsmul_eq_mul, count,
    Set.ncard_eq_toFinset_card _ hS]

end K3Atoms.LevinAbel
