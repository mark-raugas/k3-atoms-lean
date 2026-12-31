module

public import Mathlib
public import K3Atoms.Mathlib.BesselK0Uniform
public import K3Atoms.GapMonotone

/-!
# The `K₀` input of Lemma `lem:gap-monotone` from the actual Bessel function

`K3Atoms.GapMonotone.K0Input` collects, as hypotheses, the classical facts about the modified
Bessel functions `K₀`, `I₀` used in the proof of Lemma `lem:gap-monotone` of arXiv:2608.12191
(v3). Here they are proved for `K₀ := Complex.besselK₀` and `I₀ := Complex.besselI 0`
(`K3Atoms.Mathlib.BesselK0`, `K3Atoms.Mathlib.BesselK0Integral`), with the function

`F(w) = 1 / (K₀(w) K₀(w e^{−iπ}))`

of the lemma extended to the closed upper half-plane by its boundary values (`gapF`).

## Main definitions

* `gapF`: the function `F` of the lemma on the closed upper half-plane;
* `K0Input.ofBessel`: a `K0Input` for the actual `K₀`, `I₀`, `F = gapF` from the three fields
  that concern the gap `g` itself (`lift`, `g_cont`, `g_zero`).

## Main results

* `besselK₀_eq_neg_sub`: on the closed upper half-plane off `[0, ∞)`,
  `K₀(w) = K₀(−w) − iπ I₀(w)` (`K₀` takes its upper boundary values on the cut);
* `tendsto_re_besselK₀`: `Re K₀(z) → +∞` as `z → 0`, `z ≠ 0` (from `K₀(z) + log(z/2) + γ → 0`);
* `gapF_eq`, `continuousAt_gapF_zero`, `continuousOn_gapF'`: the function `F` of the
  lemma, holomorphic data on the open half-plane, continuous on the closed one, `F(0) = 0`
  (continuity uses `K₀ ≠ 0` on the slit plane, `BesselK0Uniform.besselK₀_ne_zero`);
* `gapF_asymp`: `F(w) = −(2i/π)w + O(1)` at infinity in the upper half-plane, from the uniform
  asymptotics `BesselK0Uniform.norm_besselK₀Q_sub_le` and `w^{1/2}(−w)^{1/2} = −iw`;
* `K0Input.gap_monotone_besselK₀`: the conclusion of the lemma for the actual `K₀`.

## References

* arXiv:2608.12191 (v3), Lemma `lem:gap-monotone`.
-/

@[expose] public section

namespace K3Atoms.BesselK0Input

open Complex Set Filter Topology Bornology K3Atoms.GapMonotone K3Atoms.BesselK0Uniform
open scoped Real

/-! ### `K₀` on the closed upper half-plane -/

/-- On the closed upper half-plane off `[0, ∞)`: `K₀(w) = K₀(−w) − iπ I₀(w)`. On the negative
axis this says that `K₀` (principal logarithm, `arg = π` there) takes its boundary values from
above (DLMF 10.34.2 with `m = 1`). -/
theorem besselK₀_eq_neg_sub {w : ℂ} (hw : 0 < w.im ∨ (w.im = 0 ∧ w.re < 0)) :
    besselK₀ w = besselK₀ (-w) - π * I * besselI 0 w := by
  rcases hw with hw | ⟨hw0, hwr⟩
  · have h := besselK₀_neg_of_im_neg (w := -w) (by simpa using hw)
    rw [neg_neg, besselI_zero_neg] at h
    rw [h]
  · have hlog : log (w / 2) = log (-w / 2) + π * I := by
      apply Complex.ext
      · simp only [log_re, add_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
        rw [neg_div, norm_neg]; simp
      · simp only [log_im, add_im, mul_im, ofReal_re, I_re, ofReal_im, I_im]
        rw [arg_eq_pi_iff.2 ⟨by simp; linarith, by simp [hw0]⟩,
          arg_eq_zero_iff.2 ⟨by simp; linarith, by simp [hw0]⟩]
        ring
    unfold besselK₀
    rw [besselI_zero_neg, besselK₀Series_neg, hlog]
    ring

theorem besselI_zero_im_of_im_eq_zero {w : ℂ} (hw : w.im = 0) : (besselI 0 w).im = 0 := by
  have : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hw])
  rw [this]; exact besselI_zero_ofReal_im _

/-- `Re K₀(z) → +∞` as `z → 0` in the slit plane. -/
theorem tendsto_re_besselK₀_slitPlane :
    Tendsto (fun z ↦ (besselK₀ z).re) (𝓝[slitPlane] 0) atTop := by
  have hlog : Tendsto (fun z : ℂ ↦ -Real.log (‖z‖ / 2)) (𝓝[slitPlane] 0) atTop := by
    have h1 : Tendsto (fun z : ℂ ↦ ‖z‖ / 2) (𝓝[slitPlane] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun z : ℂ ↦ ‖z‖ / 2) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ / 2)) :=
          (continuous_norm.div_const 2).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact div_pos (norm_pos_iff.2 (slitPlane_ne_zero hz)) two_pos
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  have he : Tendsto (fun z ↦ (besselK₀ z + (log (z / 2) + Real.eulerMascheroniConstant)).re
      - Real.eulerMascheroniConstant) (𝓝[slitPlane] 0) (𝓝 (0 - Real.eulerMascheroniConstant)) := by
    have := (continuous_re.tendsto 0).comp tendsto_besselK₀_add_log
    simpa using this.sub_const Real.eulerMascheroniConstant
  refine (hlog.atTop_add he).congr' ?_
  filter_upwards with z
  simp only [add_re, log_re, ofReal_re, norm_div, Complex.norm_ofNat]
  ring

/-- `Re K₀(z) → +∞` as `z → 0`, `z ≠ 0` (on the negative axis `Re K₀(z) = K₀(|z|)`). -/
theorem tendsto_re_besselK₀ : Tendsto (fun z ↦ (besselK₀ z).re) (𝓝[≠] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  have h := (tendsto_atTop.1 tendsto_re_besselK₀_slitPlane) M
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun z hz hz0 ↦ ?_⟩
  by_cases hs : z ∈ slitPlane
  · exact h hz hs
  · have hz0' : z ≠ 0 := hz0
    rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    have hre : z.re < 0 := lt_of_le_of_ne hs.1 fun h0 ↦ hz0' (Complex.ext h0 hs.2)
    have hneg : -z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
    rw [besselK₀_eq_neg_sub (Or.inr ⟨hs.2, hre⟩)]
    have hK := h (show dist (-z) 0 < δ by simpa using hz) hneg
    simp only [sub_re, mul_re, ofReal_re, I_re, ofReal_im, I_im,
      besselI_zero_im_of_im_eq_zero hs.2]
    simpa using hK

theorem tendsto_re_besselK₀_add : Tendsto (fun z ↦ (besselK₀ z + π * I * besselI 0 z).re)
    (𝓝[≠] 0) atTop := by
  have hI : Tendsto (fun z ↦ -(π * (besselI 0 z).im)) (𝓝[≠] 0) (𝓝 (-(π * 0))) := by
    have h := (differentiable_besselI_zero.continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    have := ((continuous_im.tendsto _).comp h).const_mul π
    simpa [besselI_zero_zero] using this.neg
  refine (tendsto_re_besselK₀.atTop_add hI).congr' ?_
  filter_upwards with z
  simp only [add_re, mul_re, mul_im, ofReal_re, I_re, ofReal_im, I_im]
  ring

/-! ### The function `F` of Lemma `lem:gap-monotone` -/

/-- The function `F(w) = 1/(K₀(w) K₀(w e^{−iπ}))` of Lemma `lem:gap-monotone`, written with the
continuation formula as `1/(K₀(w)(K₀(w) + iπ I₀(w)))`, so that it is defined by its boundary values
on the real axis, and `F(0) = 0`.

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
noncomputable def gapF (w : ℂ) : ℂ :=
  if w = 0 then 0 else (besselK₀ w * (besselK₀ w + π * I * besselI 0 w))⁻¹

/-- `F = 1/(K₀(w)K₀(−w))` on the open upper half-plane.

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
theorem gapF_eq {w : ℂ} (hw : 0 < w.im) : gapF w = 1 / (besselK₀ w * besselK₀ (-w)) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  simp only [gapF, hw0, ite_false, besselK₀_neg_of_im_pos hw, one_div]

theorem gapF_zero : gapF 0 = 0 := by simp [gapF]

/-- `F` is continuous at `0`: `|K₀(w)(K₀(w) + iπI₀(w))| → ∞` as `w → 0`. -/
theorem continuousAt_gapF_zero : ContinuousAt gapF 0 := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, gapF_zero]
  have hprod := tendsto_re_besselK₀.atTop_mul_atTop₀ tendsto_re_besselK₀_add
  have hnorm : Tendsto (fun z ↦ ‖besselK₀ z * (besselK₀ z + π * I * besselI 0 z)‖)
      (𝓝[≠] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ hprod
    filter_upwards [tendsto_re_besselK₀.eventually_ge_atTop 0,
      tendsto_re_besselK₀_add.eventually_ge_atTop 0] with z h1 h2
    rw [norm_mul]
    exact mul_le_mul (re_le_norm _) (re_le_norm _) h2 (norm_nonneg _)
  rw [tendsto_norm_atTop_iff_cobounded] at hnorm
  refine (tendsto_inv₀_cobounded.comp hnorm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp [gapF, hz]

/-- `F` is continuous on the closed upper half-plane, given that `K₀` has no zeros in the slit
plane.

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
theorem continuousOn_gapF (hK : ∀ z ∈ slitPlane, besselK₀ z ≠ 0) :
    ContinuousOn gapF {w | 0 ≤ w.im} := by
  intro w hw
  have hw : 0 ≤ w.im := hw
  by_cases hw0 : w = 0
  · subst hw0; exact continuousAt_gapF_zero.continuousWithinAt
  have hI0 : Continuous (besselI 0) := differentiable_besselI_zero.continuous
  by_cases hs : w ∈ slitPlane
  · -- `F` is `E⁻¹` near `w`, with `E` continuous at `w` and `E w ≠ 0`
    refine ContinuousAt.continuousWithinAt ?_
    have hKc : ContinuousAt besselK₀ w := (analyticAt_besselK₀ hs).continuousAt
    have hB : besselK₀ w + π * I * besselI 0 w ≠ 0 := by
      rcases hw.lt_or_eq with hpos | him
      · rw [← besselK₀_neg_of_im_pos hpos]
        exact hK _ (neg_mem_slitPlane_of_im_pos hpos)
      · have hre : 0 < w.re := by
          rcases mem_slitPlane_iff.1 hs with h | h
          · exact h
          · exact absurd him.symm h
        have hx : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him.symm])
        intro h0
        have := congrArg re h0
        simp only [add_re, mul_re, ofReal_re, I_re, ofReal_im, I_im, zero_re,
          besselI_zero_im_of_im_eq_zero him.symm] at this
        have hp := besselK₀_ofReal_pos hre
        rw [← hx] at hp
        linarith
    have hE : ContinuousAt (fun z ↦ (besselK₀ z * (besselK₀ z + π * I * besselI 0 z))⁻¹) w :=
      (hKc.mul (hKc.add (continuousAt_const.mul hI0.continuousAt))).inv₀
        (mul_ne_zero (hK w hs) hB)
    refine hE.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with z (hz : z ≠ 0)
    simp [gapF, hz]
  · -- `w` is on the negative axis: use `K₀(z) = K₀(−z) − iπ I₀(z)` near `w` in the half-plane
    rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    have hre : w.re < 0 := lt_of_le_of_ne hs.1 fun h0 ↦ hw0 (Complex.ext h0 hs.2)
    have hneg : -w ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
    have hKc : ContinuousAt (fun z ↦ besselK₀ (-z)) w :=
      ContinuousAt.comp (g := besselK₀) (f := fun z : ℂ ↦ -z)
        (analyticAt_besselK₀ hneg).continuousAt continuousAt_neg
    have hpos : 0 < (besselK₀ (-w)).re := by
      have hx : -w = (((-w).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hs.2])
      rw [hx]; exact besselK₀_ofReal_pos (by simp; linarith)
    have hA : besselK₀ (-w) - π * I * besselI 0 w ≠ 0 := by
      intro h0
      have := congrArg re h0
      simp only [sub_re, mul_re, ofReal_re, I_re, ofReal_im, I_im, zero_re,
        besselI_zero_im_of_im_eq_zero hs.2] at this
      linarith
    have hB : besselK₀ (-w) ≠ 0 := fun h0 ↦ by rw [h0] at hpos; simp at hpos
    have hE : ContinuousAt
        (fun z ↦ ((besselK₀ (-z) - π * I * besselI 0 z) * besselK₀ (-z))⁻¹) w :=
      ((hKc.sub (continuousAt_const.mul hI0.continuousAt)).mul hKc).inv₀ (mul_ne_zero hA hB)
    have heq : ∀ z : ℂ, 0 ≤ z.im → z.re < 0 →
        gapF z = ((besselK₀ (-z) - π * I * besselI 0 z) * besselK₀ (-z))⁻¹ := by
      intro z hz hzr
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzr
      have hcase : 0 < z.im ∨ (z.im = 0 ∧ z.re < 0) := by
        rcases hz.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.symm, hzr⟩
      simp only [gapF, hz0, ite_false]
      rw [besselK₀_eq_neg_sub hcase]
      ring_nf
    refine (hE.continuousWithinAt).congr_of_eventuallyEq ?_ (heq w hw hre)
    have hopen : {z : ℂ | z.re < 0} ∈ 𝓝 w :=
      (isOpen_lt continuous_re continuous_const).mem_nhds hre
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hopen] with z hz hzr
    exact heq z hz hzr

/-- For `Im w > 0`: `w^{1/2} (−w)^{1/2} = −i w` (principal branches). -/
theorem cpow_half_mul_cpow_half_neg {w : ℂ} (hw : 0 < w.im) :
    w ^ (1 / 2 : ℂ) * (-w) ^ (1 / 2 : ℂ) = -I * w := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hlog : log (-w) = log w - π * I := by
    rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hw]; push_cast; ring
  rw [cpow_def_of_ne_zero hw0, cpow_def_of_ne_zero (neg_ne_zero.2 hw0), ← exp_add, hlog,
    show log w * (1 / 2) + (log w - π * I) * (1 / 2) = log w + -(π / 2 * I) by ring, exp_add,
    exp_log hw0, exp_neg, exp_pi_div_two_mul_I, inv_I]
  ring

/-- For `Im w > 0`: `Q(w) Q(−w) = −i w K₀(w) K₀(−w)`, `Q(z) = z^{1/2} e^z K₀(z)`. -/
theorem besselK₀Q_mul_neg {w : ℂ} (hw : 0 < w.im) :
    besselK₀Q w * besselK₀Q (-w) = besselK₀ w * besselK₀ (-w) * (-I * w) := by
  rw [besselK₀Q, besselK₀Q]
  calc w ^ (1 / 2 : ℂ) * cexp w * besselK₀ w * ((-w) ^ (1 / 2 : ℂ) * cexp (-w) * besselK₀ (-w))
      = (w ^ (1 / 2 : ℂ) * (-w) ^ (1 / 2 : ℂ)) * (cexp w * cexp (-w)) *
          (besselK₀ w * besselK₀ (-w)) := by ring
    _ = besselK₀ w * besselK₀ (-w) * (-I * w) := by
      rw [cpow_half_mul_cpow_half_neg hw, ← exp_add, add_neg_cancel, exp_zero]; ring

/-- **The asymptotics of `F`** (field `F_asymp` of `K0Input`): `F(w) = −(2i/π)w + O(1)` as
`w → ∞` in the upper half-plane, from the uniform asymptotics of `K₀`
(`BesselK0Uniform.norm_besselK₀Q_sub_le`, DLMF 10.40.2).

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
theorem gapF_asymp :
    ∃ C R : ℝ, ∀ w : ℂ, 0 < w.im → R ≤ ‖w‖ → ‖gapF w + 2 * I / π * w‖ ≤ C := by
  set K : ℝ := 15 * √2 * rotConst with hKdef
  set c : ℝ := √(π / 2) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hK : 0 ≤ K := by
    have : 0 ≤ rotConst := MeasureTheory.setIntegral_nonneg measurableSet_Ioi
      fun r _ ↦ by positivity
    positivity
  refine ⟨20 * K / (π * c), max 1 (2 * K / c), fun w hw hR ↦ ?_⟩
  set cc : ℂ := ((c : ℝ) : ℂ) with hccdef
  have hcc : cc ^ 2 = (π : ℂ) / 2 := by
    rw [hccdef, ← ofReal_pow, hcdef, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hccn : ‖cc‖ = c := by rw [hccdef, norm_real, Real.norm_of_nonneg hc.le]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 : 1 ≤ ‖w‖ := le_trans (le_max_left _ _) hR
  have h2 : 2 * K / c ≤ ‖w‖ := le_trans (le_max_right _ _) hR
  set ε : ℝ := K / ‖w‖ with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε : ε ≤ c / 2 := by
    rw [hεdef, div_le_iff₀ hwn]; rw [div_le_iff₀ hc] at h2; linarith
  set a := besselK₀Q w
  set b := besselK₀Q (-w)
  have ha : ‖a - cc‖ ≤ ε := by
    have := norm_besselK₀Q_sub_le (z := w) hw.ne'
    rwa [← hKdef] at this
  have hb : ‖b - cc‖ ≤ ε := by
    have := norm_besselK₀Q_sub_le (z := -w) (by simp [hw.ne'])
    rwa [← hKdef, norm_neg] at this
  have ha_low : c / 2 ≤ ‖a‖ := by
    have := norm_sub_norm_le cc a
    rw [norm_sub_rev, hccn] at this; linarith
  have hb_low : c / 2 ≤ ‖b‖ := by
    have := norm_sub_norm_le cc b
    rw [norm_sub_rev, hccn] at this; linarith
  have ha_up : ‖a‖ ≤ 3 * c / 2 := by
    have := norm_add_le (a - cc) cc
    rw [sub_add_cancel, hccn] at this; linarith
  set P := a * b with hPdef
  have hPn : c ^ 2 / 4 ≤ ‖P‖ := by
    rw [hPdef, norm_mul]
    have := mul_le_mul ha_low hb_low (by positivity) (norm_nonneg a)
    nlinarith
  have hP0 : P ≠ 0 := by
    intro h; rw [h, norm_zero] at hPn; nlinarith
  have hPc : ‖P - cc ^ 2‖ ≤ 5 * c / 2 * ε := by
    have heq : P - cc ^ 2 = a * (b - cc) + cc * (a - cc) := by rw [hPdef]; ring
    rw [heq]
    calc ‖a * (b - cc) + cc * (a - cc)‖ ≤ ‖a‖ * ‖b - cc‖ + ‖cc‖ * ‖a - cc‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 3 * c / 2 * ε + c * ε := by
          rw [hccn]; gcongr
      _ = 5 * c / 2 * ε := by ring
  -- `F = −i w / P`
  have hIw : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hw0
  have hF : gapF w = -I * w / P := by
    rw [gapF_eq hw, hPdef, besselK₀Q_mul_neg hw, div_mul_cancel_right₀ hIw, one_div]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hform : gapF w + 2 * I / π * w = I * w * (2 * (P - cc ^ 2)) / (π * P) := by
    rw [hF, hcc]; field_simp; ring
  rw [hform, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, one_mul, Complex.norm_two]
  calc ‖w‖ * (2 * ‖P - cc ^ 2‖) / (π * ‖P‖)
      ≤ ‖w‖ * (2 * (5 * c / 2 * ε)) / (π * (c ^ 2 / 4)) := by gcongr
    _ = 20 * K / (π * c) := by rw [hεdef]; field_simp; ring

/-- `F` is continuous on the closed upper half-plane (field `F_cont` of `K0Input`).

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
theorem continuousOn_gapF' : ContinuousOn gapF {w | 0 ≤ w.im} :=
  continuousOn_gapF fun _ hz ↦ besselK₀_ne_zero hz

end K3Atoms.BesselK0Input

namespace K3Atoms.GapMonotone.K0Input

open Complex Set Filter Topology K3Atoms.BesselK0Input K3Atoms.BesselK0Uniform
open scoped Real

/-- **`K0Input` from the actual Bessel functions.** For `K₀ := Complex.besselK₀`,
`I₀ := Complex.besselI 0` and `F := gapF`, every field of `K0Input` is proved except the three
that concern the particular gap `g` along the ray of angle `ψ ∈ (0, π)`: that `g` is a lift of
`(1/π) arg (K₀(we^{−iπ})/K₀(w))`, its continuity, and `g → 0` at `0⁺`.

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
noncomputable def ofBessel {g : ℝ → ℝ} {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π)
    (lift : ∀ τ : ℝ, 0 < τ → besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ) =
      ‖besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ)‖ * exp ((π * g τ : ℝ) * I))
    (g_cont : ContinuousOn g (Ioi 0)) (g_zero : Tendsto g (𝓝[>] 0) (𝓝 0)) : K0Input g ψ where
  ψ_pos := hψ0
  ψ_lt := hψπ
  K0 := besselK₀
  I0 := besselI 0
  K0_diff := differentiableOn_besselK₀
  I0_diff := differentiable_besselI_zero
  K0_ne_zero := fun _ hz ↦ besselK₀_ne_zero hz
  K0_pos := fun _ hx ↦ ⟨besselK₀_ofReal_im hx, besselK₀_ofReal_pos hx⟩
  I0_real := besselI_zero_ofReal_im
  I0_even := besselI_zero_neg
  continuation := fun _ hw ↦ besselK₀_neg_of_im_pos hw
  wronskian := fun _ hz ↦ besselI_zero_besselK₀_wronskian hz
  F := gapF
  F_eq := fun _ hw ↦ gapF_eq hw
  F_cont := continuousOn_gapF'
  F_zero := gapF_zero
  F_asymp := gapF_asymp
  lift := lift
  g_cont := g_cont
  g_zero := g_zero

/-- **Lemma `lem:gap-monotone` for the actual `K₀`**: a continuous lift `g` of
`(1/π) arg (K₀(we^{−iπ})/K₀(w))` along the ray of angle `ψ ∈ (0, π)`, normalised by `g → 0` at
`0⁺`, is strictly increasing on `(0, ∞)` and crosses `1` exactly once, transversally.

v3-note: `K₀ := Complex.besselK₀`, `I₀ := Complex.besselI 0`; the lift is a hypothesis here; its
existence is `BesselK0Gap.exists_gap_lift`, and `K0Input.gap_monotone_besselK₀'` is the
hypothesis-free form.

v3: lem:gap-monotone, l. 1512 -/
theorem gap_monotone_besselK₀ {g : ℝ → ℝ} {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π)
    (lift : ∀ τ : ℝ, 0 < τ → besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ) =
      ‖besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ)‖ * exp ((π * g τ : ℝ) * I))
    (g_cont : ContinuousOn g (Ioi 0)) (g_zero : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    StrictMonoOn g (Ioi 0) ∧
      ∃! τ₀, 0 < τ₀ ∧ g τ₀ = 1 ∧ (∀ τ, 0 < τ → τ < τ₀ → g τ < 1) ∧ (∀ τ, τ₀ < τ → 1 < g τ) ∧
        0 < deriv g τ₀ :=
  (ofBessel hψ0 hψπ lift g_cont g_zero).gap_monotone

end K3Atoms.GapMonotone.K0Input
