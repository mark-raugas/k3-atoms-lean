module

public import Mathlib
public import K3Atoms.BesselK0Input

/-!
# Lemma `lem:gap-monotone` for the actual `K₀`, unconditionally; the constant `1/2`

`K3Atoms.BesselK0Input` proves every field of `K3Atoms.GapMonotone.K0Input` for
`K₀ := Complex.besselK₀`, `I₀ := Complex.besselI 0` except the three that concern the gap `g`
itself. Here the gap is constructed, and the constant `1/2` of the lemma is proved.

## Implementation notes

**The lift (part A).** Along the ray `w = τ e^{iψ}`, `0 ≤ ψ < π`, the function
`ρ = 1 + iπ I₀(w)/K₀(w)` (`= K₀(we^{−iπ})/K₀(w)` for `ψ > 0`) is continuous, nonvanishing, with
logarithmic derivative `iπ F(w)/τ` (Wronskian) and `ρ → 1` at `0⁺` (`|K₀| → ∞`, `I₀ → 1`).
Integrating the logarithmic derivative gives a continuous lift of `arg ρ` (`exists_lift`); its
limit at `0⁺` is a multiple of `2π` (a continuous integer-valued function on an interval is
constant, `exists_tendsto_sub_of_tendsto_exp`), which is subtracted.

**The constant (part B).** Cauchy's theorem for `F ∘ exp` on the rectangle
`[log r, log R] × [0, ψ]` (an annular sector in the `w`-plane; `F` is continuous up to the real
axis) compares the gap on the ray with `(1/π) arg ρ` on the positive axis and an arc integral of
`F` at radius `R`; the inner arc contributes `O(sup_{|w| = r} |F|) → 0`. On the outer arc,
`ρ = i e^{2w} S(w)` with `S(w) = Q(−w)/Q(w)`, `Q(z) = z^{1/2} e^z K₀(z)`, and `S → 1` uniformly
(`BesselK0Uniform.norm_besselK₀Q_sub_le`), so `2w + log S` is a primitive of `−πF(Re^{iy})` in
`y`, and the arc integral is evaluated exactly. On the positive axis `arg S(R) = arg ρ(R) − π/2`.
Together: `g(R) = 1/2 + (2/π) R sin ψ + (1/π) arg S(Re^{iψ})` for large `R`, and
`|arg S| ≤ (3/2)|S − 1| = O(1/R)`. This route needs only the first-order uniform asymptotics of
`K₀` (not v3's `F = −(2i/π)w + O(1/|w|)`, nor `Re F = O(1/log²|w|)` at `0`, nor continuity in `ψ`).

## Main definitions

* `gapRho`: `ρ = 1 + iπ I₀/K₀`.

## Main results

* `hasDerivAt_gapRho`, `tendsto_gapRho`: `ρ′ = iπ/(wK₀²)`, `ρ → 1` at `0`;
* `exists_lift`: a continuous lift, normalised at `0⁺`, of a nonvanishing `C¹` function with
  limit `1` at `0⁺`;
* `exists_gap`: the gap `g` along the ray of angle `ψ ∈ [0, π)`;
* `analyticOnNhd_gap`: any continuous lift `g` is real-analytic on `(0, ∞)`
  (`GapMonotone.analyticAt_arg_lift`: locally `πg = const + Im log (ρ/ρ(τ₁))`);
* `rect_relation`, `arc_integral`, `arg_gapS_ofReal`: Cauchy's theorem on the annular sector,
  the outer arc evaluated exactly, `arg S = arg ρ − π/2` on the positive axis;
* `gap_sub_eq_besselK₀`, `abs_gap_sub_le_besselK₀`, **`tendsto_gap_sub_besselK₀`**:
  `g(τ) = (2/π) τ sin ψ + 1/2 + O(1/τ)`;
* **`K0Input.gap_monotone_besselK₀'`**: Lemma `lem:gap-monotone` (real-analyticity,
  monotonicity, unique transversal crossing, the asymptote with the constant `1/2`) for the
  actual `K₀`, with no hypotheses beyond `0 < ψ < π`.

## References

* arXiv:2608.12191 (v3), Lemma `lem:gap-monotone`.
-/

@[expose] public section

namespace K3Atoms.BesselK0Gap

open Complex Set Filter Topology Bornology K3Atoms.GapMonotone K3Atoms.BesselK0Uniform
  K3Atoms.BesselK0Input
open scoped Real Interval

/-! ### `ρ = 1 + iπ I₀/K₀` -/

/-- `ρ(w) = 1 + iπ I₀(w)/K₀(w)`; on the upper half-plane `ρ = K₀(we^{−iπ})/K₀(w)`
(`gapRho_eq`), on the positive axis it is the boundary value.

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
noncomputable def gapRho (w : ℂ) : ℂ := 1 + π * I * besselI 0 w / besselK₀ w

theorem gapRho_eq {w : ℂ} (hw : 0 < w.im) : gapRho w = besselK₀ (-w) / besselK₀ w := by
  have hK := besselK₀_ne_zero (mem_slitPlane_of_im_pos hw)
  rw [gapRho, besselK₀_neg_of_im_pos hw]; field_simp

/-- `K₀(w) + iπ I₀(w) ≠ 0` on the closed upper half-plane inside the slit plane. -/
theorem besselK₀_add_ne_zero {w : ℂ} (hs : w ∈ slitPlane) (hw : 0 ≤ w.im) :
    besselK₀ w + π * I * besselI 0 w ≠ 0 := by
  rcases hw.lt_or_eq with hpos | him
  · rw [← besselK₀_neg_of_im_pos hpos]
    exact besselK₀_ne_zero (neg_mem_slitPlane_of_im_pos hpos)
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

theorem gapRho_ne_zero {w : ℂ} (hs : w ∈ slitPlane) (hw : 0 ≤ w.im) : gapRho w ≠ 0 := by
  have hK := besselK₀_ne_zero hs
  have hB := besselK₀_add_ne_zero hs hw
  rw [gapRho, show (1 : ℂ) + π * I * besselI 0 w / besselK₀ w =
    (besselK₀ w + π * I * besselI 0 w) / besselK₀ w by field_simp]
  exact div_ne_zero hB hK

/-- `ρ′ = iπ/(w K₀²)`, from the Wronskian `I₀′K₀ − I₀K₀′ = 1/w`. -/
theorem hasDerivAt_gapRho {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt gapRho (π * I / (w * besselK₀ w ^ 2)) w := by
  have hK := besselK₀_ne_zero hw
  have hw0 := slitPlane_ne_zero hw
  have hKd : HasDerivAt besselK₀ (deriv besselK₀ w) w :=
    (differentiableOn_besselK₀.differentiableAt (isOpen_slitPlane.mem_nhds hw)).hasDerivAt
  have hId : HasDerivAt (besselI 0) (deriv (besselI 0) w) w :=
    (differentiable_besselI_zero w).hasDerivAt
  have h1 := ((hId.div hKd hK).const_mul ((π : ℂ) * I)).const_add 1
  have hW := besselI_zero_besselK₀_wronskian hw
  have hfun : (fun x ↦ 1 + (π : ℂ) * I * (besselI 0 / besselK₀) x) = gapRho := by
    funext z; simp only [gapRho, Pi.div_apply]; ring
  rw [hfun, hW] at h1
  convert h1 using 1
  field_simp

/-- The logarithmic derivative: `ρ′/ρ = iπ F(w)/w`. -/
theorem gapRho_deriv_eq {w : ℂ} (hs : w ∈ slitPlane) (hw : 0 ≤ w.im) :
    π * I / (w * besselK₀ w ^ 2) = gapRho w * (π * I * gapF w / w) := by
  have hK := besselK₀_ne_zero hs
  have hB := besselK₀_add_ne_zero hs hw
  have hw0 := slitPlane_ne_zero hs
  simp only [gapRho, gapF, hw0, ite_false]
  field_simp

/-- `ρ → 1` as `w → 0`: `|K₀| ≥ Re K₀ → ∞` and `I₀ → 1`. -/
theorem tendsto_gapRho : Tendsto gapRho (𝓝[≠] 0) (𝓝 1) := by
  have hK : Tendsto besselK₀ (𝓝[≠] 0) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun z ↦ re_le_norm _) tendsto_re_besselK₀
  have hinv := tendsto_inv₀_cobounded.comp hK
  have hI : Tendsto (besselI 0) (𝓝[≠] 0) (𝓝 1) := by
    have := (differentiable_besselI_zero.continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    rwa [besselI_zero_zero] at this
  have := ((hI.mul hinv).const_mul ((π : ℂ) * I)).const_add 1
  simp only [mul_zero, add_zero] at this
  refine this.congr fun z ↦ ?_
  simp [gapRho, div_eq_mul_inv, mul_assoc]

/-! ### Continuous lifts -/

/-- **Normalising a continuous angle.** If `θ` is continuous on `(0, ∞)` and `e^{iθ} → 1` at
`0⁺`, then `θ − 2πn → 0` at `0⁺` for some integer `n`.

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
theorem exists_tendsto_sub_of_tendsto_exp {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Ioi 0))
    (h : Tendsto (fun τ ↦ exp (θ τ * I)) (𝓝[>] 0) (𝓝 1)) :
    ∃ n : ℤ, Tendsto (fun τ ↦ θ τ - n * (2 * π)) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ τ in 𝓝[>] 0, exp (θ τ * I) ∈ slitPlane :=
    h.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  have hδ : 0 < δ := hδ
  have hδs : ∀ τ ∈ Ioo 0 δ, exp (θ τ * I) ∈ slitPlane := fun τ hτ ↦ hsub hτ
  have hp : (0 : ℝ) < 2 * π := mul_pos two_pos Real.pi_pos
  set N : ℝ → ℤ := fun τ ↦ toIocDiv hp (-π) (θ τ) with hN
  have hA : ∀ τ, θ τ = arg (exp (θ τ * I)) + N τ * (2 * π) := by
    intro τ
    rw [arg_exp_mul_I]
    have := toIocMod_add_toIocDiv_zsmul hp (-π) (θ τ)
    rw [zsmul_eq_mul] at this
    linarith
  have harg : ContinuousOn (fun τ ↦ arg (exp (θ τ * I))) (Ioo 0 δ) := by
    intro τ hτ
    have h1 : ContinuousWithinAt (fun τ ↦ exp (θ τ * I)) (Ioo 0 δ) τ :=
      ContinuousAt.comp_continuousWithinAt (g := cexp) continuous_exp.continuousAt
        ((ContinuousAt.comp_continuousWithinAt (g := ofReal) continuous_ofReal.continuousAt
          ((hθ τ hτ.1).mono Ioo_subset_Ioi_self)).mul continuousWithinAt_const)
    exact ContinuousAt.comp_continuousWithinAt (g := arg) (continuousAt_arg (hδs τ hτ)) h1
  have hNc : ContinuousOn N (Ioo 0 δ) := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff]
    have : ContinuousOn (fun τ ↦ (θ τ - arg (exp (θ τ * I))) / (2 * π)) (Ioo 0 δ) :=
      ((hθ.mono Ioo_subset_Ioi_self).sub harg).div_const _
    refine this.congr fun τ _ ↦ ?_
    simp only [Function.comp_apply]
    rw [eq_div_iff hp.ne']
    linarith [hA τ]
  have hδ2 : δ / 2 ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
  have hconst : ∀ τ ∈ Ioo 0 δ, N τ = N (δ / 2) := fun τ hτ ↦
    isPreconnected_Ioo.constant hNc hτ hδ2
  refine ⟨N (δ / 2), ?_⟩
  have harg0 : Tendsto (fun τ ↦ arg (exp (θ τ * I))) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (continuousAt_arg one_mem_slitPlane).tendsto
    rw [arg_one] at h0
    exact h0.comp h
  refine harg0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with τ hτ
  have := hA τ
  rw [hconst τ hτ] at this
  linarith

/-- **Continuous lift.** If `ρ` is differentiable and nonvanishing on `(0, ∞)` with continuous
logarithmic derivative `ℓ` and `ρ → 1` at `0⁺`, then `ρ = |ρ| e^{iθ}` for a continuous `θ` with
`θ → 0` at `0⁺` and `θ′ = Im ℓ`.

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
theorem exists_lift {ρ ℓ : ℝ → ℂ} (hℓ : ContinuousOn ℓ (Ioi 0))
    (hρ : ∀ τ, 0 < τ → HasDerivAt ρ (ρ τ * ℓ τ) τ) (hρ0 : ∀ τ, 0 < τ → ρ τ ≠ 0)
    (hlim : Tendsto ρ (𝓝[>] 0) (𝓝 1)) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧ Tendsto θ (𝓝[>] 0) (𝓝 0) ∧
      (∀ τ, 0 < τ → ρ τ = ‖ρ τ‖ * exp (θ τ * I)) ∧
      (∀ τ, 0 < τ → HasDerivAt θ (ℓ τ).im τ) := by
  set Φ : ℝ → ℂ := fun τ ↦ ∫ s in (1 : ℝ)..τ, ℓ s with hΦdef
  have hΦ : ∀ τ, 0 < τ → HasDerivAt Φ (ℓ τ) τ := by
    intro τ hτ
    have hsub : uIcc 1 τ ⊆ Ioi 0 := fun x hx ↦
      lt_of_lt_of_le (lt_min one_pos hτ) (by simpa [uIcc] using hx.1)
    exact intervalIntegral.integral_hasDerivAt_right ((hℓ.mono hsub).intervalIntegrable)
      (hℓ.stronglyMeasurableAtFilter isOpen_Ioi τ hτ) (hℓ.continuousAt (Ioi_mem_nhds hτ))
  set h : ℝ → ℂ := fun τ ↦ ρ τ * exp (-Φ τ) with hhdef
  have hh : ∀ τ, 0 < τ → HasDerivAt h 0 τ := by
    intro τ hτ
    have := (hρ τ hτ).mul ((hΦ τ hτ).neg.cexp)
    convert this using 1; ring
  have hconst : ∀ τ, 0 < τ → h τ = h 1 := fun τ hτ ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
      (fun x hx ↦ (hh x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hh x hx).deriv) hτ (mem_Ioi.2 one_pos)
  have hΦ1 : Φ 1 = 0 := intervalIntegral.integral_same
  have hρeq : ∀ τ, 0 < τ → ρ τ = ρ 1 * exp (Φ τ) := by
    intro τ hτ
    have := hconst τ hτ
    simp only [hhdef, hΦ1, neg_zero, exp_zero, mul_one] at this
    calc ρ τ = ρ τ * exp (-Φ τ) * exp (Φ τ) := by rw [mul_assoc, ← exp_add]; simp
      _ = _ := by rw [this]
  set θ₀ : ℝ → ℝ := fun τ ↦ arg (ρ 1) + (Φ τ).im with hθ₀
  have hlift₀ : ∀ τ, 0 < τ → ρ τ = ‖ρ τ‖ * exp (θ₀ τ * I) := by
    intro τ hτ
    have e1 : ρ 1 * exp (Φ τ) = ((‖ρ 1‖ * Real.exp (Φ τ).re : ℝ) : ℂ) * exp (θ₀ τ * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I (ρ 1), ← re_add_im (Φ τ)]
      rw [hθ₀]; push_cast
      rw [exp_add, ← ofReal_exp, show ((arg (ρ 1) : ℂ) + ((Φ τ).im : ℂ)) * I =
        arg (ρ 1) * I + (Φ τ).im * I by ring, exp_add]
      ring
    rw [hρeq τ hτ, e1, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
      norm_exp_ofReal_mul_I, mul_one]
  have hθ₀d : ∀ τ, 0 < τ → HasDerivAt θ₀ (ℓ τ).im τ := by
    intro τ hτ
    have := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt τ (hΦ τ hτ)
    exact (by simpa [Function.comp_def] using this : HasDerivAt (fun s ↦ (Φ s).im) (ℓ τ).im τ)
      |>.const_add _
  have hθ₀c : ContinuousOn θ₀ (Ioi 0) := fun τ hτ ↦
    (hθ₀d τ hτ).continuousAt.continuousWithinAt
  have hexp : Tendsto (fun τ ↦ exp (θ₀ τ * I)) (𝓝[>] 0) (𝓝 1) := by
    have hn : Tendsto (fun τ ↦ ((‖ρ τ‖ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have := (continuous_ofReal.tendsto _).comp hlim.norm
      rw [norm_one, ofReal_one] at this
      exact this
    have := hlim.div hn one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hn0 : ((‖ρ τ‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hρ0 τ hτ))
    rw [Pi.div_apply, eq_comm, eq_div_iff hn0, mul_comm]
    exact (hlift₀ τ hτ).symm
  obtain ⟨n, hn⟩ := exists_tendsto_sub_of_tendsto_exp hθ₀c hexp
  refine ⟨fun τ ↦ θ₀ τ - n * (2 * π), ?_, hn, ?_, ?_⟩
  · exact hθ₀c.sub continuousOn_const
  · intro τ hτ
    rw [hlift₀ τ hτ]
    congr 1
    · rw [← hlift₀ τ hτ]
    · push_cast
      rw [show ((θ₀ τ : ℂ) - n * (2 * π)) * I = θ₀ τ * I - n * (2 * π * I) by ring, exp_sub,
        exp_int_mul_two_pi_mul_I, div_one]
  · intro τ hτ
    exact (hθ₀d τ hτ).sub_const _

/-! ### The gap along a ray -/

theorem ray_zero_angle (τ : ℝ) : ray 0 τ = τ := by simp [ray]

theorem ray_mem_slitPlane {ψ τ : ℝ} (hψ0 : 0 ≤ ψ) (hψπ : ψ < π) (hτ : 0 < τ) :
    ray ψ τ ∈ slitPlane := by
  rcases hψ0.lt_or_eq with h | h
  · exact mem_slitPlane_of_im_pos (ray_im_pos h hψπ hτ)
  · subst h; rw [ray_zero_angle]; exact ofReal_mem_slitPlane.2 hτ

theorem ray_im_nonneg {ψ τ : ℝ} (hψ0 : 0 ≤ ψ) (hψπ : ψ < π) (hτ : 0 ≤ τ) :
    0 ≤ (ray ψ τ).im := by
  rw [ray_im]; exact mul_nonneg hτ (Real.sin_nonneg_of_nonneg_of_le_pi hψ0 hψπ.le)

theorem continuous_ray (ψ : ℝ) : Continuous (ray ψ) :=
  continuous_ofReal.mul continuous_const

theorem ray_ne_zero {ψ τ : ℝ} (hτ : 0 < τ) : ray ψ τ ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 hτ.ne') (Complex.exp_ne_zero _)

theorem tendsto_ray_zero (ψ : ℝ) : Tendsto (ray ψ) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h0 : ray ψ 0 = 0 := by simp [ray]
    have := ((continuous_ray ψ).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h0] at this
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ) using ray_ne_zero hτ

/-- **The gap along a ray** of angle `ψ ∈ [0, π)`: a continuous `g` on `(0, ∞)` with `g → 0` at
`0⁺`, `ρ(τe^{iψ}) = |ρ| e^{iπ g(τ)}` and `g′ = Re F(τe^{iψ})/τ`.

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
theorem exists_gap {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψπ : ψ < π) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧ Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      (∀ τ, 0 < τ → gapRho (ray ψ τ) = ‖gapRho (ray ψ τ)‖ * exp ((π * g τ : ℝ) * I)) ∧
      (∀ τ, 0 < τ → HasDerivAt g ((gapF (ray ψ τ)).re / τ) τ) := by
  set ℓ : ℝ → ℂ := fun τ ↦ π * I * gapF (ray ψ τ) / τ with hℓdef
  have hℓ : ContinuousOn ℓ (Ioi 0) :=
    ContinuousOn.div (continuousOn_const.mul (continuousOn_gapF'.comp
      (continuous_ray ψ).continuousOn fun τ hτ ↦ ray_im_nonneg hψ0 hψπ (le_of_lt hτ)))
      continuous_ofReal.continuousOn (fun τ hτ ↦ ofReal_ne_zero.2 (ne_of_gt hτ))
  have hρ : ∀ τ, 0 < τ →
      HasDerivAt (fun τ ↦ gapRho (ray ψ τ)) (gapRho (ray ψ τ) * ℓ τ) τ := by
    intro τ hτ
    have hs := ray_mem_slitPlane hψ0 hψπ hτ
    have := (hasDerivAt_gapRho hs).comp τ (hasDerivAt_ray ψ τ)
    refine HasDerivAt.congr_deriv (f := fun τ ↦ gapRho (ray ψ τ)) this ?_
    rw [gapRho_deriv_eq hs (ray_im_nonneg hψ0 hψπ hτ.le)]
    have hw : ray ψ τ = τ * exp (ψ * I) := rfl
    have key : ∀ A B : ℂ, A * (B / ray ψ τ) * exp (ψ * I) = A * (B / τ) := by
      intro A B
      have : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ.ne'
      rw [hw]; field_simp
    rw [key]
  have hρ0 : ∀ τ, 0 < τ → gapRho (ray ψ τ) ≠ 0 := fun τ hτ ↦
    gapRho_ne_zero (ray_mem_slitPlane hψ0 hψπ hτ) (ray_im_nonneg hψ0 hψπ hτ.le)
  have hlim : Tendsto (fun τ ↦ gapRho (ray ψ τ)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_gapRho.comp (tendsto_ray_zero ψ)
  obtain ⟨θ, hc, h0, hl, hd⟩ := exists_lift hℓ hρ hρ0 hlim
  refine ⟨fun τ ↦ θ τ / π, hc.div_const _, by simpa using h0.div_const π, ?_, ?_⟩
  · intro τ hτ
    have : (π * (θ τ / π) : ℝ) = θ τ := by field_simp
    rw [this]; exact hl τ hτ
  · intro τ hτ
    have him : (ℓ τ).im = π * (gapF (ray ψ τ)).re / τ := by
      simp only [hℓdef]
      rw [show (π : ℂ) * I * gapF (ray ψ τ) / τ =
        ((π / τ : ℝ) : ℂ) * (I * gapF (ray ψ τ)) by push_cast; ring, im_ofReal_mul, I_mul_im]
      ring
    convert (hd τ hτ).div_const π using 1
    rw [him]; field_simp

/-- The gap of Lemma `lem:gap-monotone` exists for the actual `K₀`: for `ψ ∈ (0, π)` there is a
continuous lift `g` of `(1/π) arg (K₀(we^{−iπ})/K₀(w))` along the ray with `g → 0` at `0⁺` (the
three ray-specific fields of `K0Input`).

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
theorem exists_gap_lift {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π) :
    ∃ g : ℝ → ℝ, (∀ τ : ℝ, 0 < τ → besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ) =
      ‖besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ)‖ * exp ((π * g τ : ℝ) * I)) ∧
      ContinuousOn g (Ioi 0) ∧ Tendsto g (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨g, hc, h0, hl, -⟩ := exists_gap hψ0.le hψπ
  refine ⟨g, fun τ hτ ↦ ?_, hc, h0⟩
  rw [← gapRho_eq (ray_im_pos hψ0 hψπ hτ)]
  exact hl τ hτ

/-! ### Real-analyticity of the gap -/

/-- `ρ` is holomorphic on the slit plane (`K₀ ≠ 0` there). -/
theorem analyticAt_gapRho {w : ℂ} (hw : w ∈ slitPlane) : AnalyticAt ℂ gapRho w :=
  DifferentiableOn.analyticAt (s := slitPlane)
    (fun _ hz ↦ (hasDerivAt_gapRho hz).differentiableAt.differentiableWithinAt)
    (isOpen_slitPlane.mem_nhds hw)

theorem analyticAt_ray (ψ τ : ℝ) : AnalyticAt ℝ (ray ψ) τ :=
  (ofRealCLM.analyticAt τ).mul analyticAt_const

/-- **The gap is real-analytic**: any continuous lift `g` of `(1/π) arg (K₀(we^{−iπ})/K₀(w))`
along the ray `w = τe^{iψ}`, `0 < ψ < π`, is real-analytic on `(0, ∞)`. Near `τ₁`,
`π g(τ) = π g(τ₁) + Im log (ρ(τ)/ρ(τ₁))` with `ρ = K₀(−w)/K₀(w)` holomorphic and nonvanishing on the
upper half-plane.

v3: lem:gap-monotone, l. 1512; l. 1549 -/
theorem analyticOnNhd_gap {g : ℝ → ℝ} {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π)
    (lift : ∀ τ : ℝ, 0 < τ → besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ) =
      ‖besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ)‖ * exp ((π * g τ : ℝ) * I))
    (g_cont : ContinuousOn g (Ioi 0)) : AnalyticOnNhd ℝ g (Ioi 0) := by
  intro τ (hτ : 0 < τ)
  have hs := ray_mem_slitPlane hψ0.le hψπ hτ
  have hγ : AnalyticAt ℝ (fun s ↦ gapRho (ray ψ s)) τ :=
    ((analyticAt_gapRho hs).restrictScalars (𝕜 := ℝ)).comp (analyticAt_ray ψ τ)
  have hθ : AnalyticAt ℝ (fun s ↦ π * g s) τ := by
    refine analyticAt_arg_lift hγ (gapRho_ne_zero hs (ray_im_nonneg hψ0.le hψπ hτ.le))
      (continuousAt_const.mul (g_cont.continuousAt (Ioi_mem_nhds hτ))) ?_
    filter_upwards [Ioi_mem_nhds hτ] with s (hs : 0 < s)
    rw [gapRho_eq (ray_im_pos hψ0 hψπ hs)]
    exact lift s hs
  have := (analyticAt_const (v := 1 / π)).mul hθ
  refine this.congr (Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.mul_apply]
  field_simp

/-! ### The constant `1/2`: the positive axis -/

theorem besselK₀_ofReal_eq {x : ℝ} (hx : 0 < x) : besselK₀ x = ((besselK₀ x).re : ℂ) :=
  Complex.ext (by simp) (by simp [besselK₀_ofReal_im hx])

theorem besselI_zero_ofReal_eq (x : ℝ) : besselI 0 x = ((besselI 0 x).re : ℂ) :=
  Complex.ext (by simp) (by simp [besselI_zero_ofReal_im x])

/-- On the positive axis `Re ρ = 1`. -/
theorem gapRho_ofReal_re {x : ℝ} (hx : 0 < x) : (gapRho x).re = 1 := by
  rw [gapRho, besselK₀_ofReal_eq hx, besselI_zero_ofReal_eq x,
    show (1 : ℂ) + π * I * ((besselI 0 x).re : ℂ) / ((besselK₀ x).re : ℂ) =
      1 + ((π * (besselI 0 x).re / (besselK₀ x).re : ℝ) : ℂ) * I by push_cast; ring]
  simp

theorem gapRho_ofReal_mem_slitPlane {x : ℝ} (hx : 0 < x) : gapRho x ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (by rw [gapRho_ofReal_re hx]; norm_num))

/-- On the positive axis `(1/π) arg ρ` has derivative `Re F(x)/x`. -/
theorem hasDerivAt_arg_gapRho {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ ↦ arg (gapRho x) / π) ((gapF x).re / x) x := by
  have hs : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
  have hd := (hasDerivAt_gapRho hs).comp_ofReal
  have hl := hd.clog_real (gapRho_ofReal_mem_slitPlane hx)
  have him : HasDerivAt (fun y : ℝ ↦ (log (gapRho y)).im)
      ((π * I / (x * besselK₀ x ^ 2)) / gapRho x).im x := by
    have := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt x hl
    simpa [Function.comp_def] using this
  have hρ0 := gapRho_ne_zero hs (by simp)
  have hval : ((π * I / (x * besselK₀ x ^ 2)) / gapRho x).im / π = (gapF x).re / x := by
    rw [gapRho_deriv_eq hs (by simp), mul_div_cancel_left₀ _ hρ0,
      show (π : ℂ) * I * gapF x / x = ((π / x : ℝ) : ℂ) * (I * gapF x) by push_cast; ring,
      im_ofReal_mul, I_mul_im]
    field_simp
  have hfun : (fun x : ℝ ↦ arg (gapRho x) / π) = fun y : ℝ ↦ (log (gapRho y)).im / π := by
    funext y; rw [log_im]
  rw [hfun, ← hval]
  exact him.div_const π

theorem tendsto_arg_gapRho : Tendsto (fun x : ℝ ↦ arg (gapRho x) / π) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ gapRho x) (𝓝[>] 0) (𝓝 1) := by
    have := tendsto_gapRho.comp (tendsto_ray_zero 0)
    refine this.congr fun x ↦ ?_
    simp [ray_zero_angle]
  have h0 := (continuousAt_arg one_mem_slitPlane).tendsto
  rw [arg_one] at h0
  simpa using (h0.comp h1).div_const π

/-! ### The constant `1/2`: Cauchy's theorem on an annular sector -/

theorem continuousOn_gapF_comp {s : Set ℝ} {γ : ℝ → ℂ} (hγ : ContinuousOn γ s)
    (h : ∀ t ∈ s, 0 ≤ (γ t).im) : ContinuousOn (fun t ↦ gapF (γ t)) s :=
  continuousOn_gapF'.comp hγ h

theorem exp_log_add_mul_I {R : ℝ} (hR : 0 < R) (y : ℝ) :
    exp (Real.log R + y * I) = ray y R := by
  rw [exp_add, ← ofReal_exp, Real.exp_log hR]; rfl

theorem exp_add_mul_I (x y : ℝ) : exp (x + y * I) = ray y (Real.exp x) := by
  rw [exp_add, ← ofReal_exp]; rfl

theorem continuous_ray_angle (R : ℝ) : Continuous (fun y : ℝ ↦ ray y R) :=
  continuous_const.mul (continuous_exp.comp (continuous_ofReal.mul continuous_const))

theorem ray_angle_im_nonneg {R y : ℝ} (hR : 0 ≤ R) (hy : y ∈ Icc 0 π) : 0 ≤ (ray y R).im := by
  rw [ray_im]; exact mul_nonneg hR (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)

theorem intervalIntegrable_arc {ψ R : ℝ} (hψ0 : 0 ≤ ψ) (hψπ : ψ ≤ π) (hR : 0 ≤ R) :
    IntervalIntegrable (fun y ↦ gapF (ray y R)) MeasureTheory.volume 0 ψ := by
  refine ContinuousOn.intervalIntegrable (continuousOn_gapF_comp
    (continuous_ray_angle R).continuousOn fun y hy ↦ ray_angle_im_nonneg hR ?_)
  rw [uIcc_of_le hψ0] at hy; exact ⟨hy.1, hy.2.trans hψπ⟩

/-- **Cauchy's theorem** for `F ∘ exp` on `[log r, log R] × [0, ψ]`, real part: the gap
integrand on the ray, the boundary integrand on the positive axis and the arcs at radii `r`,
`R`.

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
theorem rect_relation {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (∫ x in Real.log r..Real.log R, (gapF (Real.exp x)).re) -
      (∫ x in Real.log r..Real.log R, (gapF (ray ψ (Real.exp x))).re) -
      (∫ y in (0 : ℝ)..ψ, (gapF (ray y R)).im) + (∫ y in (0 : ℝ)..ψ, (gapF (ray y r)).im) = 0 := by
  set f : ℂ → ℂ := fun u ↦ gapF (exp u) with hf
  have Hc : ContinuousOn f ([[Real.log r, Real.log R]] ×ℂ [[0, ψ]]) := by
    refine continuousOn_gapF'.comp continuous_exp.continuousOn fun u hu ↦ ?_
    have h2 : u.im ∈ Icc 0 ψ := by rw [← uIcc_of_le hψ0.le]; exact hu.2
    change 0 ≤ (exp u).im
    rw [exp_im]; exact mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi h2.1 (h2.2.trans hψπ.le))
  have hF : DifferentiableOn ℂ gapF {w | 0 < w.im} := by
    intro w (hw : 0 < w.im)
    have hK := besselK₀_ne_zero (mem_slitPlane_of_im_pos hw)
    have hKn := besselK₀_ne_zero (neg_mem_slitPlane_of_im_pos hw)
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
    have h1 : DifferentiableAt ℂ besselK₀ w := differentiableOn_besselK₀.differentiableAt
      (isOpen_slitPlane.mem_nhds (mem_slitPlane_of_im_pos hw))
    have h2 : DifferentiableAt ℂ (fun z ↦ besselK₀ (-z)) w :=
      DifferentiableAt.comp (g := besselK₀) w (differentiableOn_besselK₀.differentiableAt
        (isOpen_slitPlane.mem_nhds (neg_mem_slitPlane_of_im_pos hw))) differentiableAt_id.neg
    have hd : DifferentiableAt ℂ (fun z ↦ (besselK₀ z * besselK₀ (-z))⁻¹) w :=
      (h1.mul h2).inv (mul_ne_zero hK hKn)
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hopen.mem_nhds hw] with z (hz : 0 < z.im)
    rw [gapF_eq hz, one_div]
  have Hd : DifferentiableOn ℂ f (Ioo (min (Real.log r) (Real.log R)) (max (Real.log r)
      (Real.log R)) ×ℂ Ioo (min 0 ψ) (max 0 ψ)) := by
    refine hF.comp differentiable_exp.differentiableOn fun u hu ↦ ?_
    have h2 := hu.2
    rw [min_eq_left hψ0.le, max_eq_right hψ0.le] at h2
    change 0 < (exp u).im
    rw [exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h2.1
      (h2.2.trans hψπ))
  have e1 : (Real.log r : ℂ).re = Real.log r := ofReal_re _
  have e2 : (Real.log r : ℂ).im = 0 := ofReal_im _
  have e3 : (Real.log R + ψ * I : ℂ).re = Real.log R := by simp
  have e4 : (Real.log R + ψ * I : ℂ).im = ψ := by simp
  have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    (Real.log r) (Real.log R + ψ * I) (by rw [e1, e2, e3, e4]; exact Hc)
    (by rw [e1, e2, e3, e4]; exact Hd)
  rw [e1, e2, e3, e4] at h
  have i1 : (∫ x in Real.log r..Real.log R, f (x + ((0 : ℝ) : ℂ) * I)) =
      ∫ x in Real.log r..Real.log R, gapF (Real.exp x) := by
    congr 1; funext x; simp [hf, ofReal_exp]
  have i2 : (∫ x in Real.log r..Real.log R, f (x + (ψ : ℂ) * I)) =
      ∫ x in Real.log r..Real.log R, gapF (ray ψ (Real.exp x)) := by
    congr 1; funext x; simp only [hf, exp_add_mul_I]
  have i3 : ∀ {ρ : ℝ}, 0 < ρ → (∫ y in (0 : ℝ)..ψ, f (Real.log ρ + (y : ℂ) * I)) =
      ∫ y in (0 : ℝ)..ψ, gapF (ray y ρ) := by
    intro ρ hρ; congr 1; funext y; simp only [hf, exp_log_add_mul_I hρ]
  rw [i1, i2, i3 hR, i3 hr] at h
  have hA : IntervalIntegrable (fun x : ℝ ↦ gapF (Real.exp x)) MeasureTheory.volume
      (Real.log r) (Real.log R) :=
    (continuousOn_gapF'.comp_continuous (continuous_ofReal.comp Real.continuous_exp)
      (fun x ↦ by simp)).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun x : ℝ ↦ gapF (ray ψ (Real.exp x))) MeasureTheory.volume
      (Real.log r) (Real.log R) :=
    (continuousOn_gapF'.comp_continuous ((continuous_ray ψ).comp Real.continuous_exp)
      (fun x ↦ ray_im_nonneg hψ0.le hψπ (Real.exp_pos x).le)).intervalIntegrable _ _
  have hC := intervalIntegrable_arc hψ0.le hψπ.le hR.le
  have hD := intervalIntegrable_arc hψ0.le hψπ.le hr.le
  have r1 := intervalIntegral.intervalIntegral_re hA
  have r2 := intervalIntegral.intervalIntegral_re hB
  have r3 := intervalIntegral.intervalIntegral_im hC
  have r4 := intervalIntegral.intervalIntegral_im hD
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at r1 r2 r3 r4
  rw [r1, r2, r3, r4]
  have := congrArg re h
  simp only [sub_re, add_re, smul_eq_mul, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub,
    zero_re] at this
  linarith

/-! ### The constant `1/2`: the outer arc -/

/-- `S(w) = −i e^{−2w} ρ(w)`, so that `ρ = i e^{2w} S`; on the upper half-plane
`S = Q(−w)/Q(w)` with `Q(z) = z^{1/2} e^z K₀(z)` (`gapS_eq`).

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
noncomputable def gapS (w : ℂ) : ℂ := -I * gapRho w * exp (-2 * w)

theorem cpow_half_mul_self {w : ℂ} (hw : w ≠ 0) : w ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ) = w := by
  rw [← cpow_add _ _ hw]; norm_num

theorem cpow_half_ne_zero {w : ℂ} (hw : w ≠ 0) : w ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h; have := cpow_half_mul_self hw; rw [h, zero_mul] at this; exact hw this.symm

/-- For `Im w > 0`: `(−w)^{1/2} = −i w^{1/2}`. -/
theorem neg_cpow_half {w : ℂ} (hw : 0 < w.im) : (-w) ^ (1 / 2 : ℂ) = -I * w ^ (1 / 2 : ℂ) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  apply mul_left_cancel₀ (cpow_half_ne_zero hw0)
  rw [cpow_half_mul_cpow_half_neg hw]
  calc -I * w = -I * (w ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ)) := by rw [cpow_half_mul_self hw0]
    _ = _ := by ring

theorem besselK₀Q_ne_zero {z : ℂ} (hz : z ∈ slitPlane) : besselK₀Q z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (cpow_half_ne_zero (slitPlane_ne_zero hz)) (Complex.exp_ne_zero _))
    (besselK₀_ne_zero hz)

theorem gapS_eq {w : ℂ} (hw : 0 < w.im) : gapS w = besselK₀Q (-w) / besselK₀Q w := by
  have hQ := besselK₀Q_ne_zero (mem_slitPlane_of_im_pos hw)
  have hK := besselK₀_ne_zero (mem_slitPlane_of_im_pos hw)
  have he : exp (-w) = exp (-2 * w) * exp w := by rw [← exp_add]; ring_nf
  rw [eq_div_iff hQ, gapS, gapRho_eq hw, besselK₀Q, besselK₀Q, neg_cpow_half hw, he]
  field_simp

/-- `S → 1` uniformly at infinity in the upper half-plane:
`|S(w) − 1| ≤ C/|w|`, from `BesselK0Uniform.norm_besselK₀Q_sub_le`.

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
theorem exists_norm_gapS_sub_one_le :
    ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ w : ℂ, 0 < w.im → R₀ ≤ ‖w‖ → ‖gapS w - 1‖ ≤ C / ‖w‖ := by
  set K : ℝ := 15 * √2 * rotConst with hKdef
  set c : ℝ := √(π / 2) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hK : 0 ≤ K := by
    have : 0 ≤ rotConst := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun r _ ↦ by
      positivity
    positivity
  refine ⟨4 * K / c, 2 * K / c + 1, by positivity, fun w hw hR ↦ ?_⟩
  have h2 : 2 * K / c ≤ ‖w‖ := by linarith
  have hwn : 0 < ‖w‖ := by linarith [show 0 ≤ 2 * K / c by positivity]
  set cc : ℂ := ((c : ℝ) : ℂ) with hccdef
  have hccn : ‖cc‖ = c := by rw [hccdef, norm_real, Real.norm_of_nonneg hc.le]
  have ha : ‖besselK₀Q w - cc‖ ≤ K / ‖w‖ := by
    have := norm_besselK₀Q_sub_le (z := w) hw.ne'
    rwa [← hKdef] at this
  have hb : ‖besselK₀Q (-w) - cc‖ ≤ K / ‖w‖ := by
    have := norm_besselK₀Q_sub_le (z := -w) (by simp [hw.ne'])
    rwa [← hKdef, norm_neg] at this
  have hε : K / ‖w‖ ≤ c / 2 := by
    rw [div_le_iff₀ hwn]; rw [div_le_iff₀ hc] at h2; linarith
  have hlow : c / 2 ≤ ‖besselK₀Q w‖ := by
    have := norm_sub_norm_le cc (besselK₀Q w)
    rw [norm_sub_rev, hccn] at this; linarith
  have hQ0 : besselK₀Q w ≠ 0 := besselK₀Q_ne_zero (mem_slitPlane_of_im_pos hw)
  rw [gapS_eq hw, div_sub_one hQ0, norm_div]
  have hnum : ‖besselK₀Q (-w) - besselK₀Q w‖ ≤ 2 * (K / ‖w‖) := by
    calc ‖besselK₀Q (-w) - besselK₀Q w‖ = ‖(besselK₀Q (-w) - cc) - (besselK₀Q w - cc)‖ := by
          ring_nf
      _ ≤ ‖besselK₀Q (-w) - cc‖ + ‖besselK₀Q w - cc‖ := norm_sub_le _ _
      _ ≤ 2 * (K / ‖w‖) := by linarith
  calc ‖besselK₀Q (-w) - besselK₀Q w‖ / ‖besselK₀Q w‖ ≤ (2 * (K / ‖w‖)) / (c / 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hlow
    _ = 4 * K / c / ‖w‖ := by field_simp; ring

/-- `S′ = S · (iπF(w)/w − 2)`. -/
theorem hasDerivAt_gapS {w : ℂ} (hs : w ∈ slitPlane) (hw : 0 ≤ w.im) :
    HasDerivAt gapS (gapS w * (π * I * gapF w / w - 2)) w := by
  have h1 := hasDerivAt_gapRho hs
  rw [gapRho_deriv_eq hs hw] at h1
  have h2 : HasDerivAt (fun z ↦ exp (-2 * z)) (exp (-2 * w) * (-2)) w := by
    have := ((hasDerivAt_id w).const_mul (-2 : ℂ)).cexp
    simpa using this
  have := (h1.const_mul (-I)).mul h2
  refine HasDerivAt.congr_deriv (f := gapS) this ?_
  simp only [gapS]; ring

theorem hasDerivAt_ray_angle (R y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ray y R) (I * ray y R) y := by
  have h := (((hasDerivAt_id y).ofReal_comp).mul_const I).cexp.const_mul (R : ℂ)
  refine HasDerivAt.congr_deriv (f := fun y : ℝ ↦ ray y R) h ?_
  simp only [ray, id, ofReal_one, one_mul]; ring

/-- On the positive axis `S = |S| e^{i(arg ρ − π/2)}`: `arg S(x) = arg ρ(x) − π/2`, and `S(x)` is
in the slit plane. -/
theorem arg_gapS_ofReal {x : ℝ} (hx : 0 < x) :
    arg (gapS x) = arg (gapRho x) - π / 2 ∧ gapS x ∈ slitPlane := by
  set a := arg (gapRho x) with ha
  have hs : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
  have hρ0 := gapRho_ne_zero hs (by simp)
  have hab : |a| < π / 2 :=
    abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [gapRho_ofReal_re hx]; norm_num))
  have heq : gapS x = ((‖gapRho x‖ * Real.exp (-2 * x) : ℝ) : ℂ) * exp ((a - π / 2 : ℝ) * I) := by
    rw [gapS]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (gapRho x)]
    rw [← ha]
    push_cast
    rw [show ((a : ℂ) - π / 2) * I = a * I + -(π / 2 * I) by ring, exp_add, exp_neg,
      exp_pi_div_two_mul_I, inv_I, ← ofReal_ofNat, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp]
    push_cast; ring
  have hpos : 0 < ‖gapRho x‖ * Real.exp (-2 * x) := by
    have := norm_pos_iff.2 hρ0; positivity
  have harg : arg (gapS x) = a - π / 2 := by
    rw [heq, arg_ofReal_mul hpos, exp_mul_I,
      arg_cos_add_sin_mul_I ⟨by linarith [(abs_lt.1 hab).1],
        by linarith [(abs_lt.1 hab).2, Real.pi_pos]⟩]
  refine ⟨harg, mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩⟩
  · rw [harg]; intro h; linarith [(abs_lt.1 hab).2, Real.pi_pos]
  · rw [heq]
    exact mul_ne_zero (ofReal_ne_zero.2 hpos.ne') (Complex.exp_ne_zero _)

/-- **The outer arc, evaluated exactly.** If `S(Re^{iy})` stays in the slit plane for
`0 < y ≤ ψ`, then `2w + log S(w)` is a primitive of `−πF(Re^{iy})` along the arc, and
`−π ∫₀^ψ Im F(Re^{iy}) dy = 2R sin ψ + arg S(Re^{iψ}) − arg S(R)`.

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
theorem arc_integral {ψ R : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π) (hR : 0 < R)
    (hS : ∀ y ∈ Ioc 0 ψ, gapS (ray y R) ∈ slitPlane) :
    -π * ∫ y in (0 : ℝ)..ψ, (gapF (ray y R)).im =
      2 * R * Real.sin ψ + arg (gapS (ray ψ R)) - arg (gapS R) := by
  set L : ℝ → ℂ := fun y ↦ 2 * ray y R + log (gapS (ray y R)) with hLdef
  have hmem : ∀ y ∈ uIcc 0 ψ, ray y R ∈ slitPlane ∧ 0 ≤ (ray y R).im ∧
      gapS (ray y R) ∈ slitPlane := by
    intro y hy
    rw [uIcc_of_le hψ0.le] at hy
    refine ⟨ray_mem_slitPlane hy.1 (hy.2.trans_lt hψπ) hR,
      ray_im_nonneg hy.1 (hy.2.trans_lt hψπ) hR.le, ?_⟩
    rcases hy.1.lt_or_eq with h | h
    · exact hS y ⟨h, hy.2⟩
    · rw [← h, ray_zero_angle]; exact (arg_gapS_ofReal hR).2
  have hL : ∀ y ∈ uIcc 0 ψ, HasDerivAt L (-π * gapF (ray y R)) y := by
    intro y hy
    obtain ⟨hs, him, hSs⟩ := hmem y hy
    have hr := hasDerivAt_ray_angle R y
    have hS' := (hasDerivAt_gapS hs him).comp y hr
    have hlog := hS'.clog_real (f := gapS ∘ fun y : ℝ ↦ ray y R) hSs
    have h := (hr.const_mul (2 : ℂ)).add hlog
    refine HasDerivAt.congr_deriv (f := L) h ?_
    have hw0 : ray y R ≠ 0 := slitPlane_ne_zero hs
    have hS0 : gapS (ray y R) ≠ 0 := slitPlane_ne_zero hSs
    simp only [Function.comp_apply]
    calc 2 * (I * ray y R) + gapS (ray y R) * (π * I * gapF (ray y R) / ray y R - 2) *
          (I * ray y R) / gapS (ray y R)
        = 2 * (I * ray y R) + (π * I * gapF (ray y R) / ray y R - 2) * (I * ray y R) := by
          rw [mul_assoc (gapS _), mul_div_assoc, mul_div_left_comm, div_self hS0, mul_one]
      _ = π * (I * I) * gapF (ray y R) * (ray y R / ray y R) := by ring
      _ = -π * gapF (ray y R) := by rw [I_mul_I, div_self hw0]; ring
  have hint : IntervalIntegrable (fun y ↦ -(π : ℂ) * gapF (ray y R)) MeasureTheory.volume 0 ψ :=
    (intervalIntegrable_arc hψ0.le hψπ.le hR.le).const_mul _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hL hint
  have him := congrArg im hftc
  rw [intervalIntegral.integral_const_mul] at him
  have e : (∫ y in (0 : ℝ)..ψ, gapF (ray y R)).im = ∫ y in (0 : ℝ)..ψ, (gapF (ray y R)).im := by
    have := intervalIntegral.intervalIntegral_im (intervalIntegrable_arc hψ0.le hψπ.le hR.le)
    simp only [RCLike.im_to_complex] at this; exact this.symm
  rw [show (-(π : ℂ) * ∫ y in (0 : ℝ)..ψ, gapF (ray y R)).im =
    -π * (∫ y in (0 : ℝ)..ψ, gapF (ray y R)).im by simp, e] at him
  rw [him]
  simp [hLdef, ray_im, log_im, ray_zero_angle]
  ring

/-! ### The constant `1/2` -/

theorem continuous_gapF_exp : Continuous fun x : ℝ ↦ gapF (Real.exp x) :=
  continuousOn_gapF'.comp_continuous (continuous_ofReal.comp Real.continuous_exp)
    (fun x ↦ by simp)

theorem continuous_gapF_ray_exp {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψπ : ψ < π) :
    Continuous fun x : ℝ ↦ gapF (ray ψ (Real.exp x)) :=
  continuousOn_gapF'.comp_continuous ((continuous_ray ψ).comp Real.continuous_exp)
    (fun x ↦ ray_im_nonneg hψ0 hψπ (Real.exp_pos x).le)

/-- The arc integral at radius `r` tends to `0` as `r → 0⁺` (`F` is continuous at `0`, `F(0) = 0`).
-/
theorem tendsto_arc_zero {ψ : ℝ} (hψ0 : 0 < ψ) :
    Tendsto (fun r ↦ ∫ y in (0 : ℝ)..ψ, (gapF (ray y r)).im) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hF⟩ := Metric.continuousAt_iff.1 continuousAt_gapF_zero (ε / (ψ + 1))
    (by positivity)
  refine ⟨δ, hδ, fun r (hr : 0 < r) hrd ↦ ?_⟩
  rw [dist_zero_right]
  have hb : ∀ y ∈ Ι 0 ψ, ‖(gapF (ray y r)).im‖ ≤ ε / (ψ + 1) := by
    intro y _
    have hn : dist (ray y r) 0 < δ := by
      rw [dist_zero_right, norm_ray hr]
      rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hrd; exact hrd
    have := hF hn
    rw [gapF_zero, dist_zero_right] at this
    rw [Real.norm_eq_abs]
    exact (abs_im_le_norm _).trans this.le
  calc ‖∫ y in (0 : ℝ)..ψ, (gapF (ray y r)).im‖ ≤ ε / (ψ + 1) * |ψ - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hb
    _ < ε := by
        rw [sub_zero, abs_of_pos hψ0, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- **The gap at large `τ`, exactly**: for the gap `g` along the ray of angle `ψ ∈ (0, π)`,
`g(R) − (2/π) R sin ψ = 1/2 + (1/π) arg S(Re^{iψ})` for all large `R`, where
`S = Q(−w)/Q(w)` satisfies `|S − 1| ≤ C/R ≤ 1/2`.

v3: beyond (cf. lem:gap-monotone, l. 1512) -/
theorem gap_sub_eq_besselK₀ {g : ℝ → ℝ} {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π)
    (lift : ∀ τ : ℝ, 0 < τ → besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ) =
      ‖besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ)‖ * exp ((π * g τ : ℝ) * I))
    (g_cont : ContinuousOn g (Ioi 0)) (g_zero : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    ∃ C R₁ : ℝ, 0 < R₁ ∧ ∀ R, R₁ ≤ R →
      g R - 2 / π * R * Real.sin ψ = 1 / 2 + arg (gapS (ray ψ R)) / π ∧
      ‖gapS (ray ψ R) - 1‖ ≤ C / R ∧ C / R ≤ 1 / 2 := by
  have hg : ∀ τ, 0 < τ → HasDerivAt g ((gapF (ray ψ τ)).re / τ) τ :=
    (K0Input.ofBessel hψ0 hψπ lift g_cont g_zero).hasDerivAt
  set A : ℝ → ℝ := fun ρ ↦ ∫ y in (0 : ℝ)..ψ, (gapF (ray y ρ)).im with hAdef
  set g₀ : ℝ → ℝ := fun x ↦ arg (gapRho x) / π with hg₀def
  have ftc1 : ∀ r R : ℝ, 0 < r → 0 < R →
      ∫ x in Real.log r..Real.log R, (gapF (ray ψ (Real.exp x))).re = g R - g r := by
    intro r R hr hR
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ g (Real.exp x))
      (f' := fun x ↦ (gapF (ray ψ (Real.exp x))).re) (a := Real.log r) (b := Real.log R)
      (fun x _ ↦ by
        have h := (hg (Real.exp x) (Real.exp_pos x)).comp x (Real.hasDerivAt_exp x)
        refine HasDerivAt.congr_deriv (f := fun x ↦ g (Real.exp x)) h ?_
        have := Real.exp_pos x
        field_simp)
      ((continuous_re.comp (continuous_gapF_ray_exp hψ0.le hψπ)).intervalIntegrable _ _)
    rwa [Real.exp_log hr, Real.exp_log hR] at this
  have ftc0 : ∀ r R : ℝ, 0 < r → 0 < R →
      ∫ x in Real.log r..Real.log R, (gapF (Real.exp x)).re = g₀ R - g₀ r := by
    intro r R hr hR
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ g₀ (Real.exp x))
      (f' := fun x ↦ (gapF (Real.exp x)).re) (a := Real.log r) (b := Real.log R)
      (fun x _ ↦ by
        have h := (hasDerivAt_arg_gapRho (Real.exp_pos x)).comp x (Real.hasDerivAt_exp x)
        refine HasDerivAt.congr_deriv (f := fun x ↦ g₀ (Real.exp x)) h ?_
        have := Real.exp_pos x
        field_simp)
      ((continuous_re.comp continuous_gapF_exp).intervalIntegrable _ _)
    rwa [Real.exp_log hr, Real.exp_log hR] at this
  -- Cauchy's theorem and `r → 0⁺`: `g = g₀ − A`
  have hrel : ∀ R, 0 < R → g R = g₀ R - A R := by
    intro R hR
    have hlim : Tendsto (fun r ↦ g r - g₀ r + A r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (g_zero.sub tendsto_arg_gapRho).add (tendsto_arc_zero hψ0)
    have hconst : ∀ᶠ r in 𝓝[>] 0, g R - g₀ R + A R = g r - g₀ r + A r := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have := rect_relation hψ0 hψπ hr hR
      rw [ftc0 r R hr hR, ftc1 r R hr hR] at this
      simp only [hAdef]
      linarith
    have := tendsto_nhds_unique (tendsto_const_nhds.congr' hconst) hlim
    linarith
  -- the outer arc
  obtain ⟨C, R₀, hR₀, hCS⟩ := exists_norm_gapS_sub_one_le
  set R₁ : ℝ := max R₀ (2 * |C|) + 1 with hR₁
  have hR₁0 : 0 < R₁ := by positivity
  have hS1 : ∀ R, R₁ ≤ R → ∀ y ∈ Ioc 0 ψ, ‖gapS (ray y R) - 1‖ < 1 := by
    intro R hR y hy
    have hRpos : 0 < R := by linarith
    have him : 0 < (ray y R).im := ray_im_pos hy.1 (hy.2.trans_lt hψπ) hRpos
    have h1 := hCS _ him (by rw [norm_ray hRpos]; linarith [le_max_left R₀ (2 * |C|)])
    rw [norm_ray hRpos] at h1
    refine h1.trans_lt ?_
    rw [div_lt_one hRpos]
    linarith [le_abs_self C, le_max_right R₀ (2 * |C|), abs_nonneg C]
  have hval : ∀ R, R₁ ≤ R →
      g R - 2 / π * R * Real.sin ψ = 1 / 2 + arg (gapS (ray ψ R)) / π := by
    intro R hR
    have hRpos : 0 < R := by linarith
    have hS : ∀ y ∈ Ioc 0 ψ, gapS (ray y R) ∈ slitPlane := by
      intro y hy
      have h := hS1 R hR y hy
      refine mem_slitPlane_iff.2 (Or.inl ?_)
      have := (abs_re_le_norm (gapS (ray y R) - 1)).trans_lt h
      rw [sub_re, one_re] at this
      linarith [(abs_lt.1 this).1]
    have harc := arc_integral hψ0 hψπ hRpos hS
    rw [(arg_gapS_ofReal hRpos).1] at harc
    rw [hrel R hRpos]
    simp only [hg₀def, hAdef] at harc ⊢
    have hπ := Real.pi_pos
    field_simp
    linarith
  refine ⟨C, R₁, hR₁0, fun R hR ↦ ⟨hval R hR, ?_, ?_⟩⟩
  · have hRpos : 0 < R := by linarith
    have h1 := hCS _ (ray_im_pos hψ0 hψπ hRpos)
      (by rw [norm_ray hRpos]; linarith [le_max_left R₀ (2 * |C|)])
    rwa [norm_ray hRpos] at h1
  · have hRpos : 0 < R := by linarith
    rw [div_le_iff₀ hRpos]
    linarith [le_abs_self C, le_max_right R₀ (2 * |C|), abs_nonneg C]

/-- **The asymptote of Lemma `lem:gap-monotone`, with the constant `1/2` and the rate**: for the
gap `g` along the ray of angle `ψ ∈ (0, π)` (a continuous lift of
`(1/π) arg (K₀(we^{−iπ})/K₀(w))` with `g → 0` at `0⁺`),
`g(τ) = (2/π) τ sin ψ + 1/2 + O(1/τ)` as `τ → ∞`.

v3-note: The route avoids v3's sharper claims (`F = −(2i/π)w + O(1/|w|)` uniformly,
`Re F = O(1/log²|w|)` at `0`, continuity in `ψ` up to `[0, π]`): Cauchy's theorem for `F ∘ exp`
on an annular sector reduces the constant to the positive axis, where `arg S = arg ρ − π/2`
exactly, `ρ = i e^{2w} S`, `S = Q(−w)/Q(w)`; only the first-order uniform asymptotics of `K₀`
are used.

v3: lem:gap-monotone, l. 1512 -/
theorem abs_gap_sub_le_besselK₀ {g : ℝ → ℝ} {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π)
    (lift : ∀ τ : ℝ, 0 < τ → besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ) =
      ‖besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ)‖ * exp ((π * g τ : ℝ) * I))
    (g_cont : ContinuousOn g (Ioi 0)) (g_zero : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    ∃ C T : ℝ, 0 < T ∧ ∀ τ, T ≤ τ → |g τ - 2 / π * τ * Real.sin ψ - 1 / 2| ≤ C / τ := by
  obtain ⟨C, R₁, hR₁, h⟩ := gap_sub_eq_besselK₀ hψ0 hψπ lift g_cont g_zero
  refine ⟨3 / 2 * C / π, R₁, hR₁, fun τ hτ ↦ ?_⟩
  obtain ⟨heq, hle, hhalf⟩ := h τ hτ
  have hτ0 : 0 < τ := by linarith
  have hlog := norm_log_one_add_half_le_self (z := gapS (ray ψ τ) - 1) (hle.trans hhalf)
  rw [add_sub_cancel] at hlog
  have harg : |arg (gapS (ray ψ τ))| ≤ 3 / 2 * (C / τ) := by
    rw [← log_im]
    exact (abs_im_le_norm _).trans (hlog.trans (by gcongr))
  rw [show g τ - 2 / π * τ * Real.sin ψ - 1 / 2 = arg (gapS (ray ψ τ)) / π by linarith, abs_div,
    abs_of_pos Real.pi_pos]
  calc |arg (gapS (ray ψ τ))| / π ≤ 3 / 2 * (C / τ) / π := by gcongr
    _ = 3 / 2 * C / π / τ := by ring

/-- **The constant `1/2` of Lemma `lem:gap-monotone`**: `g(τ) − (2/π) τ sin ψ → 1/2`.

v3: lem:gap-monotone, l. 1512 -/
theorem tendsto_gap_sub_besselK₀ {g : ℝ → ℝ} {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π)
    (lift : ∀ τ : ℝ, 0 < τ → besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ) =
      ‖besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ)‖ * exp ((π * g τ : ℝ) * I))
    (g_cont : ContinuousOn g (Ioi 0)) (g_zero : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun τ ↦ g τ - 2 / π * τ * Real.sin ψ) atTop (𝓝 (1 / 2)) := by
  obtain ⟨C, T, hT, h⟩ := abs_gap_sub_le_besselK₀ hψ0 hψπ lift g_cont g_zero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hC : Tendsto (fun τ : ℝ ↦ C / τ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hC
  filter_upwards [eventually_ge_atTop T] with τ hτ
  rw [Real.norm_eq_abs]
  exact h τ hτ

end K3Atoms.BesselK0Gap

namespace K3Atoms.GapMonotone.K0Input

open Complex Set Filter Topology K3Atoms.BesselK0Input K3Atoms.BesselK0Gap
open scoped Real

/-- **Lemma `lem:gap-monotone` for the actual `K₀`, unconditionally**: for every `ψ ∈ (0, π)` the
gap `g`, a continuous lift of `(1/π) arg (K₀(we^{−iπ})/K₀(w))` along the ray `w = τe^{iψ}` with
`g → 0` at `0⁺`, exists, is real-analytic, positive and strictly increasing on `(0, ∞)`, crosses
`1` exactly once, transversally, and `g(τ) = (2/π) τ sin ψ + 1/2 + O(1/τ)` as `τ → ∞`.

v3-note: `K₀ := Complex.besselK₀`, `I₀ := Complex.besselI 0`; no hypotheses remain. The
symmetry `τ₀(π − ψ) = τ₀(ψ)` is `K0Input.τ₀_reflect`; real-analyticity is `analyticOnNhd_gap`.

v3: lem:gap-monotone, l. 1512; l. 1549 -/
theorem gap_monotone_besselK₀' {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π) :
    ∃ g : ℝ → ℝ, (∀ τ : ℝ, 0 < τ → besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ) =
      ‖besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ)‖ * exp ((π * g τ : ℝ) * I)) ∧
      ContinuousOn g (Ioi 0) ∧ AnalyticOnNhd ℝ g (Ioi 0) ∧ Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      (∀ τ, 0 < τ → 0 < g τ) ∧ StrictMonoOn g (Ioi 0) ∧
      (∃! τ₀, 0 < τ₀ ∧ g τ₀ = 1 ∧ (∀ τ, 0 < τ → τ < τ₀ → g τ < 1) ∧ (∀ τ, τ₀ < τ → 1 < g τ) ∧
        0 < deriv g τ₀) ∧
      ∃ C T : ℝ, 0 < T ∧ ∀ τ, T ≤ τ → |g τ - 2 / π * τ * Real.sin ψ - 1 / 2| ≤ C / τ := by
  obtain ⟨g, hl, hc, h0⟩ := exists_gap_lift hψ0 hψπ
  have hmono := (gap_monotone_besselK₀ hψ0 hψπ hl hc h0).1
  have hpos : ∀ τ, 0 < τ → 0 < g τ := by
    have hge : ∀ s, 0 < s → 0 ≤ g s := fun s hs ↦ le_of_tendsto h0 (by
      filter_upwards [Ioo_mem_nhdsGT hs] with r hr using (hmono hr.1 hs hr.2).le)
    intro τ hτ
    exact (hge (τ / 2) (half_pos hτ)).trans_lt (hmono (half_pos hτ) hτ (half_lt_self hτ))
  exact ⟨g, hl, hc, analyticOnNhd_gap hψ0 hψπ hl hc, h0, hpos, hmono,
    (gap_monotone_besselK₀ hψ0 hψπ hl hc h0).2,
    abs_gap_sub_le_besselK₀ hψ0 hψπ hl hc h0⟩

end K3Atoms.GapMonotone.K0Input
