module

public import Mathlib
public import K3Atoms.VorosSum
public import K3Atoms.VorosMellin

/-!
# The Voros–Mellin dictionary: `ζ_D(0)`, `ζ_D(1)`, `ζ_D′(0)` from the large-`a` expansion

The Mellin-transform dictionary of arXiv:2608.12191 (v3) (the sentence before eq.
`eq:det-zeta0`, and the proof of Prop. `prop:det-log2`, step (iii)) in the direction the paper
uses: if the logarithm of the canonical product over a zero family has the canonical large-`a`
expansion `b a^{5/4} + d a log a + c₁ a + c_log log a + c₀ + o(1)` along the positive axis, and
`ζ_D` continues holomorphically to `{0 < Re s < 2} \ {1, 5/4}` and is regular at `0` and `1`,
then `d = 0`, `ζ_D(1) = −c₁`, `ζ_D(0) = c_log` and `ζ_D′(0) = c₀`. For the pinned branch
`voroLog` of `log Δ_ζ` this says that the coefficients of `a` and `a⁰` vanish and the coefficient
of `log a` is `ζ_D(0)`.

## Main results

* `mellin_dictionary`: the abstract dictionary, for any `f` with a
  `K3Atoms.VorosMellin.CanonExpansion` whose Mellin transform `∫₀^∞ f(a) a^{−s−1} da` equals
  `ζc(s) π / (s sin πs)` on a real interval `(σ, 2)`, with `ζc` holomorphic on an open set
  containing `voroStrip`, `0` and `1`.
* `voros_dictionary` (Theorem A): for a zero family `Z` (`σ₀ < 2`, closed sector) with a
  continuation `C`: `d = 0 ∧ ζc 1 = −c₁ ∧ ζc 0 = c_log ∧ ζc′(0) = c₀`.
* `voros_log_canonical` (Corollary A′): for `voroLog Z.lam (ζc′(0)) (ζc 1)`:
  `d = 0 ∧ c₁ = 0 ∧ c_log = ζc 0 ∧ c₀ = 0`, with no hypothesis on `ζc 0` or `d`.
* Non-vacuity and consistency: `log_one_add_div_eq` (the branch identity
  `Log (1 + a/λ) = log a − Log λ + Log (1 + λ/a)`), `tendsto_logCanonProd_sub_canonTerms` (the
  expansion of a finite family, with `(b, d, c₁, c_log, c₀) = (0, 0, −∑ λ⁻¹, #ι, −∑ Log λ)`),
  `voros_dictionary_fintype` (Theorem A returns `ζ(0) = #ι`, `ζ(1) = ∑ λ⁻¹`,
  `ζ′(0) = −∑ Log λ`, the values of `∑ λ^{−s}`), and `zeta_zero_twoPoint` (`ζ(0) = 2` for the
  two-point model: the theorem is not vacuous and does not force `ζ(0) = 0`).

## What is assumed

Nothing beyond the hypotheses: the zero family (`ZeroData`) with `σ₀ < 2` in a closed sector
`|arg λ_i| ≤ π − δ`, a continuation `ZetaContinuation Z ζc` whose domain contains `voroStrip`
(in the paper `ζ_D` is meromorphic with poles only at `5/4 − 5k/2`, so this holds), and the
canonical expansion with an `o(1)` remainder. The expansion itself is not derived here (from
(H_WKB) it is the content of the paper's Appendix; see `K3Atoms.HWKB`). Only the positive axis
enters, no sector of validity of the expansion and no growth bound on `ζ_D`: the argument is
Abelian (identity theorem on `voroStrip`, then limits along the real axis).

## References

* arXiv:2608.12191 (v3), the Mellin dictionary before eq. `eq:det-zeta0`, Prop. `prop:det-log2`
* A. Voros, *Spectral functions, special functions and the Selberg zeta function*,
  Comm. Math. Phys. **110** (1987)
* P. Flajolet, X. Gourdon, P. Dumas, *Mellin transforms and asymptotics: harmonic sums*,
  Theoret. Comput. Sci. **144** (1995), §2
-/

@[expose] public section

namespace K3Atoms.VorosDictionary

open Real Set MeasureTheory Filter Topology
open Complex (arg slitPlane)
open K3Atoms.HWKB K3Atoms.VorosKernel K3Atoms.VorosMellin K3Atoms.VorosSum
  K3Atoms.ZetaReflection

/-! ### Elementary facts on `sin` -/

/-- `sin x = x · sinc x` for every real `x`. -/
theorem sin_eq_mul_sinc (x : ℝ) : Real.sin x = x * sinc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

/-- `sin (π s) < 0` for `1 < s < 2`. -/
theorem sin_pi_mul_neg {s : ℝ} (h1 : 1 < s) (h2 : s < 2) : Real.sin (π * s) < 0 := by
  have h : Real.sin (π * s) = -Real.sin (π * s - π) := by rw [Real.sin_sub_pi, neg_neg]
  rw [h, neg_lt_zero]
  apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos]

/-- `(sinc (π t) − 1)/t → 0` as `t → 0⁺` (from `cos x ≤ sinc x ≤ 1` and `1 − x²/2 ≤ cos x`). -/
theorem tendsto_sinc_sub_one_div :
    Tendsto (fun t : ℝ ↦ (sinc (π * t) - 1) / t) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ π ^ 2 / 2 * t) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ π ^ 2 / 2 * t) (𝓝 0) (𝓝 (π ^ 2 / 2 * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    simpa using h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  have hpi := Real.pi_pos
  have hx : |π * t| < π / 2 := by
    rw [abs_of_pos (by nlinarith [ht.1])]; nlinarith [ht.2]
  have h1 := cos_le_sinc hx
  have h2 := Real.one_sub_sq_div_two_le_cos (x := π * t)
  have h3 := sinc_le_one (π * t)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1, abs_of_nonpos (by linarith),
    div_le_iff₀ ht.1]
  nlinarith

/-! ### The abstract dictionary -/

section Abstract

variable {f : ℝ → ℂ} {b d c₁ cl c₀ : ℂ} (hf : CanonExpansion f b d c₁ cl c₀)
include hf

/-- **The identity on `voroStrip`**: if `∫₀^∞ f(a) a^{−s−1} da = ζc(s) π / (s sin πs)` for real
`s ∈ (σ, 2)`, `s > 5/4`, and `ζc` is holomorphic on an open `U ⊇ voroStrip`, then
`ζc(s) π = F̃(s) s sin(πs)` on `voroStrip` (`F̃ = canonCont f b d c₁ cl c₀`). -/
theorem eqOn_voroStrip_of_integral {ζc : ℂ → ℂ} {U : Set ℂ} (hWU : voroStrip ⊆ U)
    (hζ : DifferentiableOn ℂ ζc U) {σ : ℝ} (hσ : σ < 2)
    (hmel : ∀ s : ℝ, σ < s → 5 / 4 < s → s < 2 →
      ∫ a in Ioi (0 : ℝ), f a * (a : ℂ) ^ (-(s : ℂ) - 1) =
        ζc s * ((π / (s * Real.sin (π * s)) : ℝ) : ℂ)) :
    EqOn (fun z ↦ ζc z * π) (fun z ↦ canonCont f b d c₁ cl c₀ z * (z * Complex.sin (π * z)))
      voroStrip := by
  have hG : AnalyticOnNhd ℂ (fun z ↦ ζc z * π) voroStrip :=
    ((hζ.mono hWU).mul_const _).analyticOnNhd isOpen_voroStrip
  have hH : AnalyticOnNhd ℂ (fun z ↦ canonCont f b d c₁ cl c₀ z * (z * Complex.sin (π * z)))
      voroStrip :=
    (hf.differentiableOn_canonCont.mul (by fun_prop : Differentiable ℂ
      (fun z : ℂ ↦ z * Complex.sin (π * z))).differentiableOn).analyticOnNhd isOpen_voroStrip
  set m := max σ (5 / 4) with hm
  have hm2 : m < 2 := max_lt hσ (by norm_num)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, m < t₀ ∧ t₀ < 2 := ⟨(m + 2) / 2, by linarith, by linarith⟩
  have hm54 : 5 / 4 ≤ m := le_max_right _ _
  have hmem : (t₀ : ℂ) ∈ voroStrip :=
    ofReal_mem_voroStrip (by linarith) ht₀.2 (by linarith) (by linarith)
  refine hG.eqOn_of_preconnected_of_frequently_eq hH isPreconnected_voroStrip hmem ?_
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] t₀, ζc (t : ℂ) * π =
      canonCont f b d c₁ cl c₀ t * ((t : ℂ) * Complex.sin (π * t)) := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht₀.1 ht₀.2)] with t ht
    have h54 : 5 / 4 < t := lt_of_le_of_lt hm54 ht.1
    have hσt : σ < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    rw [(hf.canonCont_eq_integral h54 ht.2).2, hmel t hσt h54 ht.2]
    have hsin : Real.sin (π * t) ≠ 0 := (sin_pi_mul_neg (by linarith) ht.2).ne
    have ht0 : t ≠ 0 := by linarith
    have hsinC : Complex.sin (π * t) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]; exact_mod_cast hsin
    have ht0C : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
    push_cast
    field_simp
  have hT : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto t₀).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht ↦ by
        simpa [Complex.ofReal_inj] using ht⟩
  exact hT.frequently hev.frequently

/-- **The abstract Mellin dictionary**: let `f` have the canonical expansion
`b a^{5/4} + d a log a + c₁ a + cl log a + c₀ + o(1)` (`CanonExpansion`), let `ζc` be holomorphic
on an open `U` containing `voroStrip`, `0` and `1`, and let
`∫₀^∞ f(a) a^{−s−1} da = ζc(s) π / (s sin πs)` for real `s > max σ (5/4)`, `s < 2`, where `σ < 2`.
Then `d = 0`, `ζc 1 = −c₁`, `ζc 0 = cl` and `ζc′(0) = c₀`.

v3: beyond (cf. l. 4988–4999) -/
theorem mellin_dictionary {ζc : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hWU : voroStrip ⊆ U)
    (h0 : (0 : ℂ) ∈ U) (h1 : (1 : ℂ) ∈ U) (hζ : DifferentiableOn ℂ ζc U) {σ : ℝ} (hσ : σ < 2)
    (hmel : ∀ s : ℝ, σ < s → 5 / 4 < s → s < 2 →
      ∫ a in Ioi (0 : ℝ), f a * (a : ℂ) ^ (-(s : ℂ) - 1) =
        ζc s * ((π / (s * Real.sin (π * s)) : ℝ) : ℂ)) :
    d = 0 ∧ ζc 1 = -c₁ ∧ ζc 0 = cl ∧ deriv ζc 0 = c₀ := by
  have hEq := eqOn_voroStrip_of_integral hf hWU hζ hσ hmel
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  -- the identity at real points, in two forms
  have hreal : ∀ s : ℝ, (s : ℂ) ∈ voroStrip →
      ζc s * π = canonCont f b d c₁ cl c₀ s * (s * (Real.sin (π * s) : ℂ)) := fun s hs ↦ by
    have h := hEq hs
    dsimp only at h
    rw [h, Complex.ofReal_sin, Complex.ofReal_mul]
  have hz0 : ∀ s : ℝ, (s : ℂ) ∈ voroStrip →
      ζc s = (s : ℂ) ^ 2 * canonCont f b d c₁ cl c₀ s * (sinc (π * s) : ℂ) := fun s hs ↦ by
    have h := hreal s hs
    rw [sin_eq_mul_sinc] at h
    push_cast at h
    apply mul_right_cancel₀ hpi
    linear_combination h
  have hz1 : ∀ s : ℝ, (s : ℂ) ∈ voroStrip →
      ζc s = -(((s : ℂ) - 1) * canonCont f b d c₁ cl c₀ s) * s * (sinc (π * (1 - s)) : ℂ) :=
    fun s hs ↦ by
    have h := hreal s hs
    rw [show π * s = π - π * (1 - s) by ring, Real.sin_pi_sub, sin_eq_mul_sinc] at h
    push_cast at h
    apply mul_right_cancel₀ hpi
    linear_combination h
  -- continuity of `ζc` at `0` and `1`
  have hc0 : ContinuousAt ζc 0 := (hζ.differentiableAt (hU.mem_nhds h0)).continuousAt
  have hc1 : ContinuousAt ζc 1 := (hζ.differentiableAt (hU.mem_nhds h1)).continuousAt
  have hsinc0 : Tendsto (fun s : ℝ ↦ (sinc (π * s) : ℂ)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun s : ℝ ↦ ((sinc (π * s) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_sinc.comp (continuous_const.mul continuous_id))
    simpa using hc.tendsto 0
  have hsinc1 : Tendsto (fun s : ℝ ↦ (sinc (π * (1 - s)) : ℂ)) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun s : ℝ ↦ ((sinc (π * (1 - s)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_sinc.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))
    simpa using hc.tendsto 1
  have hof1 : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[≠] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  -- real points near `0⁺` and near `1` lie in `voroStrip`
  have hev0 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (s : ℂ) ∈ voroStrip := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact ofReal_mem_voroStrip hs.1 (by linarith [hs.2]) (by linarith [hs.2])
      (by linarith [hs.2])
  have hev1 : ∀ᶠ s : ℝ in 𝓝[≠] (1 : ℝ), (s : ℂ) ∈ voroStrip := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 9 / 8 by norm_num)), self_mem_nhdsWithin] with s hs hs1
    exact ofReal_mem_voroStrip (by linarith [hs.1]) (by linarith [hs.2]) hs1
      (by linarith [hs.2])
  -- `d = 0`
  have hd : d = 0 := by
    have hA : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * ζc s) (𝓝[≠] 1) (𝓝 (-d * 1 * 1)) := by
      refine ((hf.tendsto_sq_mul_canonCont_one.neg.mul hof1).mul
        (hsinc1.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [hev1] with s hs
      rw [hz1 s hs]; ring
    have hsub : Tendsto (fun s : ℝ ↦ (s : ℂ) - 1) (𝓝[≠] 1) (𝓝 0) := by
      simpa using hof1.sub_const 1
    have hB : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * ζc s) (𝓝[≠] 1) (𝓝 (0 * ζc 1)) :=
      hsub.mul (hc1.tendsto.comp hof1)
    have := tendsto_nhds_unique hA hB
    linear_combination -this
  -- `ζc 1 = −c₁`
  have h1' : ζc 1 = -c₁ := by
    have hA : Tendsto (fun s : ℝ ↦ ζc s) (𝓝[≠] 1) (𝓝 (-c₁ * 1 * 1)) := by
      refine ((hf.tendsto_mul_canonCont_sub_one.neg.mul hof1).mul
        (hsinc1.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [hev1] with s hs
      rw [hz1 s hs, hd]; ring
    have hB : Tendsto (fun s : ℝ ↦ ζc s) (𝓝[≠] 1) (𝓝 (ζc 1)) :=
      hc1.tendsto.comp hof1
    rw [tendsto_nhds_unique hB hA]; ring
  -- `ζc 0 = cl`
  have hof0 : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have h0' : ζc 0 = cl := by
    have hA : Tendsto (fun s : ℝ ↦ ζc s) (𝓝[>] 0) (𝓝 (cl * 1)) := by
      refine (hf.tendsto_sq_mul_canonCont_zero.mul (hsinc0.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [hev0] with s hs
      rw [hz0 s hs]
    have hB : Tendsto (fun s : ℝ ↦ ζc s) (𝓝[>] 0) (𝓝 (ζc 0)) := hc0.tendsto.comp hof0
    rw [tendsto_nhds_unique hB hA, mul_one]
  -- `ζc′(0) = c₀`
  have hder : deriv ζc 0 = c₀ := by
    have hD : HasDerivAt ζc (deriv ζc 0) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact (hζ.differentiableAt (hU.mem_nhds h0)).hasDerivAt
    have hB := hD.comp_ofReal.tendsto_slope_zero_right
    have hsl : Tendsto (fun t : ℝ ↦ ((sinc (π * t) - 1) / t : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_sinc_sub_one_div
    have hA : Tendsto (fun t : ℝ ↦ (t : ℂ) * (canonCont f b d c₁ cl c₀ t - cl / (t : ℂ) ^ 2) *
        (sinc (π * t) : ℂ) + cl * (((sinc (π * t) - 1) / t : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (c₀ * 1 + cl * ((0 : ℝ) : ℂ))) :=
      (hf.tendsto_mul_canonCont_sub_zero.mul (hsinc0.mono_left nhdsWithin_le_nhds)).add
        ((Complex.continuous_ofReal.tendsto 0 |>.comp hsl).const_mul cl)
    simp only [mul_one, Complex.ofReal_zero, mul_zero, add_zero] at hA
    refine tendsto_nhds_unique hB (hA.congr' ?_)
    filter_upwards [hev0, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht0)
    rw [zero_add, Complex.ofReal_zero, h0', hz0 t ht, Complex.real_smul]
    push_cast
    field_simp
    ring
  exact ⟨hd, h1', h0', hder⟩

end Abstract

/-! ### Theorem A and Corollary A′ -/

variable {ι : Type*}

/-- **The Voros–Mellin dictionary (Theorem A)**. Let `Z` be a zero family with `σ₀ < 2` in a
closed sector `|arg λ_i| ≤ π − δ`, and `C` a continuation of its zeta function `ζc` whose domain
contains `voroStrip = {0 < Re s < 2} \ {1, 5/4}`. If the logarithm of the canonical product has
the canonical large-`a` expansion
`logCanonProd λ a = b a^{5/4} + d a log a + c₁ a + cl log a + c₀ + o(1)` as `a → +∞`, then
`d = 0`, `ζc 1 = −c₁`, `ζc 0 = cl` (the coefficient of `log a`) and `ζc′(0) = c₀`.

v3-note: the continuation of `ζ_D` to `voroStrip` and its regularity at `0` and `1` are inputs
(`C`, `hW`), and the sector hypothesis on the zeros is added; the paper also derives the
continuation from the expansion (not formalized).

v3: l. 4988–4999 -/
theorem voros_dictionary (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) {ζc : ℂ → ℂ} (C : ZetaContinuation Z ζc)
    (hW : voroStrip ⊆ C.U) {b d c₁ cl c₀ : ℂ}
    (h : Tendsto (fun a ↦ logCanonProd Z.lam a - canonTerms b d c₁ cl c₀ a) atTop (𝓝 0)) :
    d = 0 ∧ ζc 1 = -c₁ ∧ ζc 0 = cl ∧ deriv ζc 0 = c₀ := by
  have hf : CanonExpansion (logCanonProd Z.lam) b d c₁ cl c₀ :=
    ⟨(continuousOn_logCanonProd Z hσ hδ hsec).mono Ioi_subset_Ici_self,
      logCanonProd_isBigO_sq Z hσ hδ hsec, h⟩
  refine mellin_dictionary hf C.isOpen hW C.zero_mem C.one_mem C.differentiableOn hσ
    fun s hsσ hs54 hs2 ↦ ?_
  rw [integral_logCanonProd_mul_cpow Z hδ hsec hsσ (by linarith) hs2,
    C.eqOn (show Z.σ₀ < (s : ℂ).re by simpa using hsσ)]

/-- **The canonical normalisation of `log Δ_ζ` (Corollary A′)**. Under the hypotheses of
`voros_dictionary`, if the pinned branch `voroLog λ ζc′(0) ζc(1)` of `log Δ_ζ` (value
`−ζ_D′(0)` at `0`) has the expansion `b a^{5/4} + d a log a + c₁ a + cl log a + c₀ + o(1)`, then
`d = 0`, `c₁ = 0`, `cl = ζc 0` and `c₀ = 0`: no `a log a`, no `a¹` and no `a⁰` term, and the
coefficient of `log a` is `ζ_D(0)`. No hypothesis on `ζc 0` or on `d` is needed.

v3-note: as for `voros_dictionary`; the constant term is `0` for the pinned branch `voroLog`
(for another branch of `log Δ_ζ` it is in `2πiℤ`).

v3: l. 4997–4999 -/
theorem voros_log_canonical (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) {ζc : ℂ → ℂ} (C : ZetaContinuation Z ζc)
    (hW : voroStrip ⊆ C.U) {b d c₁ cl c₀ : ℂ}
    (h : Tendsto (fun a ↦ voroLog Z.lam (deriv ζc 0) (ζc 1) a - canonTerms b d c₁ cl c₀ a)
      atTop (𝓝 0)) :
    d = 0 ∧ c₁ = 0 ∧ cl = ζc 0 ∧ c₀ = 0 := by
  have h' : Tendsto (fun a ↦ logCanonProd Z.lam a -
      canonTerms b d (c₁ - ζc 1) cl (c₀ + deriv ζc 0) a) atTop (𝓝 0) := by
    refine h.congr fun a ↦ ?_
    simp only [voroLog, canonTerms]
    ring
  obtain ⟨hd, h1, h0, hd0⟩ := voros_dictionary Z hσ hδ hsec C hW h'
  refine ⟨hd, ?_, h0.symm, ?_⟩
  · linear_combination h1
  · linear_combination -hd0

/-! ### Non-vacuity and consistency: finite families -/

/-- **The branch identity**: for `λ` in the slit plane and `a > 0`,
`Log (1 + a/λ) = log a − Log λ + Log (1 + λ/a)`. -/
theorem log_one_add_div_eq {l : ℂ} (hl : l ∈ slitPlane) {a : ℝ} (ha : 0 < a) :
    Complex.log (1 + a / l) = Real.log a - Complex.log l + Complex.log (1 + l / a) := by
  have hl0 : l ≠ 0 := Complex.slitPlane_ne_zero hl
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  set w : ℂ := l * ((a⁻¹ : ℝ) : ℂ) with hw
  have hwl : l / a = w := by rw [hw, Complex.ofReal_inv, div_eq_mul_inv]
  have hw0 : w ≠ 0 := by rw [← hwl]; exact div_ne_zero hl0 ha0
  have hargw : arg w = arg l := Complex.arg_mul_ofReal l (inv_pos.2 ha)
  have hwpi : arg w ≠ π := by rw [hargw]; exact Complex.slitPlane_arg_ne_pi hl
  have h1w : 1 + w ≠ 0 := by
    intro h
    have : w = -1 := by linear_combination h
    exact hwpi (by rw [this]; simp)
  have hsplit : 1 + a / l = (1 + w) * w⁻¹ := by
    rw [← hwl]; field_simp; ring
  have hlogw : Complex.log w = -Real.log a + Complex.log l := by
    rw [hw, Complex.log_mul_ofReal _ (inv_pos.2 ha) _ hl0, Real.log_inv]
    push_cast; ring
  have him : (1 + w).im = w.im := by simp
  have harg : arg (1 + w) + arg w⁻¹ ∈ Ioc (-π) π := by
    rw [Complex.arg_inv]
    simp only [hwpi, ↓reduceIte]
    have h1 := Complex.neg_pi_lt_arg (1 + w)
    have h2 := Complex.arg_le_pi (1 + w)
    have h3 := Complex.neg_pi_lt_arg w
    have h4 := lt_of_le_of_ne (Complex.arg_le_pi w) hwpi
    rcases le_or_gt 0 w.im with hi | hi
    · have h5 : 0 ≤ arg (1 + w) := Complex.arg_nonneg_iff.2 (him ▸ hi)
      have h6 : 0 ≤ arg w := Complex.arg_nonneg_iff.2 hi
      constructor <;> linarith
    · have h5 : arg (1 + w) < 0 := Complex.arg_neg_iff.2 (him ▸ hi)
      have h6 : arg w < 0 := Complex.arg_neg_iff.2 hi
      constructor <;> linarith
  rw [hsplit, Complex.log_mul h1w (inv_ne_zero hw0) harg, Complex.log_inv _ hwpi, hlogw, hwl]
  ring

/-- **The expansion of a finite family**: for finitely many `λ_i` in the slit plane,
`logCanonProd λ a − canonTerms 0 0 (−∑ λ_i⁻¹) (#ι) (−∑ Log λ_i) a = ∑ Log (1 + λ_i/a) → 0`. -/
theorem tendsto_logCanonProd_sub_canonTerms [Fintype ι] {lam : ι → ℂ}
    (hlam : ∀ i, lam i ∈ slitPlane) :
    Tendsto (fun a ↦ logCanonProd lam a - canonTerms 0 0 (-∑ i, (lam i)⁻¹) (Fintype.card ι)
      (-∑ i, Complex.log (lam i)) a) atTop (𝓝 0) := by
  have hlim : Tendsto (fun a : ℝ ↦ ∑ i, Complex.log (1 + lam i / a)) atTop (𝓝 0) := by
    have h : ∀ i, Tendsto (fun a : ℝ ↦ Complex.log (1 + lam i / a)) atTop
        (𝓝 (Complex.log (1 + lam i * 0))) := fun i ↦ by
      have hinv : Tendsto (fun a : ℝ ↦ ((a : ℂ))⁻¹) atTop (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
        simpa [Function.comp_def] using this
      have hc : ContinuousAt Complex.log (1 + lam i * 0) := by
        simpa using continuousAt_clog (x := 1) (by simp)
      exact hc.tendsto.comp ((tendsto_const_nhds.mul hinv).const_add 1 |>.congr
        fun a ↦ by simp [div_eq_mul_inv])
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ h i
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have hrw : ∀ i, Complex.log (1 + a / lam i) =
      Real.log a - Complex.log (lam i) + Complex.log (1 + lam i / a) := fun i ↦
    log_one_add_div_eq (hlam i) ha
  simp only [logCanonProd, tsum_fintype, voroKernel, canonTerms, hrw]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, div_eq_mul_inv, ← Finset.mul_sum]
  ring

/-- **Consistency check**: for a finite zero family in a closed sector (with `σ₀ < 2`), whose
zeta function continues to `ℂ` (`ZeroData.continuationOfFintype`), Theorem A applied to the
expansion of `tendsto_logCanonProd_sub_canonTerms` returns `ζ(0) = #ι`, `ζ(1) = ∑ λ_i⁻¹` and
`ζ′(0) = −∑ Log λ_i`: the values of `ζ(s) = ∑ λ_i^{−s}` computed directly.

v3: beyond (cf. l. 4988–4999) -/
theorem voros_dictionary_fintype [Fintype ι] (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ}
    (hδ : 0 < δ) (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) :
    Z.zeta 0 = Fintype.card ι ∧ Z.zeta 1 = ∑ i, (Z.lam i)⁻¹ ∧
      deriv Z.zeta 0 = -∑ i, Complex.log (Z.lam i) := by
  have hslit : ∀ i, Z.lam i ∈ slitPlane := fun i ↦
    mem_slitPlane_of_abs_arg_le hδ (Z.lam_ne_zero i) (hsec i)
  obtain ⟨-, h1, h0, hd0⟩ := voros_dictionary Z hσ hδ hsec Z.continuationOfFintype
    (subset_univ _) (tendsto_logCanonProd_sub_canonTerms hslit)
  exact ⟨h0, by rw [h1, neg_neg], hd0⟩

/-- The two-point model `{1, ω⁻¹}` lies in the closed sector `|arg λ| ≤ π − 3π/5`. -/
theorem abs_arg_twoPoint_le (i : Bool × Unit) :
    |arg (ZeroData.twoPoint.lam i)| ≤ π - 3 * π / 5 := by
  obtain ⟨b, u⟩ := i
  have hpi := Real.pi_pos
  cases b
  · show |arg (1 : ℂ)| ≤ _
    rw [Complex.arg_one, abs_zero]; linarith
  · show |arg (lamRefl (1 : ℂ))| ≤ _
    rw [arg_lamRefl one_ne_zero (by rw [Complex.arg_one]; positivity), Complex.arg_one, neg_zero,
      zero_sub, abs_neg, abs_of_pos (by positivity)]
    linarith

/-- **Non-vacuity**: the hypotheses of `voros_dictionary` hold for the two-point model, with
`ζ(0) = 2`; so Theorem A is not vacuous and does not force `ζ(0) = 0` (which in the paper comes
from (H_WKB), through the absence of a `log a` term). -/
theorem zeta_zero_twoPoint : ZeroData.twoPoint.zeta 0 = 2 := by
  have h := (voros_dictionary_fintype ZeroData.twoPoint (by norm_num [ZeroData.twoPoint,
    ZeroData.symmetrize]) (by positivity : (0 : ℝ) < 3 * π / 5) abs_arg_twoPoint_le).1
  rw [h]
  simp

end K3Atoms.VorosDictionary
