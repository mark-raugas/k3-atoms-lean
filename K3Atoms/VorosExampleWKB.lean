module

public import Mathlib
public import K3Atoms.VorosExampleShift
public import K3Atoms.HWKBVoros

/-!
# The example and the `(H_WKB)` route: everything but Sibuya's value

For the infinite two-ray family `λ = (n + 1/2)^{4/5}`, `ω⁻¹ (n + 1/2)^{4/5}`
(`K3Atoms.VorosExample`) and `D = e^w Δ_ζ` with `|e^w| = 2` (`Δ_ζ` Voros's genus-one product,
eq. `eq:det-zetanorm` of arXiv:2608.12191 (v3)), the expansion of `K3Atoms.VorosExampleShift`
gives the leading-order `(H_WKB)` (`K3Atoms.HWKB.WKBLead`) with `F = voroLog`, `Z₀ = b`,
`η = 1/2`. So the hypotheses of `K3Atoms.HWKB.det_log2_golden_of_lead` and of
`K3Atoms.HWKB.det_log2_golden_of_zeros_lead` other than Sibuya's `D(0)` are jointly satisfiable
by an infinite zero family with `ζ_D(0) = 0` (not only by the abstract toy or the empty family),
and the Sibuya-free conclusions hold (`voros_of_wkb_exDet`: `ζ_D(0) = 0`, `κ₁ = 0`,
`κ₀ ≡ w`). Sibuya's value fails for this family, necessarily
(`exDet_zero_ne_sibuya`): it encodes `ζ_D′(0) = −log φ`, which is specific to Painlevé I, while
here `ζ_D′(0) = −(4/5) log 2`.

## Main definitions

* `exDet w a = e^w Δ_ζ(a)`; `exWKBLead w hw : WKBLead (exDet w)`.

## Main results

* `isBigO_voroLog_exZero`: `log Δ_ζ(a) = b a^{5/4} + O(a^{−1/2})` for the pinned branch.
* `exDet_hypotheses_lead`: the hypotheses of `det_log2_golden_of_lead` except `hsib`.
* `voros_of_wkb_exDet`: Theorem B with the dictionary (`K3Atoms.HWKB.voros_of_wkb`) on the
  example.
* `exDet_zero_ne_sibuya`: `exDet w 0 ≠ (1 + ω) · 2e^{−iπ/10}`, derived from
  `det_log2_golden_of_zeros_lead` itself.

## What is assumed

Nothing.

## References

* arXiv:2608.12191 (v3), eq:det-zetanorm, prop:det-log2, cor:det-golden
-/

@[expose] public section

open Real Set Filter Topology Asymptotics
open Complex (I)
open K3Atoms.SpecialValues K3Atoms.ZetaReflection K3Atoms.VorosSum K3Atoms.HWKB
open scoped goldenRatio

namespace K3Atoms.VorosExample

/-- **The expansion of the pinned logarithm of `Δ_ζ`**: `log Δ_ζ(a) = b a^{5/4} + O(a^{−1/2})`
for the branch `voroLog` (no `a`, `log a` or constant term). -/
theorem isBigO_voroLog_exZero :
    (fun a : ℝ ↦ voroLog exZero.lam (deriv exZeta 0) (exZeta 1) a -
      exB * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) =O[atTop] fun a : ℝ ↦ a ^ (-(1 / 2 : ℝ)) := by
  refine isLittleO_logCanonProd_exZero.isBigO.congr' (Eventually.of_forall fun a ↦ ?_)
    EventuallyEq.rfl
  simp only [voroLog, deriv_exZeta_zero, canonTerms]
  push_cast
  ring

/-- **The example determinant** `D(a) = e^w Δ_ζ(a)`, `Δ_ζ` Voros's product over the example. -/
noncomputable def exDet (w : ℂ) (a : ℂ) : ℂ :=
  Complex.exp w * DetHadamard.zetaDet exZero.lam (deriv exZeta 0) (exZeta 1) a

/-- **Leading-order `(H_WKB)` for the example** (`K3Atoms.HWKB.WKBLead`): for `|e^w| = 2`,
`exDet w = e^{F + w}` on the positive axis with `F = voroLog` and `F − b a^{5/4} = O(a^{−1/2})`
(`Z₀ = exB`, `η = 1/2`). -/
noncomputable def exWKBLead (w : ℂ) (hw : ‖Complex.exp w‖ = 2) : WKBLead (exDet w) where
  w := w
  wronskian_norm := hw
  F := voroLog exZero.lam (deriv exZeta 0) (exZeta 1)
  F_cont := by
    have h := (continuousOn_logCanonProd exZero exZero_σ₀_lt_two three_pi_div_five_pos
      abs_arg_exZero_le).mono Ioi_subset_Ici_self
    exact (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul
      continuousOn_const)).add h
  wronskian_split a ha := by
    rw [exDet, ← exp_voroLog exZero exZero_σ₀_lt_two three_pi_div_five_pos abs_arg_exZero_le
      _ _ ha.le, ← Complex.exp_add, add_comm]
  Z₀ := exB
  η := 1 / 2
  η_pos := by norm_num
  isBigO_F := by simpa using isBigO_voroLog_exZero

/-- `∑ |λ|^{−2} < ∞` for the example. -/
theorem summable_exZero_two : Summable fun i ↦ ‖exZero.lam i‖ ^ (-2 : ℝ) :=
  exZero.summable 2 exZero_σ₀_lt_two

/-- `exDet w` is entire. -/
theorem differentiable_exDet (w : ℂ) : Differentiable ℂ (exDet w) :=
  (differentiable_const _).mul (DetHadamard.differentiable_zetaDet summable_exZero_two)

/-- `exDet w` has order at most `orderExponent (5/4) < 2`. -/
theorem orderLE_exDet (w : ℂ) : TauCeti.OrderLE (exDet w) (DetHadamard.orderExponent exZero.σ₀) :=
  (DetHadamard.orderLE_zetaDet_of_zeroData exZero exZero_σ₀_lt_two).const_mul _

/-- The zeros of `exDet w` are the `−λ_i`, with multiplicity. -/
theorem analyticOrderAt_exDet (w z : ℂ) :
    analyticOrderAt (exDet w) z = ({i | -exZero.lam i = z}.ncard : ℕ∞) := by
  classical
  have ha : AnalyticAt ℂ (DetHadamard.zetaDet exZero.lam (deriv exZeta 0) (exZeta 1)) z :=
    (DetHadamard.differentiable_zetaDet summable_exZero_two).analyticAt z
  have h := analyticOrderAt_fun_const_mul ha (Complex.exp w)
  simp only [Complex.exp_ne_zero, ite_false] at h
  rw [show exDet w = fun a ↦ Complex.exp w *
    DetHadamard.zetaDet exZero.lam (deriv exZeta 0) (exZeta 1) a from rfl, h,
    DetHadamard.analyticOrderAt_zetaDet exZero.lam_ne_zero summable_exZero_two]

/-- **Non-vacuity of the leading-order `(H_WKB)` route up to Sibuya's value**: for `|e^w| = 2`,
`D = exDet w` and the example family satisfy all hypotheses of
`K3Atoms.HWKB.det_log2_golden_of_lead` except `hsib`: `σ₀ < 2`, the sector `δ = 3π/5`, `D`
entire of order `< 2` with zeros `−λ_i`, and `WKBLead D`. -/
theorem exDet_hypotheses_lead (w : ℂ) (hw : ‖Complex.exp w‖ = 2) :
    exZero.σ₀ < 2 ∧ (∀ i, |Complex.arg (exZero.lam i)| ≤ Real.pi - 3 * π / 5) ∧
      Differentiable ℂ (exDet w) ∧ DetHadamard.orderExponent exZero.σ₀ < 2 ∧
      TauCeti.OrderLE (exDet w) (DetHadamard.orderExponent exZero.σ₀) ∧
      (∀ z, analyticOrderAt (exDet w) z = ({i | -exZero.lam i = z}.ncard : ℕ∞)) ∧
      Nonempty (WKBLead (exDet w)) :=
  ⟨exZero_σ₀_lt_two, abs_arg_exZero_le, differentiable_exDet w,
    DetHadamard.orderExponent_lt_two exZero_σ₀_lt_two, orderLE_exDet w, analyticOrderAt_exDet w,
    ⟨exWKBLead w hw⟩⟩

/-- **Theorem B and the dictionary on the example, without Sibuya**: `voros_of_wkb` applies to
`exDet w` (`|e^w| = 2`) and gives `ζ_D(0) = 0`, `κ₁ = 0` and `κ₀ ≡ w (mod 2πi)`, so
`Re κ₀ = log 2` as in prop:det-log2.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem voros_of_wkb_exDet (w : ℂ) (hw : ‖Complex.exp w‖ = 2) :
    exZeta 0 = 0 ∧ DetHadamard.kappa1 (exDet w) (exZeta 1) = 0 ∧
      ∃ n : ℤ, DetHadamard.kappa0 (exDet w) (deriv exZeta 0) = w - n * (2 * Real.pi * I) := by
  have h := voros_of_wkb exZero exZero_σ₀_lt_two three_pi_div_five_pos abs_arg_exZero_le
    exContinuation voroStrip_subset_exContinuation (differentiable_exDet w)
    (DetHadamard.orderExponent_lt_two exZero_σ₀_lt_two) (orderLE_exDet w)
    (analyticOrderAt_exDet w) (exWKBLead w hw).F_cont (exWKBLead w hw).wronskian_split
    (exWKBLead w hw).tendsto_F
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- `φ⁵ = 5φ + 3`. -/
theorem goldenRatio_pow_five : φ ^ 5 = 5 * φ + 3 := by
  have h := Real.goldenRatio_sq
  have : φ ^ 5 = (φ ^ 2) ^ 2 * φ := by ring
  rw [this, h]; nlinarith [h]

/-- **Sibuya's value fails for the example, and only it**: `exDet w` (with `|e^w| = 2`) satisfies
every hypothesis of `det_log2_golden_of_zeros_lead` (zero family with `σ₀ = 5/4 < 2` on the two
rays, continuation to `ℂ \ {5/4}`, `D` entire of order `< 2` with zeros `−λ_i`, leading-order
`(H_WKB)`) except Sibuya's `D(0) = (1 + ω) · 2e^{−iπ/10}`, which it violates: the theorem would
give `ζ_D′(0) = −log φ`, but `ζ_D′(0) = −(4/5) log 2` (`2^{4/5} ≠ φ`, as `φ⁵ = 5φ + 3 < 16`).
So Sibuya's value is the one input of the `(H_WKB)` route that a canonical product over a
two-ray family does not supply: it carries the Painlevé I information `ζ_D′(0) = −log φ`.

v3: beyond (cf. prop:det-log2, l. 5791; cor:det-golden, l. 5824) -/
theorem exDet_zero_ne_sibuya (w : ℂ) (hw : ‖Complex.exp w‖ = 2) :
    exDet w 0 ≠ (1 + ω) * (2 * Complex.exp (-(Real.pi * I / 10))) := by
  intro hsib
  have h := (det_log2_golden_of_zeros_lead exZero exZero_σ₀_lt_two three_pi_div_five_pos
    abs_arg_exZero_le exContinuation (fun s _ h54 ↦ h54) (differentiable_exDet w)
    (DetHadamard.orderExponent_lt_two exZero_σ₀_lt_two) (orderLE_exDet w)
    (analyticOrderAt_exDet w) hsib (exWKBLead w hw)).2.2.2.2.1
  rw [deriv_exZeta_zero] at h
  have hr : 4 / 5 * Real.log 2 = Real.log φ := by
    have : ((4 / 5 * Real.log 2 : ℝ) : ℂ) = ((Real.log φ : ℝ) : ℂ) := by
      push_cast; linear_combination -h
    exact_mod_cast this
  have h16 : (16 : ℝ) = φ ^ 5 := by
    have e1 : Real.log 16 = Real.log (φ ^ 5) := by
      rw [Real.log_pow, ← hr, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
    exact Real.log_injOn_pos (by norm_num) (by simp only [mem_Ioi]; positivity) e1
  rw [goldenRatio_pow_five] at h16
  linarith [Real.goldenRatio_lt_two]

end K3Atoms.VorosExample
