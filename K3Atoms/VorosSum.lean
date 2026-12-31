module

public import Mathlib
public import K3Atoms.DetHadamard
public import K3Atoms.VorosKernel

/-!
# The logarithm of the canonical product and its Mellin transform

The second step of the Mellin-transform dictionary between the large-`a` expansion of the
zeta-normalised determinant and the zeta function of its zeros (arXiv:2608.12191 (v3),
eq. `eq:det-zetanorm` and the sentence before eq. `eq:det-zeta0`). For a zero family
`Z : K3Atoms.ZetaReflection.ZeroData ι` with `σ₀ < 2` in a closed sector `|arg λ_i| ≤ π − δ`,
the sum of the Voros kernels `∑ g(a/λ_i)` is the logarithm of the genus-one canonical product
on `[0, ∞)` that vanishes at `0`, and its Mellin transform is `ζ(s) · π / (s sin πs)`.

## Main definitions

* `logCanonProd λ a = ∑' i, g(a/λ_i)`, `g(w) = Log (1 + w) − w` (`K3Atoms.VorosKernel.voroKernel`).
* `voroLog λ ζ'₀ ζ₁ a = −ζ'₀ + a ζ₁ + logCanonProd λ a`: the branch of `log Δ_ζ` on `[0, ∞)`
  with value `−ζ'₀` at `a = 0`.

## Main results

Under `σ₀ < 2` and the sector hypothesis, for real `a ≥ 0`:
* `summable_voroKernel`: the series converges absolutely;
* `exp_logCanonProd`, `exp_voroLog`: `exp (logCanonProd λ a) = canonProd λ a` and
  `exp (voroLog λ ζ'₀ ζ₁ a) = Δ_ζ(a)` (`K3Atoms.DetHadamard.canonProd`, `…zetaDet`);
* `continuousOn_logCanonProd`: continuity on `[0, ∞)`; `logCanonProd_zero`: the value `0` at `0`;
* `norm_logCanonProd_le`, `logCanonProd_isBigO_sq`: `|logCanonProd λ a| ≤ C a²`;
* `integral_logCanonProd_mul_cpow`: for real `s` with `max σ₀ 1 < s < 2`,
  `∫₀^∞ logCanonProd λ a · a^{−s−1} da = ζ(s) · π / (s sin πs)` (termwise from
  `K3Atoms.VorosKernel.integral_voroKernel_div_mul_cpow`, exchanged with the sum by the uniform
  bound `K3Atoms.VorosKernel.integral_norm_voroKernel_div_mul_rpow_le`);
* `integral_logCanonProd_twoRay`: the hypotheses hold for the infinite two-ray model
  `ZeroData.twoRay` (`δ = 3π/5`, `σ₀ = 5/4`).

## What is assumed

Nothing beyond the hypotheses: the zero family (`ZeroData`) with `σ₀ < 2`, and that the zeros
lie in a closed sector `|arg λ_i| ≤ π − δ`, `δ > 0`. The sector hypothesis is not implied by
`ZeroData.arg_lt` (which only bounds `arg λ` from above); in the paper the divisor lies on the
two rays `arg λ ∈ {0, −2π/5}`, so `δ = 3π/5` works. The continuation of the Mellin transform
through the expansion of `log Δ_ζ` is not in this file. A Tau Ceti module.

## References

* arXiv:2608.12191 (v3), eq. `eq:det-zetanorm`, the Mellin dictionary before eq. `eq:det-zeta0`
* A. Voros, *Spectral functions, special functions and the Selberg zeta function*,
  Comm. Math. Phys. **110** (1987)
-/

@[expose] public section

namespace K3Atoms.VorosSum

open Real Set MeasureTheory Filter Topology
open Complex (exp slitPlane arg)
open K3Atoms.VorosKernel K3Atoms.ZetaReflection

variable {ι : Type*}

/-- **The logarithm of the canonical product**: `logCanonProd λ a = ∑' i, Log (1 + a/λ_i) − a/λ_i`
for real `a`. On `[0, ∞)`, for a zero family in a closed sector, it is the logarithm of
`∏_ρ (1 + a/λ_ρ) e^{−a/λ_ρ}` that is continuous and vanishes at `0` (`exp_logCanonProd`).

v3: beyond (cf. eq:det-zetanorm, l. 5022) -/
noncomputable def logCanonProd (lam : ι → ℂ) (a : ℝ) : ℂ :=
  ∑' i, voroKernel (a / lam i)

/-- **The pinned logarithm of `Δ_ζ`**: `voroLog λ ζ'₀ ζ₁ a = −ζ'₀ + a ζ₁ + logCanonProd λ a`, the
branch of `log Δ_ζ` on `[0, ∞)` with value `−ζ'₀ = −ζ_D′(0)` at `a = 0` (`exp_voroLog`).

v3: beyond (cf. eq:det-zetanorm, l. 5022) -/
noncomputable def voroLog (lam : ι → ℂ) (ζ'₀ ζ₁ : ℂ) (a : ℝ) : ℂ :=
  -ζ'₀ + a * ζ₁ + logCanonProd lam a

/-- `logCanonProd λ 0 = 0`. -/
@[simp]
theorem logCanonProd_zero (lam : ι → ℂ) : logCanonProd lam 0 = 0 := by
  simp [logCanonProd]

/-- `voroLog λ ζ'₀ ζ₁ 0 = −ζ'₀`. -/
@[simp]
theorem voroLog_zero (lam : ι → ℂ) (ζ'₀ ζ₁ : ℂ) : voroLog lam ζ'₀ ζ₁ 0 = -ζ'₀ := by
  simp [voroLog]

/-- The index set of a zero family is countable (its terms `‖λ_i‖^{−σ}` are positive and
summable). -/
theorem countable_of_zeroData (Z : ZeroData ι) : Countable ι := by
  have hc := (Z.summable (Z.σ₀ + 1) (by linarith)).countable_support
  refine Set.countable_univ_iff.mp (hc.mono fun i _ ↦ ?_)
  exact (Real.rpow_pos_of_pos (norm_pos_iff.2 (Z.lam_ne_zero i)) _).ne'

variable (Z : ZeroData ι) {δ : ℝ}

/-- The termwise bound `‖g(a/λ_i)‖ ≤ sin(δ/2)⁻¹ a² ‖λ_i‖^{−2}` in the sector, `a ≥ 0`. -/
theorem norm_voroKernel_div_lam_le (hδ : 0 < δ) (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) (i : ι)
    {a : ℝ} (ha : 0 ≤ a) :
    ‖voroKernel (a / Z.lam i)‖ ≤ (Real.sin (δ / 2))⁻¹ * a ^ 2 * ‖Z.lam i‖ ^ (-2 : ℝ) := by
  refine (norm_voroKernel_div_le_sq hδ (Z.lam_ne_zero i) (hsec i) ha).trans_eq ?_
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  ring

/-- **Absolute convergence**: for `σ₀ < 2`, a closed sector and `a ≥ 0`, `∑ g(a/λ_i)` converges
absolutely. -/
theorem summable_voroKernel (hσ : Z.σ₀ < 2) (hδ : 0 < δ) (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ)
    {a : ℝ} (ha : 0 ≤ a) : Summable fun i ↦ voroKernel (a / Z.lam i) :=
  ((Z.summable 2 hσ).mul_left ((Real.sin (δ / 2))⁻¹ * a ^ 2)).of_norm_bounded
    fun i ↦ norm_voroKernel_div_lam_le Z hδ hsec i ha

/-- **`logCanonProd` is a logarithm of the canonical product**: for `a ≥ 0`,
`exp (logCanonProd λ a) = ∏_ρ (1 + a/λ_ρ) e^{−a/λ_ρ}`.

v3: beyond (cf. eq:det-zetanorm, l. 5022) -/
theorem exp_logCanonProd (hσ : Z.σ₀ < 2) (hδ : 0 < δ) (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ)
    {a : ℝ} (ha : 0 ≤ a) : exp (logCanonProd Z.lam a) = DetHadamard.canonProd Z.lam a := by
  have h := (summable_voroKernel Z hσ hδ hsec ha).hasSum.cexp
  rw [logCanonProd, ← h.tprod_eq, DetHadamard.canonProd]
  refine tprod_congr fun i ↦ ?_
  have hl := mem_slitPlane_of_abs_arg_le hδ (Z.lam_ne_zero i) (hsec i)
  rw [Function.comp_apply,
    exp_voroKernel (Complex.slitPlane_ne_zero (one_add_ofReal_div_mem_slitPlane hl ha)),
    div_eq_inv_mul, neg_mul]

/-- **`voroLog` is a logarithm of `Δ_ζ`**: for `a ≥ 0`,
`exp (voroLog λ ζ'₀ ζ₁ a) = e^{−ζ'₀ + a ζ₁} ∏_ρ (1 + a/λ_ρ) e^{−a/λ_ρ} = Δ_ζ(a)`.

v3: eq:det-zetanorm, l. 5022 -/
theorem exp_voroLog (hσ : Z.σ₀ < 2) (hδ : 0 < δ) (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ)
    (ζ'₀ ζ₁ : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    exp (voroLog Z.lam ζ'₀ ζ₁ a) = DetHadamard.zetaDet Z.lam ζ'₀ ζ₁ a := by
  rw [voroLog, Complex.exp_add, exp_logCanonProd Z hσ hδ hsec ha, DetHadamard.zetaDet]

/-- **Continuity on `[0, ∞)`**: locally uniform convergence (Weierstrass M-test on `[0, A]`). -/
theorem continuousOn_logCanonProd (hσ : Z.σ₀ < 2) (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) : ContinuousOn (logCanonProd Z.lam) (Ici 0) := by
  intro x hx
  have hx : (0 : ℝ) ≤ x := hx
  have hA : ContinuousOn (fun a : ℝ ↦ ∑' i, voroKernel (a / Z.lam i)) (Icc 0 (x + 1)) := by
    refine continuousOn_tsum
      (u := fun i ↦ (Real.sin (δ / 2))⁻¹ * (x + 1) ^ 2 * ‖Z.lam i‖ ^ (-2 : ℝ))
      (fun i a ha ↦ ?_) ((Z.summable 2 hσ).mul_left _) (fun i a ha ↦ ?_)
    · exact (hasDerivAt_voroKernel_div (mem_slitPlane_of_abs_arg_le hδ (Z.lam_ne_zero i)
        (hsec i)) ha.1).continuousAt.continuousWithinAt
    · refine (norm_voroKernel_div_lam_le Z hδ hsec i ha.1).trans ?_
      have : 0 ≤ (Real.sin (δ / 2))⁻¹ :=
        (inv_pos.2 (TauCeti.sin_half_pos_of_abs_arg_le hδ (hsec i))).le
      have h2 : a ^ 2 ≤ (x + 1) ^ 2 := pow_le_pow_left₀ ha.1 ha.2 2
      gcongr
  refine (hA x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds (lt_add_one x))

/-- **Quadratic bound**: `‖logCanonProd λ a‖ ≤ sin(δ/2)⁻¹ (∑ ‖λ_i‖^{−2}) a²` for `a ≥ 0`. -/
theorem norm_logCanonProd_le (hσ : Z.σ₀ < 2) (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) {a : ℝ} (ha : 0 ≤ a) :
    ‖logCanonProd Z.lam a‖ ≤ (Real.sin (δ / 2))⁻¹ * (∑' i, ‖Z.lam i‖ ^ (-2 : ℝ)) * a ^ 2 := by
  have h := ((Z.summable 2 hσ).mul_left ((Real.sin (δ / 2))⁻¹ * a ^ 2)).hasSum
  refine (tsum_of_norm_bounded h fun i ↦ norm_voroKernel_div_lam_le Z hδ hsec i ha).trans_eq ?_
  rw [tsum_mul_left]
  ring

/-- `logCanonProd λ a = O(a²)` as `a → 0⁺`. -/
theorem logCanonProd_isBigO_sq (hσ : Z.σ₀ < 2) (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) :
    logCanonProd Z.lam =O[𝓝[>] 0] fun a : ℝ ↦ a ^ (2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound
    ((Real.sin (δ / 2))⁻¹ * (∑' i, ‖Z.lam i‖ ^ (-2 : ℝ))) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha : (0 : ℝ) < a := ha
  rw [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (by positivity)]
  exact norm_logCanonProd_le Z hσ hδ hsec ha.le

/-- **The Mellin transform of `logCanonProd`**: for real `s` with `σ₀ < s`, `1 < s < 2`, and a zero
family in a closed sector,
`∫₀^∞ logCanonProd λ a · a^{−s−1} da = ζ(s) · π / (s sin πs)`, `ζ(s) = ∑ λ_i^{−s}`.

The integral and the sum are exchanged by `MeasureTheory.integral_tsum`: the `L¹` norms of the
terms are at most `C(δ, s) ‖λ_i‖^{−s}`, summable for `s > σ₀`. This is the identity, on the
real segment `(max σ₀ 1, 2)`, behind the Mellin dictionary of the paper.

v3: beyond (cf. l. 4988–4994; eq:det-zetanorm, l. 5022) -/
theorem integral_logCanonProd_mul_cpow (hδ : 0 < δ) (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ)
    {s : ℝ} (hsσ : Z.σ₀ < s) (hs1 : 1 < s) (hs2 : s < 2) :
    ∫ a in Ioi (0 : ℝ), logCanonProd Z.lam a * (a : ℂ) ^ (-(s : ℂ) - 1) =
      Z.zeta s * ((π / (s * Real.sin (π * s)) : ℝ) : ℂ) := by
  have : Countable ι := countable_of_zeroData Z
  have hslit : ∀ i, Z.lam i ∈ slitPlane :=
    fun i ↦ mem_slitPlane_of_abs_arg_le hδ (Z.lam_ne_zero i) (hsec i)
  set f : ι → ℝ → ℂ := fun i a ↦ voroKernel (a / Z.lam i) * (a : ℂ) ^ (-(s : ℂ) - 1) with hf
  have hint : ∀ i, IntegrableOn (f i) (Ioi 0) :=
    fun i ↦ integrableOn_voroKernel_div_mul_cpow hs1 hs2 (hslit i)
  have hnorm : ∀ i, ∫ a in Ioi (0 : ℝ), ‖f i a‖ =
      ∫ a in Ioi (0 : ℝ), ‖voroKernel (a / Z.lam i)‖ * a ^ (-s - 1) :=
    fun i ↦ setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ norm_voroKernel_div_mul_cpow s ha
  set B : ℝ := (Real.sin (δ / 2))⁻¹ * (π / Real.sin (π * (2 - s))) with hB
  have hsin2 : 0 < Real.sin (π * (2 - s)) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hnn : ∀ i, 0 ≤ B * ‖Z.lam i‖ ^ (-s) := fun i ↦ by
    have := TauCeti.sin_half_pos_of_abs_arg_le hδ (hsec i)
    have : 0 ≤ B := by rw [hB]; positivity
    positivity
  have hfin : ∑' i, ∫⁻ a in Ioi (0 : ℝ), ‖f i a‖ₑ ≠ ⊤ := by
    have hsum := (Z.summable s hsσ).mul_left B
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' i, B * ‖Z.lam i‖ ^ (-s))) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    refine tsum_le_tsum fun i ↦ ?_
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint i), hnorm i]
    exact ENNReal.ofReal_le_ofReal (integral_norm_voroKernel_div_mul_rpow_le hδ (hsec i) hs1 hs2)
  have hrw : ∫ a in Ioi (0 : ℝ), logCanonProd Z.lam a * (a : ℂ) ^ (-(s : ℂ) - 1) =
      ∫ a in Ioi (0 : ℝ), ∑' i, f i a := by
    congr 1; funext a; exact tsum_mul_right.symm
  rw [hrw, integral_tsum (fun i ↦ (hint i).aestronglyMeasurable) hfin]
  rw [tsum_congr fun i ↦ integral_voroKernel_div_mul_cpow hs1 hs2 (hslit i), tsum_mul_right]
  rfl

/-! ### Non-vacuity: the two-ray model -/

/-- The two-ray model `ZeroData.twoRay` lies in the closed sector `|arg λ| ≤ π − 3π/5`. -/
theorem abs_arg_twoRay_le (i : Bool × ℕ) : |arg (ZeroData.twoRay.lam i)| ≤ π - 3 * π / 5 := by
  obtain ⟨b, n⟩ := i
  have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h0 : arg ((n : ℂ) + 1) = 0 := by
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.arg_ofReal_of_nonneg (by positivity)]
  have hpi := Real.pi_pos
  cases b
  · show |arg ((n : ℂ) + 1)| ≤ _
    rw [h0, abs_zero]; linarith
  · show |arg (lamRefl ((n : ℂ) + 1))| ≤ _
    rw [arg_lamRefl hne (by rw [h0]; positivity), h0, neg_zero, zero_sub, abs_neg,
      abs_of_pos (by positivity)]
    linarith

/-- **Non-vacuity**: the hypotheses of `integral_logCanonProd_mul_cpow` hold for the infinite
two-ray model (`σ₀ = 5/4`, `δ = 3π/5`), so for `5/4 < s < 2`
`∫₀^∞ logCanonProd λ a · a^{−s−1} da = ζ(s) π / (s sin πs)` there. -/
theorem integral_logCanonProd_twoRay {s : ℝ} (hs : 5 / 4 < s) (hs2 : s < 2) :
    ∫ a in Ioi (0 : ℝ), logCanonProd ZeroData.twoRay.lam a * (a : ℂ) ^ (-(s : ℂ) - 1) =
      ZeroData.twoRay.zeta s * ((π / (s * Real.sin (π * s)) : ℝ) : ℂ) :=
  integral_logCanonProd_mul_cpow ZeroData.twoRay (by positivity) abs_arg_twoRay_le hs
    (by linarith) hs2

end K3Atoms.VorosSum
