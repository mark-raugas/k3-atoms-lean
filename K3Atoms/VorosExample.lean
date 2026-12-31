module

public import Mathlib
public import K3Atoms.VorosDictionary

/-!
# An infinite zero family on the two rays: `λ = (n + 1/2)^{4/5}`

For the Voros–Mellin dictionary of arXiv:2608.12191 (v3) (the sentence before
eq. `eq:det-zeta0`): a genuine infinite zero family, with the paper's two-ray geometry and
convergence exponent `5/4`, for which the hypotheses of the dictionary and of the
`(H_WKB)`-route theorems can be checked. The family is `λ = μ_n` (on `arg λ = 0`) and
`λ = ω⁻¹ μ_n` (on `arg λ = −2π/5`) with `μ_n = (n + 1/2)^{4/5}`, the shape of the divisor of
lem:det-reflection (a family and its reflection `J(λ) = ω⁻¹ λ̄`). Its zeta function is
`ζ_D(s) = (1 + ω^s)(2^{4s/5} − 1) ζ(4s/5)`, entire except for a simple pole at `5/4`, with
`ζ_D(0) = 0` and `ζ_D′(0) = −(4/5) log 2`.

This file has the zeta function and its continuation, and, for any zero family in a closed
sector, the complex Mellin transform of `logCanonProd` on its strip of convergence (the input of
Mellin inversion). The line shift that gives the large-`a` expansion of `logCanonProd` for the
example is in `K3Atoms.VorosExampleShift`, and the consequences for the `(H_WKB)` route in
`K3Atoms.VorosExampleWKB`.

## Main definitions

* `exMu n = (n + 1/2)^{4/5}`; `exZero : ZeroData (Bool × ℕ)`, the symmetrised family
  (`σ₀ = 5/4`).
* `exZeta s = (1 + ω^s)(2^{4s/5} − 1) ζ(4s/5)`; `exContinuation : ZetaContinuation exZero exZeta`
  with domain `ℂ \ {5/4}`.
* `mellinStrip σ₀ = {−2 < Re z < −max σ₀ 1}`.

## Main results

* `hasSum_half_cpow_neg`: `∑_{n ≥ 0} (n + 1/2)^{−w} = (2^w − 1) ζ(w)` for `Re w > 1`.
* `exZero_zeta`: `ζ_D = exZeta` on `Re s > 5/4`; `exZeta_zero`: `ζ_D(0) = 0`;
  `hasDerivAt_exZeta_zero`: `ζ_D′(0) = −(4/5) log 2`; `abs_arg_exZero_le`: the sector
  `δ = 3π/5`.
* For a zero family with `σ₀ < 2` in a closed sector: `norm_logCanonProd_le_rpow`
  (`|logCanonProd λ a| ≤ C a^σ`, `1 ≤ σ ≤ 2`, `σ > σ₀`), `mellinConvergent_logCanonProd`,
  `differentiableAt_mellin_logCanonProd` and `mellin_logCanonProd`:
  `𝓜[logCanonProd](z) = ζ(−z) π / (z sin πz)` for complex `z` in `mellinStrip σ₀` (the identity
  theorem from the real case `K3Atoms.VorosSum.integral_logCanonProd_mul_cpow`);
  `mellin_logCanonProd_exZero` for the example.

## What is assumed

Nothing: every statement is unconditional (the example) or has only the standing hypotheses of
the Voros files (zero family, `σ₀ < 2`, closed sector).

## References

* arXiv:2608.12191 (v3), lem:det-reflection, eq:det-zeta-refl, the Mellin dictionary before
  eq:det-zeta0
* A. Voros, *Spectral functions, special functions and the Selberg zeta function*,
  Comm. Math. Phys. **110** (1987)
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology Asymptotics ComplexConjugate
open Complex (arg slitPlane I ofReal_cpow cpow_mul ofReal_log ofReal_mul ofReal_im norm_real
  arg_ofReal_of_nonneg cpow_conj conj_conj conj_ofReal ofReal_mul_cpow inv_cpow cpow_neg ofReal_inv
  cpow_zero)
open K3Atoms.SpecialValues K3Atoms.VorosKernel K3Atoms.VorosSum K3Atoms.VorosDictionary
  K3Atoms.ZetaReflection

namespace K3Atoms.VorosExample

/-! ### The Mellin transform of `logCanonProd` off the real axis -/

section Generic

variable {ι : Type*} (Z : ZeroData ι) {δ : ℝ}

/-- `a²/(L(L + a)) ≤ a^σ L^{−σ}` for `a ≥ 0`, `L > 0`, `1 ≤ σ ≤ 2` (with `x = a/L`:
`x²/(1 + x) ≤ min(x, x²) ≤ x^σ`). -/
theorem sq_div_mul_add_le_rpow {a L σ : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (h1 : 1 ≤ σ) (h2 : σ ≤ 2) :
    a ^ 2 / (L * (L + a)) ≤ a ^ σ * L ^ (-σ) := by
  set x := a / L with hx
  have hx0 : 0 ≤ x := div_nonneg ha hL.le
  have hax : a = x * L := by rw [hx]; field_simp
  have hlhs : a ^ 2 / (L * (L + a)) = x ^ 2 / (1 + x) := by
    rw [hax]; field_simp
  have hrhs : a ^ σ * L ^ (-σ) = x ^ σ := by
    rw [hax, Real.mul_rpow hx0 hL.le, Real.rpow_neg hL.le, mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hL σ).ne', mul_one]
  rw [hlhs, hrhs]
  rcases le_total x 1 with hx1 | hx1
  · calc x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (by positivity) (by linarith)
      _ = x ^ (2 : ℝ) := (Real.rpow_natCast x 2).symm
      _ ≤ x ^ σ := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 (by linarith) h2
  · calc x ^ 2 / (1 + x) ≤ x := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
      _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ σ := Real.rpow_le_rpow_of_exponent_le hx1 h1

/-- **Growth at infinity**: `‖logCanonProd λ a‖ ≤ sin(δ/2)⁻¹ (∑ ‖λ_i‖^{−σ}) a^σ` for `a ≥ 0`,
`1 ≤ σ ≤ 2`, `σ > σ₀`. -/
theorem norm_logCanonProd_le_rpow (hδ : 0 < δ) (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ)
    {σ : ℝ} (hσ₀ : Z.σ₀ < σ) (h1 : 1 ≤ σ) (h2 : σ ≤ 2) {a : ℝ} (ha : 0 ≤ a) :
    ‖logCanonProd Z.lam a‖ ≤ (Real.sin (δ / 2))⁻¹ * (∑' i, ‖Z.lam i‖ ^ (-σ)) * a ^ σ := by
  have h := ((Z.summable σ hσ₀).mul_left ((Real.sin (δ / 2))⁻¹ * a ^ σ)).hasSum
  refine (tsum_of_norm_bounded h fun i ↦ ?_).trans_eq ?_
  · have hL : 0 < ‖Z.lam i‖ := norm_pos_iff.2 (Z.lam_ne_zero i)
    have hs : 0 ≤ (Real.sin (δ / 2))⁻¹ :=
      (inv_pos.2 (TauCeti.sin_half_pos_of_abs_arg_le hδ (hsec i))).le
    refine (norm_voroKernel_div_le hδ (Z.lam_ne_zero i) (hsec i) ha).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sq_div_mul_add_le_rpow ha hL h1 h2) hs
  · rw [tsum_mul_left]; ring

/-- `logCanonProd λ a = O(a^σ)` as `a → ∞`, for `1 ≤ σ ≤ 2`, `σ > σ₀`. -/
theorem logCanonProd_isBigO_rpow (hδ : 0 < δ) (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ)
    {σ : ℝ} (hσ₀ : Z.σ₀ < σ) (h1 : 1 ≤ σ) (h2 : σ ≤ 2) :
    logCanonProd Z.lam =O[atTop] fun a : ℝ ↦ a ^ σ := by
  refine IsBigO.of_bound ((Real.sin (δ / 2))⁻¹ * (∑' i, ‖Z.lam i‖ ^ (-σ))) ?_
  filter_upwards [eventually_ge_atTop 0] with a ha
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ha σ)]
  exact norm_logCanonProd_le_rpow Z hδ hsec hσ₀ h1 h2 ha

/-- `logCanonProd λ` is locally integrable on `(0, ∞)`. -/
theorem locallyIntegrableOn_logCanonProd (hσ : Z.σ₀ < 2) (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) : LocallyIntegrableOn (logCanonProd Z.lam) (Ioi 0) :=
  ((continuousOn_logCanonProd Z hσ hδ hsec).mono Ioi_subset_Ici_self).locallyIntegrableOn
    measurableSet_Ioi

/-- `logCanonProd λ a = O(a²)` at `0⁺`, in the form used by Mathlib's Mellin lemmas. -/
theorem logCanonProd_isBigO_nhdsGT (hσ : Z.σ₀ < 2) (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) :
    logCanonProd Z.lam =O[𝓝[>] 0] fun a : ℝ ↦ a ^ (-(-2 : ℝ)) := by
  simpa using logCanonProd_isBigO_sq Z hσ hδ hsec

/-- The open strip `−2 < Re z < −max σ₀ 1` where the Mellin integral of `logCanonProd`
converges. -/
def mellinStrip (σ₀ : ℝ) : Set ℂ := {z : ℂ | -2 < z.re} ∩ {z : ℂ | z.re < -max σ₀ 1}

theorem mem_mellinStrip {σ₀ : ℝ} {z : ℂ} :
    z ∈ mellinStrip σ₀ ↔ -2 < z.re ∧ z.re < -max σ₀ 1 := Iff.rfl

theorem isOpen_mellinStrip (σ₀ : ℝ) : IsOpen (mellinStrip σ₀) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem convex_mellinStrip (σ₀ : ℝ) : Convex ℝ (mellinStrip σ₀) :=
  (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)

/-- A growth exponent `σ ∈ (max σ₀ 1, −Re z)`, `σ ≤ 2`, for `z` in the Mellin strip. -/
theorem exists_exponent {σ₀ : ℝ} {z : ℂ} (hz : z ∈ mellinStrip σ₀) :
    ∃ σ : ℝ, σ₀ < σ ∧ 1 ≤ σ ∧ σ ≤ 2 ∧ z.re < -σ := by
  obtain ⟨h2, hm⟩ := mem_mellinStrip.1 hz
  refine ⟨(max σ₀ 1 - z.re) / 2, ?_, ?_, ?_, ?_⟩ <;>
    linarith [le_max_left σ₀ 1, le_max_right σ₀ 1]

/-- **Convergence of the Mellin transform** of `logCanonProd` on the strip
`−2 < Re z < −max σ₀ 1`. -/
theorem mellinConvergent_logCanonProd (hσ : Z.σ₀ < 2) (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) {z : ℂ} (hz : z ∈ mellinStrip Z.σ₀) :
    MellinConvergent (logCanonProd Z.lam) z := by
  obtain ⟨σ, hσ₀, h1, h2, hzσ⟩ := exists_exponent hz
  exact mellinConvergent_of_isBigO_rpow (a := -σ) (locallyIntegrableOn_logCanonProd Z hσ hδ hsec)
    (by simpa using logCanonProd_isBigO_rpow Z hδ hsec hσ₀ h1 h2) hzσ
    (logCanonProd_isBigO_nhdsGT Z hσ hδ hsec) hz.1

/-- **Holomorphy of the Mellin transform** of `logCanonProd` on the same strip. -/
theorem differentiableAt_mellin_logCanonProd (hσ : Z.σ₀ < 2) (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) {z : ℂ} (hz : z ∈ mellinStrip Z.σ₀) :
    DifferentiableAt ℂ (mellin (logCanonProd Z.lam)) z := by
  obtain ⟨σ, hσ₀, h1, h2, hzσ⟩ := exists_exponent hz
  exact mellin_differentiableAt_of_isBigO_rpow (a := -σ)
    (locallyIntegrableOn_logCanonProd Z hσ hδ hsec)
    (by simpa using logCanonProd_isBigO_rpow Z hδ hsec hσ₀ h1 h2) hzσ
    (logCanonProd_isBigO_nhdsGT Z hσ hδ hsec) hz.1

/-- `sin(πz) ≠ 0` for `−2 < Re z < −1`. -/
theorem sin_pi_mul_ne_zero_of_re {z : ℂ} (h1 : -2 < z.re) (h2 : z.re < -1) :
    Complex.sin (π * z) ≠ 0 := by
  rw [Ne, Complex.sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  have hz : z = k := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
    exact mul_left_cancel₀ hπ (by rw [hk]; ring)
  rw [hz, Complex.intCast_re] at h1 h2
  have : (-2 : ℤ) < k := by exact_mod_cast h1
  have : k < (-1 : ℤ) := by exact_mod_cast h2
  omega

/-- **The complex Mellin transform of `logCanonProd`**: on the strip `−2 < Re z < −max σ₀ 1`,
`𝓜[logCanonProd](z) = ζ(−z) · π / (z sin πz)` (in Mathlib's convention
`𝓜 f (z) = ∫₀^∞ t^{z−1} f(t) dt`; at `z = −s` this is `ζ(s) π / (s sin πs)`). -/
theorem mellin_logCanonProd (hσ : Z.σ₀ < 2) (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) {z : ℂ} (hz : z ∈ mellinStrip Z.σ₀) :
    mellin (logCanonProd Z.lam) z = Z.zeta (-z) * (π / (z * Complex.sin (π * z))) := by
  set S := mellinStrip Z.σ₀
  set m := max Z.σ₀ 1 with hm
  have hm2 : m < 2 := max_lt hσ (by norm_num)
  have hm1 : 1 ≤ m := le_max_right _ _
  have hG : AnalyticOnNhd ℂ (mellin (logCanonProd Z.lam)) S :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦
      (differentiableAt_mellin_logCanonProd Z hσ hδ hsec hw).differentiableWithinAt)
      (isOpen_mellinStrip _)
  have hH : AnalyticOnNhd ℂ (fun w ↦ Z.zeta (-w) * (π / (w * Complex.sin (π * w)))) S := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) (isOpen_mellinStrip _)
    obtain ⟨hw1, hw2⟩ := mem_mellinStrip.1 hw
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw2; linarith
    have hsin := sin_pi_mul_ne_zero_of_re hw1 (by linarith)
    have hζ : DifferentiableAt ℂ Z.zeta (-w) := by
      refine (Z.differentiableOn_zeta _ ?_).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_) <;>
        · show Z.σ₀ < (-w).re
          rw [Complex.neg_re]; linarith [le_max_left Z.σ₀ 1]
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ w * Complex.sin (π * w)) w :=
      differentiableAt_id.mul (Complex.differentiable_sin.differentiableAt.comp w
        ((differentiableAt_const _).mul differentiableAt_id))
    exact ((hζ.comp w differentiableAt_id.neg).mul
      ((differentiableAt_const _).div hd (mul_ne_zero hw0 hsin))).differentiableWithinAt
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, -2 < t₀ ∧ t₀ < -m := ⟨-(m + 2) / 2, by linarith, by linarith⟩
  have hmem : (t₀ : ℂ) ∈ S := by simpa [S, mellinStrip] using ht₀
  refine hG.eqOn_of_preconnected_of_frequently_eq hH (convex_mellinStrip _).isPreconnected
    hmem ?_ hz
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] t₀, mellin (logCanonProd Z.lam) (t : ℂ) =
      Z.zeta (-(t : ℂ)) * (π / ((t : ℂ) * Complex.sin (π * t))) := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht₀.1 ht₀.2)] with t ht
    have hsσ : Z.σ₀ < -t := by linarith [ht.2, le_max_left Z.σ₀ 1]
    have h := integral_logCanonProd_mul_cpow Z hδ hsec hsσ (by linarith [ht.2]) (by linarith [ht.1])
    rw [mellin]
    have hcongr : ∫ a in Ioi (0 : ℝ), (a : ℂ) ^ ((t : ℂ) - 1) • logCanonProd Z.lam a =
        ∫ a in Ioi (0 : ℝ), logCanonProd Z.lam a * (a : ℂ) ^ (-((-t : ℝ) : ℂ) - 1) := by
      congr 1; funext a; rw [smul_eq_mul, mul_comm]; push_cast; ring_nf
    rw [hcongr, h]
    push_cast
    rw [show (π : ℂ) * -(t : ℂ) = -(π * t) by ring, Complex.sin_neg]
    ring
  have hT : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto t₀).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht ↦ by
        simpa [Complex.ofReal_inj] using ht⟩
  exact hT.frequently hev.frequently

end Generic

/-! ### The example: the family, its zeta function and the continuation -/

/-- The resonance moduli `μ_n = (n + 1/2)^{4/5}`. -/
noncomputable def exMu (n : ℕ) : ℂ := (((n : ℝ) + 1 / 2) ^ (4 / 5 : ℝ) : ℝ)

theorem exMu_pos (n : ℕ) : 0 < ((n : ℝ) + 1 / 2) ^ (4 / 5 : ℝ) := by positivity

theorem exMu_ne_zero (n : ℕ) : exMu n ≠ 0 := by
  rw [exMu, Complex.ofReal_ne_zero]; exact (exMu_pos n).ne'

theorem arg_exMu (n : ℕ) : arg (exMu n) = 0 :=
  arg_ofReal_of_nonneg (exMu_pos n).le

theorem norm_exMu (n : ℕ) : ‖exMu n‖ = ((n : ℝ) + 1 / 2) ^ (4 / 5 : ℝ) := by
  rw [exMu, norm_real, Real.norm_of_nonneg (exMu_pos n).le]

/-- `μ_n^{−s} = (n + 1/2)^{−4s/5}`. -/
theorem exMu_cpow_neg (n : ℕ) (s : ℂ) :
    exMu n ^ (-s) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) ^ (-(4 * s / 5)) := by
  have hx : (0 : ℝ) ≤ (n : ℝ) + 1 / 2 := by positivity
  rw [exMu, ofReal_cpow hx, ← cpow_mul]
  · congr 1; push_cast; ring
  · rw [← ofReal_log hx, ← ofReal_mul, ofReal_im]; linarith [Real.pi_pos]
  · rw [← ofReal_log hx, ← ofReal_mul, ofReal_im]; exact Real.pi_pos.le

/-- `∑ |μ_n|^{−σ} < ∞` for `σ > 5/4`: the convergence exponent of the example is `5/4`. -/
theorem summable_exMu (σ : ℝ) (hσ : 5 / 4 < σ) : Summable fun n ↦ ‖exMu n‖ ^ (-σ) := by
  have h := (Real.summable_one_div_nat_add_rpow (1 / 2) (4 / 5 * σ)).mpr (by linarith)
  refine h.congr fun n ↦ ?_
  have hx : (0 : ℝ) ≤ (n : ℝ) + 1 / 2 := by positivity
  rw [norm_exMu, abs_of_nonneg hx, ← Real.rpow_mul hx, mul_neg, Real.rpow_neg hx, one_div]

/-- **The example zero family**: `λ = μ_n` on the ray `arg λ = 0` and `λ = ω⁻¹ μ_n` on the ray
`arg λ = −2π/5`, `μ_n = (n + 1/2)^{4/5}`, `σ₀ = 5/4` (the convergence exponent). -/
noncomputable def exZero : ZeroData (Bool × ℕ) :=
  ZeroData.symmetrize exMu (5 / 4) exMu_ne_zero
    (fun n ↦ by rw [arg_exMu]; positivity) summable_exMu

theorem exZero_lam_false (n : ℕ) : exZero.lam (false, n) = exMu n := rfl
theorem exZero_lam_true (n : ℕ) : exZero.lam (true, n) = lamRefl (exMu n) := rfl
theorem exZero_σ₀ : exZero.σ₀ = 5 / 4 := rfl

/-- On the reflected ray: `(ω⁻¹ μ_n)^{−s} = ω^s μ_n^{−s}` (`ω^s = e^{2πis/5}`). -/
theorem lamRefl_exMu_cpow_neg (n : ℕ) (s : ℂ) :
    lamRefl (exMu n) ^ (-s) = omegaPow s * exMu n ^ (-s) := by
  rw [lamRefl_cpow_neg (exMu_ne_zero n) (by rw [arg_exMu]; positivity)]
  congr 1
  have hx : (0 : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ (4 / 5 : ℝ) := (exMu_pos n).le
  have harg : arg (((((n : ℝ) + 1 / 2) ^ (4 / 5 : ℝ) : ℝ)) : ℂ) ≠ π := by
    rw [arg_ofReal_of_nonneg hx]; exact Real.pi_pos.ne
  rw [exMu, ← map_neg, cpow_conj _ _ harg, conj_conj, conj_ofReal]

/-- `(k + 1/2)^{−w} = 2^w (2k + 1)^{−w}`. -/
theorem half_cpow_neg (w : ℂ) (k : ℕ) :
    (((k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ (-w) = 2 ^ w * (1 / (((2 * k : ℕ) : ℂ) + 1) ^ w) := by
  have h1 : (((k : ℝ) + 1 / 2 : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) * ((2 * k + 1 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, ofReal_mul_cpow (by positivity), ofReal_inv, inv_cpow _ _ (by simp [Real.pi_pos.ne]),
    cpow_neg, cpow_neg]
  push_cast; field_simp

/-- **The odd-integer Dirichlet series**: `∑_{n ≥ 0} (n + 1/2)^{−w} = (2^w − 1) ζ(w)` for
`Re w > 1` (split `ζ(w) = ∑ (k + 1)^{−w}` into odd and even terms). -/
theorem hasSum_half_cpow_neg {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun n : ℕ ↦ (((n : ℝ) + 1 / 2 : ℝ) : ℂ) ^ (-w)) ((2 ^ w - 1) * riemannZeta w) := by
  set f : ℕ → ℂ := fun k ↦ 1 / ((k : ℂ) + 1) ^ w with hf
  have hfs : Summable f := by
    have := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hw)
    simpa [hf, Nat.cast_add, Nat.cast_one] using this
  have he : Summable fun k ↦ f (2 * k) :=
    hfs.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun k ↦ f (2 * k + 1) :=
    hfs.comp_injective fun a b h ↦ by simpa using h
  have hodd : ∀ k : ℕ, f (2 * k + 1) = 2 ^ (-w) * f k := by
    intro k
    simp only [hf]
    have : (((2 * k + 1 : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) * ((k : ℂ) + 1) := by push_cast; ring
    rw [this, ofReal_mul_cpow (by norm_num), cpow_neg]
    push_cast; field_simp
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hw
  have hsplit := tsum_even_add_odd he ho
  rw [tsum_congr hodd, tsum_mul_left, ← hz] at hsplit

  have h2 : (2 : ℂ) ^ w ≠ 0 := by simp
  have key : ∑' k, f (2 * k) = (1 - 2 ^ (-w)) * riemannZeta w := by
    linear_combination hsplit
  have hsum : HasSum (fun n : ℕ ↦ 2 ^ w * f (2 * n)) (2 ^ w * ((1 - 2 ^ (-w)) * riemannZeta w)) :=
    key ▸ (he.hasSum.mul_left _)
  convert hsum using 1
  · funext n; rw [half_cpow_neg]
  · rw [cpow_neg]; field_simp

/-- **The zeta function of the example**: `ζ_D(s) = (1 + ω^s)(2^{4s/5} − 1) ζ(4s/5)`. -/
noncomputable def exZeta (s : ℂ) : ℂ :=
  (1 + omegaPow s) * ((2 : ℂ) ^ (4 * s / 5) - 1) * riemannZeta (4 * s / 5)

/-- `∑ μ_n^{−s} = (2^{4s/5} − 1) ζ(4s/5)` for `Re s > 5/4`. -/
theorem hasSum_exMu_cpow_neg {s : ℂ} (hs : 5 / 4 < s.re) :
    HasSum (fun n ↦ exMu n ^ (-s)) (((2 : ℂ) ^ (4 * s / 5) - 1) * riemannZeta (4 * s / 5)) := by
  have hw : 1 < (4 * s / 5).re := by
    have : (4 * s / 5).re = 4 / 5 * s.re := by simp; ring
    rw [this]; linarith
  simpa only [exMu_cpow_neg] using hasSum_half_cpow_neg hw

/-- **The zeta function of the example in closed form**: for `Re s > 5/4`,
`ζ_D(s) = ∑ λ^{−s} = (1 + ω^s)(2^{4s/5} − 1) ζ(4s/5)`.

v3: beyond (cf. eq:det-zeta-refl, l. 5687) -/
theorem exZero_zeta {s : ℂ} (hs : 5 / 4 < s.re) : exZero.zeta s = exZeta s := by
  have hsum : Summable fun i ↦ exZero.lam i ^ (-s) :=
    (exZero.summable_norm_cpow (by rw [exZero_σ₀]; exact hs)).of_norm
  have h := hasSum_exMu_cpow_neg hs
  rw [ZeroData.zeta, hsum.tsum_prod, tsum_bool]
  simp only [exZero_lam_false, exZero_lam_true, lamRefl_exMu_cpow_neg, tsum_mul_left, h.tsum_eq,
    exZeta]
  ring

/-- `exZeta` is holomorphic on `ℂ \ {5/4}` (the pole of `ζ(4s/5)`). -/
theorem differentiableAt_exZeta {s : ℂ} (hs : s ≠ 5 / 4) : DifferentiableAt ℂ exZeta s := by
  have h1 : (4 * s / 5) ≠ 1 := fun h ↦ hs (by linear_combination 5 / 4 * h)
  have hω : DifferentiableAt ℂ omegaPow s := (hasDerivAt_omegaPow s).differentiableAt
  have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ (2 : ℂ) ^ (4 * s / 5)) s :=
    (differentiableAt_id.const_mul 4 |>.div_const 5).const_cpow (Or.inl two_ne_zero)
  have hζ : DifferentiableAt ℂ (fun s : ℂ ↦ riemannZeta (4 * s / 5)) s :=
    (differentiableAt_riemannZeta h1).comp s (differentiableAt_id.const_mul 4 |>.div_const 5)
  exact ((differentiableAt_const _).add hω).mul (h2.sub (differentiableAt_const _)) |>.mul hζ

/-- **`ζ_D(0) = 0`** for the example: the factor `2^{4s/5} − 1` vanishes at `0`.

v3: beyond (cf. eq:det-zeta0, l. 4994) -/
theorem exZeta_zero : exZeta 0 = 0 := by simp [exZeta]

/-- **`ζ_D′(0) = −(4/5) log 2`** for the example (`= 2 · (4/5) log 2 · ζ(0)`, `ζ(0) = −1/2`). -/
theorem hasDerivAt_exZeta_zero : HasDerivAt exZeta (-(4 / 5 * Real.log 2 : ℂ)) 0 := by
  have hlin : HasDerivAt (fun s : ℂ ↦ 4 * s / 5) (4 / 5) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul 4).div_const 5
  have hω := hasDerivAt_omegaPow 0
  have h2 : HasDerivAt (fun s : ℂ ↦ (2 : ℂ) ^ (4 * s / 5)) (Complex.log 2 * (4 / 5)) 0 := by
    simpa using hlin.const_cpow (c := 2) (Or.inl two_ne_zero)
  have hζ : HasDerivAt (fun s : ℂ ↦ riemannZeta (4 * s / 5))
      (deriv riemannZeta 0 * (4 / 5)) 0 := by
    have hr : HasDerivAt riemannZeta (deriv riemannZeta 0) (4 * 0 / 5) := by
      simpa using (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt
    simpa [Function.comp_def] using hr.comp (0 : ℂ) hlin
  have := ((hω.const_add 1).mul (h2.sub_const 1)).mul hζ
  convert this using 1
  · rfl
  · simp only [Pi.mul_apply, omegaPow_zero, mul_zero, zero_div, cpow_zero, sub_self,
      riemannZeta_zero, ofReal_log two_pos.le]
    push_cast; ring

/-- **The continuation of the example**: `exZeta` on `ℂ \ {5/4}`, an open connected,
conjugation-stable set containing `0`, `1` and `Re s > 5/4`.

v3: beyond (cf. l. 4988–4999) -/
noncomputable def exContinuation : ZetaContinuation exZero exZeta where
  U := {(5 / 4 : ℂ)}ᶜ
  isOpen := isOpen_compl_singleton
  isPreconnected := (isConnected_compl_singleton_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) _).isPreconnected
  halfPlane_subset s hs := by
    rintro rfl; simp [exZero_σ₀] at hs
  conj_mem s hs h := hs (by
    have h54 : (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [h54] at h ⊢
    have := congrArg conj h
    rwa [conj_conj, conj_ofReal] at this)
  zero_mem := by norm_num
  one_mem := by norm_num
  differentiableOn s hs := (differentiableAt_exZeta hs).differentiableWithinAt
  eqOn s hs := (exZero_zeta (by simpa [exZero_σ₀] using hs)).symm

/-- `σ₀ = 5/4 < 2`. -/
theorem exZero_σ₀_lt_two : exZero.σ₀ < 2 := by rw [exZero_σ₀]; norm_num

/-- `δ = 3π/5 > 0`. -/
theorem three_pi_div_five_pos : 0 < 3 * π / 5 := by positivity

/-- **The sector hypothesis** for the example: `|arg λ| ≤ π − 3π/5` (the two rays). -/
theorem abs_arg_exZero_le (i : Bool × ℕ) : |arg (exZero.lam i)| ≤ π - 3 * π / 5 := by
  obtain ⟨b, n⟩ := i
  have hpi := Real.pi_pos
  cases b
  · rw [exZero_lam_false, arg_exMu, abs_zero]; linarith
  · rw [exZero_lam_true, arg_lamRefl (exMu_ne_zero n) (by rw [arg_exMu]; positivity), arg_exMu,
      neg_zero, zero_sub, abs_neg, abs_of_pos (by positivity)]
    linarith

/-- **The complex Mellin transform for the example**: on `−2 < Re z < −5/4`,
`𝓜[logCanonProd](z) = ζ_D(−z) π / (z sin πz)` with `ζ_D` in closed form. -/
theorem mellin_logCanonProd_exZero {z : ℂ} (hz : z ∈ mellinStrip exZero.σ₀) :
    mellin (logCanonProd exZero.lam) z = exZeta (-z) * (π / (z * Complex.sin (π * z))) := by
  rw [mellin_logCanonProd exZero exZero_σ₀_lt_two three_pi_div_five_pos abs_arg_exZero_le hz,
    exZero_zeta]
  rw [mem_mellinStrip, exZero_σ₀] at hz
  rw [Complex.neg_re]
  have : max (5 / 4 : ℝ) 1 = 5 / 4 := by norm_num
  linarith [hz.2]

end K3Atoms.VorosExample
