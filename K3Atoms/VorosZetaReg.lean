module

public import Mathlib
public import K3Atoms.VorosDictionary

/-!
# The zeta-regularised form of Voros's product: the second equality of eq. `eq:det-zetanorm`

eq. `eq:det-zetanorm` of arXiv:2608.12191 (v3) identifies Voros's product
`Δ_ζ(a) = e^{−ζ_D′(0) + a ζ_D(1)} ∏ (1 + a/λ) e^{−a/λ}` with the zeta-regularised product
`exp(−∂_s|_{s=0} ∑ (λ + a)^{−s})`, the shifted zeta function being continued in `s`. Here this is
proved for `a ≥ 0` on the positive axis: for `Re s > σ₀`,
`∑ (λ_i + a)^{−s} = ζ(s) − s a ζ(s + 1) + ∑ λ_i^{−s} R₂(s, a/λ_i)` with
`R₂(s, w) = (1 + w)^{−s} − 1 + s w = O(|w|²)`, and the last sum is holomorphic on
`Re s > σ₀ − 2 ∋ 0`. So the shifted zeta function continues wherever `ζ(s)` and `ζ(s + 1)` do
(in particular near `s = 0`, given that `ζ_D` is regular at `0` and `1`), and its derivative at
`0` is `ζ′(0) − a ζ(1) − ∑ (Log (1 + a/λ_i) − a/λ_i)`, whose exponential is `Δ_ζ(a)^{−1}`.

## Main definitions

* `binomRem s w = (1 + w)^{−s} − 1 + s w`; `regSum λ a s = ∑ λ_i^{−s} R₂(s, a/λ_i)`.
* `shiftZeta λ a s = ∑ (λ_i + a)^{−s}`, the shifted zeta series.
* `regCont λ ζc a s = ζc(s) − s a ζc(s + 1) + regSum λ a s`, its continuation.

## Main results

* `cpow_neg_add_eq`: `(λ + a)^{−s} = λ^{−s} (1 + a/λ)^{−s}` for `λ` in the slit plane, `a ≥ 0`.
* `norm_binomRem_le`: `|R₂(s, w)| ≤ ((9/4) M² e^M + M) |w|²` for `|w| ≤ 1/2`, `|s| ≤ M`.
* `differentiableOn_regSum` (holomorphic on `Re s > σ₀ − 2`), `hasSum_shiftZeta` (the
  decomposition for `Re s > σ₀`), `deriv_regSum_zero` (`= −logCanonProd λ a`).
* `differentiableOn_regCont`, `zetaDet_eq_exp_neg_deriv_regCont`:
  `Δ_ζ(a) = exp(−∂_s regCont(0))`; `zetaDet_eq_exp_neg_deriv_of_eqOn`: the same for any
  holomorphic continuation of `shiftZeta` on a preconnected domain containing `0`.

## What is assumed

Nothing beyond the hypotheses: a zero family with `σ₀ < 2`, a continuation of its zeta function
(regular at `0` and `1`), and, for the identification with Voros's product through
`K3Atoms.VorosSum.exp_voroLog`, the closed sector `|arg λ_i| ≤ π − δ`. Only `a ≥ 0` real (the
positive axis) is treated; complex `a` would need the branch identity off the axis.

## References

* arXiv:2608.12191 (v3), eq. `eq:det-zetanorm`
* A. Voros, *Spectral functions, special functions and the Selberg zeta function*,
  Comm. Math. Phys. **110** (1987)
-/

@[expose] public section

namespace K3Atoms.VorosZetaReg

open Real Set Filter Topology
open Complex (arg slitPlane)
open K3Atoms.VorosKernel K3Atoms.VorosSum K3Atoms.ZetaReflection

variable {ι : Type*}

/-! ### The branch identity and the binomial remainder -/

/-- **The branch identity**: `(λ + a)^{−s} = λ^{−s} (1 + a/λ)^{−s}` for `λ` in the slit plane and
real `a ≥ 0` (the arguments of `λ` and `1 + a/λ` have opposite signs). -/
theorem cpow_neg_add_eq {l : ℂ} (hl : l ∈ slitPlane) {a : ℝ} (ha : 0 ≤ a) (s : ℂ) :
    (l + a) ^ (-s) = l ^ (-s) * (1 + a / l) ^ (-s) := by
  have hl0 : l ≠ 0 := Complex.slitPlane_ne_zero hl
  have hy := one_add_ofReal_div_mem_slitPlane hl ha
  have hy0 : 1 + (a : ℂ) / l ≠ 0 := Complex.slitPlane_ne_zero hy
  have hypi : arg (1 + (a : ℂ) / l) ≠ π := Complex.slitPlane_arg_ne_pi hy
  have hlpi : arg l ≠ π := Complex.slitPlane_arg_ne_pi hl
  have hsplit : l + a = l * (1 + a / l) := by field_simp
  have him : (1 + (a : ℂ) / l).im = -(a * l.im / Complex.normSq l) := by
    simp [Complex.div_im]
  have hns : 0 < Complex.normSq l := Complex.normSq_pos.2 hl0
  have harg : arg l + arg (1 + a / l) ∈ Ioc (-π) π := by
    have h1 := Complex.neg_pi_lt_arg l
    have h2 := lt_of_le_of_ne (Complex.arg_le_pi l) hlpi
    have h3 := Complex.neg_pi_lt_arg (1 + (a : ℂ) / l)
    have h4 := lt_of_le_of_ne (Complex.arg_le_pi (1 + (a : ℂ) / l)) hypi
    rcases le_or_gt 0 l.im with hi | hi
    · have h5 : 0 ≤ arg l := Complex.arg_nonneg_iff.2 hi
      have h6 : arg (1 + (a : ℂ) / l) ≤ 0 := by
        refine le_of_not_gt fun h ↦ ?_
        have him0 : (1 + (a : ℂ) / l).im ≤ 0 := by
          rw [him, neg_nonpos]; positivity
        have him0' : 0 ≤ (1 + (a : ℂ) / l).im := Complex.arg_nonneg_iff.1 h.le
        have hre : (1 + (a : ℂ) / l).im = 0 := le_antisymm him0 him0'
        have hre' : 0 < (1 + (a : ℂ) / l).re := by
          rcases Complex.mem_slitPlane_iff.1 hy with h' | h'
          · exact h'
          · exact absurd hre h'
        have := Complex.arg_eq_zero_iff.2 ⟨hre'.le, hre⟩
        linarith
      constructor <;> linarith
    · have h5 : arg l < 0 := Complex.arg_neg_iff.2 hi
      have h6 : 0 ≤ arg (1 + (a : ℂ) / l) := by
        refine Complex.arg_nonneg_iff.2 ?_
        rw [him]
        have : a * l.im / Complex.normSq l ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha hi.le) hns.le
        linarith
      constructor <;> linarith
  rw [hsplit, Complex.cpow_def_of_ne_zero (mul_ne_zero hl0 hy0),
    (Complex.log_mul_eq_add_log_iff hl0 hy0).2 harg, Complex.cpow_def_of_ne_zero hl0,
    Complex.cpow_def_of_ne_zero hy0, ← Complex.exp_add]
  ring_nf

/-- **The binomial remainder** `R₂(s, w) = (1 + w)^{−s} − 1 + s w`. -/
noncomputable def binomRem (s w : ℂ) : ℂ := (1 + w) ^ (-s) - 1 + s * w

/-- **`R₂(s, w) = O(|w|²)`** uniformly for `|s| ≤ M`: for `|w| ≤ 1/2`,
`|R₂(s, w)| ≤ ((9/4) M² e^M + M) |w|²`. -/
theorem norm_binomRem_le {s w : ℂ} {M : ℝ} (hw : ‖w‖ ≤ 1 / 2) (hs : ‖s‖ ≤ M) :
    ‖binomRem s w‖ ≤ (9 / 4 * M ^ 2 * Real.exp M + M) * ‖w‖ ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hs
  have hw1 : ‖w‖ < 1 := by linarith
  have h1w : 1 + w ≠ 0 := by
    intro h
    have : w = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hw; norm_num at hw
  set L := Complex.log (1 + w) with hL
  set z := L * (-s) with hz
  have hLn : ‖L‖ ≤ 3 / 2 * ‖w‖ := Complex.norm_log_one_add_half_le_self hw
  have hLw : ‖L - w‖ ≤ ‖w‖ ^ 2 := by
    have h := Complex.norm_log_one_add_sub_self_le hw1
    have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ‖L - w‖ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 := h
      _ ≤ ‖w‖ ^ 2 * 2 / 2 := by gcongr
      _ = ‖w‖ ^ 2 := by ring
  have hzn : ‖z‖ ≤ 3 / 2 * M * ‖w‖ := by
    rw [hz, norm_mul, norm_neg]
    calc ‖L‖ * ‖s‖ ≤ 3 / 2 * ‖w‖ * M := mul_le_mul hLn hs (norm_nonneg _) (by positivity)
      _ = 3 / 2 * M * ‖w‖ := by ring
  have hzM : ‖z‖ ≤ M := by nlinarith [norm_nonneg w]
  have hexp : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
    simpa [Finset.sum_range_succ, sub_sub] using h
  have hrw : binomRem s w = (Complex.exp z - 1 - z) - s * (L - w) := by
    rw [binomRem, Complex.cpow_def_of_ne_zero h1w, hz]; ring
  rw [hrw]
  calc ‖(Complex.exp z - 1 - z) - s * (L - w)‖
      ≤ ‖Complex.exp z - 1 - z‖ + ‖s‖ * ‖L - w‖ := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
    _ ≤ (3 / 2 * M * ‖w‖) ^ 2 * Real.exp M + M * ‖w‖ ^ 2 := by
        gcongr
        · exact hexp.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzn 2)
            (Real.exp_le_exp.2 hzM) (Real.exp_pos _).le (by positivity))
    _ = (9 / 4 * M ^ 2 * Real.exp M + M) * ‖w‖ ^ 2 := by ring

/-- A crude bound for `R₂(s, w)` on a box (used for the finitely many large `|w|`). -/
theorem norm_binomRem_le_crude {s w : ℂ} (h1w : 1 + w ≠ 0) {σ R T M : ℝ} (hσ : σ ≤ s.re)
    (hR : s.re ≤ R) (hT : |s.im| ≤ T) (hs : ‖s‖ ≤ M) :
    ‖binomRem s w‖ ≤ (‖1 + w‖ ^ (-σ) + ‖1 + w‖ ^ (-R)) * Real.exp (π * T) + 1 + M * ‖w‖ := by
  rw [binomRem]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_cpow_neg_le h1w hσ hR hT)
    (by simp))) ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

/-! ### The regular part of the shifted zeta function -/

/-- The term `λ^{−s} R₂(s, a/λ)`. -/
noncomputable def regTerm (l : ℂ) (a : ℝ) (s : ℂ) : ℂ := l ^ (-s) * binomRem s (a / l)

/-- **The regular part** `∑ λ_i^{−s} R₂(s, a/λ_i)` (holomorphic on `Re s > σ₀ − 2`). -/
noncomputable def regSum (lam : ι → ℂ) (a : ℝ) (s : ℂ) : ℂ := ∑' i, regTerm (lam i) a s

/-- **The shifted zeta series** `∑ (λ_i + a)^{−s}` (convergent for `Re s > σ₀`).

v3: eq:det-zetanorm, l. 5022 -/
noncomputable def shiftZeta (lam : ι → ℂ) (a : ℝ) (s : ℂ) : ℂ := ∑' i, (lam i + a) ^ (-s)

/-- **The continuation of the shifted zeta function**:
`ζc(s) − s a ζc(s + 1) + ∑ λ_i^{−s} R₂(s, a/λ_i)`. -/
noncomputable def regCont (lam : ι → ℂ) (ζc : ℂ → ℂ) (a : ℝ) (s : ℂ) : ℂ :=
  ζc s - s * a * ζc (s + 1) + regSum lam a s

/-- The zeros of a `ZeroData` lie in the slit plane (`arg λ < 3π/5`, `λ ≠ 0`). -/
theorem lam_mem_slitPlane (Z : ZeroData ι) (i : ι) : Z.lam i ∈ slitPlane :=
  Complex.mem_slitPlane_iff_arg.2 ⟨fun h ↦ by
    have := Z.arg_lt i
    rw [h] at this
    linarith [Real.pi_pos], Z.lam_ne_zero i⟩

/-- `regTerm λ a` is entire in `s`. -/
theorem differentiable_regTerm {l : ℂ} (hl : l ∈ slitPlane) {a : ℝ} (ha : 0 ≤ a) :
    Differentiable ℂ (regTerm l a) := by
  have hl0 : l ≠ 0 := Complex.slitPlane_ne_zero hl
  have hy0 : 1 + (a : ℂ) / l ≠ 0 :=
    Complex.slitPlane_ne_zero (one_add_ofReal_div_mem_slitPlane hl ha)
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ l ^ (-s)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hl0)
  have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ (1 + (a : ℂ) / l) ^ (-s)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hy0)
  unfold regTerm binomRem
  fun_prop

section Box

variable (Z : ZeroData ι) {a : ℝ}

/-- The constant of `norm_binomRem_le` for the box `σ ≤ Re s ≤ R`, `|Im s| ≤ T`. -/
noncomputable def boxM (σ R T : ℝ) : ℝ := max |σ| |R| + T

theorem norm_le_boxM {s : ℂ} {σ R T : ℝ} (hσ : σ ≤ s.re) (hR : s.re ≤ R) (hT : |s.im| ≤ T) :
    ‖s‖ ≤ boxM σ R T :=
  (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add (abs_le_max_abs_abs hσ hR) hT)

/-- The dominating sequence on the box `σ ≤ Re s ≤ R`, `|Im s| ≤ T`. -/
noncomputable def boxBound (a : ℝ) (σ R T : ℝ) (i : ι) : ℝ :=
  (‖Z.lam i‖ ^ (-σ) + ‖Z.lam i‖ ^ (-R)) * Real.exp (π * T) *
    if ‖(a : ℂ) / Z.lam i‖ ≤ 1 / 2 then
      (9 / 4 * boxM σ R T ^ 2 * Real.exp (boxM σ R T) + boxM σ R T) * ‖(a : ℂ) / Z.lam i‖ ^ 2
    else
      (‖1 + (a : ℂ) / Z.lam i‖ ^ (-σ) + ‖1 + (a : ℂ) / Z.lam i‖ ^ (-R)) * Real.exp (π * T) + 1 +
        boxM σ R T * ‖(a : ℂ) / Z.lam i‖

/-- The box bound dominates the terms. -/
theorem norm_regTerm_le (ha : 0 ≤ a) {σ R T : ℝ} (i : ι) {s : ℂ} (hσ : σ ≤ s.re)
    (hR : s.re ≤ R) (hT : |s.im| ≤ T) : ‖regTerm (Z.lam i) a s‖ ≤ boxBound Z a σ R T i := by
  have hl := lam_mem_slitPlane Z i
  have hy0 : 1 + (a : ℂ) / Z.lam i ≠ 0 :=
    Complex.slitPlane_ne_zero (one_add_ofReal_div_mem_slitPlane hl ha)
  have hsM := norm_le_boxM hσ hR hT
  rw [regTerm, norm_mul, boxBound]
  refine mul_le_mul (norm_cpow_neg_le (Z.lam_ne_zero i) hσ hR hT) ?_ (norm_nonneg _)
    (by positivity)
  split_ifs with hw
  · exact norm_binomRem_le hw hsM
  · exact norm_binomRem_le_crude hy0 hσ hR hT hsM

/-- Cofinitely many `|a/λ_i|` are `≤ 1/2`. -/
theorem eventually_norm_div_le (hσ : Z.σ₀ < 2) (a : ℝ) :
    ∀ᶠ i in cofinite, ‖(a : ℂ) / Z.lam i‖ ≤ 1 / 2 := by
  have ht := (Z.summable 2 hσ).tendsto_cofinite_zero
  have hpos : (0 : ℝ) < 1 / (4 * (a ^ 2 + 1)) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds hpos)] with i hi
  have hl : 0 < ‖Z.lam i‖ := norm_pos_iff.2 (Z.lam_ne_zero i)
  rw [Real.rpow_neg hl.le, Real.rpow_two] at hi
  have hsq : ‖(a : ℂ) / Z.lam i‖ ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [norm_div, Complex.norm_real, div_pow, Real.norm_eq_abs, sq_abs, div_eq_mul_inv]
    calc a ^ 2 * (‖Z.lam i‖ ^ 2)⁻¹ ≤ a ^ 2 * (1 / (4 * (a ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left hi.le (sq_nonneg _)
      _ ≤ (1 / 2) ^ 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hsq

/-- **The box bound is summable** when `σ > σ₀ − 2` (and `σ₀ < 2`). -/
theorem summable_boxBound (hσ : Z.σ₀ < 2) (a : ℝ) {σ R T : ℝ} (hσσ : Z.σ₀ - 2 < σ)
    (hσR : σ ≤ R) (hT : 0 ≤ T) : Summable (boxBound Z a σ R T) := by
  set M := boxM σ R T
  have hM : 0 ≤ M := add_nonneg ((abs_nonneg σ).trans (le_max_left _ _)) hT
  set K := (9 / 4 * M ^ 2 * Real.exp M + M) * a ^ 2 * Real.exp (π * T)
  have hv : Summable fun i ↦ K * (‖Z.lam i‖ ^ (-(σ + 2)) + ‖Z.lam i‖ ^ (-(R + 2))) :=
    ((Z.summable _ (by linarith)).add (Z.summable _ (by linarith))).mul_left K
  refine Summable.of_norm_bounded_eventually hv ?_
  filter_upwards [eventually_norm_div_le Z hσ a] with i hi
  have hl : 0 < ‖Z.lam i‖ := norm_pos_iff.2 (Z.lam_ne_zero i)
  have hdiv : ‖(a : ℂ) / Z.lam i‖ ^ 2 = a ^ 2 * ‖Z.lam i‖ ^ (-(2 : ℝ)) := by
    rw [norm_div, Complex.norm_real, div_pow, Real.norm_eq_abs, sq_abs, Real.rpow_neg hl.le,
      Real.rpow_two, div_eq_mul_inv]
  have hadd : ∀ x : ℝ, ‖Z.lam i‖ ^ (-x) * ‖Z.lam i‖ ^ (-(2 : ℝ)) = ‖Z.lam i‖ ^ (-(x + 2)) :=
    fun x ↦ by rw [← Real.rpow_add hl]; ring_nf
  have hnn : 0 ≤ boxBound Z a σ R T i := by
    rw [boxBound, ite_eq_left hi]
    exact mul_nonneg (by positivity) (mul_nonneg (add_nonneg (by positivity) hM) (by positivity))
  rw [Real.norm_of_nonneg hnn, boxBound, ite_eq_left hi, hdiv, ← hadd σ, ← hadd R]
  apply le_of_eq
  simp only [K]
  ring

/-- The box `σ < Re s < R`, `|Im s| < T`. -/
def box (σ R T : ℝ) : Set ℂ := {s | σ < s.re} ∩ {s | s.re < R} ∩ {s | |s.im| < T}

theorem isOpen_box (σ R T : ℝ) : IsOpen (box σ R T) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

/-- Every `s` with `Re s > σ₁` lies in a box with `σ > σ₁`. -/
theorem mem_box_of_lt {σ₁ : ℝ} {s : ℂ} (hs : σ₁ < s.re) :
    s ∈ box ((σ₁ + s.re) / 2) (s.re + 1) (|s.im| + 1) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [mem_ofPred_eq] <;> linarith

theorem box_bound (ha : 0 ≤ a) {σ R T : ℝ} :
    ∀ i, ∀ s ∈ box σ R T, ‖regTerm (Z.lam i) a s‖ ≤ boxBound Z a σ R T i :=
  fun i _ ⟨⟨h1, h2⟩, h3⟩ ↦ norm_regTerm_le Z ha i h1.le h2.le h3.le

end Box

variable (Z : ZeroData ι) {a : ℝ}

/-- **The regular part is holomorphic** on `Re s > σ₀ − 2`. -/
theorem differentiableOn_regSum (hσ : Z.σ₀ < 2) (ha : 0 ≤ a) :
    DifferentiableOn ℂ (regSum Z.lam a) {s | Z.σ₀ - 2 < s.re} := by
  intro s hs
  have hs' : Z.σ₀ - 2 < s.re := hs
  have hB := mem_box_of_lt hs'
  have hd : DifferentiableOn ℂ (regSum Z.lam a) (box ((Z.σ₀ - 2 + s.re) / 2) (s.re + 1)
      (|s.im| + 1)) :=
    Complex.differentiableOn_tsum_of_summable_norm
      (summable_boxBound Z hσ a (by linarith) (by linarith) (by positivity))
      (fun i ↦ (differentiable_regTerm (lam_mem_slitPlane Z i) ha).differentiableOn)
      (isOpen_box _ _ _) (box_bound Z ha)
  exact (hd.differentiableAt ((isOpen_box _ _ _).mem_nhds hB)).differentiableWithinAt

/-- The terms of the regular part are summable on `Re s > σ₀ − 2`. -/
theorem summable_regTerm (hσ : Z.σ₀ < 2) (ha : 0 ≤ a) {s : ℂ} (hs : Z.σ₀ - 2 < s.re) :
    Summable fun i ↦ regTerm (Z.lam i) a s :=
  Summable.of_norm_bounded (summable_boxBound Z hσ a (by linarith) (by linarith)
    (by positivity))
    fun i ↦ box_bound Z ha i s (mem_box_of_lt hs)

/-- **The decomposition of the shifted zeta series**: for `Re s > σ₀`,
`∑ (λ_i + a)^{−s} = ζ(s) − s a ζ(s + 1) + ∑ λ_i^{−s} R₂(s, a/λ_i)` (absolutely convergent). -/
theorem hasSum_shiftZeta (hσ : Z.σ₀ < 2) (ha : 0 ≤ a) {s : ℂ} (hs : Z.σ₀ < s.re) :
    HasSum (fun i ↦ (Z.lam i + a) ^ (-s))
      (Z.zeta s - s * a * Z.zeta (s + 1) + regSum Z.lam a s) := by
  have h0 := (Z.summable_norm_cpow hs).of_norm.hasSum
  have h1 := (Z.summable_norm_cpow (s := s + 1) (by simp; linarith)).of_norm.hasSum
  have h2 := (summable_regTerm Z hσ ha (s := s) (by linarith)).hasSum
  refine ((h0.sub (h1.mul_left (s * a))).add h2).congr_fun fun i ↦ ?_
  have hl := lam_mem_slitPlane Z i
  have hl0 := Z.lam_ne_zero i
  rw [cpow_neg_add_eq hl ha, regTerm, binomRem, neg_add, Complex.cpow_add _ _ hl0,
    Complex.cpow_neg_one]
  field_simp
  ring

/-- `regTerm λ a` has derivative `−(Log (1 + a/λ) − a/λ)` at `s = 0`. -/
theorem hasDerivAt_regTerm_zero {l : ℂ} (hl : l ∈ slitPlane) (ha : 0 ≤ a) :
    HasDerivAt (regTerm l a) (-voroKernel (a / l)) 0 := by
  have hl0 : l ≠ 0 := Complex.slitPlane_ne_zero hl
  have hy0 : 1 + (a : ℂ) / l ≠ 0 :=
    Complex.slitPlane_ne_zero (one_add_ofReal_div_mem_slitPlane hl ha)
  have h1 : HasDerivAt (fun s : ℂ ↦ l ^ (-s)) (l ^ (-(0 : ℂ)) * Complex.log l * (-1)) 0 :=
    (hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl hl0)
  have h2 : HasDerivAt (fun s : ℂ ↦ (1 + (a : ℂ) / l) ^ (-s))
      ((1 + (a : ℂ) / l) ^ (-(0 : ℂ)) * Complex.log (1 + a / l) * (-1)) 0 :=
    (hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl hy0)
  have h3 : HasDerivAt (fun s : ℂ ↦ s * ((a : ℂ) / l)) (1 * ((a : ℂ) / l)) 0 :=
    (hasDerivAt_id (0 : ℂ)).mul_const _
  have h := h1.mul ((h2.sub_const 1).add h3)
  convert h using 1
  · funext s
    simp [regTerm, binomRem]
  · simp only [Pi.add_apply, neg_zero, Complex.cpow_zero, zero_mul, sub_self, add_zero,
      voroKernel]
    ring

/-- **The derivative of the regular part at `0`** is `−logCanonProd λ a`
(termwise, by locally uniform convergence). -/
theorem deriv_regSum_zero (hσ : Z.σ₀ < 2) (ha : 0 ≤ a) :
    deriv (regSum Z.lam a) 0 = -logCanonProd Z.lam a := by
  set σ := (Z.σ₀ - 2) / 2
  have hB : (0 : ℂ) ∈ box σ 1 1 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [mem_ofPred_eq, σ] <;> norm_num; linarith
  have h := Complex.hasSum_deriv_of_summable_norm
    (summable_boxBound Z hσ a (σ := σ) (R := 1) (T := 1)
      (by simp only [σ]; linarith) (by simp only [σ]; linarith) zero_le_one)
    (fun i ↦ (differentiable_regTerm (lam_mem_slitPlane Z i) ha).differentiableOn)
    (isOpen_box _ _ _) (box_bound Z ha) hB
  simp only [(hasDerivAt_regTerm_zero (lam_mem_slitPlane Z _) ha).deriv] at h
  show deriv (fun w ↦ ∑' i, regTerm (Z.lam i) a w) 0 = _
  rw [← h.tsum_eq, tsum_neg, logCanonProd]

/-! ### The second equality of eq. `eq:det-zetanorm` -/

/-- The domain `{Re s > σ₀ − 2} ∩ U ∩ (U − 1)` of `regCont`. -/
def regDomain (σ₀ : ℝ) (U : Set ℂ) : Set ℂ :=
  {s | σ₀ - 2 < s.re} ∩ U ∩ (fun s ↦ s + 1) ⁻¹' U

variable {ζc : ℂ → ℂ}

/-- `regDomain` is open, and contains `0` and the half-plane `Re s > σ₀` for a continuation. -/
theorem isOpen_regDomain (C : ZetaContinuation Z ζc) : IsOpen (regDomain Z.σ₀ C.U) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter C.isOpen).inter
    (C.isOpen.preimage (continuous_id.add continuous_const))

theorem zero_mem_regDomain (hσ : Z.σ₀ < 2) (C : ZetaContinuation Z ζc) :
    (0 : ℂ) ∈ regDomain Z.σ₀ C.U :=
  ⟨⟨show Z.σ₀ - 2 < (0 : ℂ).re by simp; linarith, C.zero_mem⟩, show (0 : ℂ) + 1 ∈ C.U by
    simpa using C.one_mem⟩

theorem halfPlane_subset_regDomain (C : ZetaContinuation Z ζc) :
    {s | Z.σ₀ < s.re} ⊆ regDomain Z.σ₀ C.U := fun s hs ↦ by
  have hs' : Z.σ₀ < s.re := hs
  exact ⟨⟨show Z.σ₀ - 2 < s.re by linarith, C.halfPlane_subset hs⟩,
    C.halfPlane_subset (show Z.σ₀ < (s + 1).re by simp; linarith)⟩

/-- **The continuation of the shifted zeta function is holomorphic** on `regDomain`. -/
theorem differentiableOn_regCont (hσ : Z.σ₀ < 2) (ha : 0 ≤ a) (C : ZetaContinuation Z ζc) :
    DifferentiableOn ℂ (regCont Z.lam ζc a) (regDomain Z.σ₀ C.U) := by
  rintro s ⟨⟨hs, hU⟩, hU1⟩
  have hs : Z.σ₀ - 2 < s.re := hs
  have hU1 : s + 1 ∈ C.U := hU1
  refine DifferentiableAt.differentiableWithinAt ?_
  have h1 : DifferentiableAt ℂ ζc s := C.differentiableOn.differentiableAt (C.isOpen.mem_nhds hU)
  have h2 : DifferentiableAt ℂ (fun s ↦ ζc (s + 1)) s :=
    (C.differentiableOn.differentiableAt (C.isOpen.mem_nhds hU1)).comp s
      (differentiableAt_id.add_const 1)
  have h3 : DifferentiableAt ℂ (regSum Z.lam a) s :=
    (differentiableOn_regSum Z hσ ha).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  exact (h1.sub ((differentiableAt_id.mul_const _).mul h2)).add h3

/-- **`regCont` continues the shifted zeta series**: it equals `∑ (λ_i + a)^{−s}` on `Re s > σ₀`.

v3: eq:det-zetanorm, l. 5022 -/
theorem regCont_eq_shiftZeta (hσ : Z.σ₀ < 2) (ha : 0 ≤ a) (C : ZetaContinuation Z ζc) {s : ℂ}
    (hs : Z.σ₀ < s.re) : regCont Z.lam ζc a s = shiftZeta Z.lam a s := by
  rw [regCont, shiftZeta, (hasSum_shiftZeta Z hσ ha hs).tsum_eq, C.eqOn hs,
    C.eqOn (show Z.σ₀ < (s + 1).re by simp; linarith)]

/-- `∂_s regCont(0) = ζc′(0) − a ζc(1) − logCanonProd λ a`. -/
theorem deriv_regCont_zero (hσ : Z.σ₀ < 2) (ha : 0 ≤ a) (C : ZetaContinuation Z ζc) :
    deriv (regCont Z.lam ζc a) 0 = deriv ζc 0 - a * ζc 1 - logCanonProd Z.lam a := by
  have h1 : HasDerivAt ζc (deriv ζc 0) 0 :=
    (C.differentiableOn.differentiableAt (C.isOpen.mem_nhds C.zero_mem)).hasDerivAt
  have h2 : HasDerivAt (fun s ↦ ζc (s + 1)) (deriv ζc 1) 0 := by
    have h : HasDerivAt ζc (deriv ζc 1) (0 + 1) := by
      rw [zero_add]
      exact (C.differentiableOn.differentiableAt (C.isOpen.mem_nhds C.one_mem)).hasDerivAt
    exact h.comp_add_const 0 1
  have h3 : HasDerivAt (regSum Z.lam a) (-logCanonProd Z.lam a) 0 := by
    rw [← deriv_regSum_zero Z hσ ha]
    exact ((differentiableOn_regSum Z hσ ha).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show Z.σ₀ - 2 < (0 : ℂ).re by simp; linarith))).hasDerivAt
  have h4 : HasDerivAt (fun s : ℂ ↦ s * a) (1 * a) 0 := (hasDerivAt_id 0).mul_const _
  have h := (h1.sub (h4.mul h2)).add h3
  have h' : HasDerivAt (regCont Z.lam ζc a) _ 0 := h
  rw [h'.deriv]
  simp only [one_mul, zero_add, zero_mul, add_zero]
  ring

/-- **The second equality of eq. `eq:det-zetanorm`** (positive axis): for a zero family with
`σ₀ < 2` in a closed sector, a continuation `ζc` of its zeta function (regular at `0` and `1`)
and real `a ≥ 0`, Voros's product `Δ_ζ(a) = e^{−ζc′(0) + a ζc(1)} ∏ (1 + a/λ) e^{−a/λ}` equals
`exp(−∂_s|_{s=0} regCont(s))`, where `regCont` is the continuation of `∑ (λ_i + a)^{−s}`
(`regCont_eq_shiftZeta`, `differentiableOn_regCont`).

v3-note: proved on the positive axis `a ≥ 0` (the paper states it for the determinant as a
function of `a`); the sector hypothesis on the zeros is added (for `exp_voroLog`).

v3: eq:det-zetanorm, l. 5022 -/
theorem zetaDet_eq_exp_neg_deriv_regCont (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) (C : ZetaContinuation Z ζc) (ha : 0 ≤ a) :
    DetHadamard.zetaDet Z.lam (deriv ζc 0) (ζc 1) a =
      Complex.exp (-deriv (regCont Z.lam ζc a) 0) := by
  rw [← exp_voroLog Z hσ hδ hsec _ _ ha, deriv_regCont_zero Z hσ ha C, voroLog]
  congr 1
  ring

/-- **eq. `eq:det-zetanorm`, second equality, for any continuation of the shifted series**: if
`H` is holomorphic on a preconnected open `W ⊆ regDomain σ₀ U` containing `0` and agrees with
`∑ (λ_i + a)^{−s}` on `W ∩ {Re s > σ₀} ≠ ∅`, then `Δ_ζ(a) = exp(−H′(0))`: the right side of
eq. `eq:det-zetanorm` does not depend on how the shifted zeta function is continued.

v3-note: as for `zetaDet_eq_exp_neg_deriv_regCont` (positive axis, sector hypothesis).

v3: eq:det-zetanorm, l. 5022 -/
theorem zetaDet_eq_exp_neg_deriv_of_eqOn (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) (C : ZetaContinuation Z ζc) (ha : 0 ≤ a)
    {H : ℂ → ℂ} {W : Set ℂ} (hWo : IsOpen W) (hWc : IsPreconnected W)
    (hWD : W ⊆ regDomain Z.σ₀ C.U) (hW0 : (0 : ℂ) ∈ W) (hH : DifferentiableOn ℂ H W)
    (hne : (W ∩ {s | Z.σ₀ < s.re}).Nonempty)
    (hHeq : EqOn H (shiftZeta Z.lam a) (W ∩ {s | Z.σ₀ < s.re})) :
    DetHadamard.zetaDet Z.lam (deriv ζc 0) (ζc 1) a = Complex.exp (-deriv H 0) := by
  obtain ⟨s₀, hs₀W, hs₀⟩ := hne
  have hopen : IsOpen (W ∩ {s | Z.σ₀ < s.re}) :=
    hWo.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hEq : EqOn H (regCont Z.lam ζc a) W := by
    refine (hH.analyticOnNhd hWo).eqOn_of_preconnected_of_eventuallyEq
      (((differentiableOn_regCont Z hσ ha C).mono hWD).analyticOnNhd hWo) hWc hs₀W ?_
    filter_upwards [hopen.mem_nhds ⟨hs₀W, hs₀⟩] with s hs
    rw [hHeq hs, regCont_eq_shiftZeta Z hσ ha C hs.2]
  have hd : deriv H 0 = deriv (regCont Z.lam ζc a) 0 := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hWo.mem_nhds hW0] with s hs using hEq hs
  rw [hd, zetaDet_eq_exp_neg_deriv_regCont Z hσ hδ hsec C ha]

/-- **Non-vacuity**: the two-point model `{1, ω⁻¹}` (closed sector `δ = 3π/5`, continuation to
`ℂ`) satisfies the hypotheses of `zetaDet_eq_exp_neg_deriv_regCont` for every `a ≥ 0`. -/
theorem zetaDet_eq_exp_neg_deriv_regCont_twoPoint (ha : 0 ≤ a) :
    DetHadamard.zetaDet ZeroData.twoPoint.lam (deriv ZeroData.twoPoint.zeta 0)
      (ZeroData.twoPoint.zeta 1) a =
      Complex.exp (-deriv (regCont ZeroData.twoPoint.lam ZeroData.twoPoint.zeta a) 0) :=
  zetaDet_eq_exp_neg_deriv_regCont _ (by norm_num [ZeroData.twoPoint, ZeroData.symmetrize])
    (by positivity) VorosDictionary.abs_arg_twoPoint_le ZeroData.twoPoint.continuationOfFintype ha

end K3Atoms.VorosZetaReg
