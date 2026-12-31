module

public import Mathlib
public import K3Atoms.BesselK0Input

/-!
# The two estimates on `F` printed in the proof of Lemma `lem:gap-monotone`

The proof of Lemma `lem:gap-monotone` of arXiv:2608.12191 (v3) states, for
`F(w) = 1/(K₀(w) K₀(w e^{−iπ}))` (here `BesselK0Input.gapF`, extended to the closed upper
half-plane by its boundary values):

* `F(w) = −(2i/π) w + O(1/|w|)` uniformly on the closed upper half-plane for `|w| ≥ 1`
  (v3: l. 1541–1542; l. 1554–1555), hence `Re F = (2/π) Im w + O(1/|w|)` (v3: l. 1543);
* `Re F(w) = O(1/log²|w|)` as `w → 0` in the closed upper half-plane (v3: l. 1556).

The Lean proof of the lemma (`K3Atoms.BesselK0Gap`) does not need them; they are proved here.

## Main results

* `norm_cpow_neg_half_sub_one_add_le`: `|(1 + u)^{−1/2} − 1 + u/2| ≤ |u|²/√δ` if `|1 + u| ≥ δ`;
* `integral_sq_mul_cexp_neg_mul_sq`: `∫₀^∞ r² e^{−br²} dr = (1/(2b)) ∫₀^∞ e^{−br²} dr`;
* `norm_besselK₀Q_sub_le₂`: `|Q(z) − √(π/2)(1 − 1/(8z))| ≤ C/|z|²` for `Im z ≠ 0`;
* **`norm_gapF_add_le`**: `|F(w) + (2i/π)w| ≤ C/|w|` for `Im w ≥ 0`, `|w| ≥ 1`;
* `abs_re_gapF_sub_le`: `|Re F(w) − (2/π) Im w| ≤ C/|w|` there;
* **`norm_gapF_le_log_sq`**, `abs_re_gapF_le_log_sq`: `|Re F(w)| ≤ |F(w)| ≤ 4/log²|w|` for
  `0 < |w| < δ`.

## Implementation notes

**The `O(1/|w|)` bound.** `F(w) = −iw/(Q(w)Q(−w))` with `Q(z) = z^{1/2} e^z K₀(z)`. The uniform
bound `Q(z) = √(π/2) + O(1/|z|)` (`BesselK0Uniform.norm_besselK₀Q_sub_le`) gives only
`F = −(2i/π)w + O(1)`; one more term of the expansion `(1 + u)^{−1/2} = 1 − u/2 + O(u²)` in the
rotated Gaussian integral gives `Q(z) = √(π/2)(1 − 1/(8z)) + O(1/|z|²)` uniformly for `Im z ≠ 0`
(`norm_besselK₀Q_sub_le₂`), and the `1/(8w)` terms cancel in `Q(w)Q(−w)`. The real axis follows
by continuity of `F` on the closed half-plane, and `1 ≤ |w| ≤ R` by compactness.

**The `log²` bound.** `Re K₀(w) = −log|w| + O(1)` and `Re(K₀(w) + iπI₀(w)) = −log|w| + O(1)` as
`w → 0` (from `K₀(z) + log(z/2) + γ → 0`), so `|F(w)| ≤ 4/log²|w|` for small `w ≠ 0` — in fact
for all small `w ≠ 0`, not only in the closed upper half-plane, and for `|F|`, not only `Re F`.

## References

* arXiv:2608.12191 (v3), Lemma `lem:gap-monotone`
* DLMF 10.40.2
-/

@[expose] public section

namespace K3Atoms.BesselK0Estimates

open Complex Set Filter Topology MeasureTheory Metric K3Atoms.BesselK0Uniform
  K3Atoms.BesselK0Input
open scoped Real ComplexConjugate

/-! ### Second-order expansion of `(1 + u)^{−1/2}` -/

/-- For `|1 + u| ≥ δ > 0`: `|(1 + u)^{−1/2} − 1 + u/2| ≤ |u|²/√δ` (principal branch). -/
theorem norm_cpow_neg_half_sub_one_add_le {u : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ ‖1 + u‖) :
    ‖(1 + u) ^ (-(1 / 2 : ℂ)) - 1 + u / 2‖ ≤ ‖u‖ ^ 2 / √δ := by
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
  have hu : u = s ^ 2 - 1 := by linear_combination -hs2
  have key : s⁻¹ - 1 + u / 2 = u ^ 2 * (s + 2) / (2 * s * (1 + s) ^ 2) := by
    subst hu
    field_simp
    ring
  have hs2n : ‖s + 2‖ ≤ 2 * ‖1 + s‖ := by
    calc ‖s + 2‖ = ‖(1 + s) + 1‖ := by ring_nf
      _ ≤ ‖1 + s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * ‖1 + s‖ := by rw [norm_one]; linarith
  have hδ' : 0 < √δ := Real.sqrt_pos.2 hδ
  rw [hpow, key, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_two]
  calc ‖u‖ ^ 2 * ‖s + 2‖ / (2 * ‖s‖ * ‖1 + s‖ ^ 2)
      ≤ ‖u‖ ^ 2 * (2 * ‖1 + s‖) / (2 * √δ * ‖1 + s‖ ^ 2) := by gcongr
    _ = ‖u‖ ^ 2 / (√δ * ‖1 + s‖) := by
        have : 0 < ‖1 + s‖ := by linarith
        field_simp
    _ ≤ ‖u‖ ^ 2 / (√δ * 1) := by gcongr
    _ = ‖u‖ ^ 2 / √δ := by rw [mul_one]

/-! ### The second moment of the complex Gaussian -/

theorem integrable_sq_mul_cexp_neg_mul_sq {b : ℂ} (hb : 0 < b.re) :
    Integrable fun r : ℝ ↦ ((r ^ 2 : ℝ) : ℂ) * cexp (-b * (r : ℂ) ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := b.re) hb (s := 2) (by norm_num)
  simp_rw [Real.rpow_two] at h
  refine h.mono' (by fun_prop) (Eventually.of_forall fun r ↦ ?_)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (sq_nonneg r), norm_exp]
  apply le_of_eq
  congr 2
  rw [neg_mul, neg_re, ← ofReal_pow, re_mul_ofReal]; ring

/-- **Second moment of the complex Gaussian** (integration by parts, `Re b > 0`):
`∫₀^∞ r² e^{−br²} dr = (1/(2b)) ∫₀^∞ e^{−br²} dr`. -/
theorem integral_sq_mul_cexp_neg_mul_sq {b : ℂ} (hb : 0 < b.re) :
    ∫ r in Ioi (0 : ℝ), ((r ^ 2 : ℝ) : ℂ) * cexp (-b * (r : ℂ) ^ 2) =
      1 / (2 * b) * ∫ r in Ioi (0 : ℝ), cexp (-b * (r : ℂ) ^ 2) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  set f : ℝ → ℂ := fun r ↦ (r : ℂ) * cexp (-b * (r : ℂ) ^ 2) with hf
  set f' : ℝ → ℂ := fun r ↦
    cexp (-b * (r : ℂ) ^ 2) - 2 * b * (((r ^ 2 : ℝ) : ℂ) * cexp (-b * (r : ℂ) ^ 2)) with hf'
  have hderiv : ∀ r : ℝ, HasDerivAt f (f' r) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 r := hasDerivAt_id r |>.ofReal_comp
    have h2 : HasDerivAt (fun r : ℝ ↦ -b * (r : ℂ) ^ 2) (-b * (2 * (r : ℂ))) r := by
      have := (h1.pow 2).const_mul (-b)
      simpa using this
    have h3 := h2.cexp
    have h4 := h1.mul h3
    refine h4.congr_deriv ?_
    simp only [hf']
    push_cast
    ring
  have hint1 : Integrable fun r : ℝ ↦ cexp (-b * (r : ℂ) ^ 2) := integrable_cexp_neg_mul_sq hb
  have hint2 := integrable_sq_mul_cexp_neg_mul_sq hb
  have hf'int : Integrable f' := hint1.sub (hint2.const_mul (2 * b))
  have hfint : Integrable f := integrable_mul_cexp_neg_mul_sq hb
  have hlim : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun r _ ↦ hderiv r)
      hf'int.integrableOn hfint.integrableOn
  have hIBP := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (f := f) (f' := f') (m := 0)
    (hderiv 0).continuousAt.continuousWithinAt (fun r _ ↦ hderiv r) hf'int.integrableOn hlim
  rw [hf] at hIBP
  simp only [ofReal_zero, zero_mul, sub_zero] at hIBP
  rw [hf', integral_sub hint1.integrableOn (hint2.const_mul _).integrableOn,
    integral_const_mul, sub_eq_zero] at hIBP
  rw [hIBP]
  field_simp

/-- The rotated first-order correction: `∫₀^∞ e^{−((2+i)r)²} (2+i) · r²(2+i)²/(4z) dr =
(√π/2)/(8z)`. -/
theorem integral_rot_correction (z : ℂ) :
    ∫ r in Ioi (0 : ℝ), cexp (-((2 + I) * r) ^ 2) * (2 + I) *
        (((r ^ 2 : ℝ) : ℂ) * ((2 + I) ^ 2 / (2 * z)) / 2) =
      ((√π / 2 : ℝ) : ℂ) / (8 * z) := by
  set ζ : ℂ := 2 + I with hζdef
  have hb : 0 < (ζ ^ 2).re := by rw [re_two_add_I_sq]; norm_num
  have hζ0 : ζ ≠ 0 := by intro h; have := congrArg re h; simp [hζdef] at this
  have h1 : ∀ r : ℝ, cexp (-(ζ * r) ^ 2) * ζ * (((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z)) / 2) =
      ζ ^ 3 / (4 * z) * (((r ^ 2 : ℝ) : ℂ) * cexp (-(ζ ^ 2) * (r : ℂ) ^ 2)) := by
    intro r
    rw [show -(ζ * (r : ℂ)) ^ 2 = -(ζ ^ 2) * (r : ℂ) ^ 2 by ring]
    by_cases hz : z = 0
    · simp [hz]
    · field_simp
      ring
  have hg := integral_gaussian_rot
  have h2 : ∀ r : ℝ, cexp (-((2 + I) * r) ^ 2) * (2 + I) = ζ * cexp (-(ζ ^ 2) * (r : ℂ) ^ 2) := by
    intro r; rw [hζdef]; ring_nf
  simp_rw [h2] at hg
  rw [integral_const_mul] at hg
  simp_rw [h1]
  rw [integral_const_mul, integral_sq_mul_cexp_neg_mul_sq hb, ← hg]
  by_cases hz : z = 0
  · simp [hz]
  · field_simp
    ring

/-! ### `Q(z) = √(π/2)(1 − 1/(8z)) + O(1/|z|²)` -/

/-- `C₂ = ∫₀^∞ r⁴ e^{−3r²} dr`, the constant of the second-order bound `norm_Φ_rot_sub_le₂`. -/
noncomputable def rotConst₂ : ℝ := ∫ r in Ioi (0 : ℝ), r ^ 4 * Real.exp (-3 * r ^ 2)

theorem integrable_pow_four_mul_exp_neg_three_mul_sq :
    Integrable fun r : ℝ ↦ r ^ 4 * Real.exp (-3 * r ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 3) (by norm_num) (s := 4) (by norm_num)
  refine h.congr (Eventually.of_forall fun r ↦ ?_)
  simp only
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem rotConst₂_nonneg : 0 ≤ rotConst₂ :=
  setIntegral_nonneg measurableSet_Ioi fun r _ ↦ by positivity

/-- **Second-order uniform bound on the rotated integral**: for `Im z > 0`,
`|Φ(2 + i, z) − (√π/2)(1 − 1/(8z))| ≤ (75/2) C₂/|z|²`, `C₂ = ∫₀^∞ r⁴ e^{−3r²} dr`. -/
theorem norm_Φ_rot_sub_le₂ {z : ℂ} (hz : 0 < z.im) :
    ‖Φ (2 + I) z - ((√π / 2 : ℝ) : ℂ) * (1 - 1 / (8 * z))‖ ≤ 75 / 2 * rotConst₂ / ‖z‖ ^ 2 := by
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
  have hint3 : IntegrableOn (fun r : ℝ ↦ cexp (-(ζ * r) ^ 2) * ζ *
      (((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z)) / 2)) (Ioi 0) := by
    have h := ((integrable_sq_mul_cexp_neg_mul_sq hb).const_mul (ζ ^ 3 / (4 * z))).integrableOn
      (s := Ioi (0 : ℝ))
    refine h.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    simp only
    rw [show -(ζ * (r : ℂ)) ^ 2 = -(ζ ^ 2) * (r : ℂ) ^ 2 by ring]
    field_simp
    ring
  have hζn2 : ‖ζ‖ ^ 2 = 5 := norm_two_add_I_sq
  have hζn : ‖ζ‖ ≤ 3 := by nlinarith [norm_nonneg ζ]
  have hsq : (1 / 2 : ℝ) ≤ √(1 / 2 : ℝ) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hpt : ∀ r : ℝ, ‖kern ζ z r - cexp (-(ζ * r) ^ 2) * ζ +
      cexp (-(ζ * r) ^ 2) * ζ * (((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z)) / 2)‖ ≤
      75 / 2 / ‖z‖ ^ 2 * (r ^ 4 * Real.exp (-3 * r ^ 2)) := by
    intro r
    set u : ℂ := ((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z)) with hudef
    have hsplit : kern ζ z r - cexp (-(ζ * r) ^ 2) * ζ + cexp (-(ζ * r) ^ 2) * ζ * (u / 2) =
        cexp (-(ζ * r) ^ 2) * ((1 + u) ^ (-(1 / 2 : ℂ)) - 1 + u / 2) * ζ := by
      unfold kern; rw [← hudef]; ring
    have he : ‖cexp (-(ζ * r) ^ 2)‖ = Real.exp (-3 * r ^ 2) := by
      rw [norm_exp]
      congr 1
      rw [neg_re, mul_pow, ← ofReal_pow, re_mul_ofReal, re_two_add_I_sq]; ring
    have hp : ‖u‖ = r ^ 2 * (5 / (2 * ‖z‖)) := by
      rw [hudef, norm_mul, norm_real, Real.norm_of_nonneg (sq_nonneg r), norm_div, norm_mul,
        norm_pow, hζn2]
      simp
    have hc := norm_cpow_neg_half_sub_one_add_le (by norm_num : (0 : ℝ) < 1 / 2)
      (rot_bound hz (r ^ 2) (sq_nonneg r))
    rw [← hudef, hp] at hc
    have hA : 0 ≤ (r ^ 2 * (5 / (2 * ‖z‖))) ^ 2 := by positivity
    have hc' : (r ^ 2 * (5 / (2 * ‖z‖))) ^ 2 / √(1 / 2) ≤ (r ^ 2 * (5 / (2 * ‖z‖))) ^ 2 / (1 / 2) :=
      div_le_div_of_nonneg_left hA (by norm_num) hsq
    rw [hsplit, norm_mul, norm_mul, he]
    calc Real.exp (-3 * r ^ 2) * ‖(1 + u) ^ (-(1 / 2 : ℂ)) - 1 + u / 2‖ * ‖ζ‖
        ≤ Real.exp (-3 * r ^ 2) * ((r ^ 2 * (5 / (2 * ‖z‖))) ^ 2 / (1 / 2)) * 3 := by
          gcongr; exact hc.trans hc'
      _ = 75 / 2 / ‖z‖ ^ 2 * (r ^ 4 * Real.exp (-3 * r ^ 2)) := by field_simp; ring
  have hint12 : IntegrableOn (fun r ↦ kern ζ z r - cexp (-(ζ * r) ^ 2) * ζ) (Ioi 0) :=
    hint1.sub hint2
  have hgauss := integral_gaussian_rot
  have hcorr := integral_rot_correction z
  have htarget : ((√π / 2 : ℝ) : ℂ) * (1 - 1 / (8 * z)) =
      (∫ r in Ioi (0 : ℝ), cexp (-(ζ * r) ^ 2) * ζ) -
        ∫ r in Ioi (0 : ℝ), cexp (-(ζ * r) ^ 2) * ζ *
          (((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z)) / 2) := by
    rw [hζdef, hgauss, hcorr]; ring
  unfold Φ
  rw [htarget, show ∀ a b c : ℂ, a - (b - c) = a - b + c from fun a b c ↦ by ring,
    ← integral_sub hint1 hint2, ← integral_add hint12 hint3]
  calc ‖∫ r in Ioi 0, (kern ζ z r - cexp (-(ζ * r) ^ 2) * ζ +
          cexp (-(ζ * r) ^ 2) * ζ * (((r ^ 2 : ℝ) : ℂ) * (ζ ^ 2 / (2 * z)) / 2))‖
      ≤ ∫ r in Ioi 0, 75 / 2 / ‖z‖ ^ 2 * (r ^ 4 * Real.exp (-3 * r ^ 2)) :=
        norm_integral_le_of_norm_le
          (integrable_pow_four_mul_exp_neg_three_mul_sq.integrableOn.const_mul _)
          (Eventually.of_forall hpt)
    _ = 75 / 2 * rotConst₂ / ‖z‖ ^ 2 := by rw [integral_const_mul, rotConst₂]; ring

/-- **Second-order uniform large-argument asymptotics of `K₀`** off the real axis (DLMF 10.40.2
with two terms, up to `|arg z| = π` from either side):
`|z^{1/2} e^z K₀(z) − √(π/2)(1 − 1/(8z))| ≤ C/|z|²` for `Im z ≠ 0`, `C = (75/2)√2 C₂`. -/
theorem norm_besselK₀Q_sub_le₂ {z : ℂ} (hz : z.im ≠ 0) :
    ‖besselK₀Q z - ((√(π / 2) : ℝ) : ℂ) * (1 - 1 / (8 * z))‖ ≤
      75 / 2 * √2 * rotConst₂ / ‖z‖ ^ 2 := by
  have hc : ((√(π / 2) : ℝ) : ℂ) = (√2 : ℂ) * ((√π / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_div' π (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (0 : ℝ) < √2 := by positivity
    push_cast
    field_simp
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast; ring
  have hup : ∀ z : ℂ, 0 < z.im →
      ‖besselK₀Q z - ((√(π / 2) : ℝ) : ℂ) * (1 - 1 / (8 * z))‖ ≤
        75 / 2 * √2 * rotConst₂ / ‖z‖ ^ 2 := by
    intro z hz
    have hs : z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr hz.ne')
    have hQ : besselK₀Q z = √2 * Φ (2 + I) z := by
      rw [besselK₀Q, mul_right_comm, cpow_mul_besselK₀_eq hs, Φ_one_eq_rot (Or.inr hz),
        mul_right_comm, mul_assoc (√2 : ℂ), ← exp_add, neg_add_cancel, exp_zero, mul_one]
    rw [hQ, hc, mul_assoc, ← mul_sub, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc √2 * ‖Φ (2 + I) z - ((√π / 2 : ℝ) : ℂ) * (1 - 1 / (8 * z))‖
        ≤ √2 * (75 / 2 * rotConst₂ / ‖z‖ ^ 2) := by
          gcongr; exact norm_Φ_rot_sub_le₂ hz
      _ = 75 / 2 * √2 * rotConst₂ / ‖z‖ ^ 2 := by ring
  rcases hz.lt_or_gt with h | h
  · have hs : conj z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr (by simp; linarith))
    have h' := hup (conj z) (by simp; linarith)
    have hq := besselK₀Q_conj hs
    rw [conj_conj] at hq
    have hconj : ((√(π / 2) : ℝ) : ℂ) * (1 - 1 / (8 * z)) =
        conj (((√(π / 2) : ℝ) : ℂ) * (1 - 1 / (8 * conj z))) := by
      simp only [map_mul, map_sub, map_one, map_div₀, conj_ofReal, conj_conj, map_ofNat]
    rw [hq, hconj, ← map_sub, Complex.norm_conj]
    simpa [Complex.norm_conj] using h'
  · exact hup z h

/-! ### `F(w) = −(2i/π)w + O(1/|w|)` -/

/-- The algebra behind the cancellation of the `1/(8w)` terms in `Q(w)Q(−w)`. -/
theorem norm_mul_sub_sq_le {cc w e₁ e₂ : ℂ} {K : ℝ} (hK : 0 ≤ K) (h1 : 1 ≤ ‖w‖)
    (ha : ‖e₁‖ ≤ K / ‖w‖ ^ 2) (hb : ‖e₂‖ ≤ K / ‖w‖ ^ 2) :
    ‖(cc * (1 - 1 / (8 * w)) + e₁) * (cc * (1 + 1 / (8 * w)) + e₂) - cc ^ 2‖ ≤
      (‖cc‖ ^ 2 / 64 + 4 * ‖cc‖ * K + K ^ 2) / ‖w‖ ^ 2 := by
  have hwn : 0 < ‖w‖ := by linarith
  have hw2 : 1 ≤ ‖w‖ ^ 2 := by nlinarith
  set x : ℂ := 1 / (8 * w) with hxdef
  have hinv : ‖x‖ ≤ 1 := by
    rw [hxdef, norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_le_one (by positivity)]
    linarith
  have hm : ‖(1 : ℂ) - x‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
  have hp : ‖(1 : ℂ) + x‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
  have hsq : ‖x ^ 2‖ = 1 / 64 / ‖w‖ ^ 2 := by
    rw [hxdef, norm_pow, norm_div, norm_one, norm_mul, Complex.norm_ofNat]; field_simp; ring
  have he12 : ‖e₁ * e₂‖ ≤ K ^ 2 / ‖w‖ ^ 2 := by
    rw [norm_mul]
    calc ‖e₁‖ * ‖e₂‖ ≤ K / ‖w‖ ^ 2 * (K / ‖w‖ ^ 2) := by gcongr
      _ ≤ K / ‖w‖ ^ 2 * K := by
          gcongr; exact div_le_self hK hw2
      _ = K ^ 2 / ‖w‖ ^ 2 := by ring
  have heq : (cc * (1 - x) + e₁) * (cc * (1 + x) + e₂) - cc ^ 2 =
      -cc ^ 2 * x ^ 2 + cc * (1 - x) * e₂ + cc * (1 + x) * e₁ + e₁ * e₂ := by ring
  have t1 : ‖-cc ^ 2 * x ^ 2‖ = ‖cc‖ ^ 2 * (1 / 64 / ‖w‖ ^ 2) := by
    rw [norm_mul, norm_neg, norm_pow, hsq]
  have t2 : ‖cc * (1 - x) * e₂‖ ≤ ‖cc‖ * 2 * (K / ‖w‖ ^ 2) := by
    rw [norm_mul, norm_mul]; gcongr
  have t3 : ‖cc * (1 + x) * e₁‖ ≤ ‖cc‖ * 2 * (K / ‖w‖ ^ 2) := by
    rw [norm_mul, norm_mul]; gcongr
  rw [heq]
  calc ‖-cc ^ 2 * x ^ 2 + cc * (1 - x) * e₂ + cc * (1 + x) * e₁ + e₁ * e₂‖
      ≤ ‖-cc ^ 2 * x ^ 2 + cc * (1 - x) * e₂ + cc * (1 + x) * e₁‖ + ‖e₁ * e₂‖ := norm_add_le _ _
    _ ≤ ‖-cc ^ 2 * x ^ 2‖ + ‖cc * (1 - x) * e₂‖ + ‖cc * (1 + x) * e₁‖ + ‖e₁ * e₂‖ := by
        gcongr; exact norm_add₃_le
    _ ≤ ‖cc‖ ^ 2 * (1 / 64 / ‖w‖ ^ 2) + ‖cc‖ * 2 * (K / ‖w‖ ^ 2) + ‖cc‖ * 2 * (K / ‖w‖ ^ 2) +
          K ^ 2 / ‖w‖ ^ 2 := by
        rw [t1]; gcongr
    _ = (‖cc‖ ^ 2 / 64 + 4 * ‖cc‖ * K + K ^ 2) / ‖w‖ ^ 2 := by ring

/-- The `O(1/|w|)` bound on the open upper half-plane for large `|w|`. -/
theorem exists_norm_gapF_add_le_of_im_pos :
    ∃ C R : ℝ, 1 ≤ R ∧ ∀ w : ℂ, 0 < w.im → R ≤ ‖w‖ → ‖gapF w + 2 * I / π * w‖ ≤ C / ‖w‖ := by
  set K : ℝ := 75 / 2 * √2 * rotConst₂ with hKdef
  set c : ℝ := √(π / 2) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hK : 0 ≤ K := by have := rotConst₂_nonneg; positivity
  set B : ℝ := c ^ 2 / 64 + 4 * c * K + K ^ 2 with hBdef
  have hB : 0 ≤ B := by positivity
  refine ⟨4 * B / (π * c ^ 2), max 1 (2 * B / c ^ 2), le_max_left _ _, fun w hw hR ↦ ?_⟩
  set cc : ℂ := ((c : ℝ) : ℂ) with hccdef
  have hcc : cc ^ 2 = (π : ℂ) / 2 := by
    rw [hccdef, ← ofReal_pow, hcdef, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hccn : ‖cc‖ = c := by rw [hccdef, norm_real, Real.norm_of_nonneg hc.le]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 : 1 ≤ ‖w‖ := le_trans (le_max_left _ _) hR
  have h2 : 2 * B / c ^ 2 ≤ ‖w‖ := le_trans (le_max_right _ _) hR
  have hw2 : ‖w‖ ≤ ‖w‖ ^ 2 := by nlinarith
  set a := besselK₀Q w
  set b := besselK₀Q (-w)
  set e₁ := a - cc * (1 - 1 / (8 * w)) with he₁
  set e₂ := b - cc * (1 + 1 / (8 * w)) with he₂
  have ha : ‖e₁‖ ≤ K / ‖w‖ ^ 2 := norm_besselK₀Q_sub_le₂ (z := w) hw.ne'
  have hb : ‖e₂‖ ≤ K / ‖w‖ ^ 2 := by
    have := norm_besselK₀Q_sub_le₂ (z := -w) (by simp [hw.ne'])
    rw [norm_neg] at this
    rw [he₂, show cc * (1 + 1 / (8 * w)) = ((√(π / 2) : ℝ) : ℂ) * (1 - 1 / (8 * -w)) by
      rw [hccdef, hcdef]; ring]
    exact this
  set P := a * b with hPdef
  have hPc : ‖P - cc ^ 2‖ ≤ B / ‖w‖ ^ 2 := by
    have := norm_mul_sub_sq_le (cc := cc) hK h1 ha hb
    rw [hccn, he₁, he₂, add_sub_cancel, add_sub_cancel] at this
    exact this
  have hPn : c ^ 2 / 2 ≤ ‖P‖ := by
    have hsmall : B / ‖w‖ ^ 2 ≤ c ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h2
      nlinarith
    have := norm_sub_norm_le (cc ^ 2) P
    rw [norm_sub_rev, norm_pow, hccn] at this
    linarith
  have hP0 : P ≠ 0 := by
    intro h; rw [h, norm_zero] at hPn; nlinarith
  have hIw : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hw0
  have hF : gapF w = -I * w / P := by
    rw [gapF_eq hw, hPdef, besselK₀Q_mul_neg hw, div_mul_cancel_right₀ hIw, one_div]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hform : gapF w + 2 * I / π * w = I * w * (2 * (P - cc ^ 2)) / (π * P) := by
    rw [hF, hcc]; field_simp; ring
  rw [hform, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, one_mul, Complex.norm_two]
  calc ‖w‖ * (2 * ‖P - cc ^ 2‖) / (π * ‖P‖)
      ≤ ‖w‖ * (2 * (B / ‖w‖ ^ 2)) / (π * (c ^ 2 / 2)) := by gcongr
    _ = 4 * B / (π * c ^ 2) / ‖w‖ := by field_simp; ring

theorem continuousOn_gapF_add :
    ContinuousOn (fun w ↦ gapF w + 2 * I / π * w) {w : ℂ | 0 ≤ w.im} :=
  continuousOn_gapF'.add (continuousOn_const.mul continuousOn_id)

/-- **`F(w) = −(2i/π)w + O(1/|w|)` uniformly on the closed upper half-plane for `|w| ≥ 1`**
(stated twice in the proof of Lemma `lem:gap-monotone`; the Lean proof of the lemma does not need
it). Off the real axis and for large `|w|` from
`Q(z) = √(π/2)(1 − 1/(8z)) + O(1/|z|²)` (`norm_besselK₀Q_sub_le₂`), on the real axis by
continuity of `F` on the closed half-plane, and for `1 ≤ |w| ≤ R` by compactness.

v3: lem:gap-monotone, l. 1512; l. 1541–1542; l. 1554–1555 -/
theorem norm_gapF_add_le :
    ∃ C : ℝ, ∀ w : ℂ, 0 ≤ w.im → 1 ≤ ‖w‖ → ‖gapF w + 2 * I / π * w‖ ≤ C / ‖w‖ := by
  obtain ⟨C, R, hR1, hC⟩ := exists_norm_gapF_add_le_of_im_pos
  set G : ℂ → ℂ := fun w ↦ gapF w + 2 * I / π * w with hGdef
  -- large `|w|`, closed half-plane: approach `w` from `w + it`, `t → 0⁺`
  have hbig : ∀ w : ℂ, 0 ≤ w.im → R ≤ ‖w‖ → ‖G w‖ ≤ C / ‖w‖ := by
    intro w hw hRw
    have hwn : 0 < ‖w‖ := lt_of_lt_of_le (by linarith) hRw
    have hpath : Tendsto (fun t : ℝ ↦ w + t * I) (𝓝[>] 0) (𝓝[{v : ℂ | 0 ≤ v.im}] w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ ↦ w + t * I) (𝓝 0) (𝓝 (w + ((0 : ℝ) : ℂ) * I)) :=
          (by fun_prop : Continuous fun t : ℝ ↦ w + t * I).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        show 0 ≤ (w + t * I).im
        simp; linarith
    have hlim : Tendsto (fun t : ℝ ↦ ‖G (w + t * I)‖) (𝓝[>] 0) (𝓝 ‖G w‖) :=
      ((continuousOn_gapF_add w hw).tendsto.comp hpath).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have him : 0 < (w + t * I).im := by simp; linarith
    have hnorm : ‖w‖ ≤ ‖w + t * I‖ := by
      rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq (norm_nonneg (w + t * I))]
      refine Real.sqrt_le_sqrt ?_
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp; nlinarith
    calc ‖G (w + t * I)‖ ≤ C / ‖w + t * I‖ := hC _ him (hRw.trans hnorm)
      _ ≤ C / ‖w‖ := by
          have hC0 : 0 ≤ C := by
            have := (norm_nonneg _).trans (hC _ him (hRw.trans hnorm))
            exact (div_nonneg_iff.1 this).elim (fun h ↦ h.1) fun h ↦ by
              have : 0 < ‖w + t * I‖ := lt_of_lt_of_le hwn hnorm
              linarith [h.2]
          gcongr
  -- `1 ≤ |w| ≤ R`: compactness
  set S : Set ℂ := {w | 0 ≤ w.im} ∩ {w | 1 ≤ ‖w‖} ∩ closedBall 0 R with hSdef
  have hScpt : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_closedBall.subset
      inter_subset_right)
    refine ((isClosed_le continuous_const continuous_im).inter
      (isClosed_le continuous_const continuous_norm)).inter isClosed_closedBall
  obtain ⟨M, hM⟩ := hScpt.exists_bound_of_continuousOn
    (continuousOn_gapF_add.mono fun w hw ↦ hw.1.1)
  refine ⟨max C (max M 0 * R), fun w hw h1 ↦ ?_⟩
  have hwn : 0 < ‖w‖ := by linarith
  rcases le_or_gt R ‖w‖ with hRw | hRw
  · exact (hbig w hw hRw).trans (by gcongr; exact le_max_left _ _)
  · have hmem : w ∈ S := ⟨⟨hw, h1⟩, by rw [mem_closedBall, dist_zero_right]; exact hRw.le⟩
    calc ‖G w‖ ≤ max M 0 := (hM w hmem).trans (le_max_left _ _)
      _ ≤ max M 0 * R / ‖w‖ := by
          rw [le_div_iff₀ hwn]; gcongr
      _ ≤ max C (max M 0 * R) / ‖w‖ := by gcongr; exact le_max_right _ _

/-- **`Re F = (2/π) Im w + O(1/|w|)`** uniformly on the closed upper half-plane for `|w| ≥ 1`.

v3: lem:gap-monotone, l. 1512; l. 1541–1543 -/
theorem abs_re_gapF_sub_le :
    ∃ C : ℝ, ∀ w : ℂ, 0 ≤ w.im → 1 ≤ ‖w‖ → |(gapF w).re - 2 / π * w.im| ≤ C / ‖w‖ := by
  obtain ⟨C, hC⟩ := norm_gapF_add_le
  refine ⟨C, fun w hw h1 ↦ le_trans (le_of_eq ?_) ((abs_re_le_norm _).trans (hC w hw h1))⟩
  have h2 : (2 * I / π * w).re = -(2 / π * w.im) := by
    rw [show 2 * I / (π : ℂ) * w = ((2 / π : ℝ) : ℂ) * (I * w) by push_cast; ring, re_ofReal_mul]
    simp
  rw [add_re, h2, sub_eq_add_neg]

/-! ### `F(w) = O(1/log²|w|)` at `0` -/

/-- `Re K₀(z) ≥ −log|z| − 1` for small `z ≠ 0` in the slit plane. -/
theorem eventually_re_besselK₀_ge_slitPlane :
    ∀ᶠ z in 𝓝[slitPlane] (0 : ℂ), -Real.log ‖z‖ - 1 ≤ (besselK₀ z).re := by
  have he : Tendsto (fun z ↦ (besselK₀ z + (log (z / 2) + Real.eulerMascheroniConstant)).re)
      (𝓝[slitPlane] 0) (𝓝 0) := by
    have h := (continuous_re.tendsto 0).comp tendsto_besselK₀_add_log
    rw [zero_re] at h
    exact h
  have hγ : Real.eulerMascheroniConstant < 1 := Real.eulerMascheroniConstant_lt_two_thirds.trans
    (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [he.eventually (Ioi_mem_nhds (show (-(1 - Real.eulerMascheroniConstant) : ℝ) < 0
    by linarith)), self_mem_nhdsWithin] with z hz hzs
  have hz0 : z ≠ 0 := slitPlane_ne_zero hzs
  simp only [add_re, log_re, ofReal_re, norm_div, Complex.norm_ofNat] at hz
  rw [Real.log_div (norm_ne_zero_iff.2 hz0) two_ne_zero] at hz
  linarith

/-- `Re K₀(z) ≥ −log|z| − 1` for small `z ≠ 0` (on the negative axis `Re K₀(z) = K₀(|z|)`). -/
theorem eventually_re_besselK₀_ge :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), -Real.log ‖z‖ - 1 ≤ (besselK₀ z).re := by
  have h := eventually_re_besselK₀_ge_slitPlane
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
    rw [norm_neg] at hK
    simp only [sub_re, mul_re, ofReal_re, I_re, ofReal_im, I_im,
      besselI_zero_im_of_im_eq_zero hs.2]
    simpa using hK

/-- `Re(K₀(z) + iπI₀(z)) ≥ −log|z| − 2` for small `z ≠ 0`. -/
theorem eventually_re_besselK₀_add_ge :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), -Real.log ‖z‖ - 2 ≤ (besselK₀ z + π * I * besselI 0 z).re := by
  have hI : Tendsto (fun z ↦ π * (besselI 0 z).im) (𝓝[≠] 0) (𝓝 (π * 0)) := by
    have h := (differentiable_besselI_zero.continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    have := ((continuous_im.tendsto _).comp h).const_mul π
    simpa [besselI_zero_zero] using this
  filter_upwards [eventually_re_besselK₀_ge, hI.eventually (Iio_mem_nhds
    (show π * 0 < 1 by simp))] with z h1 h2
  simp only [add_re, mul_re, mul_im, ofReal_re, I_re, ofReal_im, I_im]
  nlinarith

/-- **`F(w) = O(1/log²|w|)` at `0`**: `|F(w)| ≤ 4/log²|w|` for `0 < |w| < δ` (all such `w`, in
particular those of the closed upper half-plane).

v3-note: v3 states `Re F(w) = O(1/log²|w|)` as `w → 0` in the closed upper half-plane; the bound
holds for `|F|` and in a full punctured neighbourhood of `0`.

v3: lem:gap-monotone, l. 1512; l. 1556 -/
theorem norm_gapF_le_log_sq :
    ∃ δ > 0, ∀ w : ℂ, w ≠ 0 → ‖w‖ < δ → ‖gapF w‖ ≤ 4 / Real.log ‖w‖ ^ 2 := by
  have hlog : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 4 ≤ -Real.log ‖z‖ := by
    have h1 : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[≠] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
        exact norm_pos_iff.2 hz
    exact (tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp h1)).eventually_ge_atTop 4
  have h := eventually_re_besselK₀_ge.and (eventually_re_besselK₀_add_ge.and hlog)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun w hw0 hw ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h (show dist w 0 < δ by simpa using hw) hw0
  set L := -Real.log ‖w‖ with hL
  have hA : L / 2 ≤ ‖besselK₀ w‖ := by linarith [re_le_norm (besselK₀ w)]
  have hB : L / 2 ≤ ‖besselK₀ w + π * I * besselI 0 w‖ := by
    linarith [re_le_norm (besselK₀ w + π * I * besselI 0 w)]
  have hP : L ^ 2 / 4 ≤ ‖besselK₀ w * (besselK₀ w + π * I * besselI 0 w)‖ := by
    rw [norm_mul]
    have := mul_le_mul hA hB (by linarith) (norm_nonneg _)
    nlinarith
  have hL2 : 0 < L ^ 2 / 4 := by nlinarith
  have hF : gapF w = (besselK₀ w * (besselK₀ w + π * I * besselI 0 w))⁻¹ := by
    simp [gapF, hw0]
  rw [hF, norm_inv, show Real.log ‖w‖ ^ 2 = L ^ 2 by rw [hL]; ring]
  calc ‖besselK₀ w * (besselK₀ w + π * I * besselI 0 w)‖⁻¹ ≤ (L ^ 2 / 4)⁻¹ :=
        inv_anti₀ hL2 hP
    _ = 4 / L ^ 2 := by field_simp

/-- **`Re F(w) = O(1/log²|w|)` as `w → 0`** in the closed upper half-plane, with constant `4`.

v3: lem:gap-monotone, l. 1512; l. 1556 -/
theorem abs_re_gapF_le_log_sq :
    ∃ δ > 0, ∀ w : ℂ, 0 ≤ w.im → w ≠ 0 → ‖w‖ < δ → |(gapF w).re| ≤ 4 / Real.log ‖w‖ ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := norm_gapF_le_log_sq
  exact ⟨δ, hδ, fun w _ hw0 hw ↦ (abs_re_le_norm _).trans (h w hw0 hw)⟩

end K3Atoms.BesselK0Estimates
