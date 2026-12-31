module

public import Mathlib

/-!
# The tails of the trajectory `ℓ_c`: explicit inequalities

Supports arXiv:2608.12191v4: the tail lemma `lem:lg-tail` behind Lemma `lem:det-lg-eff`: beyond `|ξ| ≈ 40` the trajectory of
`f dξ²`, `f = ξ³ + ξ`, through `ξ = 0.53 i` is controlled in the variable
`w = G(ξ) = (2/5) χ^{5/2} + c_k χ^{1/2}`, and each of the two tails of
`V = ∫ |ψ| dt` is at most `5.2 × 10⁻⁵`.

Here `c` stands for `χ^{1/2}` (so `χ = c²`), and at the `S₂` end `ζ = e^{2πi/5}`, so `ζ⁵ = 1`,
`ξ = ζ² χ`, `c₂ = ζ`.

* `Gprime_sq_S0`, `Gprime_sq_S2`: `G′² = f + 1/(4ξ)` at both ends, so `dw/dt = ±√(1 + e)`,
  `e = 1/(4ξf)`;
* `G_eq_kappa`, `norm_kappa`: `w = (2/5) χ^{5/2} (1 + κ)` with `|κ| = (5/2)|ξ|⁻²`;
* `norm_e_le`: `|e| ≤ q²/(4(1 − q))` for `|ξ| ≥ R > 1`, `q = R⁻²`;
* `norm_psi_le`: `|ψ(ξ)| ≤ K_ψ |ξ|⁻⁵`, `K_ψ = (21 + 6q + 5q²)/(16(1 − q)³)`;
* `re_ne_zero_of_sq`, `branch_bounds`: if `h² = 1 + e` with `|e| < 1`, then `Re h ≠ 0`, and if
  `Re h > 0`, then `|h − 1| ≤ |e|` and `Re h ≥ 1 − |e|`;
* `tail_T1_S0`, `tail_T1_S2`, `tail_T2`, `Ieta_le_two`, `tail_T3`: the numerical conditions of
  the lemma at the certified values (`S₀`: `R₁ ≤ 40.0433`, `W₀ ≥ 4075.16`; `S₂`:
  `R₁ ≤ 40.1021`, `W₀ ≥ 4085.72`; both `R₁ ≥ 40`, `I₀ ≤ 0.51`), the last being the bound
  `5.2 × 10⁻⁵` on each tail.

* `tail_rpow_integral`, `tail_pow_integral`, `tail_integral_two`, `tail_integral_eight_fifths`:
  `∫₀^∞ (W₀ + κs)^{−p} ds = W₀^{1−p}/((p − 1)κ)` for `p > 1`, `W₀, κ > 0`, in particular the
  integrals with `p = 2` and `p = 8/5` and `κ = 1 − η₀` used in (T3) and in `I_η`, and the tails
  `c^j W₀^{1−j}/((j − 1)(1 − η₀))` of the higher Liouville–Green integrands
  (`p = j`, effective constants of `thm:det-lg`(ii)).

The continuity argument that keeps the trajectory in the tail region is elementary and is proved
in the paper, not here.
-/

@[expose] public section

namespace K3Atoms.DetLGTail

open Complex

/-! ### Algebra of `G` -/

/-- `S₀`: with `ξ = c²`, `(c³ + 1/(2c))² = ξ³ + ξ + 1/(4ξ)`. -/
theorem Gprime_sq_S0 {c : ℂ} (hc : c ≠ 0) :
    (c ^ 3 + 1 / (2 * c)) ^ 2 = (c ^ 2) ^ 3 + c ^ 2 + 1 / (4 * c ^ 2) := by
  field_simp
  ring

/-- `S₂`: with `ζ⁵ = 1`, `χ = c²`, `ξ = ζ²χ` and `G′(ξ) = ζ⁻²(c³ + ζ/(2c)) = ζ³(c³ + ζ/(2c))`,
`G′² = ξ³ + ξ + 1/(4ξ)`. -/
theorem Gprime_sq_S2 {c ζ : ℂ} (hc : c ≠ 0) (hζ : ζ ^ 5 = 1) :
    (ζ ^ 3 * (c ^ 3 + ζ / (2 * c))) ^ 2
      = (ζ ^ 2 * c ^ 2) ^ 3 + ζ ^ 2 * c ^ 2 + 1 / (4 * (ζ ^ 2 * c ^ 2)) := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; norm_num at hζ
  field_simp
  linear_combination (4 * (ζ ^ 5 + 1) + 16 * ζ ^ 4 * c ^ 4) * hζ

/-- `w = (2/5)c⁵ + c_k c = (2/5)c⁵(1 + κ)` with `κ = (5/2) c_k c⁻⁴`. -/
theorem G_eq_kappa {c ck : ℂ} (hc : c ≠ 0) :
    2 / 5 * c ^ 5 + ck * c = 2 / 5 * c ^ 5 * (1 + 5 / 2 * ck / c ^ 4) := by
  field_simp

/-- `|κ| = (5/2)|ξ|⁻²` when `|c_k| = 1` and `ξ = ε c²` with `|ε| = 1`. -/
theorem norm_kappa {c ck ε : ℂ} (hck : ‖ck‖ = 1) (hε : ‖ε‖ = 1) :
    ‖5 / 2 * ck / c ^ 4‖ = 5 / 2 * ‖ε * c ^ 2‖⁻¹ ^ 2 := by
  rw [norm_div, norm_mul, norm_mul, hck, hε, norm_pow, norm_pow]
  have : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by
    rw [norm_div]; simp
  rw [this]
  ring

/-! ### Size of `e` and of `ψ` -/

/-- `|e| ≤ q²/(4(1 − q))`, `e = 1/(4ξ(ξ³ + ξ))`, for `|ξ| ≥ R > 1`, `q = R⁻²`. -/
theorem norm_e_le {ξ : ℂ} {R : ℝ} (hR : 1 < R) (hξ : R ≤ ‖ξ‖) :
    ‖1 / (4 * ξ * (ξ ^ 3 + ξ))‖ ≤ (R⁻¹ ^ 2) ^ 2 / (4 * (1 - R⁻¹ ^ 2)) := by
  set r := ‖ξ‖ with hr
  have hr1 : 1 < r := lt_of_lt_of_le hR hξ
  have hr0 : 0 < r := by linarith
  have hlow : r ^ 3 - r ≤ ‖ξ ^ 3 + ξ‖ := by
    have h := norm_sub_norm_le (ξ ^ 3) (-ξ)
    simp only [sub_neg_eq_add, norm_neg, norm_pow] at h
    linarith
  have hpos : 0 < r ^ 3 - r := by nlinarith [mul_pos hr0 (by nlinarith : (0 : ℝ) < r ^ 2 - 1)]
  have hn : ‖1 / (4 * ξ * (ξ ^ 3 + ξ))‖ = 1 / (4 * r * ‖ξ ^ 3 + ξ‖) := by
    rw [norm_div, norm_mul, norm_mul]; simp [hr]
  rw [hn]
  have hR0 : 0 < R := by linarith
  have step1 : 1 / (4 * r * ‖ξ ^ 3 + ξ‖) ≤ 1 / (4 * r * (r ^ 3 - r)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 4 * r)
    linarith
  refine step1.trans ?_
  have hq : R⁻¹ ^ 2 < 1 := by
    have : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    have h0 : 0 ≤ R⁻¹ := by positivity
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
  have hRr : R ^ 2 ≤ r ^ 2 := by nlinarith
  field_simp
  have hR1 : 1 ≤ R ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hRr) (by nlinarith : (0 : ℝ) ≤ r ^ 2 + R ^ 2 - 1)]

/-- `|ψ(ξ)| ≤ K_ψ |ξ|⁻⁵`, `ψ = −(21ξ⁴ + 6ξ² + 5)/(16ξ³(ξ² + 1)³)`, `K_ψ` at `q = R⁻²`. -/
theorem norm_psi_le {ξ : ℂ} {R : ℝ} (hR : 1 < R) (hξ : R ≤ ‖ξ‖) :
    ‖-(21 * ξ ^ 4 + 6 * ξ ^ 2 + 5) / (16 * ξ ^ 3 * (ξ ^ 2 + 1) ^ 3)‖
      ≤ (21 + 6 * R⁻¹ ^ 2 + 5 * (R⁻¹ ^ 2) ^ 2) / (16 * (1 - R⁻¹ ^ 2) ^ 3) * ‖ξ‖⁻¹ ^ 5 := by
  set r := ‖ξ‖ with hr
  have hr1 : 1 < r := lt_of_lt_of_le hR hξ
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hnum : ‖21 * ξ ^ 4 + 6 * ξ ^ 2 + 5‖ ≤ 21 * r ^ 4 + 6 * r ^ 2 + 5 := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    simp [norm_pow, hr]
  have hden : r ^ 2 - 1 ≤ ‖ξ ^ 2 + 1‖ := by
    have h := norm_sub_norm_le (ξ ^ 2) (-1)
    simp only [sub_neg_eq_add, norm_neg, norm_one, norm_pow] at h
    linarith
  have hd0 : 0 < r ^ 2 - 1 := by nlinarith
  have hq : R⁻¹ ^ 2 < 1 := by
    have : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    have h0 : 0 ≤ R⁻¹ := by positivity
    nlinarith
  have hs : r⁻¹ ^ 2 ≤ R⁻¹ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ hR0 hξ) 2
  have hs0 : 0 ≤ r⁻¹ ^ 2 := by positivity
  have hn : ‖-(21 * ξ ^ 4 + 6 * ξ ^ 2 + 5) / (16 * ξ ^ 3 * (ξ ^ 2 + 1) ^ 3)‖
      = ‖21 * ξ ^ 4 + 6 * ξ ^ 2 + 5‖ / (16 * r ^ 3 * ‖ξ ^ 2 + 1‖ ^ 3) := by
    rw [norm_div, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow]
    norm_num [hr]
  rw [hn]
  calc ‖21 * ξ ^ 4 + 6 * ξ ^ 2 + 5‖ / (16 * r ^ 3 * ‖ξ ^ 2 + 1‖ ^ 3)
      ≤ (21 * r ^ 4 + 6 * r ^ 2 + 5) / (16 * r ^ 3 * (r ^ 2 - 1) ^ 3) := by
        apply div_le_div₀ (by positivity) hnum (by positivity)
        have := pow_le_pow_left₀ hd0.le hden 3
        have h' : (0 : ℝ) < 16 * r ^ 3 := by positivity
        nlinarith
    _ = (21 + 6 * r⁻¹ ^ 2 + 5 * (r⁻¹ ^ 2) ^ 2) / (16 * (1 - r⁻¹ ^ 2) ^ 3) * r⁻¹ ^ 5 := by
        have : r ^ 2 - 1 ≠ 0 := hd0.ne'
        have : 1 - r⁻¹ ^ 2 ≠ 0 := by
          have : r⁻¹ ^ 2 < 1 := lt_of_le_of_lt hs hq
          linarith
        field_simp
    _ ≤ (21 + 6 * R⁻¹ ^ 2 + 5 * (R⁻¹ ^ 2) ^ 2) / (16 * (1 - R⁻¹ ^ 2) ^ 3) * r⁻¹ ^ 5 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h2 : 0 < 1 - R⁻¹ ^ 2 := by linarith
        apply div_le_div₀ (by positivity) (by nlinarith) (by positivity)
        have h1 : 1 - R⁻¹ ^ 2 ≤ 1 - r⁻¹ ^ 2 := by linarith
        have := pow_le_pow_left₀ h2.le h1 3
        linarith

/-! ### The branch of `√(1 + e)` -/

/-- If `h² = 1 + e` and `|e| < 1`, then `Re h ≠ 0`. -/
theorem re_ne_zero_of_sq {h e : ℂ} (hsq : h ^ 2 = 1 + e) (he : ‖e‖ < 1) : h.re ≠ 0 := by
  intro h0
  have hre : (h ^ 2).re = -h.im ^ 2 := by
    rw [pow_two, mul_re, h0]; ring
  have : (1 + e).re ≤ 0 := by rw [← hsq, hre]; nlinarith
  have hle : |e.re| ≤ ‖e‖ := abs_re_le_norm e
  simp only [add_re, one_re] at this
  have := neg_abs_le e.re
  linarith

/-- If `h² = 1 + e` and `Re h > 0`, then `|h − 1| ≤ |e|` and `Re h ≥ 1 − |e|`. -/
theorem branch_bounds {h e : ℂ} (hsq : h ^ 2 = 1 + e) (hpos : 0 < h.re) :
    ‖h - 1‖ ≤ ‖e‖ ∧ 1 - ‖e‖ ≤ h.re := by
  have hfac : (h - 1) * (h + 1) = e := by linear_combination hsq
  have hp1 : 1 ≤ ‖h + 1‖ := by
    have := re_le_norm (h + 1)
    simp only [add_re, one_re] at this
    linarith
  have h1 : ‖h - 1‖ ≤ ‖e‖ := by
    rw [← hfac, norm_mul]
    have : 0 ≤ ‖h - 1‖ := norm_nonneg _
    nlinarith
  refine ⟨h1, ?_⟩
  have := abs_re_le_norm (h - 1)
  simp only [sub_re, one_re] at this
  have := neg_abs_le (h.re - 1)
  linarith

/-! ### The numerical conditions at the certified values -/

/-- `η₀ = q²/(4(1 − q))`. -/
noncomputable def eta0 (q : ℝ) : ℝ := q ^ 2 / (4 * (1 - q))

/-- `K_ψ = (21 + 6q + 5q²)/(16(1 − q)³)`. -/
noncomputable def Kpsi (q : ℝ) : ℝ := (21 + 6 * q + 5 * q ^ 2) / (16 * (1 - q) ^ 3)

/-- The tail bound `K_ψ ((1 + 5q/2)/(5/2))² / ((1 − η₀) W₀)`. -/
noncomputable def tailBound (q W0 : ℝ) : ℝ :=
  Kpsi q * ((1 + 5 / 2 * q) / (5 / 2)) ^ 2 / ((1 - eta0 q) * W0)

theorem eta0_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 1600) : eta0 q ≤ 1 / 10 ^ 6 := by
  unfold eta0
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- **(T3)**: each tail is below `5.2 × 10⁻⁵` once `R₁ ≥ 40` (`q ≤ 1/1600`) and
`W₀ ≥ 4075`. -/
theorem tail_T3 {q W0 : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 1600) (hW : 4075 ≤ W0) :
    tailBound q W0 < 52 / 10 ^ 6 := by
  have he := eta0_le hq0 hq
  have hK : Kpsi q ≤ 13152 / 10000 := by
    unfold Kpsi
    rw [div_le_div_iff₀ (by
      have : 0 < 1 - q := by linarith
      positivity) (by norm_num)]
    have h1 : (1 - 1 / 1600 : ℝ) ^ 3 ≤ (1 - q) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    nlinarith
  have hG : ((1 + 5 / 2 * q) / (5 / 2)) ^ 2 ≤ 16051 / 100000 := by
    rw [div_pow, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  unfold tailBound
  have hKp : 0 ≤ Kpsi q := by
    unfold Kpsi
    have : 0 < 1 - q := by linarith
    positivity
  have hden : 4075 * (1 - 1 / 10 ^ 6) ≤ (1 - eta0 q) * W0 := by
    have : (1 - 1 / 10 ^ 6 : ℝ) ≤ 1 - eta0 q := by linarith
    nlinarith
  calc Kpsi q * ((1 + 5 / 2 * q) / (5 / 2)) ^ 2 / ((1 - eta0 q) * W0)
      ≤ (13152 / 10000 * (16051 / 100000)) / (4075 * (1 - 1 / 10 ^ 6)) := by
        apply div_le_div₀ (by norm_num) (mul_le_mul hK hG (by positivity) (by norm_num))
          (by norm_num) hden
    _ < 52 / 10 ^ 6 := by norm_num

/-- **(T1)**: `(5/2)W₀/(1 + 5q/2) > R₁^{5/2}`, in the squared form
`((5/2)W₀/(1 + 5q/2))² > R₁⁵`, from `40 ≤ R₁ ≤ R̄`, `W₀ ≥ W̲` and a numerical check on `(R̄, W̲)`. -/
theorem tail_T1 {R1 W0 Rmax Wmin : ℝ} (hR : 40 ≤ R1) (hR' : R1 ≤ Rmax) (hWm : 0 ≤ Wmin)
    (hW : Wmin ≤ W0) (hnum : Rmax ^ 5 < ((5 / 2) * Wmin / (1 + 5 / 2 * (1 / 1600))) ^ 2) :
    R1 ^ 5 < ((5 / 2) * W0 / (1 + 5 / 2 * R1⁻¹ ^ 2)) ^ 2 := by
  have hq : R1⁻¹ ^ 2 ≤ 1 / 1600 := by
    rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have hq0 : 0 ≤ R1⁻¹ ^ 2 := by positivity
  have h1 : (5 / 2) * Wmin / (1 + 5 / 2 * (1 / 1600)) ≤ (5 / 2) * W0 / (1 + 5 / 2 * R1⁻¹ ^ 2) := by
    apply div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
  have h2 : R1 ^ 5 ≤ Rmax ^ 5 := pow_le_pow_left₀ (by linarith) hR' 5
  have h4 := pow_le_pow_left₀ (by positivity) h1 2
  linarith

/-- (T1) at the `S₀` end: `R₁ ≤ 40.0433`, `W₀ ≥ 4075.16`. -/
theorem tail_T1_S0 {R1 W0 : ℝ} (hR : 40 ≤ R1) (hR' : R1 ≤ 400433 / 10000)
    (hW : 407516 / 100 ≤ W0) :
    R1 ^ 5 < ((5 / 2) * W0 / (1 + 5 / 2 * R1⁻¹ ^ 2)) ^ 2 :=
  tail_T1 hR hR' (by norm_num) hW (by norm_num)

/-- (T1) at the `S₂` end: `R₁ ≤ 40.1021`, `W₀ ≥ 4085.72`. -/
theorem tail_T1_S2 {R1 W0 : ℝ} (hR : 40 ≤ R1) (hR' : R1 ≤ 401021 / 10000)
    (hW : 408572 / 100 ≤ W0) :
    R1 ^ 5 < ((5 / 2) * W0 / (1 + 5 / 2 * R1⁻¹ ^ 2)) ^ 2 :=
  tail_T1 hR hR' (by norm_num) hW (by norm_num)

/-- **(T2)** at the certified values: `(2/5)(arctan((I₀ + I_η)/W₀) + arcsin(5q/2)) < π/4`
whenever `(I₀ + I_η)/W₀ ≤ 1` and `5q/2 ≤ 1/2`; here `I₀ ≤ 0.51`, `I_η ≤ 2` and `W₀ ≥ 4075`
give `(I₀ + I_η)/W₀ ≤ 1`, and `q ≤ 1/1600`. -/
theorem tail_T2 {I0 Ieta W0 q : ℝ} (hI : I0 ≤ 51 / 100) (hIe : Ieta ≤ 2) (hW : 4075 ≤ W0) (hq : q ≤ 1 / 1600) :
    2 / 5 * (Real.arctan ((I0 + Ieta) / W0) + Real.arcsin (5 / 2 * q)) < Real.pi / 4 := by
  have ha : Real.arctan ((I0 + Ieta) / W0) ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]
    apply Real.arctan_mono
    rw [div_le_one (by linarith)]; linarith
  have hs : Real.arcsin (5 / 2 * q) ≤ Real.pi / 6 := by
    have h6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
    rw [← h6]
    exact Real.arcsin_le_arcsin (by linarith)
  have := Real.pi_pos
  linarith

/-- `I_η = K_η W₀^{−3/5}/((3/5)(1 − η₀)) ≤ 2` for `W₀ ≥ 1`, `q ≤ 1/1600`, as
`K_η = ((2/5)(1 + 5q/2))^{8/5}/(4(1 − q)) ≤ 1`. -/
theorem Ieta_le_two {q W0 : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 1600) (hW : 1 ≤ W0) :
    ((2 / 5 * (1 + 5 / 2 * q)) ^ (8 / 5 : ℝ) / (4 * (1 - q))) * W0 ^ (-(3 / 5) : ℝ)
      / (3 / 5 * (1 - eta0 q)) ≤ 2 := by
  have he := eta0_le hq0 hq
  have hb : (2 / 5 * (1 + 5 / 2 * q)) ^ (8 / 5 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by nlinarith) (by norm_num)
  have hw : W0 ^ (-(3 / 5) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hW (by norm_num)
  have hw0 : 0 ≤ W0 ^ (-(3 / 5) : ℝ) := Real.rpow_nonneg (by linarith) _
  have hb0 : 0 ≤ (2 / 5 * (1 + 5 / 2 * q)) ^ (8 / 5 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hK : (2 / 5 * (1 + 5 / 2 * q)) ^ (8 / 5 : ℝ) / (4 * (1 - q)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hK0 : 0 ≤ (2 / 5 * (1 + 5 / 2 * q)) ^ (8 / 5 : ℝ) / (4 * (1 - q)) := by
    apply div_nonneg hb0; linarith
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith [mul_le_mul hK hw hw0 (by norm_num)]

/-! ### The tail integrals -/

open Set Filter Topology MeasureTheory in
/-- `∫₀^∞ (W + κs)^a ds = −W^{a+1}/((a + 1)κ)` for `a < −1`, `W, κ > 0`. -/
theorem tail_rpow_integral {W κ a : ℝ} (hW : 0 < W) (hκ : 0 < κ) (ha : a < -1) :
    ∫ s in Ioi (0 : ℝ), (W + κ * s) ^ a = -W ^ (a + 1) / ((a + 1) * κ) := by
  have ha1 : a + 1 ≠ 0 := ne_of_lt (by linarith)
  have hpos : ∀ x ∈ Ici (0 : ℝ), 0 < W + κ * x := by
    intro x hx; have : 0 ≤ x := hx; positivity
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun s => (W + κ * s) ^ (a + 1) / ((a + 1) * κ)) ((W + κ * x) ^ a) x := by
    intro x hx
    have h1 : HasDerivAt (fun s => W + κ * s) κ x := by
      simpa using ((hasDerivAt_id x).const_mul κ).const_add W
    have h2 := (h1.rpow_const (p := a + 1) (Or.inl (hpos x hx).ne')).div_const ((a + 1) * κ)
    convert h2 using 1
    field_simp
    ring_nf
  have hlim : Tendsto (fun s => (W + κ * s) ^ (a + 1) / ((a + 1) * κ)) atTop
      (𝓝 (0 / ((a + 1) * κ))) := by
    apply Tendsto.div_const
    have h1 : Tendsto (fun s : ℝ => W + κ * s) atTop atTop :=
      tendsto_atTop_add_const_left _ W (Tendsto.const_mul_atTop hκ tendsto_id)
    have h2 := tendsto_rpow_neg_atTop (y := -(a + 1)) (by linarith)
    simp only [neg_neg] at h2
    exact h2.comp h1
  have hint : IntegrableOn (fun x => (W + κ * x) ^ a) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hd
      (fun x hx => Real.rpow_nonneg (hpos x (Ioi_subset_Ici_self hx)).le _) hlim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
  simp
  ring

/-- `∫₀^∞ (W + κs)^{−p} ds = W^{1−p}/((p − 1)κ)` for `p > 1`. -/
theorem tail_pow_integral {W κ p : ℝ} (hW : 0 < W) (hκ : 0 < κ) (hp : 1 < p) :
    ∫ s in Set.Ioi (0 : ℝ), (W + κ * s) ^ (-p) = W ^ (1 - p) / ((p - 1) * κ) := by
  rw [tail_rpow_integral hW hκ (by linarith)]
  have : -p + 1 = 1 - p := by ring
  rw [this]
  have hn : (1 - p) * κ = -((p - 1) * κ) := by ring
  rw [hn, div_neg, neg_div, neg_neg]

/-- `∫₀^∞ (W₀ + (1 − η₀)s)^{−2} ds = W₀⁻¹/(1 − η₀)`. -/
theorem tail_integral_two {W0 e : ℝ} (hW : 0 < W0) (he : e < 1) :
    ∫ s in Set.Ioi (0 : ℝ), (W0 + (1 - e) * s) ^ (-(2 : ℝ)) = W0⁻¹ / (1 - e) := by
  rw [tail_pow_integral hW (by linarith) (by norm_num)]
  norm_num [Real.rpow_neg_one]

/-- `∫₀^∞ (W₀ + (1 − η₀)s)^{−8/5} ds = W₀^{−3/5}/((3/5)(1 − η₀))`. -/
theorem tail_integral_eight_fifths {W0 e : ℝ} (hW : 0 < W0) (he : e < 1) :
    ∫ s in Set.Ioi (0 : ℝ), (W0 + (1 - e) * s) ^ (-(8 / 5 : ℝ))
      = W0 ^ (-(3 / 5) : ℝ) / (3 / 5 * (1 - e)) := by
  rw [tail_pow_integral hW (by linarith) (by norm_num)]
  norm_num

end K3Atoms.DetLGTail
