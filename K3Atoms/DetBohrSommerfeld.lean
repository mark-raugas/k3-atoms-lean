module

public import Mathlib
public import K3Atoms.DetLGExt

/-!
# Corollary `cor:det-bs`: the action, the location of the zeros and the Bohr–Sommerfeld rule

Supports, in arXiv:2608.12191 (v3), eqs. `eq:lg-action`, `eq:lg-rezp` and the
elementary parts of Corollary `cor:det-bs`(a), (c), given the sector input `LGExt` (derived in
`K3Atoms.DetLGExt` from Theorem `thm:det-lg`(ii) and the reflection) and the reality of the
coefficients `K_{2k} = P_k e^{iπν_k/5}` (eq. `eq:lg-Kreal`, `LGOrder.exists_real`).

Write `a = r e^{i(3π/5 + φ)}` (`φ` the angle from the wall `arg a = 3π/5`) and
`𝖺_k = (−1)^{k+1} P_k` (`aBS`), `𝒜_N(r) = ∑_{k<N} 𝖺_k r^{ν_k}` (`action`).

## Main results

* `Zp_polar`: `Z_N(γ₊)(a) = −i ∑_{k<N} 𝖺_k r^{ν_k} e^{iν_kφ}`; hence `Zp_wall`
  (eq. `eq:lg-action`: `Z_N(γ₊)(r e^{3πi/5}) = −i𝒜_N(r)`) and `re_Zp_polar` (eq. `eq:lg-rezp`:
  `Re Z_N(γ₊)(a) = ∑ 𝖺_k r^{ν_k} sin(ν_kφ)`).
* At a zero `a` of `D` with `0 ≤ arg a ≤ 4π/5`, `|a| ≥ A` (so `Z_N(γ₊)(a) + ε = (2m+1)πi`):
  - `norm_Zp_sub_le_of_eq_zero`: `|Z_N(γ₊)(a) − (2m + 1)πi| ≤ C|a|^μ`;
  - `location_of_eq_zero` (location, Cor. `cor:det-bs`(a)):
    `|𝖺₀| r^{5/4} |sin(5φ/4)| ≤ C r^μ + |φ| ∑_{1≤k<N} |𝖺_k||ν_k| r^{ν_k}`; for `N = 1`
    (`location_of_eq_zero_one`) `|𝖺₀| r^{5/4}|sin(5φ/4)| ≤ C r^μ`;
  - `bohrSommerfeld_of_eq_zero` (the rule behind eq. `eq:lg-maslov`):
    `|𝒜_N(r) − 2π(m' + ½)| ≤ C r^μ + |φ| ∑_{k<N} |𝖺_k||ν_k| r^{ν_k}` with `m' = −m − 1`.

## Not formalized

Simplicity of the zeros and "every large `m` occurs exactly once" (Rouché on `|s − s_m| = 1` with
a Cauchy estimate for `g′`), the count eq. `eq:lg-count` (argument principle on `|a| = R`), the
asymptotic Maslov expansion eq. `eq:lg-maslov` with its `O(·)` terms, and the indicator (d).
-/

@[expose] public section

open Complex ComplexConjugate K3Atoms.SpecialValues Finset
open scoped Real

namespace K3Atoms.DetTSystem

/-- `𝖺_k = (−1)^{k+1} P_k` (eq. `eq:lg-action`).

v3: beyond (cf. cor:det-bs, l. 7785) -/
noncomputable def aBS (P : ℕ → ℝ) (k : ℕ) : ℝ := (-1) ^ (k + 1) * P k

/-- The truncated action `𝒜_N(r) = ∑_{k<N} 𝖺_k r^{ν_k}` (eq. `eq:lg-action`).

v3: beyond (cf. cor:det-bs, l. 7785) -/
noncomputable def action (P : ℕ → ℝ) (N : ℕ) (r : ℝ) : ℝ := ∑ k ∈ range N, aBS P k * r ^ nu k

theorem exp_four_pi_nu (k : ℕ) : exp (4 * π / 5 * I * (nu k : ℂ)) = -1 := by
  have h := exp_rot_nu 2 k
  rw [pow_mul, neg_one_sq, one_pow, mul_one, show (-I) ^ 2 = -1 by rw [neg_sq, I_sq]] at h
  have : 4 * π / 5 * I * (nu k : ℂ) = -(-(2 * π * I * ((2 : ℕ) : ℂ) * (nu k : ℂ) / 5)) := by
    push_cast; ring
  rw [this, Complex.exp_neg, h]; norm_num

/-- **`Z_N(γ₊)` in polar coordinates about the wall**: for `a = r e^{i(3π/5 + φ)}`,
`Z_N(γ₊)(a) = −i ∑_{k<N} 𝖺_k r^{ν_k} e^{iν_kφ}`, given `K_{2k} = P_k e^{iπν_k/5}` for `k < N`.

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem Zp_polar {K : ℕ → ℂ} {N : ℕ} (P : ℕ → ℝ)
    (hK : ∀ k < N, K k = P k * exp (π * I * nu k / 5)) {r : ℝ} (hr : 0 < r) {φ : ℝ}
    (h1 : -π < 3 * π / 5 + φ) (h2 : 3 * π / 5 + φ ≤ π) :
    Zp K N ((r : ℂ) * exp (((3 * π / 5 + φ : ℝ) : ℂ) * I)) =
      ∑ k ∈ range N, -I * aBS P k * ((r ^ nu k : ℝ) : ℂ) * exp (((nu k * φ : ℝ) : ℂ) * I) := by
  rw [Zp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [LGOrder.cpow_ray hr h1 h2, hK k (mem_range.mp hk)]
  have he : exp (π * I * nu k / 5) * exp ((((3 * π / 5 + φ) * nu k : ℝ) : ℂ) * I) =
      exp (4 * π / 5 * I * (nu k : ℂ)) * exp (((nu k * φ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hpow : ((-1 : ℂ)) ^ (k + 1) = -(-1) ^ k := by rw [pow_succ]; ring
  calc -I * (-1) ^ k * (↑(P k) * exp (↑π * I * ↑(nu k) / 5)) *
        (↑(r ^ nu k) * exp (↑((3 * π / 5 + φ) * nu k) * I))
      = -I * (-1) ^ k * ↑(P k) * ↑(r ^ nu k) * (exp (↑π * I * ↑(nu k) / 5) *
          exp (↑((3 * π / 5 + φ) * nu k) * I)) := by ring
    _ = _ := by
      rw [he, exp_four_pi_nu, aBS]; push_cast; rw [hpow]; ring

/-- **Eq. `eq:lg-action`**: on the wall, `Z_N(γ₊)(r e^{3πi/5}) = −i𝒜_N(r)`.

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem Zp_wall {K : ℕ → ℂ} {N : ℕ} (P : ℕ → ℝ)
    (hK : ∀ k < N, K k = P k * exp (π * I * nu k / 5)) {r : ℝ} (hr : 0 < r) :
    Zp K N ((r : ℂ) * exp (((3 * π / 5 + 0 : ℝ) : ℂ) * I)) = -I * action P N r := by
  have hπ := Real.pi_pos
  rw [Zp_polar P hK hr (by linarith) (by linarith), action, ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ofReal_mul]
  ring

/-- **Eq. `eq:lg-rezp`**: `Re Z_N(γ₊)(r e^{i(3π/5 + φ)}) = ∑_{k<N} 𝖺_k r^{ν_k} sin(ν_kφ)`.

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem re_Zp_polar {K : ℕ → ℂ} {N : ℕ} (P : ℕ → ℝ)
    (hK : ∀ k < N, K k = P k * exp (π * I * nu k / 5)) {r : ℝ} (hr : 0 < r) {φ : ℝ}
    (h1 : -π < 3 * π / 5 + φ) (h2 : 3 * π / 5 + φ ≤ π) :
    (Zp K N ((r : ℂ) * exp (((3 * π / 5 + φ : ℝ) : ℂ) * I))).re =
      ∑ k ∈ range N, aBS P k * r ^ nu k * Real.sin (nu k * φ) := by
  rw [Zp_polar P hK hr h1 h2, re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have : -I * (aBS P k : ℂ) * ((r ^ nu k : ℝ) : ℂ) * exp (((nu k * φ : ℝ) : ℂ) * I) =
      ((aBS P k * r ^ nu k : ℝ) : ℂ) * (-I * exp (((nu k * φ : ℝ) : ℂ) * I)) := by
    push_cast; ring
  rw [this, re_ofReal_mul, neg_mul, neg_re, mul_comm I, mul_I_re, exp_ofReal_mul_I_im]
  ring

section Zeros

variable {D : ℂ → ℂ} {K : ℕ → ℂ} {N : ℕ} {A C μ : ℝ}

/-- At a zero, `|Z_N(γ₊)(a) − (2m + 1)πi| ≤ C|a|^μ` for the integer `m` of `eq_zero_iff`.

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem norm_Zp_sub_le_of_eq_zero (hT : TSystem D) (E : LGExt D K N A C μ) {a : ℂ}
    (ha : a ≠ 0) (h0 : 0 ≤ arg a) (h1 : arg a ≤ 4 * π / 5) (hA : A ≤ ‖a‖) (hz : D a = 0) :
    ∃ m : ℤ, ‖Zp K N a - (2 * m + 1) * π * I‖ ≤ C * ‖a‖ ^ μ := by
  obtain ⟨m, hm⟩ := (eq_zero_iff hT E ha h0 h1 hA).1 hz
  refine ⟨m, ?_⟩
  have : Zp K N a - (2 * m + 1) * π * I = -E.r (ω⁻¹ * a) := by
    rw [← hm, calZp]; ring
  rw [this, norm_neg]
  exact (twoterm_bounds E ha h0 h1 hA).2

theorem polar_wall (a : ℂ) :
    a = ((‖a‖ : ℝ) : ℂ) * exp (((3 * π / 5 + (arg a - 3 * π / 5) : ℝ) : ℂ) * I) := by
  rw [show (3 * π / 5 + (arg a - 3 * π / 5) : ℝ) = arg a by ring]
  exact (norm_mul_exp_arg_mul_I a).symm

/-- **Location of the zeros** (Cor. `cor:det-bs`(a)): at a zero `a = r e^{i(3π/5 + φ)}` with
`0 ≤ arg a ≤ 4π/5`, `|a| ≥ A`,
`|𝖺₀| r^{5/4} |sin(5φ/4)| ≤ C r^μ + |φ| ∑_{1≤k<N} |𝖺_k||ν_k| r^{ν_k}`.

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem location_of_eq_zero (hT : TSystem D) (E : LGExt D K N A C μ) (hN : 1 ≤ N)
    (P : ℕ → ℝ) (hK : ∀ k < N, K k = P k * exp (π * I * nu k / 5)) {a : ℂ}
    (ha : a ≠ 0) (h0 : 0 ≤ arg a) (h1 : arg a ≤ 4 * π / 5) (hA : A ≤ ‖a‖) (hz : D a = 0) :
    |aBS P 0| * ‖a‖ ^ (5 / 4 : ℝ) * |Real.sin (5 / 4 * (arg a - 3 * π / 5))| ≤
      C * ‖a‖ ^ μ + |arg a - 3 * π / 5| *
        ∑ k ∈ (range N).erase 0, |aBS P k| * |nu k| * ‖a‖ ^ nu k := by
  have hπ := Real.pi_pos
  set r := ‖a‖ with hr
  set φ := arg a - 3 * π / 5 with hφ
  have hr0 : 0 < r := norm_pos_iff.mpr ha
  have hre := abs_re_Zp_le_of_eq_zero hT E ha h0 h1 hA hz
  have hrez : (Zp K N a).re =
      ∑ k ∈ range N, aBS P k * r ^ nu k * Real.sin (nu k * φ) := by
    conv_lhs => rw [polar_wall a]
    exact re_Zp_polar P hK hr0 (by linarith) (by linarith [arg_le_pi a])
  rw [hrez, ← Finset.add_sum_erase _ _ (mem_range.mpr hN)] at hre
  have hnu0 : nu 0 = 5 / 4 := by simp [nu]
  rw [hnu0] at hre
  have hlow : |∑ k ∈ (range N).erase 0, aBS P k * r ^ nu k * Real.sin (nu k * φ)| ≤
      |φ| * ∑ k ∈ (range N).erase 0, |aBS P k| * |nu k| * r ^ nu k := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hs := Real.abs_sin_le_abs (x := nu k * φ)
    rw [abs_mul] at hs
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
    have hp : 0 ≤ |aBS P k| * r ^ nu k := mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hr0 _).le
    calc |aBS P k| * r ^ nu k * |Real.sin (nu k * φ)| ≤ |aBS P k| * r ^ nu k * (|nu k| * |φ|) :=
          mul_le_mul_of_nonneg_left hs hp
      _ = _ := by ring
  have hlead : |aBS P 0| * r ^ (5 / 4 : ℝ) * |Real.sin (5 / 4 * φ)| =
      |aBS P 0 * r ^ (5 / 4 : ℝ) * Real.sin (5 / 4 * φ)| := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
  rw [hlead]
  have := abs_sub_abs_le_abs_sub (aBS P 0 * r ^ (5 / 4 : ℝ) * Real.sin (5 / 4 * φ))
    (-∑ k ∈ (range N).erase 0, aBS P k * r ^ nu k * Real.sin (nu k * φ))
  rw [abs_neg, sub_neg_eq_add] at this
  linarith

/-- **Location at order one**: for `N = 1`, at a zero, `|𝖺₀| r^{5/4} |sin(5φ/4)| ≤ C r^μ`.

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem location_of_eq_zero_one (hT : TSystem D) (E : LGExt D K 1 A C μ)
    (P : ℕ → ℝ) (hK : ∀ k < 1, K k = P k * exp (π * I * nu k / 5)) {a : ℂ}
    (ha : a ≠ 0) (h0 : 0 ≤ arg a) (h1 : arg a ≤ 4 * π / 5) (hA : A ≤ ‖a‖) (hz : D a = 0) :
    |aBS P 0| * ‖a‖ ^ (5 / 4 : ℝ) * |Real.sin (5 / 4 * (arg a - 3 * π / 5))| ≤ C * ‖a‖ ^ μ := by
  have h := location_of_eq_zero hT E le_rfl P hK ha h0 h1 hA hz
  simpa using h

/-- **The Bohr–Sommerfeld rule at a zero** (Cor. `cor:det-bs`(a), (c)): with `m' = −m − 1`,
`|𝒜_N(r) − 2π(m' + ½)| ≤ C r^μ + |φ| ∑_{k<N} |𝖺_k||ν_k| r^{ν_k}`, `r = |a|`,
`φ = arg a − 3π/5`. (With the location bound `|φ| = O(r^{−5N/2})` the right side is
`O(r^{5/4 − 5N/2})`, eq. `eq:lg-maslov`.)

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem bohrSommerfeld_of_eq_zero (hT : TSystem D) (E : LGExt D K N A C μ)
    (P : ℕ → ℝ) (hK : ∀ k < N, K k = P k * exp (π * I * nu k / 5)) {a : ℂ}
    (ha : a ≠ 0) (h0 : 0 ≤ arg a) (h1 : arg a ≤ 4 * π / 5) (hA : A ≤ ‖a‖) (hz : D a = 0) :
    ∃ m' : ℤ, |action P N ‖a‖ - 2 * π * (m' + 1 / 2)| ≤
      C * ‖a‖ ^ μ + |arg a - 3 * π / 5| * ∑ k ∈ range N, |aBS P k| * |nu k| * ‖a‖ ^ nu k := by
  have hπ := Real.pi_pos
  set r := ‖a‖ with hr
  set φ := arg a - 3 * π / 5 with hφ
  have hr0 : 0 < r := norm_pos_iff.mpr ha
  obtain ⟨m, hm⟩ := norm_Zp_sub_le_of_eq_zero hT E ha h0 h1 hA hz
  refine ⟨-m - 1, ?_⟩
  have hpol := Zp_polar P hK hr0 (φ := φ) (by linarith) (by linarith [arg_le_pi a])
  rw [← polar_wall a] at hpol
  -- the difference between `Z_N(γ₊)(a)` and its wall value `−i𝒜_N(r)`
  have hdiff : ‖Zp K N a - (-I * action P N r)‖ ≤
      |φ| * ∑ k ∈ range N, |aBS P k| * |nu k| * r ^ nu k := by
    rw [hpol, action, ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have : -I * (aBS P k : ℂ) * ((r ^ nu k : ℝ) : ℂ) * exp (((nu k * φ : ℝ) : ℂ) * I) -
        -I * ((aBS P k * r ^ nu k : ℝ) : ℂ) =
        -I * ((aBS P k * r ^ nu k : ℝ) : ℂ) * (exp (((nu k * φ : ℝ) : ℂ) * I) - 1) := by
      push_cast; ring
    rw [this, norm_mul, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
    have hexp : ‖exp (((nu k * φ : ℝ) : ℂ) * I) - 1‖ ≤ |nu k| * |φ| := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := nu k * φ)
      rw [mul_comm I] at this
      simpa [abs_mul, Real.norm_eq_abs] using this
    calc |aBS P k| * r ^ nu k * ‖exp (((nu k * φ : ℝ) : ℂ) * I) - 1‖
        ≤ |aBS P k| * r ^ nu k * (|nu k| * |φ|) :=
          mul_le_mul_of_nonneg_left hexp
            (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hr0 _).le)
      _ = |φ| * (|aBS P k| * |nu k| * r ^ nu k) := by ring
  have hkey : ‖(-I * action P N r) - (2 * m + 1) * π * I‖ ≤
      C * r ^ μ + |φ| * ∑ k ∈ range N, |aBS P k| * |nu k| * r ^ nu k := by
    have := norm_sub_le_norm_sub_add_norm_sub (-I * action P N r) (Zp K N a)
      ((2 * m + 1) * π * I)
    have h3 : ‖-I * action P N r - Zp K N a‖ = ‖Zp K N a - -I * action P N r‖ :=
      norm_sub_rev _ _
    linarith
  have heq : (-I * action P N r) - (2 * m + 1) * π * I =
      -I * ((action P N r - 2 * π * ((-m - 1 : ℤ) + 1 / 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs] at hkey
  exact hkey

end Zeros

end K3Atoms.DetTSystem
