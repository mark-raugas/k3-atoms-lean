module

public import Mathlib

/-!
# An enclosure of the period constant `β = B(3/4, 3/2)`

Supports, in arXiv:2608.12191 (v3), the constant `β = B(3/4, 3/2) ≈ 0.958512` of
Lemma `lem:det-lg-eff` and Prop. `prop:det-zeros-eff`, which enters the census only through
the enclosure `0 < β ≤ 0.959` (`K3Atoms.DetCensusEta`, `K3Atoms.DetCensusWall.census`).

* `betaConst = Γ(3/4)Γ(3/2)/Γ(9/4)`, `betaIntegral_eq`: it is `B(3/4, 3/2)`;
* `betaConst_eq`: `β = 8Γ(3/4)²/(5√(2π))` (from `Γ(1/4)Γ(3/4) = π√2`, `Γ(1/2) = √π`);
* `Gamma_three_quarters_le`: `Γ(3/4) ≤ 1.22551`, from the log-convexity of `Γ`
  (Bohr–Mollerup) at `m = 1296 = 6⁴`: `Γ(m + 3/4) ≤ Γ(m)^{1/4}Γ(m+1)^{3/4} = (m−1)! m^{3/4}`,
  `m^{3/4} = 216`, and `Γ(m + 3/4) = Γ(3/4) ∏_{j<m}(j + 3/4)`; the resulting integer
  inequality is checked by `decide` (kernel arithmetic);
* `betaConst_pos`, `betaConst_le`: `0 < β ≤ 0.959`.
-/

@[expose] public section

open Real Set

namespace K3Atoms.DetBetaBound

/-- `n!` by recursion (for kernel evaluation). -/
def facN : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * facN n

/-- `∏_{j<n} (4j + 3)` by recursion. -/
def oddP : ℕ → ℕ
  | 0 => 1
  | n + 1 => (4 * n + 3) * oddP n

theorem facN_eq (n : ℕ) : facN n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [facN, ih, Nat.factorial_succ]

/-- `Γ(x + n) = Γ(x) ∏_{j<n} (x + j)` for `x > 0`. -/
theorem Gamma_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Gamma (x + n) = Gamma x * ∏ j ∈ Finset.range n, (x + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc,
      Gamma_add_one (by positivity : x + (n : ℝ) ≠ 0), ih]
    ring

theorem prod_three_quarters (n : ℕ) :
    ∏ j ∈ Finset.range n, ((3 / 4 : ℝ) + j) = (oddP n : ℝ) / 4 ^ n := by
  induction n with
  | zero => simp [oddP]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, oddP]
    push_cast
    field_simp
    ring

/-- **Log-convexity step**: `Γ(m + 3/4) ≤ Γ(m) m^{3/4}` for `m ≥ 1`. -/
theorem Gamma_add_three_quarters_le {m : ℝ} (hm : 1 ≤ m) :
    Gamma (m + 3 / 4) ≤ Gamma m * m ^ (3 / 4 : ℝ) := by
  have hm0 : 0 < m := by linarith
  have hc := convexOn_log_Gamma.2 (show m ∈ Ioi (0 : ℝ) from hm0)
    (show m + 1 ∈ Ioi (0 : ℝ) by simp only [mem_Ioi]; linarith)
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)
  simp only [Function.comp, smul_eq_mul] at hc
  rw [show 1 / 4 * m + 3 / 4 * (m + 1) = m + 3 / 4 by ring, Gamma_add_one hm0.ne'] at hc
  have hG := Gamma_pos_of_pos hm0
  have hG' := Gamma_pos_of_pos (show 0 < m + 3 / 4 by linarith)
  rw [Real.log_mul hm0.ne' hG.ne'] at hc
  have h2 : Real.log (Gamma (m + 3 / 4)) ≤ Real.log (Gamma m * m ^ (3 / 4 : ℝ)) := by
    rw [Real.log_mul hG.ne' (by positivity), Real.log_rpow hm0]; linarith
  exact (Real.log_le_log_iff hG' (by positivity)).1 h2

set_option maxRecDepth 100000 in
theorem key_ineq : 216 * facN 1295 * 4 ^ 1296 * 10 ^ 5 ≤ 122551 * oddP 1296 := by decide

theorem oddP_pos (n : ℕ) : 0 < oddP n := by
  induction n with
  | zero => simp [oddP]
  | succ n ih => simp only [oddP]; positivity

/-- `Γ(3/4) ≤ (m−1)! c 4^m / ∏_{j<m}(4j+3)` whenever `m^{3/4} = c`, `m ≥ 1`. -/
theorem Gamma_three_quarters_le_of (n : ℕ) {c : ℝ} (hc : ((n : ℝ) + 1) ^ (3 / 4 : ℝ) = c) :
    Gamma (3 / 4) * (oddP (n + 1) : ℝ) ≤ (facN n : ℝ) * c * 4 ^ (n + 1) := by
  have h := Gamma_add_three_quarters_le (m := (n : ℝ) + 1) (by linarith [n.cast_nonneg (α := ℝ)])
  have h1 := Gamma_add_nat (x := 3 / 4) (by norm_num) (n + 1)
  rw [prod_three_quarters] at h1
  have h2 : Gamma ((n : ℝ) + 1) = (facN n : ℝ) := by rw [facN_eq, Gamma_nat_eq_factorial]
  rw [show (3 / 4 : ℝ) + ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 + 3 / 4 by push_cast; ring] at h1
  rw [h1, h2, hc] at h
  have h4 : (0 : ℝ) < 4 ^ (n + 1) := by positivity
  rw [mul_div_assoc', div_le_iff₀ h4] at h
  linarith

/-- **`Γ(3/4) ≤ 1.22551`** (`Γ(3/4) = 1.2254167…`).

v3: beyond (cf. lem:det-lg-eff, l. 9169) -/
theorem Gamma_three_quarters_le : Gamma (3 / 4) ≤ 1.22551 := by
  have h3 : ((1295 : ℕ) + 1 : ℝ) ^ (3 / 4 : ℝ) = 216 := by
    rw [show ((1295 : ℕ) + 1 : ℝ) = 6 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h := Gamma_three_quarters_le_of 1295 h3
  have hk := Nat.cast_le (α := ℝ) |>.mpr key_ineq
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hk
  have hP : (0 : ℝ) < oddP 1296 := by exact_mod_cast oddP_pos 1296
  have : Gamma (3 / 4) * oddP 1296 ≤ 1.22551 * oddP 1296 := by
    have e : (1295 + 1 : ℕ) = 1296 := rfl
    rw [e] at h
    nlinarith
  exact le_of_mul_le_mul_right this hP

/-- `β = Γ(3/4)Γ(3/2)/Γ(9/4)`.

v3: beyond (cf. lem:det-lg-eff, l. 9169) -/
noncomputable def betaConst : ℝ := Gamma (3 / 4) * Gamma (3 / 2) / Gamma (9 / 4)

/-- `betaConst = B(3/4, 3/2)`.

v3: beyond (cf. lem:det-lg-eff, l. 9169) -/
theorem betaIntegral_eq : Complex.betaIntegral (3 / 4) (3 / 2) = (betaConst : ℂ) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 3 / 4) (t := 3 / 2)
    (by norm_num) (by norm_num)
  have e1 : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
  have e3 : (3 / 4 : ℂ) + 3 / 2 = ((9 / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [e3, e1, e2, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
  rw [← e1, ← e2] at h
  have hG : (Gamma (9 / 4) : ℂ) ≠ 0 := by
    exact_mod_cast (Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 9 / 4)).ne'
  rw [betaConst]; push_cast
  field_simp
  linear_combination -h

theorem betaConst_pos : 0 < betaConst := by
  unfold betaConst
  have := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  have := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 9 / 4)
  positivity

/-- `β = 8Γ(3/4)²/(5√2·√π)`.

v3: beyond (cf. lem:det-lg-eff, l. 9169) -/
theorem betaConst_eq : betaConst = 8 * Gamma (3 / 4) ^ 2 / (5 * √2 * √π) := by
  have h32 : Gamma (3 / 2) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have h94 : Gamma (9 / 4) = 5 / 16 * Gamma (1 / 4) := by
    rw [show (9 / 4 : ℝ) = (1 / 4 + 1) + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_add_one (by norm_num)]
    ring
  have hrefl : Gamma (1 / 4) * Gamma (3 / 4) = π * √2 := by
    have := Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4) = π / 4 by ring,
      Real.sin_pi_div_four] at this
    rw [this]
    have h2 : √2 ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  have h14 : Gamma (1 / 4) = π * √2 / Gamma (3 / 4) := by
    have := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
    field_simp; linarith
  have hpi : √π ≠ 0 := by positivity
  have hpi2 : (√π) ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hG := (Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).ne'
  rw [betaConst, h32, h94, h14]
  field_simp
  linear_combination 16 * hpi2

/-- **`β ≤ 0.959`**.

v3: beyond (cf. lem:det-lg-eff, l. 9169) -/
theorem betaConst_le : betaConst ≤ 0.959 := by
  rw [betaConst_eq]
  have hG := Gamma_three_quarters_le
  have hG0 := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  have hs2 : (1.4142135 : ℝ) ≤ √2 := by
    rw [show (1.4142135 : ℝ) = √(1.4142135 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hspi : (1.772453 : ℝ) ≤ √π := by
    rw [show (1.772453 : ℝ) = √(1.772453 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_d6])
  rw [div_le_iff₀ (by positivity)]
  have hsq : Gamma (3 / 4) ^ 2 ≤ 1.22551 ^ 2 := by gcongr
  nlinarith [mul_le_mul hs2 hspi (by norm_num) (by positivity)]

end K3Atoms.DetBetaBound
