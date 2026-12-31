module

public import Mathlib
public import K3Atoms.SliceBetaPeriods
public import K3Atoms.DetTwoTerm
public import K3Atoms.DetLGExt

/-!
# Positivity of the ray coefficients `a_k` for `k ≤ 8`

Supports, in arXiv:2608.12191 (v3), Remark `rem:lt-positivity`: on the Stokes ray
`arg a = π/5`, `Z_{2k}(γ₋)(a) = −i a_k v^{1−2k}` (`v = |a|^{5/4}`) with
`a_k = i K_{2k} e^{iπν_k/5}`, `ν_k = 5/4 − 5k/2` (`ray_term`), and for `k ≤ 8` the constants
`K_{2k}` are exact (`K3Atoms.SliceBetaPeriods.K2_eq`, …, `K16_eq`). Here `Kslice k` is the
coefficient of `a^{ν_k}` there (`Kslice_spec`), and `a_pos`: `a_k` is a positive real number
for `1 ≤ k ≤ 8`, namely `|r_k| B(1/4, 1/2)` (odd `k`) and `|r_k| B(3/4, 1/2)` (even `k`);
e.g. `a₁ = B(1/4,1/2)/16`, `a₂ = (1617/5120) B(3/4,1/2)`.
-/

@[expose] public section

open Complex
open scoped Real

namespace K3Atoms.DetLeastTermPos

open K3Atoms.SliceBetaPeriods K3Atoms.Periods

/-- `B(1/4, 1/2)`. -/
noncomputable def B1 : ℂ := betaIntegral (1 / 4) (1 / 2)
/-- `B(3/4, 1/2)`. -/
noncomputable def B3 : ℂ := betaIntegral (3 / 4) (1 / 2)

/-- The exact `K_{2k}` of `K3Atoms.SliceBetaPeriods` (`k = 1, …, 8`), as coefficients of
`a^{ν_k}`.

v3: beyond (cf. rem:lt-positivity, l. 8858) -/
noncomputable def Kslice : ℕ → ℂ
  | 1 => (1/16) * (cexp (-(π / 4 * I)) * B1)
  | 2 => (1617/5120) * (cexp (π / 4 * I) * B3)
  | 3 => -(435149/229376) * (cexp (-(π / 4 * I)) * B1)
  | 4 => -(2822232963/20971520) * (cexp (π / 4 * I) * B3)
  | 5 => (5489151127005/1476395008) * (cexp (-(π / 4 * I)) * B1)
  | 6 => (6803075635196649/8589934592) * (cexp (π / 4 * I) * B3)
  | 7 => -(14224761286783365675/274877906944) * (cexp (-(π / 4 * I)) * B1)
  | 8 => -(511262934291594761018976387/22869841857740800) * (cexp (π / 4 * I) * B3)
  | _ => 0

/-- `Kslice` is the coefficient of `K₂, K₆` (two samples; the others are verbatim the same
right-hand sides of `K4_eq`, …, `K16_eq`).

v3: beyond (cf. rem:lt-positivity, l. 8858) -/
theorem Kslice_spec {a : ℝ} (ha : 0 < a) :
    pathIntegral (gammaMinus ha) (fun z ↦ (QuantumPeriods.N2 (a : ℂ) 0).eval z /
        (branchMinus ha).y z ^ 5) = Kslice 1 * ((a ^ (5 / 4 - 5 * 1 / 2 : ℝ) : ℝ) : ℂ) ∧
    pathIntegral (gammaMinus ha) (fun z ↦ (QuantumPeriodsHigher.NS6 (a : ℂ)).eval z /
        (branchMinus ha).y z ^ 17) = Kslice 3 * ((a ^ (5 / 4 - 5 * 3 / 2 : ℝ) : ℝ) : ℂ) :=
  ⟨K2_eq ha, K6_eq ha⟩

/-- `e^{iπν_k/5} = e^{iπ/4}(−i)^k`. -/
theorem exp_nu (k : ℕ) :
    cexp (π * I * (DetTSystem.nu k : ℂ) / 5) = cexp (π / 4 * I) * (-I) ^ k := by
  rw [show π * I * (DetTSystem.nu k : ℂ) / 5 = π / 4 * I + k * (-(π * I / 2)) by
    simp only [DetTSystem.nu]; push_cast; ring, Complex.exp_add, exp_natCast_mul,
    DetTSystem.exp_neg_pi_div_two_mul_I]

/-- **The ray term**: `K a^{ν}` at `a = r e^{iπ/5}` is `−i (iKe^{iπν/5}) r^ν`.

v3: beyond (cf. rem:lt-positivity, l. 8858; subsec:lg-leastterm, l. 8435) -/
theorem ray_term (K : ℂ) {r : ℝ} (hr : 0 < r) (ν : ℝ) :
    K * ((r : ℂ) * cexp ((π / 5 : ℝ) * I)) ^ (ν : ℂ) =
      -I * (I * K * cexp (π * I * ν / 5)) * ((r ^ ν : ℝ) : ℂ) := by
  rw [DetTSystem.LGOrder.cpow_ray hr (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have : cexp (((π / 5 * ν : ℝ) : ℂ) * I) = cexp (π * I * ν / 5) := by
    congr 1; push_cast; ring
  rw [this]
  ring_nf
  rw [I_sq]; ring

theorem betaIntegral_real {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    betaIntegral u v = ((Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) : ℝ) : ℂ) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := u) (t := v) (by simpa) (by simpa)
  rw [← ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
  have hG : (Real.Gamma (u + v) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith)).ne'
  push_cast
  field_simp
  linear_combination -h

theorem B1_eq : ∃ b : ℝ, 0 < b ∧ B1 = b := by
  refine ⟨_, ?_, by
    rw [B1, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact betaIntegral_real (by norm_num) (by norm_num)⟩
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4 + 1 / 2)
  positivity

theorem B3_eq : ∃ b : ℝ, 0 < b ∧ B3 = b := by
  refine ⟨_, ?_, by
    rw [B3, show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact betaIntegral_real (by norm_num) (by norm_num)⟩
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4 + 1 / 2)
  positivity

theorem exp_quarter_mul_neg : cexp (-(π / 4 * I)) * cexp (π / 4 * I) = 1 := by
  rw [← Complex.exp_add]; simp

theorem exp_quarter_sq : cexp (π / 4 * I) * cexp (π / 4 * I) = I := by
  rw [← sq]; exact ζ_sq

/-- **Remark `rem:lt-positivity` for `k ≤ 8`**: `a_k = i K_{2k} e^{iπν_k/5}` is a positive real
number for `1 ≤ k ≤ 8`.

v3: beyond (cf. rem:lt-positivity, l. 8858) -/
theorem a_pos {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    ∃ c : ℝ, 0 < c ∧ I * Kslice k * cexp (π * I * (DetTSystem.nu k : ℂ) / 5) = c := by
  obtain ⟨b1, hb1, h1⟩ := B1_eq
  obtain ⟨b3, hb3, h3⟩ := B3_eq
  have e1 := exp_quarter_mul_neg
  have e2 := exp_quarter_sq
  have key1 : ∀ (c b : ℂ) (n : ℕ), I * (c * (cexp (-(π / 4 * I)) * b)) *
      (cexp (π / 4 * I) * (-I) ^ n) = c * b * (I * (-I) ^ n) := fun c b n ↦ by
    linear_combination (I * c * b * (-I) ^ n) * e1
  have key2 : ∀ (c b : ℂ) (n : ℕ), I * (c * (cexp (π / 4 * I) * b)) *
      (cexp (π / 4 * I) * (-I) ^ n) = c * b * (I * I * (-I) ^ n) := fun c b n ↦ by
    linear_combination (I * c * b * (-I) ^ n) * e2
  rw [exp_nu]
  interval_cases k
  · exact ⟨1/16 * b1, by positivity, by
      simp only [Kslice]; rw [key1, h1]; simp [pow_succ]⟩
  · exact ⟨1617/5120 * b3, by positivity, by
      simp only [Kslice]; rw [key2, h3]; simp [pow_succ]⟩
  · exact ⟨435149/229376 * b1, by positivity, by
      simp only [Kslice]; rw [key1, h1]; simp [pow_succ]⟩
  · exact ⟨2822232963/20971520 * b3, by positivity, by
      simp only [Kslice]; rw [key2, h3]; simp [pow_succ]⟩
  · exact ⟨5489151127005/1476395008 * b1, by positivity, by
      simp only [Kslice]; rw [key1, h1]; simp [pow_succ]⟩
  · exact ⟨6803075635196649/8589934592 * b3, by positivity, by
      simp only [Kslice]; rw [key2, h3]; simp [pow_succ]⟩
  · exact ⟨14224761286783365675/274877906944 * b1, by positivity, by
      simp only [Kslice]; rw [key1, h1]; simp [pow_succ]⟩
  · exact ⟨511262934291594761018976387/22869841857740800 * b3, by positivity, by
      simp only [Kslice]; rw [key2, h3]; simp [pow_succ]⟩

end K3Atoms.DetLeastTermPos
