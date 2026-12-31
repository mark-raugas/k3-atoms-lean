module

public import Mathlib
public import K3Atoms.DetTSystem

/-!
# The two-term formula and the Bohr–Sommerfeld rule from the `T`-system

Supports, in arXiv:2608.12191 (v3), Theorem `thm:det-twoterm` (parts (i) and
(ii)) and Corollary `cor:det-bs` (a), in their algebraic form: the power-rate asymptotics on the
closed sector `S̄_N = {−4π/5 ≤ arg b ≤ 2π/5, |b| ≥ A_N}` (eq. `eq:lg-ext`) is an input
(`LGExt`), and everything else, the rotation identities eq. `eq:lg-rot`, the `T`-system step and
the quantisation condition, is proved.

## Main definitions

* `LGExt D K N A C μ`: eq. `eq:lg-ext`, `log D = κ₀ + Z_N(γ₋) + r_N` on `S̄_N` with
  `|r_N(b)| ≤ C|b|^μ` (`μ = 5/4 − 5N/2` in the paper; any real `μ` here).

## Main results

* `cpow_rot`, `log_rot`, `arg_rot`: `(ω^{−j}a)^ν = e^{−2πijν/5} a^ν` for principal powers when
  `arg a − 2πj/5 > −π`.
* `Zm_rot_one`, `Zm_rot_two`, `Zm_rot_three` (eq. `eq:lg-rot` and its `j = 3` companion):
  `Z_N(γ₋)(ω⁻¹a) = Z_N(γ₊)(a)`, `Z_N(γ₋)(ω⁻²a) = −Z_N(γ₋)(a)`, `Z_N(γ₋)(ω⁻³a) = −Z_N(γ₊)(a)`.
* `twoterm` (Theorem `thm:det-twoterm`(i), eq. `eq:lg-twoterm`): for `0 ≤ arg a ≤ 4π/5`,
  `|a| ≥ A`: `D(a) = e^{κ₀} e^{Z_N(γ₋)(a) + ε⁻}(1 + e^{Z_N(γ₊)(a) + ε⁺})`, with
  `ε⁻ = −r_N(ω⁻²a)`, `ε⁺ = r_N(ω⁻¹a)`, both `≤ C|a|^μ` (`twoterm_bounds`).
* `threeterm` (Theorem `thm:det-twoterm`(ii), eq. `eq:lg-threeterm`) for `2π/5 ≤ arg a ≤ π`.
* `eq_zero_iff_exp_eq_neg_one`, `eq_zero_iff` (Cor. `cor:det-bs`(a), eq. `eq:lg-bs`): zeros with
  `0 ≤ arg a ≤ 4π/5` are exactly the solutions of `e^{𝒵₊(a)} = −1`, i.e.
  `𝒵₊(a) = (2m + 1)πi`, where `𝒵₊(a) = Z_N(γ₊)(a) + r_N(ω⁻¹a)` is the branch of
  `log D(ω⁻¹a) − κ₀` of eq. `eq:lg-ext` (`calZp_spec`); `abs_re_Zp_le_of_eq_zero`: at a zero,
  `|Re Z_N(γ₊)(a)| ≤ C|a|^μ` (the first step of the location argument).
* `LGExt.ne_zero`: no zeros in `S̄_N`.

## What is assumed

`TSystem D` (proved from Sibuya's Cauchy data in `K3Atoms.DetTSystem`) and `LGExt` (eq.
`eq:lg-ext`, which the paper derives from Theorem `thm:det-lg`(ii) and Lemma
`lem:det-reflection` by comparing asymptotic expansions on the overlap of two sectors; that
comparison, the continuity of `r_N` and the Rouché/argument-principle parts of
Cor. `cor:det-bs` are not formalized here).
-/

@[expose] public section

open Complex ComplexConjugate K3Atoms.SpecialValues Finset
open scoped Real

namespace K3Atoms.DetTSystem

/-! ### Rotations and principal powers -/

theorem omega_inv_pow_eq_exp (j : ℕ) : ω⁻¹ ^ j = exp (-(2 * π * I * j / 5)) := by
  rw [ZetaReflection.omega_inv_eq, ← Complex.exp_natCast_mul]
  congr 1; ring

theorem norm_rot (j : ℕ) (a : ℂ) : ‖ω⁻¹ ^ j * a‖ = ‖a‖ := by
  rw [norm_mul, norm_pow, ZetaReflection.norm_omega_inv, one_pow, one_mul]

theorem rot_ne_zero (j : ℕ) {a : ℂ} (ha : a ≠ 0) : ω⁻¹ ^ j * a ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by rw [omega_eq]; exact pow_ne_zero _ e10_ne_zero)))
    ha

/-- `log(ω^{−j}a) = log a − 2πij/5` when `arg a − 2πj/5 > −π`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem log_rot (j : ℕ) {a : ℂ} (ha : a ≠ 0) (h : -π < arg a - 2 * π * j / 5) :
    log (ω⁻¹ ^ j * a) = log a - 2 * π * I * j / 5 := by
  have hpos : (0 : ℝ) < ‖a‖ := norm_pos_iff.mpr ha
  have hj : (0 : ℝ) ≤ 2 * π * j / 5 := by positivity
  have hrep : ω⁻¹ ^ j * a = (‖a‖ : ℂ) * exp (((arg a - 2 * π * j / 5 : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I a]
    rw [omega_inv_pow_eq_exp, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hrep, log_ofReal_mul_exp hpos h (by linarith [arg_le_pi a])]
  apply Complex.ext <;> simp [log_re, log_im]

/-- `arg(ω^{−j}a) = arg a − 2πj/5` when `arg a − 2πj/5 > −π`. -/
theorem arg_rot (j : ℕ) {a : ℂ} (ha : a ≠ 0) (h : -π < arg a - 2 * π * j / 5) :
    arg (ω⁻¹ ^ j * a) = arg a - 2 * π * j / 5 := by
  rw [← log_im, log_rot j ha h]
  simp [log_im]

/-- **Principal powers under rotation**: `(ω^{−j}a)^ν = e^{−2πijν/5} a^ν` when
`arg a − 2πj/5 > −π`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem cpow_rot (j : ℕ) {a : ℂ} (ha : a ≠ 0) (h : -π < arg a - 2 * π * j / 5) (ν : ℂ) :
    (ω⁻¹ ^ j * a) ^ ν = exp (-(2 * π * I * j * ν / 5)) * a ^ ν := by
  rw [cpow_def_of_ne_zero (rot_ne_zero j ha), cpow_def_of_ne_zero ha, log_rot j ha h,
    ← Complex.exp_add]
  congr 1; ring

theorem exp_neg_pi_div_two_mul_I : exp (-(π * I / 2)) = -I := by
  have hI : exp (π * I / 2) = I := by
    rw [show (π : ℂ) * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [Complex.exp_neg, hI, inv_I]

/-- `e^{−2πijν_k/5} = (−i)^j (−1)^{jk}`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem exp_rot_nu (j k : ℕ) :
    exp (-(2 * π * I * j * (nu k : ℂ) / 5)) = (-I) ^ j * (-1) ^ (j * k) := by
  have harg : -(2 * π * I * j * (nu k : ℂ) / 5) =
      (j : ℂ) * (-(π * I / 2)) + ((j * k : ℕ) : ℂ) * (π * I) := by
    simp only [nu]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_natCast_mul,
    exp_neg_pi_div_two_mul_I, exp_pi_mul_I]

theorem Zm_rot (j : ℕ) (K : ℕ → ℂ) (N : ℕ) {a : ℂ} (ha : a ≠ 0)
    (h : -π < arg a - 2 * π * j / 5) :
    Zm K N (ω⁻¹ ^ j * a) = ∑ k ∈ range N, (-I) ^ j * (-1) ^ (j * k) * K k * a ^ (nu k : ℂ) := by
  rw [Zm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cpow_rot j ha h, exp_rot_nu]
  ring

/-- **Eq. `eq:lg-rot`, first identity**: `Z_N(γ₋)(ω⁻¹a) = Z_N(γ₊)(a)` for `arg a > −3π/5`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem Zm_rot_one (K : ℕ → ℂ) (N : ℕ) {a : ℂ} (ha : a ≠ 0) (h : -(3 * π / 5) < arg a) :
    Zm K N (ω⁻¹ * a) = Zp K N a := by
  have h' : -π < arg a - 2 * π * (1 : ℕ) / 5 := by push_cast; linarith
  rw [← pow_one ω⁻¹, Zm_rot 1 K N ha h', Zp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- **Eq. `eq:lg-rot`, second identity**: `Z_N(γ₋)(ω⁻²a) = −Z_N(γ₋)(a)` for `arg a > −π/5`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem Zm_rot_two (K : ℕ → ℂ) (N : ℕ) {a : ℂ} (ha : a ≠ 0) (h : -(π / 5) < arg a) :
    Zm K N (ω⁻¹ ^ 2 * a) = -Zm K N a := by
  have h' : -π < arg a - 2 * π * (2 : ℕ) / 5 := by push_cast; linarith
  rw [Zm_rot 2 K N ha h', Zm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_mul, neg_one_sq, one_pow]
  ring_nf; rw [I_sq]; ring

/-- `Z_N(γ₋)(ω⁻³a) = −Z_N(γ₊)(a)` for `arg a > π/5` (used in part (ii)).

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem Zm_rot_three (K : ℕ → ℂ) (N : ℕ) {a : ℂ} (ha : a ≠ 0) (h : π / 5 < arg a) :
    Zm K N (ω⁻¹ ^ 3 * a) = -Zp K N a := by
  have h' : -π < arg a - 2 * π * (3 : ℕ) / 5 := by push_cast; linarith
  rw [Zm_rot 3 K N ha h', Zp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_mul, show ((-1 : ℂ) ^ 3) = -1 by norm_num]
  have : (-I) ^ 3 = I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; simp
  rw [this]; ring

/-! ### The asymptotic input on the closed sector `S̄_N` -/

/-- **The input eq. `eq:lg-ext`**: on `S̄_N = {−4π/5 ≤ arg b ≤ 2π/5, |b| ≥ A}`,
`D(b) = exp(κ₀ + Z_N(γ₋)(b) + r(b))` with `|r(b)| ≤ C|b|^μ`. In the paper this is derived from
Theorem `thm:det-lg`(ii) on `|arg b| < 2π/5` and Lemma `lem:det-reflection` (step (a) of the
proof of Theorem `thm:det-twoterm`), with `A = A_N`, `C = C_N`, `μ = 5/4 − 5N/2`; it is TRUE
for the spectral determinant with those constants.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
structure LGExt (D : ℂ → ℂ) (K : ℕ → ℂ) (N : ℕ) (A C μ : ℝ) where
  /-- The remainder `r_N`. -/
  r : ℂ → ℂ
  /-- `log D = κ₀ + Z_N(γ₋) + r_N` on `S̄_N`. -/
  eq : ∀ b : ℂ, b ≠ 0 → -(4 * π / 5) ≤ arg b → arg b ≤ 2 * π / 5 → A ≤ ‖b‖ →
    D b = exp (kappa0 + Zm K N b + r b)
  /-- `|r_N(b)| ≤ C|b|^μ` on `S̄_N`. -/
  bound : ∀ b : ℂ, b ≠ 0 → -(4 * π / 5) ≤ arg b → arg b ≤ 2 * π / 5 → A ≤ ‖b‖ →
    ‖r b‖ ≤ C * ‖b‖ ^ μ

/-- The rotated point `ω^{−j}a` lies in `S̄_N` when `arg a − 2πj/5 ∈ [−4π/5, 2π/5]`. -/
theorem rot_mem_sector {A : ℝ} (j : ℕ) {a : ℂ} (ha : a ≠ 0) (h1 : -(4 * π / 5) ≤ arg a - 2 * π * j / 5)
    (h2 : arg a - 2 * π * j / 5 ≤ 2 * π / 5) (hA : A ≤ ‖a‖) :
    ω⁻¹ ^ j * a ≠ 0 ∧ -(4 * π / 5) ≤ arg (ω⁻¹ ^ j * a) ∧ arg (ω⁻¹ ^ j * a) ≤ 2 * π / 5 ∧
      A ≤ ‖ω⁻¹ ^ j * a‖ := by
  have hπ := Real.pi_pos
  have h0 : -π < arg a - 2 * π * j / 5 := by linarith
  refine ⟨rot_ne_zero j ha, ?_, ?_, ?_⟩
  · rw [arg_rot j ha h0]; exact h1
  · rw [arg_rot j ha h0]; exact h2
  · rw [norm_rot]; exact hA

namespace LGExt

variable {D : ℂ → ℂ} {K : ℕ → ℂ} {N : ℕ} {A C μ : ℝ} (E : LGExt D K N A C μ)

theorem dn_eq {b : ℂ} (hb : b ≠ 0) (h1 : -(4 * π / 5) ≤ arg b) (h2 : arg b ≤ 2 * π / 5)
    (hA : A ≤ ‖b‖) : dn D b = exp (Zm K N b + E.r b) := by
  rw [dn, E.eq b hb h1 h2 hA, ← Complex.exp_add]
  congr 1; ring

include E in
/-- `D` has no zeros in `S̄_N`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem ne_zero {b : ℂ} (hb : b ≠ 0) (h1 : -(4 * π / 5) ≤ arg b) (h2 : arg b ≤ 2 * π / 5)
    (hA : A ≤ ‖b‖) : D b ≠ 0 := by
  rw [E.eq b hb h1 h2 hA]; exact exp_ne_zero _

theorem dn_rot (j : ℕ) {a : ℂ} (ha : a ≠ 0) (h1 : -(4 * π / 5) ≤ arg a - 2 * π * j / 5)
    (h2 : arg a - 2 * π * j / 5 ≤ 2 * π / 5) (hA : A ≤ ‖a‖) :
    dn D (ω⁻¹ ^ j * a) = exp (Zm K N (ω⁻¹ ^ j * a) + E.r (ω⁻¹ ^ j * a)) := by
  obtain ⟨hb, hb1, hb2, hbA⟩ := rot_mem_sector j ha h1 h2 hA
  exact E.dn_eq hb hb1 hb2 hbA

theorem bound_rot (j : ℕ) {a : ℂ} (ha : a ≠ 0) (h1 : -(4 * π / 5) ≤ arg a - 2 * π * j / 5)
    (h2 : arg a - 2 * π * j / 5 ≤ 2 * π / 5) (hA : A ≤ ‖a‖) :
    ‖E.r (ω⁻¹ ^ j * a)‖ ≤ C * ‖a‖ ^ μ := by
  obtain ⟨hb, hb1, hb2, hbA⟩ := rot_mem_sector j ha h1 h2 hA
  have := E.bound _ hb hb1 hb2 hbA
  rwa [norm_rot] at this

end LGExt

/-! ### Theorem `thm:det-twoterm` -/

section TwoTerm

variable {D : ℂ → ℂ} {K : ℕ → ℂ} {N : ℕ} {A C μ : ℝ}

theorem exp_neg_add_mul_exp (x y : ℂ) : exp (-x + y) * exp (x + -y) = 1 := by
  rw [← Complex.exp_add, show -x + y + (x + -y) = 0 by ring, Complex.exp_zero]

/-- **Theorem `thm:det-twoterm`(i)** (eq. `eq:lg-twoterm`): from the `T`-system and the input
eq. `eq:lg-ext`, for `0 ≤ arg a ≤ 4π/5` and `|a| ≥ A`,
`D(a) = e^{κ₀} e^{Z_N(γ₋)(a) + ε⁻(a)} (1 + e^{Z_N(γ₊)(a) + ε⁺(a)})` with `ε⁻ = −r_N(ω⁻²a)`,
`ε⁺ = r_N(ω⁻¹a)`.

v3: beyond (cf. thm:det-twoterm, l. 7622; lem:det-tsystem, l. 7579) -/
theorem twoterm (hT : TSystem D) (E : LGExt D K N A C μ) {a : ℂ} (ha : a ≠ 0)
    (h0 : 0 ≤ arg a) (h1 : arg a ≤ 4 * π / 5) (hA : A ≤ ‖a‖) :
    D a = exp kappa0 * exp (Zm K N a + -E.r (ω⁻¹ ^ 2 * a)) *
      (1 + exp (Zp K N a + E.r (ω⁻¹ * a))) := by
  have hπ := Real.pi_pos
  have e1 := E.dn_rot 1 ha (by push_cast; linarith) (by push_cast; linarith) hA
  have e2 := E.dn_rot 2 ha (by push_cast; linarith) (by push_cast; linarith) hA
  rw [pow_one, Zm_rot_one K N ha (by linarith)] at e1
  rw [Zm_rot_two K N ha (by linarith)] at e2
  have key := (tsystem_iff_dn D).1 hT a
  rw [e1, e2] at key
  have hd : dn D a = (1 + exp (Zp K N a + E.r (ω⁻¹ * a))) *
      exp (Zm K N a + -E.r (ω⁻¹ ^ 2 * a)) := by
    calc dn D a = dn D a * (exp (-Zm K N a + E.r (ω⁻¹ ^ 2 * a)) *
          exp (Zm K N a + -E.r (ω⁻¹ ^ 2 * a))) := by rw [exp_neg_add_mul_exp, mul_one]
      _ = dn D a * exp (-Zm K N a + E.r (ω⁻¹ ^ 2 * a)) *
          exp (Zm K N a + -E.r (ω⁻¹ ^ 2 * a)) := by ring
      _ = _ := by rw [key]
  rw [D_eq_exp_kappa0_mul_dn D a, hd]; ring

/-- The error bounds of Theorem `thm:det-twoterm`(i): `|ε^±(a)| ≤ C|a|^μ`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem twoterm_bounds (E : LGExt D K N A C μ) {a : ℂ} (ha : a ≠ 0)
    (h0 : 0 ≤ arg a) (h1 : arg a ≤ 4 * π / 5) (hA : A ≤ ‖a‖) :
    ‖-E.r (ω⁻¹ ^ 2 * a)‖ ≤ C * ‖a‖ ^ μ ∧ ‖E.r (ω⁻¹ * a)‖ ≤ C * ‖a‖ ^ μ := by
  have hπ := Real.pi_pos
  refine ⟨?_, ?_⟩
  · rw [norm_neg]; exact E.bound_rot 2 ha (by push_cast; linarith) (by push_cast; linarith) hA
  · have := E.bound_rot 1 ha (by push_cast; linarith) (by push_cast; linarith) hA
    rwa [pow_one] at this

/-- **Theorem `thm:det-twoterm`(ii)** (eq. `eq:lg-threeterm`): for `2π/5 ≤ arg a ≤ π` and
`|a| ≥ A`, with `r_j = r_N(ω^{−j}a)`,
`e^{−κ₀}D(a) = e^{Z₋ − r₂} + e^{Z₋ + Z₊ − r₂ − r₃} + e^{Z₊ − r₃}`, `Z_± = Z_N(γ_±)(a)`
(`δ₁ = −r₂`, `δ₂ = −r₂ − r₃`, `δ₃ = −r₃`).

v3: beyond (cf. thm:det-twoterm, l. 7622; lem:det-tsystem, l. 7579) -/
theorem threeterm (hT : TSystem D) (E : LGExt D K N A C μ) {a : ℂ} (ha : a ≠ 0)
    (h0 : 2 * π / 5 ≤ arg a) (hA : A ≤ ‖a‖) :
    dn D a = exp (Zm K N a + -E.r (ω⁻¹ ^ 2 * a)) +
      exp (Zm K N a + Zp K N a + (-E.r (ω⁻¹ ^ 2 * a) - E.r (ω⁻¹ ^ 3 * a))) +
      exp (Zp K N a + -E.r (ω⁻¹ ^ 3 * a)) := by
  have hπ := Real.pi_pos
  have h1 := arg_le_pi a
  have e2 := E.dn_rot 2 ha (by push_cast; linarith) (by push_cast; linarith) hA
  have e3 := E.dn_rot 3 ha (by push_cast; linarith) (by push_cast; linarith) hA
  rw [Zm_rot_two K N ha (by linarith)] at e2
  rw [Zm_rot_three K N ha (by linarith)] at e3
  -- the `T`-system at `ω⁻¹a`
  have kb := (tsystem_iff_dn D).1 hT (ω⁻¹ * a)
  rw [show ω⁻¹ ^ 2 * (ω⁻¹ * a) = ω⁻¹ ^ 3 * a by ring,
    show ω⁻¹ * (ω⁻¹ * a) = ω⁻¹ ^ 2 * a by ring, e2, e3] at kb
  have hd1 : dn D (ω⁻¹ * a) = (1 + exp (-Zm K N a + E.r (ω⁻¹ ^ 2 * a))) *
      exp (Zp K N a + -E.r (ω⁻¹ ^ 3 * a)) := by
    calc dn D (ω⁻¹ * a) = dn D (ω⁻¹ * a) * (exp (-Zp K N a + E.r (ω⁻¹ ^ 3 * a)) *
          exp (Zp K N a + -E.r (ω⁻¹ ^ 3 * a))) := by rw [exp_neg_add_mul_exp, mul_one]
      _ = dn D (ω⁻¹ * a) * exp (-Zp K N a + E.r (ω⁻¹ ^ 3 * a)) *
          exp (Zp K N a + -E.r (ω⁻¹ ^ 3 * a)) := by ring
      _ = _ := by rw [kb]
  -- the `T`-system at `a`
  have ka := (tsystem_iff_dn D).1 hT a
  rw [e2, hd1] at ka
  have hd : dn D a = (1 + (1 + exp (-Zm K N a + E.r (ω⁻¹ ^ 2 * a))) *
      exp (Zp K N a + -E.r (ω⁻¹ ^ 3 * a))) * exp (Zm K N a + -E.r (ω⁻¹ ^ 2 * a)) := by
    calc dn D a = dn D a * (exp (-Zm K N a + E.r (ω⁻¹ ^ 2 * a)) *
          exp (Zm K N a + -E.r (ω⁻¹ ^ 2 * a))) := by rw [exp_neg_add_mul_exp, mul_one]
      _ = dn D a * exp (-Zm K N a + E.r (ω⁻¹ ^ 2 * a)) *
          exp (Zm K N a + -E.r (ω⁻¹ ^ 2 * a)) := by ring
      _ = _ := by rw [ka]
  rw [hd]
  have hx := exp_neg_add_mul_exp (Zm K N a) (E.r (ω⁻¹ ^ 2 * a))
  have hsplit : exp (Zm K N a + Zp K N a + (-E.r (ω⁻¹ ^ 2 * a) - E.r (ω⁻¹ ^ 3 * a))) =
      exp (Zp K N a + -E.r (ω⁻¹ ^ 3 * a)) * exp (Zm K N a + -E.r (ω⁻¹ ^ 2 * a)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hsplit]
  linear_combination (exp (Zp K N a + -E.r (ω⁻¹ ^ 3 * a))) * hx

/-! ### Corollary `cor:det-bs` (a): the exact quantisation condition -/

theorem exp_eq_neg_one_iff (z : ℂ) : exp z = -1 ↔ ∃ m : ℤ, z = (2 * m + 1) * π * I := by
  have h : exp z = -1 ↔ exp (z - π * I) = 1 := by
    rw [Complex.exp_sub, exp_pi_mul_I, div_neg, div_one, neg_eq_iff_eq_neg]
  rw [h, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by linear_combination hn⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by linear_combination hn⟩

/-- `𝒵₊(a) = Z_N(γ₊)(a) + r_N(ω⁻¹a)` (eq. `eq:lg-bs`).

v3: beyond (cf. cor:det-bs, l. 7785) -/
noncomputable def calZp {D : ℂ → ℂ} (E : LGExt D K N A C μ) (a : ℂ) : ℂ :=
  Zp K N a + E.r (ω⁻¹ * a)

/-- `𝒵₊(a)` is the branch of `log D(ω⁻¹a) − κ₀` given by eq. `eq:lg-ext`:
`D(ω⁻¹a) = exp(κ₀ + 𝒵₊(a))`, for `−2π/5 ≤ arg a ≤ 4π/5`, `|a| ≥ A`.

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem calZp_spec (E : LGExt D K N A C μ) {a : ℂ} (ha : a ≠ 0) (h0 : -(2 * π / 5) ≤ arg a)
    (h1 : arg a ≤ 4 * π / 5) (hA : A ≤ ‖a‖) :
    D (ω⁻¹ * a) = exp (kappa0 + calZp E a) := by
  have hπ := Real.pi_pos
  obtain ⟨hb, hb1, hb2, hbA⟩ :=
    rot_mem_sector 1 ha (by push_cast; linarith) (by push_cast; linarith) hA
  rw [pow_one] at hb hb1 hb2 hbA
  rw [E.eq _ hb hb1 hb2 hbA, Zm_rot_one K N ha (by linarith), calZp, add_assoc]

/-- **Cor. `cor:det-bs`(a), eq. `eq:lg-bs`**: for `0 ≤ arg a ≤ 4π/5`, `|a| ≥ A`,
`D(a) = 0 ⟺ e^{𝒵₊(a)} = −1`.

v3: beyond (cf. cor:det-bs, l. 7785; thm:det-twoterm, l. 7622) -/
theorem eq_zero_iff_exp_eq_neg_one (hT : TSystem D) (E : LGExt D K N A C μ) {a : ℂ}
    (ha : a ≠ 0) (h0 : 0 ≤ arg a) (h1 : arg a ≤ 4 * π / 5) (hA : A ≤ ‖a‖) :
    D a = 0 ↔ exp (calZp E a) = -1 := by
  rw [twoterm hT E ha h0 h1 hA, calZp, mul_eq_zero, mul_eq_zero]
  simp only [exp_ne_zero, false_or]
  constructor <;> intro h <;> linear_combination h

/-- **The zeros as quantised values**: for `0 ≤ arg a ≤ 4π/5`, `|a| ≥ A`,
`D(a) = 0 ⟺ 𝒵₊(a) = (2m + 1)πi` for some `m ∈ ℤ`.

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem eq_zero_iff (hT : TSystem D) (E : LGExt D K N A C μ) {a : ℂ}
    (ha : a ≠ 0) (h0 : 0 ≤ arg a) (h1 : arg a ≤ 4 * π / 5) (hA : A ≤ ‖a‖) :
    D a = 0 ↔ ∃ m : ℤ, calZp E a = (2 * m + 1) * π * I := by
  rw [eq_zero_iff_exp_eq_neg_one hT E ha h0 h1 hA, exp_eq_neg_one_iff]

/-- **At a zero, `|Re Z_N(γ₊)(a)| ≤ C|a|^μ`** (proof of Cor. `cor:det-bs`(a): `Re 𝒵₊ = 0`), the
inequality that, with eq. `eq:lg-rezp`, forces the zeros to within `O(|a|^{−5N/2})` of the wall.

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem abs_re_Zp_le_of_eq_zero (hT : TSystem D) (E : LGExt D K N A C μ) {a : ℂ}
    (ha : a ≠ 0) (h0 : 0 ≤ arg a) (h1 : arg a ≤ 4 * π / 5) (hA : A ≤ ‖a‖) (hz : D a = 0) :
    |(Zp K N a).re| ≤ C * ‖a‖ ^ μ := by
  obtain ⟨m, hm⟩ := (eq_zero_iff hT E ha h0 h1 hA).1 hz
  have hre : (Zp K N a).re = -(E.r (ω⁻¹ * a)).re := by
    have := congrArg re hm
    simp only [calZp, add_re] at this
    simp at this
    linarith
  rw [hre, abs_neg]
  exact (abs_re_le_norm _).trans (twoterm_bounds E ha h0 h1 hA).2

end TwoTerm

end K3Atoms.DetTSystem
