module

public import Mathlib

/-!
# The Laurent expansion of a Painlevé I solution at a pole

Supports, in arXiv:2608.12191 (v3), §`subsec:det-divisor` (before eq. `eq:det-dict-PI`): at a pole
`t*` of a solution of `q″ = 6q² + t`,
`q = (t − t*)^{−2} − (t*/10)(t − t*)² − (1/6)(t − t*)³ + h (t − t*)⁴ + ⋯` with `h` free.

## Main definitions

With `τ = t − t*`:

* `q`, `dq`, `d2q`: the ansatz `q = τ^{−2} + c₀ + c₁τ + c₂τ² + c₃τ³ + hτ⁴` and its first two
  derivatives;
* `R`: the remainder of `residual_eq`.

## Main results

* `hasDerivAt_q`, `hasDerivAt_dq`: `q′` and `q″` (genuine derivatives on `τ ≠ 0`);
* `residual_eq`: `τ⁴ (q″ − 6q² − t* − τ) = −12c₀τ² − 12c₁τ³ + (−6c₀² − 10c₂ − t*)τ⁴
  + (−12c₀c₁ − 6c₃ − 1)τ⁵ − 6(2c₀c₂ + c₁²)τ⁶ + τ⁷ R(τ)`, with `R` explicit;
* `laurent_coeffs_iff`: the residual is `O(τ³)` at this order (all displayed coefficients vanish)
  **iff** `c₀ = c₁ = 0`, `c₂ = −t*/10`, `c₃ = −1/6`; `h` does not enter (the resonance at `τ⁴`);
* `laurent_residual`: for these coefficients,
  `q″ − 6q² − t* − τ = τ⁴ (−3t*²/50 − (t*/5)τ + (6t*h/5 − 1/6)τ² + 2hτ³ − 6h²τ⁴)`, so the
  truncated expansion solves the equation to `O(τ⁴)` for every `h`.

## References

* arXiv:2608.12191 (v3), §`subsec:det-divisor`, eq. `eq:det-dict-PI`
-/

@[expose] public section

namespace K3Atoms.PainleveLaurent

/-- The Laurent ansatz `q(τ) = τ^{−2} + c₀ + c₁τ + c₂τ² + c₃τ³ + hτ⁴`.

v3: l. 5950–5954 -/
noncomputable def q (c₀ c₁ c₂ c₃ h : ℂ) (τ : ℂ) : ℂ :=
  τ ^ (-2 : ℤ) + c₀ + c₁ * τ + c₂ * τ ^ 2 + c₃ * τ ^ 3 + h * τ ^ 4

/-- `q′`. -/
noncomputable def dq (c₁ c₂ c₃ h : ℂ) (τ : ℂ) : ℂ :=
  -2 * τ ^ (-3 : ℤ) + c₁ + 2 * c₂ * τ + 3 * c₃ * τ ^ 2 + 4 * h * τ ^ 3

/-- `q″`. -/
noncomputable def d2q (c₂ c₃ h : ℂ) (τ : ℂ) : ℂ :=
  6 * τ ^ (-4 : ℤ) + 2 * c₂ + 6 * c₃ * τ + 12 * h * τ ^ 2

theorem hasDerivAt_q (c₀ c₁ c₂ c₃ h : ℂ) {τ : ℂ} (hτ : τ ≠ 0) :
    HasDerivAt (q c₀ c₁ c₂ c₃ h) (dq c₁ c₂ c₃ h τ) τ := by
  have h1 := hasDerivAt_zpow (-2) τ (Or.inl hτ)
  have h2 := ((((h1.add_const c₀).add ((hasDerivAt_id τ).const_mul c₁)).add
    ((hasDerivAt_pow 2 τ).const_mul c₂)).add ((hasDerivAt_pow 3 τ).const_mul c₃)).add
    ((hasDerivAt_pow 4 τ).const_mul h)
  convert h2 using 1
  · ext x; simp only [q, Pi.add_apply, id]
  · simp only [dq]
    norm_num
    ring

theorem hasDerivAt_dq (c₁ c₂ c₃ h : ℂ) {τ : ℂ} (hτ : τ ≠ 0) :
    HasDerivAt (dq c₁ c₂ c₃ h) (d2q c₂ c₃ h τ) τ := by
  have h1 := (hasDerivAt_zpow (-3) τ (Or.inl hτ)).const_mul (-2 : ℂ)
  have h2 := (((h1.add_const c₁).add ((hasDerivAt_id τ).const_mul (2 * c₂))).add
    ((hasDerivAt_pow 2 τ).const_mul (3 * c₃))).add ((hasDerivAt_pow 3 τ).const_mul (4 * h))
  convert h2 using 1
  · ext x; simp only [dq, Pi.add_apply, id]
  · simp only [d2q]
    norm_num
    ring

/-- The remainder `R(τ)` of `residual_eq`. -/
def R (c₀ c₁ c₂ c₃ h : ℂ) (τ : ℂ) : ℂ :=
  -12 * (c₀ * c₃ + c₁ * c₂) - 6 * (2 * c₀ * h + 2 * c₁ * c₃ + c₂ ^ 2) * τ
    - 12 * (c₁ * h + c₂ * c₃) * τ ^ 2 - 6 * (2 * c₂ * h + c₃ ^ 2) * τ ^ 3
    - 12 * c₃ * h * τ ^ 4 - 6 * h ^ 2 * τ ^ 5

/-- **The residual of the Laurent ansatz in `q″ = 6q² + t* + τ`.** -/
theorem residual_eq (t c₀ c₁ c₂ c₃ h : ℂ) {τ : ℂ} (hτ : τ ≠ 0) :
    τ ^ 4 * (d2q c₂ c₃ h τ - 6 * q c₀ c₁ c₂ c₃ h τ ^ 2 - t - τ)
      = -12 * c₀ * τ ^ 2 - 12 * c₁ * τ ^ 3 + (-6 * c₀ ^ 2 - 10 * c₂ - t) * τ ^ 4
        + (-12 * c₀ * c₁ - 6 * c₃ - 1) * τ ^ 5 - 6 * (2 * c₀ * c₂ + c₁ ^ 2) * τ ^ 6
        + τ ^ 7 * R c₀ c₁ c₂ c₃ h τ := by
  simp only [d2q, q, R, zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- **The Laurent coefficients are forced, `h` is free.** The coefficients of `τ², …, τ⁶` in
`residual_eq` vanish iff `c₀ = c₁ = 0`, `c₂ = −t*/10` and `c₃ = −1/6`.

v3: l. 5950–5954 -/
theorem laurent_coeffs_iff (t c₀ c₁ c₂ c₃ : ℂ) :
    (-12 * c₀ = 0 ∧ -12 * c₁ = 0 ∧ -6 * c₀ ^ 2 - 10 * c₂ - t = 0 ∧
        -12 * c₀ * c₁ - 6 * c₃ - 1 = 0 ∧ -6 * (2 * c₀ * c₂ + c₁ ^ 2) = 0) ↔
      (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = -t / 10 ∧ c₃ = -1 / 6) := by
  constructor
  · rintro ⟨h0, h1, h2, h3, -⟩
    have hc₀ : c₀ = 0 := by linear_combination -h0 / 12
    have hc₁ : c₁ = 0 := by linear_combination -h1 / 12
    subst hc₀ hc₁
    refine ⟨rfl, rfl, ?_, ?_⟩
    · linear_combination -h2 / 10
    · linear_combination -h3 / 6
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **The paper's expansion solves `q″ = 6q² + t* + τ` to `O(τ⁴)`, for every `h`.**

v3: l. 5950–5954 -/
theorem laurent_residual (t h : ℂ) {τ : ℂ} (hτ : τ ≠ 0) :
    d2q (-t / 10) (-1 / 6) h τ - 6 * q 0 0 (-t / 10) (-1 / 6) h τ ^ 2 - t - τ
      = τ ^ 4 * (-3 * t ^ 2 / 50 - t / 5 * τ + (6 * t * h / 5 - 1 / 6) * τ ^ 2
        + 2 * h * τ ^ 3 - 6 * h ^ 2 * τ ^ 4) := by
  simp only [d2q, q, zpow_neg, zpow_ofNat]
  field_simp
  ring

end K3Atoms.PainleveLaurent
