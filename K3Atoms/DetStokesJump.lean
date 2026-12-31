module

public import Mathlib
public import K3Atoms.DetTSystem
public import K3Atoms.ConjJumps

/-!
# The Stokes jump on the ray `arg a = π/5` and the weight `½`

Supports, in arXiv:2608.12191 (v3), Theorem `thm:det-stokes`(iii) (stated
as a hypothesis, `StokesJump`) and Corollary `cor:sr-median`(b), which is derived here from
(iii) and Corollary `cor:sr-median`(a) (`K3Atoms.DetTSystem.sr_median_re`).

## The hypothesis

`StokesJump D K τ₀` packages, on the ray `a = r e^{iπ/5}` with `r^{5/4} > τ₀`, the lateral
Borel sums `S_± = S_{−π/4±0}(u)` and the exponent `X(a)` of Theorem `thm:det-stokes`(iii) as
abstract functions with the properties stated there: `S₊` is a logarithm of `e^{−κ₀ − Z₀(γ₋)}D`
(the left side of eq. `eq:sr-sum`), the jump eq. `eq:sr-jump`
`S₊ − S₋ = log(1 + e^X)` (principal `log`) with `|e^X| ≤ ½` and `e^X = d(ω⁻¹a)`, both lateral
sums have the asymptotic expansion `∑_{k≥1} Z_{2k}(γ₋)(a)` at every order, and
`|Im X| < π` (true, as `X` is real on the ray, eq. `eq:sr-median`; the paper derives it from
continuity along the ray and `X − Z₀(γ₊) → 0`). The Borel-summation theory that produces these
functions (Laplace transform along a ray, Borel summability, Ramis–Sibuya) is not available in
Mathlib or Tau Ceti; see `K3Atoms.ConjJumps` for the vendored Borel-sum predicates.

## Main results

* `StokesJump.X_real`: `X(a)` is real.
* `StokesJump.jump_eq_real`: `S₊ − S₋ = log(1 + d(ω⁻¹a))` is real.
* `StokesJump.re_plus`, `StokesJump.re_minus`: `Re S_± = ±½ log(1 + d(ω⁻¹a))`, from (iii) and
  Cor. `cor:sr-median`(a); no symmetry `S₋ = −conj S₊` is assumed.
* `StokesJump.sr_median` (eq. `eq:sr-median`): `log D = κ₀ + Z₀(γ₋) + S_med + ½ log(1 + e^X)`
  with `S_med = ½(S₊ + S₋)` purely imaginary.
* `jump_sign`, `StokesJump.exp_jump_eq_conj_form`: the jump in the form of
  `DetJumps.ConjJumpsExpAt`, `e^{S₊ − S₋} = (1 + e^{−𝒱_γ})^{Ω(γ)⟨γ_vis, γ⟩}` with the data the
  paper fixes (rem. `rem:sr-scope`(b) and the text after `conj:jumps`): `γ_vis = γ₋ ↦ γ₂ = (0,1)`,
  active class `γ = −γ₊ ↦ −γ₁ = (−1,0)`, `−𝒱_γ = X`, `Ω(γ)⟨γ_vis, γ⟩ = 1` in both chambers.
  `ConjJumpsExpAt` itself is not instantiated: it asks for the vendored `HasUpper/LowerLateralBorelSum`
  of the `ħ`-series, which would need the Borel-summability theorem to identify with `S_±`.
-/

@[expose] public section

open Complex ComplexConjugate K3Atoms.SpecialValues Finset
open scoped Real

namespace K3Atoms.DetTSystem

/-- The ray point `a = r e^{iπ/5}`. -/
noncomputable def rayPt (r : ℝ) : ℂ := (r : ℂ) * e10 ^ 2

/-- **Theorem `thm:det-stokes`(iii) on the Stokes ray, as a hypothesis**: lateral sums `S_±`,
exponent `X` on `{r e^{iπ/5} : r > 0, r^{5/4} > τ₀}` with the stated properties. TRUE for the
spectral determinant with `τ₀` of Theorem `thm:det-stokes` and `K` the quantum-period
coefficients.

v3: beyond (cf. thm:det-stokes, l. 8056; eq:sr-jump, l. 8084) -/
structure StokesJump (D : ℂ → ℂ) (K : ℕ → ℂ) (τ₀ : ℝ) where
  /-- `S₊ = S_{−π/4+0}(u)`. -/
  Sp : ℝ → ℂ
  /-- `S₋ = S_{−π/4−0}(u)`. -/
  Sm : ℝ → ℂ
  /-- `X(a) = Z₀(γ₊)(a) + S_{π/4}(e^{−iπ/2}u)`. -/
  X : ℝ → ℂ
  /-- `S₊` is the left side of eq. `eq:sr-sum`: `D = exp(κ₀ + Z₀(γ₋) + S₊)`. -/
  plus : ∀ r : ℝ, 0 < r → τ₀ < r ^ (5 / 4 : ℝ) →
    exp (kappa0 + Zm K 1 (rayPt r) + Sp r) = D (rayPt r)
  /-- Eq. `eq:sr-jump`, principal `log`. -/
  jump : ∀ r : ℝ, 0 < r → τ₀ < r ^ (5 / 4 : ℝ) → Sp r - Sm r = log (1 + exp (X r))
  /-- `e^{X} = d(ω⁻¹a)`. -/
  exp_X : ∀ r : ℝ, 0 < r → τ₀ < r ^ (5 / 4 : ℝ) → exp (X r) = dn D (ω⁻¹ * rayPt r)
  /-- `|e^{X}| ≤ ½`. -/
  small : ∀ r : ℝ, 0 < r → τ₀ < r ^ (5 / 4 : ℝ) → ‖exp (X r)‖ ≤ 1 / 2
  /-- `|Im X| < π` (indeed `X` is real). -/
  im_X : ∀ r : ℝ, 0 < r → τ₀ < r ^ (5 / 4 : ℝ) → |(X r).im| < π
  /-- `S₊ ∼ ∑_{k≥1} Z_{2k}(γ₋)` at every order. -/
  asymp_plus : ∀ N : ℕ, ∃ C R : ℝ, ∀ r : ℝ, 0 < r → τ₀ < r ^ (5 / 4 : ℝ) → R ≤ r →
    ‖Sp r - ∑ k ∈ Ico 1 N, K k * rayPt r ^ (nu k : ℂ)‖ ≤ C * r ^ nu N
  /-- `S₋ ∼ ∑_{k≥1} Z_{2k}(γ₋)` at every order. -/
  asymp_minus : ∀ N : ℕ, ∃ C R : ℝ, ∀ r : ℝ, 0 < r → τ₀ < r ^ (5 / 4 : ℝ) → R ≤ r →
    ‖Sm r - ∑ k ∈ Ico 1 N, K k * rayPt r ^ (nu k : ℂ)‖ ≤ C * r ^ nu N

namespace StokesJump

variable {D : ℂ → ℂ} {K : ℕ → ℂ} {τ₀ : ℝ} (S : StokesJump D K τ₀)

/-- `d(ω⁻¹a)` is real on the ray (Cor. `cor:sr-median`(a)), so `X` is real.

v3: beyond (cf. cor:sr-median, l. 8313) -/
theorem X_real (hR : Reflection D) {r : ℝ} (hr : 0 < r) (hτ : τ₀ < r ^ (5 / 4 : ℝ)) :
    (S.X r).im = 0 := by
  have hc := hR.dn_rot_real_on_ray (conj_on_ray r)
  rw [← rayPt, ← S.exp_X r hr hτ] at hc
  have him : (exp (S.X r)).im = 0 := by
    have := congrArg im hc; rw [conj_im] at this; linarith
  rw [exp_im] at him
  have hs : Real.sin (S.X r).im = 0 :=
    (mul_eq_zero.mp him).resolve_left (Real.exp_pos _).ne'
  have hb := S.im_X r hr hτ
  exact (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp hb).1 (abs_lt.mp hb).2).mp hs

/-- The jump is real: `S₊ − S₋ = log(1 + d(ω⁻¹a))` with `1 + d(ω⁻¹a) ∈ [½, 3/2]`.

v3: beyond (cf. thm:det-stokes, l. 8056; cor:sr-median, l. 8313) -/
theorem jump_eq_real (hR : Reflection D) {r : ℝ} (hr : 0 < r) (hτ : τ₀ < r ^ (5 / 4 : ℝ)) :
    S.Sp r - S.Sm r = (Real.log (1 + (dn D (ω⁻¹ * rayPt r)).re) : ℂ) ∧
      1 / 2 ≤ 1 + (dn D (ω⁻¹ * rayPt r)).re := by
  have hc := hR.dn_rot_real_on_ray (conj_on_ray r)
  rw [← rayPt] at hc
  have hreal : ((dn D (ω⁻¹ * rayPt r)).re : ℂ) = dn D (ω⁻¹ * rayPt r) :=
    conj_eq_iff_re.mp hc
  have hsm := S.small r hr hτ
  rw [S.exp_X r hr hτ] at hsm
  have hle : |(dn D (ω⁻¹ * rayPt r)).re| ≤ 1 / 2 := (abs_re_le_norm _).trans hsm
  have hpos : 1 / 2 ≤ 1 + (dn D (ω⁻¹ * rayPt r)).re := by
    linarith [(abs_le.mp hle).1]
  refine ⟨?_, hpos⟩
  rw [S.jump r hr hτ, S.exp_X r hr hτ, ← hreal, ← ofReal_one, ← ofReal_add,
    ← ofReal_log (by linarith), ofReal_re]

include S in
/-- `Re S₊ = ½ log(1 + d(ω⁻¹a))`: Cor. `cor:sr-median`(a) with `T = Z₀(γ₋)(a)` imaginary.

v3: beyond (cf. cor:sr-median, l. 8313) -/
theorem re_plus (hT : TSystem D) (hR : Reflection D) (P : ℕ → ℝ)
    (hK : ∀ k, K k = P k * exp (π * I * nu k / 5)) {r : ℝ} (hr : 0 < r)
    (hτ : τ₀ < r ^ (5 / 4 : ℝ)) :
    (S.Sp r).re = Real.log (1 + (dn D (ω⁻¹ * rayPt r)).re) / 2 := by
  have h := sr_median_re hT hR P hK 1 hr (L := kappa0 + Zm K 1 (rayPt r) + S.Sp r)
    (S.plus r hr hτ)
  rw [← rayPt] at h
  rw [← h]; congr 1; ring

include S in
/-- `Re S₋ = −½ log(1 + d(ω⁻¹a))`.

v3: beyond (cf. cor:sr-median, l. 8313) -/
theorem re_minus (hT : TSystem D) (hR : Reflection D) (P : ℕ → ℝ)
    (hK : ∀ k, K k = P k * exp (π * I * nu k / 5)) {r : ℝ} (hr : 0 < r)
    (hτ : τ₀ < r ^ (5 / 4 : ℝ)) :
    (S.Sm r).re = -(Real.log (1 + (dn D (ω⁻¹ * rayPt r)).re) / 2) := by
  have hp := S.re_plus hT hR P hK hr hτ
  have hj := congrArg re (S.jump_eq_real hR hr hτ).1
  rw [sub_re, ofReal_re] at hj
  linarith

/-- **Cor. `cor:sr-median`(b)** (eq. `eq:sr-median`), from Theorem `thm:det-stokes`(iii) and
Cor. `cor:sr-median`(a): on the ray, with `S_med = ½(S₊ + S₋)`,
`log D = κ₀ + Z₀(γ₋)(a) + S_med + ½ log(1 + e^{X})` (for the branch `κ₀ + Z₀(γ₋) + S₊`),
`S_med` is purely imaginary and `X` is real.

v3: beyond (cf. cor:sr-median, l. 8313; thm:det-stokes, l. 8056) -/
theorem sr_median (hT : TSystem D) (hR : Reflection D) (P : ℕ → ℝ)
    (hK : ∀ k, K k = P k * exp (π * I * nu k / 5)) {r : ℝ} (hr : 0 < r)
    (hτ : τ₀ < r ^ (5 / 4 : ℝ)) :
    exp (kappa0 + Zm K 1 (rayPt r) + (S.Sp r + S.Sm r) / 2 + log (1 + exp (S.X r)) / 2) =
        D (rayPt r) ∧
      ((S.Sp r + S.Sm r) / 2).re = 0 ∧ (S.X r).im = 0 := by
  refine ⟨?_, ?_, S.X_real hR hr hτ⟩
  · rw [← S.plus r hr hτ, ← S.jump r hr hτ]; congr 1; ring
  · rw [div_re, add_re, S.re_plus hT hR P hK hr hτ, S.re_minus hT hR P hK hr hτ]
    simp

/-! ### The form of Conjecture `conj:jumps` -/

/-- **The data the paper fixes for Conjecture `conj:jumps` on this ray** (text after
`conj:jumps`; rem. `rem:sr-scope`(b)): with `γ₊ ↦ γ₁ = (1,0)`, `γ₋ ↦ γ₂ = (0,1)`,
`γ_vis = γ₋` and the active class `γ = −γ₊`, `⟨γ_vis, γ⟩ = 1` and `Ω(γ) = 1` in both chambers.

v3: beyond (cf. conj:jumps, l. 6302) -/
theorem jump_sign :
    Pentagon.pair (0, 1) (-1, 0) = 1 ∧ DetJumps.omegaTwo (-1, 0) = 1 ∧
      DetJumps.omegaThree (-1, 0) = 1 := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp [DetJumps.omegaTwo, DetJumps.omegaThree]

/-- **The jump in the form of `DetJumps.ConjJumpsExpAt`**: `e^{S₊ − S₋} = (1 + e^{X})^{Ω⟨γ_vis, γ⟩}`
with `Ω⟨γ_vis, γ⟩ = Ω(−γ₁)⟨γ₂, −γ₁⟩ = 1` (either chamber) and `e^{−𝒱_γ} = e^{X}`.

v3: beyond (cf. conj:jumps, l. 6302; eq:sr-jump, l. 8084) -/
theorem exp_jump_eq_conj_form {r : ℝ} (hr : 0 < r) (hτ : τ₀ < r ^ (5 / 4 : ℝ))
    (Ω : ℤ × ℤ → ℤ) (hΩ : Ω = DetJumps.omegaTwo ∨ Ω = DetJumps.omegaThree) :
    exp (S.Sp r - S.Sm r) = (1 + exp (S.X r)) ^ (Ω (-1, 0) * Pentagon.pair (0, 1) (-1, 0)) := by
  have hne : 1 + exp (S.X r) ≠ 0 := by
    intro h
    have hs := S.small r hr hτ
    rw [show exp (S.X r) = -1 by linear_combination h] at hs
    norm_num at hs
  have h1 : Ω (-1, 0) * Pentagon.pair (0, 1) (-1, 0) = 1 := by
    obtain ⟨hp, h2, h3⟩ := jump_sign
    rcases hΩ with rfl | rfl
    · rw [h2, hp]; rfl
    · rw [h3, hp]; rfl
  rw [h1, zpow_one, S.jump r hr hτ, exp_log hne]

end StokesJump

end K3Atoms.DetTSystem
