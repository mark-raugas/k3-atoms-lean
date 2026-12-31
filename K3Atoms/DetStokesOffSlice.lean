module

public import Mathlib
public import K3Atoms.DetTwoTermOffSlice
public import K3Atoms.DetBetaBound

/-!
# The Stokes data off the symmetric slice: the exact, finite parts

Supports the companion paper on the cubic oscillator (in preparation), on the Borel plane and the
Stokes jumps of the
spectral determinant `D(a, b; ħ)` of the deformed cubic oscillator near the slice `b = 0`, the
extension of Theorem `thm:det-stokes` that Remark `rem:det-b-scope` leaves open (v3: beyond (cf.
thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130)). Everything below is exact algebra, phase
bookkeeping on the reflection, or real inequalities; the Borel–Laplace analysis is not touched.

The statements of the companion paper referred to are its covering lemma, its Stokes theorem and
its corollary on the three chambers near the slice, its lemma on the first quantum periods near
the slice and its proposition on the reflection and the median; the module
`K3Atoms.DetTwoTermOffSlice` (C1–C8) supplies the rotated `T`-system.

## Main results

* S1: `SibuyaCauchyB.cover` (`𝔡(e^{iπn}ħ)` for `n ∈ ℤ`), `cover_natCast`, `cover_add_five`,
  `cover_tsystem` (`f_n f_{n+1} = 1 + f_{n+3}` on `ℤ`);
* S2: the eight chamber formulas `StokesB.ch₁ … ch₈` and the ten crossings `cross_*` (the
  formula on the left of each Stokes ray equals the one on the right after the
  Delabaere–Dillinger–Pham substitution; the last one gives `1/Y`); the DDP automorphisms
  `ddp γ` on `(K^×)²` for `γ ∈ ℤ²` with `⟨γ₋, γ₊⟩ = −1`, their four instances `ddp_*` and the
  invariance `chi_ddp_self` of the active class; the cluster variables `clusterVar` with
  `cluster_tsystem` on `ℤ/5`, `cluster_A2` (the order `f₀, f₃, f₁, f₄, f₂`), `cluster_chambers`
  (the five values are the chamber formulas at the rotated arguments), `mutA2_iterate_five`
  (Zamolodchikov periodicity), `cluster_cross_B_add_pi` and the pentagon `ddp_pentagon`;
* S3: `iotaB` with `iotaB_iotaB`, `iotaB_sig_iotaB` (`ιρι = ρ⁻¹`), `iotaB_sig_sq`,
  `sig_three_iotaB_sig`, `iotaB_sig`; the representation `repB r α ς` with `repB_add_two_pi`,
  `iotaB_sig_repB` (`(α, ς) ↦ (2π/5 − α, −ς̄)`) and the fixed points `repB_fixed_imag`,
  `repB_fixed_real`, `A_sharp`;
* S4 (reflection as a hypothesis): `dB_iotaB`, `SibuyaCauchyB.d_one_eq_conj_sharp`,
  `d_three_eq_conj_sharp`, `d_zero_mul_conj_sharp`;
* S5: `StokesB.median_iff` (`S′_c = −S̄_c ⟺ Re c = 1/2`), `median_real_iff`;
* S6: `StokesB.hasSum_pole_pair` and `poleCoef_even`, `poleCoef_odd` (the leading term of the
  large orders);
* S7: `StokesB.rays_strictMono`, `chamber_lengths_pos`, `chamber_lengths_sum`,
  `ray_mem_persist`, `ray_mem_plus`, `overlap_rays`, `cover_gaps`, `m_bounds`, `theta_bounds`,
  `sector_sub`;
* S8: `StokesB.s2_exact`, `z2coef_eq` (the weights `1/8`, `7/4`), `G4_mul_H4`,
  `Bq_quarter_half`, `betaIntegral_quarter_half`, `Bq_neg_quarter_neg_half`, `betaConst_eq_G4`,
  `z0_mul_z1` (`z₀z₁ = −4π/5`), `z1_sq`, `z0_mul_z2`, `z0_mul_conj_z2`, `eps1_zero`
  (`ε₁(0) = π/10`), `eps1_deriv` (`ε₁′(0) = −ic₊`), `g_deriv` (`g′(0) = c₋`),
  `Gamma_quarter_pow_eight_gt` (`Γ(1/4)⁸ > (1344/5)π⁴`, from `Γ(3/4) ≤ 1.22551` of
  `K3Atoms.DetBetaBound`) and `cMinus_pos`.

## What is assumed

The reflection `D(ι(a, b)) = −ω³ conj D(a, b)` off the slice (the companion paper's proof
of part (b) of the proposition on the reflection and the median, from
`conj y₀(x̄; ā, b̄) = y₀(x; a, b)`) is a hypothesis of S4. The
identification of the loop integrals `z_n` with the Beta values (finite parts), the Borel sums,
the lateral sums and the jumps are analytic and are not formalized: S2 is the algebra of the
substitutions, S8 the algebra of the Gamma values.
-/

@[expose] public section

open Complex Finset Filter Topology ComplexConjugate K3Atoms.SpecialValues
open scoped Real

namespace K3Atoms.DetTSystem

/-! ### S1. The determinant on the universal cover -/

namespace SibuyaCauchyB

variable (S : SibuyaCauchyB)

/-- **The covering lemma near the slice**: `f_n = 𝔡(e^{iπn}ħ) = d_{n mod 5}` for `n ∈ ℤ`, the values of the
determinant on the universal cover at the rotated points.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
noncomputable def cover (p : ℂ × ℂ) (n : ℤ) : ℂ := S.dz p (n : ZMod 5)

theorem cover_natCast (p : ℂ × ℂ) (j : ℕ) : S.cover p j = S.d j p := by
  simp only [cover, dz, Int.cast_natCast, ZMod.val_natCast]
  exact (S.d_mod j p).symm

/-- **The covering lemma near the slice**, the period `5π`: `𝔡(e^{5πi}ħ) = 𝔡(ħ)` (from `ρ⁵ = id`).

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cover_add_five (p : ℂ × ℂ) (n : ℤ) : S.cover p (n + 5) = S.cover p n := by
  simp only [cover, Int.cast_add]
  congr 1
  rw [show ((5 : ℤ) : ZMod 5) = 0 by decide, add_zero]

/-- **The covering lemma near the slice**, eq. the covering lemma near the slice: `𝔡(ħ)𝔡(e^{iπ}ħ) = 1 + 𝔡(e^{3πi}ħ)` on the cover.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cover_tsystem (p : ℂ × ℂ) (n : ℤ) :
    S.cover p n * S.cover p (n + 1) = 1 + S.cover p (n + 3) := by
  simp only [cover, Int.cast_add, Int.cast_one, Int.cast_ofNat]
  exact S.dz_tsystem p _

end SibuyaCauchyB

/-! ### S2. The chamber formulas, the DDP automorphisms and the cluster variables -/

namespace StokesB

section Chambers

variable {K : Type*} [Field K]

/-- **The corollary on the three chambers near the slice**, first chamber `(B − 2π, B − π)`: `𝔡 = Y`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def ch₁ (_X Y : K) : K := Y

/-- Second chamber `(B − π, A − 2π)`: `𝔡 = Y(1 + X)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def ch₂ (X Y : K) : K := Y * (1 + X)

/-- Third chamber `(A − 2π, B)`: `𝔡 = XY + X + Y`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def ch₃ (X Y : K) : K := X * Y + X + Y

/-- Fourth chamber `(B, A − π)`: `𝔡 = X(1 + Y)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def ch₄ (X Y : K) : K := X * (1 + Y)

/-- Fifth chamber `(A − π, A)`: `𝔡 = X`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def ch₅ (X _Y : K) : K := X

/-- Sixth chamber `(A, B + 2π)`: `𝔡 = X(1 + Y⁻¹)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def ch₆ (X Y : K) : K := X * (1 + Y⁻¹)

/-- Seventh chamber `(B + 2π, A + π)`: `𝔡 = X + XY⁻¹ + Y⁻¹`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def ch₇ (X Y : K) : K := X + X * Y⁻¹ + Y⁻¹

/-- Eighth chamber `(A + π, B + 3π)`: `𝔡 = Y⁻¹(1 + X)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def ch₈ (X Y : K) : K := Y⁻¹ * (1 + X)

variable {X Y : K}

/-- **Ray `A − 3π`** (class `−γ₊`, `X ↦ X(1 + Y)`): the first formula does not change.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cross_A_sub_three_pi : ch₁ X Y = ch₁ (X * (1 + Y)) Y := rfl

/-- **Ray `B − π`** (class `−γ₋`, `Y ↦ Y/(1 + X)`): `ch₁ = ch₂` after the substitution.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cross_B_sub_pi (hX1 : 1 + X ≠ 0) : ch₁ X Y = ch₂ X (Y / (1 + X)) := by
  simp only [ch₁, ch₂]; field_simp

/-- **Ray `A − 2π`** (class `γ₊`, `X ↦ X/(1 + Y⁻¹)`): `ch₂ = ch₃`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cross_A_sub_two_pi (hY : Y ≠ 0) (hY1 : 1 + Y ≠ 0) :
    ch₂ X Y = ch₃ (X / (1 + Y⁻¹)) Y := by
  have h : 1 + Y⁻¹ = (1 + Y) / Y := by field_simp; ring
  simp only [ch₂, ch₃, h]; field_simp; ring

/-- **Ray `B`** (class `γ₋`, `Y ↦ Y(1 + X⁻¹)`): `ch₃ = ch₄`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cross_B (hX : X ≠ 0) : ch₃ X Y = ch₄ X (Y * (1 + X⁻¹)) := by
  simp only [ch₃, ch₄]; field_simp; ring

/-- **Ray `A − π`** (class `−γ₊`, `X ↦ X(1 + Y)`): `ch₄ = ch₅`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cross_A_sub_pi : ch₄ X Y = ch₅ (X * (1 + Y)) Y := rfl

/-- **Ray `B + π`** (class `−γ₋`, `Y ↦ Y/(1 + X)`): the fifth formula does not change.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cross_B_add_pi : ch₅ X Y = ch₅ X (Y / (1 + X)) := rfl

/-- **Ray `A`** (class `γ₊`, `X ↦ X/(1 + Y⁻¹)`): `ch₅ = ch₆`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cross_A (hY : Y ≠ 0) (hY1 : 1 + Y ≠ 0) : ch₅ X Y = ch₆ (X / (1 + Y⁻¹)) Y := by
  have hY1' : Y + 1 ≠ 0 := by rwa [add_comm]
  simp only [ch₅, ch₆]; field_simp

/-- **Ray `B + 2π`** (class `γ₋`, `Y ↦ Y(1 + X⁻¹)`): `ch₆ = ch₇`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cross_B_add_two_pi (hX : X ≠ 0) (hY : Y ≠ 0) (hX1 : 1 + X ≠ 0) :
    ch₆ X Y = ch₇ X (Y * (1 + X⁻¹)) := by
  have h : 1 + X⁻¹ = (1 + X) / X := by field_simp; ring
  simp only [ch₆, ch₇, h]; field_simp; ring

/-- **Ray `A + π`** (class `−γ₊`, `X ↦ X(1 + Y)`): `ch₇ = ch₈`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cross_A_add_pi (hY : Y ≠ 0) : ch₇ X Y = ch₈ (X * (1 + Y)) Y := by
  simp only [ch₇, ch₈]; field_simp; ring

/-- **Ray `B + 3π`** (class `−γ₋`, `Y ↦ Y/(1 + X)`): `ch₈` becomes `1/Y`, the first formula
moved by the period `5π` (oddness of the Borel sums).

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cross_B_add_three_pi : ch₈ X Y = (Y / (1 + X))⁻¹ := by
  rw [ch₈, inv_div, div_eq_inv_mul]

/-! #### The DDP automorphisms -/

/-- The character `x_γ = X^m Y^n` of the class `γ = mγ₋ + nγ₊` (`X = e^{𝒵₋}`, `Y = e^{𝒵₊}`).

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def chi (γ : ℤ × ℤ) (p : K × K) : K := p.1 ^ γ.1 * p.2 ^ γ.2

/-- The pairing with `⟨γ₋, γ₊⟩ = −1`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def pair (γ μ : ℤ × ℤ) : ℤ := -(γ.1 * μ.2 - γ.2 * μ.1)

theorem pair_minus_plus : pair (1, 0) (0, 1) = -1 := by decide

theorem pair_self (γ : ℤ × ℤ) : pair γ γ = 0 := by simp only [pair]; ring

/-- **The DDP automorphism** of the active class `γ` (the corollary on the three chambers near the slice):
`e^{𝒵_μ} ↦ e^{𝒵_μ}(1 + e^{−𝒵_γ})^{⟨μ,γ⟩}` for `μ = γ₋, γ₊`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def ddp (γ : ℤ × ℤ) (p : K × K) : K × K :=
  (p.1 * (1 + chi (-γ) p) ^ pair (1, 0) γ, p.2 * (1 + chi (-γ) p) ^ pair (0, 1) γ)

/-- The Borel sum of the active class itself does not jump: `x_γ ∘ K_γ = x_γ`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem chi_ddp_self (γ : ℤ × ℤ) (p : K × K) (h : 1 + chi (-γ) p ≠ 0) :
    chi γ (ddp γ p) = chi γ p := by
  simp only [ddp]
  generalize 1 + chi (-γ) p = c at h ⊢
  simp only [chi, pair, mul_zpow, ← zpow_mul]
  have e : c ^ (-(1 * γ.2 - 0 * γ.1) * γ.1) * c ^ (-(0 * γ.2 - 1 * γ.1) * γ.2) = 1 := by
    rw [← zpow_add₀ h]
    convert zpow_zero c using 2; ring
  linear_combination (p.1 ^ γ.1 * p.2 ^ γ.2) * e

/-- Class `−γ₊` (rays `A − π + 2πℤ`): `X ↦ X(1 + Y)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem ddp_neg_plus (p : K × K) : ddp (0, -1) p = (p.1 * (1 + p.2), p.2) := by
  simp [ddp, chi, pair]

/-- Class `γ₊` (rays `A + 2πℤ`): `X ↦ X/(1 + Y⁻¹)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem ddp_plus (p : K × K) : ddp (0, 1) p = (p.1 / (1 + p.2⁻¹), p.2) := by
  simp [ddp, chi, pair, div_eq_mul_inv]

/-- Class `γ₋` (rays `B + 2πℤ`): `Y ↦ Y(1 + X⁻¹)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem ddp_minus (p : K × K) : ddp (1, 0) p = (p.1, p.2 * (1 + p.1⁻¹)) := by
  simp [ddp, chi, pair]

/-- Class `−γ₋` (rays `B + π + 2πℤ`): `Y ↦ Y/(1 + X)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem ddp_neg_minus (p : K × K) : ddp (-1, 0) p = (p.1, p.2 / (1 + p.1)) := by
  simp [ddp, chi, pair, div_eq_mul_inv]

/-- Class `γ₋ + γ₊`: `X ↦ X/(1 + X⁻¹Y⁻¹)`, `Y ↦ Y(1 + X⁻¹Y⁻¹)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem ddp_minus_plus (p : K × K) :
    ddp (1, 1) p = (p.1 / (1 + p.1⁻¹ * p.2⁻¹), p.2 * (1 + p.1⁻¹ * p.2⁻¹)) := by
  simp [ddp, chi, pair, div_eq_mul_inv]

/-- **The pentagon** `K_{γ₋} K_{γ₊} = K_{γ₊} K_{γ₋+γ₊} K_{γ₋}` (`⟨γ₋, γ₊⟩ = −1`), off the
zeros of the denominators. (The companion paper does not use it inside `𝓜`: there the class
`γ₋ + γ₊` contributes no ray.)

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem ddp_pentagon (hX : X ≠ 0) (hY : Y ≠ 0) (hX1 : 1 + X ≠ 0) (hY1 : 1 + Y ≠ 0)
    (hXY : X * Y + Y + 1 ≠ 0) :
    ddp (1, 0) (ddp (0, 1) (X, Y)) = ddp (0, 1) (ddp (1, 1) (ddp (1, 0) (X, Y))) := by
  have hY1' : Y + 1 ≠ 0 := by rwa [add_comm]
  have hX1' : X + 1 ≠ 0 := by rwa [add_comm]
  have h2 : X * Y + X + Y + 1 ≠ 0 := by
    rw [show X * Y + X + Y + 1 = (X + 1) * (Y + 1) by ring]; exact mul_ne_zero hX1' hY1'
  have hL : ddp (1, 0) (ddp (0, 1) (X, Y)) = (X * Y / (Y + 1), (X * Y + Y + 1) / X) := by
    rw [ddp_plus, ddp_minus]
    ext <;> simp only <;> field_simp
    ring
  have e1 : ddp (1, 0) (X, Y) = (X, Y * (X + 1) / X) := by
    rw [ddp_minus, Prod.mk.injEq]; exact ⟨rfl, by field_simp⟩
  have hy1 : Y * (X + 1) / X ≠ 0 := div_ne_zero (mul_ne_zero hY hX1') hX
  have e2 : ddp (1, 1) (X, Y * (X + 1) / X) =
      (X * Y * (X + 1) / (X * Y + Y + 1), (X * Y + Y + 1) / X) := by
    rw [ddp_minus_plus]
    have e3 : 1 + X⁻¹ * (Y * (X + 1) / X)⁻¹ = (X * Y + Y + 1) / (Y * (X + 1)) := by
      field_simp
    simp only [e3]
    ext <;> simp only <;> field_simp
  rw [hL, e1, e2, ddp_plus]
  have hy2 : (X * Y + Y + 1) / X ≠ 0 := div_ne_zero hXY hX
  have e4 : 1 + ((X * Y + Y + 1) / X)⁻¹ = (X * Y + X + Y + 1) / (X * Y + Y + 1) := by
    rw [inv_div, eq_div_iff hXY, add_mul, div_mul_cancel₀ _ hXY]; ring
  rw [e4, div_div_div_cancel_right₀ hXY, show X * Y + X + Y + 1 = (Y + 1) * (X + 1) by ring,
    show X * Y * (X + 1) = (X * Y) * (X + 1) by ring, mul_div_mul_right _ _ hX1']

/-! #### The cluster variables -/

/-- **The five cluster variables** `X, (1 + Y)/X, (1 + X)/Y, Y, (1 + X + Y)/(XY)`: the values
of `𝔡` at `ħ, e^{iπ}ħ, …, e^{4πi}ħ` for `A − π < arg ħ < B + π`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def clusterVar (X Y : K) : ZMod 5 → K :=
  ![X, (1 + Y) / X, (1 + X) / Y, Y, (1 + X + Y) / (X * Y)]

theorem clusterVar_zero (X Y : K) : clusterVar X Y 0 = X := rfl
theorem clusterVar_one (X Y : K) : clusterVar X Y 1 = (1 + Y) / X := rfl
theorem clusterVar_two (X Y : K) : clusterVar X Y 2 = (1 + X) / Y := rfl
theorem clusterVar_three (X Y : K) : clusterVar X Y 3 = Y := rfl
theorem clusterVar_four (X Y : K) : clusterVar X Y 4 = (1 + X + Y) / (X * Y) := rfl

/-- **The `T`-system of the cluster variables**: `f_n f_{n+1} = 1 + f_{n+3}` on `ℤ/5`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130; lem:det-tsystem, l. 7579) -/
theorem cluster_tsystem (hX : X ≠ 0) (hY : Y ≠ 0) (n : ZMod 5) :
    clusterVar X Y n * clusterVar X Y (n + 1) = 1 + clusterVar X Y (n + 3) := by
  fin_cases n
  · show clusterVar X Y 0 * clusterVar X Y 1 = 1 + clusterVar X Y 3
    rw [clusterVar_zero, clusterVar_one, clusterVar_three]; field_simp
  · show clusterVar X Y 1 * clusterVar X Y 2 = 1 + clusterVar X Y 4
    rw [clusterVar_one, clusterVar_two, clusterVar_four]; field_simp; ring
  · show clusterVar X Y 2 * clusterVar X Y 3 = 1 + clusterVar X Y 0
    rw [clusterVar_two, clusterVar_three, clusterVar_zero]; field_simp
  · show clusterVar X Y 3 * clusterVar X Y 4 = 1 + clusterVar X Y 1
    rw [clusterVar_three, clusterVar_four, clusterVar_one]; field_simp; ring
  · show clusterVar X Y 4 * clusterVar X Y 0 = 1 + clusterVar X Y 2
    rw [clusterVar_four, clusterVar_zero, clusterVar_two]; field_simp; ring

/-- **The `A₂` exchange relation** in the order `f₀, f₃, f₁, f₄, f₂`:
`g_n g_{n+2} = 1 + g_{n+1}` for `g_n = f_{3n}`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cluster_A2 (hX : X ≠ 0) (hY : Y ≠ 0) (n : ZMod 5) :
    clusterVar X Y (3 * n) * clusterVar X Y (3 * (n + 2)) = 1 + clusterVar X Y (3 * (n + 1)) :=
  chamber_reindex (cluster_tsystem hX hY) n

/-- **The cluster variables are the chamber formulas** at the rotated arguments: `f₀ = ch₅`,
`f₁ = ch₆` and `f₄ = ch₃` with `(X, Y) ↦ (X⁻¹, Y⁻¹)` (oddness), `f₂ = ch₈`, `f₃ = ch₁`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cluster_chambers (hX : X ≠ 0) (hY : Y ≠ 0) :
    clusterVar X Y 0 = ch₅ X Y ∧ clusterVar X Y 1 = ch₆ X⁻¹ Y⁻¹ ∧
      clusterVar X Y 2 = ch₈ X Y ∧ clusterVar X Y 3 = ch₁ X Y ∧
        clusterVar X Y 4 = ch₃ X⁻¹ Y⁻¹ := by
  refine ⟨rfl, ?_, ?_, rfl, ?_⟩
  · rw [clusterVar_one, ch₆, inv_inv]; field_simp
  · rw [clusterVar_two, ch₈, div_eq_inv_mul]
  · rw [clusterVar_four, ch₃]; field_simp; ring

/-- Across `B + π` the initial cluster variables `(f₀, f₃) = (X, Y)` become `(X, Y(1 + X))`, in the
right-hand sums: `f₃` on `(B + π, A)` is `ch₂`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cluster_cross_B_add_pi (hX1 : 1 + X ≠ 0) :
    clusterVar X (Y / (1 + X)) 0 = X ∧ ch₂ X (Y / (1 + X)) = Y := by
  refine ⟨rfl, ?_⟩
  simp only [ch₂]; field_simp

/-- The `A₂` mutation `(x, y) ↦ (y, (1 + y)/x)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def mutA2 (p : K × K) : K × K := (p.2, (1 + p.2) / p.1)

/-- **Zamolodchikov periodicity** (the pentagon recurrence): `mutA2⁵ = id` off the zeros of
`X, Y, 1 + X, 1 + Y, 1 + X + Y`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem mutA2_iterate_five (hX : X ≠ 0) (hY : Y ≠ 0) (hX1 : 1 + X ≠ 0) (hY1 : 1 + Y ≠ 0)
    (hXY : 1 + X + Y ≠ 0) : mutA2^[5] (X, Y) = (X, Y) := by
  have h1 : mutA2 (X, Y) = (Y, (1 + Y) / X) := rfl
  have h2 : mutA2 (Y, (1 + Y) / X) = ((1 + Y) / X, (1 + X + Y) / (X * Y)) := by
    simp only [mutA2, Prod.mk.injEq, true_and]; field_simp; ring
  have h3 : mutA2 ((1 + Y) / X, (1 + X + Y) / (X * Y)) = ((1 + X + Y) / (X * Y), (1 + X) / Y) := by
    simp only [mutA2, Prod.mk.injEq, true_and]; field_simp; ring
  have h4 : mutA2 ((1 + X + Y) / (X * Y), (1 + X) / Y) = ((1 + X) / Y, X) := by
    simp only [mutA2, Prod.mk.injEq, true_and]; field_simp; ring
  have h5 : mutA2 ((1 + X) / Y, X) = (X, Y) := by
    simp only [mutA2, Prod.mk.injEq, true_and]; field_simp
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [h1, h2, h3, h4, h5]

end Chambers

end StokesB

/-! ### S3. The reflection -/

theorem conj_omega : conj ω = ω⁻¹ := by
  have := congrArg (starRingEnd ℂ) conj_omega_inv'
  rw [conj_conj] at this; exact this.symm

theorem omega_ne_zero : ω ≠ 0 := by rw [omega_eq]; exact pow_ne_zero _ e10_ne_zero

theorem omega_mul_inv : ω * ω⁻¹ = 1 := mul_inv_cancel₀ omega_ne_zero

theorem omega_pow_five : ω ^ 5 = 1 := omega_isPrimitiveRoot.pow_eq_one

theorem omega_inv_eq_pow : ω⁻¹ = ω ^ 4 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact omega_pow_five)

theorem omega_pow_mod (n : ℕ) : ω ^ n = ω ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

/-- **The reflection** `ι(a, b) = (ω⁻¹ā, ωb̄)` (the proposition on the reflection and the median (b)).

v3: beyond (cf. lem:det-reflection, l. 5432; rem:det-b-scope, l. 9130) -/
noncomputable def iotaB (p : ℂ × ℂ) : ℂ × ℂ := (ω⁻¹ * conj p.1, ω * conj p.2)

/-- `ι² = id`.

v3: beyond (cf. lem:det-reflection, l. 5432; rem:det-b-scope, l. 9130) -/
theorem iotaB_iotaB (p : ℂ × ℂ) : iotaB (iotaB p) = p := by
  simp only [iotaB, map_mul, conj_conj, conj_omega, conj_omega_inv']
  ext <;> simp only
  · linear_combination p.1 * omega_mul_inv
  · linear_combination p.2 * omega_mul_inv

/-- `ιρ(a, b) = (ωā, ω⁻¹b̄)`.

v3: beyond (cf. lem:det-reflection, l. 5432; rem:det-b-scope, l. 9130) -/
theorem iotaB_sig (p : ℂ × ℂ) : iotaB (sig p) = (ω * conj p.1, ω⁻¹ * conj p.2) := by
  simp only [iotaB, sig, map_mul, map_pow, conj_omega, omega_inv_eq_pow]
  ext <;> simp only <;> ring_nf
  · rw [omega_pow_mod 36]; norm_num
  · rw [omega_pow_mod 49]; norm_num

/-- `ιρι = ρ⁻¹ = ρ⁴`.

v3: beyond (cf. lem:det-reflection, l. 5432; rem:det-b-scope, l. 9130) -/
theorem iotaB_sig_iotaB (p : ℂ × ℂ) : iotaB (sig (iotaB p)) = sig^[4] p := by
  rw [sig_iterate]
  simp only [iotaB, sig, map_mul, map_pow, conj_conj, conj_omega, omega_inv_eq_pow]
  ext <;> simp only <;> ring_nf
  · rw [omega_pow_mod 52, omega_pow_mod 32]
  · rw [omega_pow_mod 53, omega_pow_mod 48]

/-- `(ιρ)² = id`.

v3: beyond (cf. lem:det-reflection, l. 5432; rem:det-b-scope, l. 9130) -/
theorem iotaB_sig_sq (p : ℂ × ℂ) : iotaB (sig (iotaB (sig p))) = p := by
  rw [iotaB_sig_iotaB, ← Function.iterate_succ_apply, sig_iterate_five]

/-- `ρ³ιρ = ιρ³`.

v3: beyond (cf. lem:det-reflection, l. 5432; rem:det-b-scope, l. 9130) -/
theorem sig_three_iotaB_sig (p : ℂ × ℂ) : sig^[3] (iotaB (sig p)) = iotaB (sig^[3] p) := by
  rw [sig_iterate, sig_iterate]
  simp only [iotaB, sig, map_mul, map_pow, conj_omega, omega_inv_eq_pow]
  ext <;> simp only <;> ring_nf
  · rw [omega_pow_mod 60, omega_pow_mod 100]
  · rw [omega_pow_mod 85, omega_pow_mod 145]

/-- **The representation** `(a, b) = (re^{iα}, r^{3/2}e^{3iα/2}ς)` of the window lemma near the slice.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
noncomputable def repB (r α : ℝ) (ς : ℂ) : ℂ × ℂ :=
  ((r : ℂ) * exp ((α : ℂ) * I), ((r ^ (3 / 2 : ℝ) : ℝ) : ℂ) * exp (3 * (α : ℂ) / 2 * I) * ς)

/-- `(α, ς) ∼ (α + 2π, −ς)`: the two representations of one point.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
theorem repB_add_two_pi (r α : ℝ) (ς : ℂ) : repB r (α + 2 * π) (-ς) = repB r α ς := by
  simp only [repB]
  push_cast
  ext <;> simp only
  · rw [show ((α : ℂ) + 2 * π) * I = α * I + 2 * π * I by ring, exp_add, exp_two_pi_mul_I,
      mul_one]
  · rw [show 3 * ((α : ℂ) + 2 * π) / 2 * I = 3 * α / 2 * I + (π * I + 2 * π * I) by ring,
      exp_add, exp_add, exp_pi_mul_I, exp_two_pi_mul_I]
    ring

/-- **The proposition on the reflection and the median (a)**: `ιρ` acts on representations by
`(α, ς) ↦ (2π/5 − α, ς♯)`, `ς♯ = −ς̄`.

v3: beyond (cf. lem:det-reflection, l. 5432; rem:det-b-scope, l. 9130) -/
theorem iotaB_sig_repB (r α : ℝ) (ς : ℂ) :
    iotaB (sig (repB r α ς)) = repB r (2 * π / 5 - α) (-conj ς) := by
  rw [iotaB_sig]
  simp only [repB, map_mul, conj_ofReal, ← exp_conj, map_div₀, map_ofNat, conj_I]
  have h1 : ω * exp ((α : ℂ) * -I) = exp (((2 * π / 5 - α : ℝ) : ℂ) * I) := by
    rw [show ω = exp (2 * π * I / 5) from rfl, ← exp_add]
    congr 1; push_cast; ring
  have h2 : ω⁻¹ * exp (3 * (α : ℂ) / 2 * -I) = -exp (3 * ((2 * π / 5 - α : ℝ) : ℂ) / 2 * I) := by
    rw [show ω = exp (2 * π * I / 5) from rfl, ← exp_neg,
      show 3 * ((2 * π / 5 - α : ℝ) : ℂ) / 2 * I =
        π * I + (-(2 * π * I / 5) + 3 * (α : ℂ) / 2 * -I) by push_cast; ring,
      exp_add (π * I), exp_pi_mul_I, ← exp_add]
    ring
  ext <;> simp only
  · linear_combination (r : ℂ) * h1
  · linear_combination ((r ^ (3 / 2 : ℝ) : ℝ) : ℂ) * conj ς * h2

/-- **The proposition on the reflection and the median (d)**: for `ς ∈ iℝ` and `α = π/5` the point is fixed by `ιρ`.

v3: beyond (cf. lem:det-reflection, l. 5432; cor:sr-median, l. 8313) -/
theorem repB_fixed_imag (r : ℝ) {ς : ℂ} (h : ς.re = 0) :
    iotaB (sig (repB r (π / 5) ς)) = repB r (π / 5) ς := by
  rw [iotaB_sig_repB, show 2 * π / 5 - π / 5 = π / 5 by ring]
  congr 1
  apply Complex.ext <;> simp [h]

/-- The second family of fixed representations: `α = 6π/5`, `ς ∈ ℝ`.

v3: beyond (cf. lem:det-reflection, l. 5432; rem:det-b-scope, l. 9130) -/
theorem repB_fixed_real (r : ℝ) {ς : ℂ} (h : ς.im = 0) :
    iotaB (sig (repB r (6 * π / 5) ς)) = repB r (6 * π / 5) ς := by
  rw [iotaB_sig_repB, Complex.conj_eq_iff_im.mpr h, show 2 * π / 5 - 6 * π / 5 = -4 * π / 5 by ring,
    ← repB_add_two_pi r (-4 * π / 5) (-ς), neg_neg, show -4 * π / 5 + 2 * π = 6 * π / 5 by ring]

/-- **The proposition on the reflection and the median (a)**, the angle: with `A = (5/4)α + A₊(ς)` and
`A₊(ς♯) = 3π/2 − A₊(ς)`, the reflected point has `A♯ = 2π − A`; so `A = π` is preserved.

v3: beyond (cf. lem:det-reflection, l. 5432; rem:det-b-scope, l. 9130) -/
theorem A_sharp (α Ap : ℝ) :
    5 / 4 * (2 * π / 5 - α) + (3 * π / 2 - Ap) = 2 * π - (5 / 4 * α + Ap) := by
  ring

/-! ### S4. The reflection of the determinant (as a hypothesis) -/

/-- With `D(ι p) = −ω³ conj D(p)`, `d = e^{−κ₀}D` satisfies `d(ι p) = conj d(p)`
(`−ω³ e^{conj κ₀} = e^{κ₀}`).

v3: beyond (cf. lem:det-reflection, l. 5432; rem:det-b-scope, l. 9130) -/
theorem dB_iotaB {D : ℂ × ℂ → ℂ} (hR : ∀ p, D (iotaB p) = -ω ^ 3 * conj (D p)) (p : ℂ × ℂ) :
    dB D (iotaB p) = conj (dB D p) := by
  simp only [dB, hR, map_mul]
  rw [conj_exp_neg_kappa0, exp_neg_kappa0, neg_omega_cube]
  linear_combination (conj (D p) / 2 * e10) * e10_pow_twenty

namespace SibuyaCauchyB

variable (S : SibuyaCauchyB)

/-- **The proposition on the reflection and the median (b)**: `d₁ = conj d₀♯` with `d♯_j = d_j(ιρ(a, b))`.

v3: beyond (cf. lem:det-reflection, l. 5432; cor:sr-median, l. 8313) -/
theorem d_one_eq_conj_sharp (hR : ∀ p, S.D (iotaB p) = -ω ^ 3 * conj (S.D p)) (p : ℂ × ℂ) :
    S.d 1 p = conj (S.d 0 (iotaB (sig p))) := by
  rw [d_zero, dB_iotaB hR, conj_conj]; rfl

/-- **The proposition on the reflection and the median (b)**: `d₃ = conj d₃♯`.

v3: beyond (cf. lem:det-reflection, l. 5432; cor:sr-median, l. 8313) -/
theorem d_three_eq_conj_sharp (hR : ∀ p, S.D (iotaB p) = -ω ^ 3 * conj (S.D p)) (p : ℂ × ℂ) :
    S.d 3 p = conj (S.d 3 (iotaB (sig p))) := by
  simp only [d]
  rw [sig_three_iotaB_sig, dB_iotaB hR, conj_conj]

/-- **The proposition on the reflection and the median (b)**: `d₀ conj d₀♯ = 1 + d₃`.

v3: beyond (cf. lem:det-reflection, l. 5432; cor:sr-median, l. 8313) -/
theorem d_zero_mul_conj_sharp (hR : ∀ p, S.D (iotaB p) = -ω ^ 3 * conj (S.D p)) (p : ℂ × ℂ) :
    S.d 0 p * conj (S.d 0 (iotaB (sig p))) = 1 + S.d 3 p := by
  rw [← S.d_one_eq_conj_sharp hR]; exact S.dn_tsystem 0 p

end SibuyaCauchyB

namespace StokesB

/-! ### S5. The median weight -/

/-- **The proposition on the reflection and the median (c)**: if `S′₊ = −S̄₋`, `S′₋ = −S̄₊` and `S₊ ≠ S₋`, then
`S′_c = −conj S_c` for `S_c = (1 − c)S₊ + cS₋` exactly when `Re c = 1/2`.

v3: beyond (cf. cor:sr-median, l. 8313; rem:det-b-scope, l. 9130) -/
theorem median_iff {Sp Sm : ℂ} (hne : Sp ≠ Sm) (c : ℂ) :
    (1 - c) * -conj Sm + c * -conj Sp = -conj ((1 - c) * Sp + c * Sm) ↔ c.re = 1 / 2 := by
  have hne' : conj Sp - conj Sm ≠ 0 := by
    rw [sub_ne_zero]; exact fun h ↦ hne (star_injective h)
  have hc := Complex.add_conj c
  simp only [map_add, map_mul, map_sub, map_one]
  constructor
  · intro h
    have h2 : (1 - (c + conj c)) * (conj Sp - conj Sm) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [hc] at h3
      have := congrArg Complex.re h3
      simp at this
      linarith
    · exact absurd h3 hne'
  · intro h
    rw [h] at hc
    have hc' : conj c = 1 - c := by
      rw [show (1 : ℂ) = ((2 * (1 / 2) : ℝ) : ℂ) by norm_num, ← hc]; ring
    rw [hc']; ring

/-- Among real weights, `c = 1/2` is the only one.

v3: beyond (cf. cor:sr-median, l. 8313; rem:det-b-scope, l. 9130) -/
theorem median_real_iff {Sp Sm : ℂ} (hne : Sp ≠ Sm) (c : ℝ) :
    (1 - c) * -conj Sm + c * -conj Sp = -conj ((1 - c) * Sp + c * Sm) ↔ c = 1 / 2 := by
  rw [median_iff hne, Complex.ofReal_re]

/-! ### S6. The leading term of the large orders -/

/-- The Taylor coefficients of `−(1/(2πi))(1/(s − t) − 1/(s + t))` at `s = 0`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
noncomputable def poleCoef (t : ℂ) (n : ℕ) : ℂ := (1 + (-1) ^ n) / (2 * π * I * t ^ (n + 1))

/-- **The Stokes theorem near the slice (vi)**, the pole pair `±t₊`: the expansion
`−(1/(2πi))(1/(s − t) − 1/(s + t)) = ∑ poleCoef t n sⁿ` for `|s| < |t|`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem hasSum_pole_pair {s t : ℂ} (hst : ‖s‖ < ‖t‖) :
    HasSum (fun n ↦ poleCoef t n * s ^ n) (-(1 / (2 * π * I)) * (1 / (s - t) - 1 / (s + t))) := by
  have ht : t ≠ 0 := by rintro rfl; simp at hst; linarith [norm_nonneg s]
  have hq : ‖s / t‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 ht)]; exact hst
  have hq' : ‖-(s / t)‖ < 1 := by rwa [norm_neg]
  have h := ((hasSum_geometric_of_norm_lt_one hq).add
    (hasSum_geometric_of_norm_lt_one hq')).mul_left (1 / (2 * π * I * t))
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hst1 : s - t ≠ 0 := by
    intro h0; rw [sub_eq_zero.1 h0] at hst; exact lt_irrefl _ hst
  have hst2 : s + t ≠ 0 := by
    intro h0; rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at hst; exact lt_irrefl _ hst
  have h1q : 1 - s / t ≠ 0 := by
    rw [one_sub_div ht]; exact div_ne_zero (by rw [← neg_sub]; exact neg_ne_zero.2 hst1) ht
  have h2q : 1 - -(s / t) ≠ 0 := by
    rw [sub_neg_eq_add, one_add_div ht, add_comm]; exact div_ne_zero hst2 ht
  have hts : t - s ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hst1
  have e1 : (1 - s / t)⁻¹ = t / (t - s) := by rw [one_sub_div ht, inv_div]
  have e2 : (1 - -(s / t))⁻¹ = t / (t + s) := by rw [sub_neg_eq_add, one_add_div ht, inv_div]
  have hts' : t + s ≠ 0 := by rwa [add_comm]
  convert h using 1
  · funext n
    rw [poleCoef, neg_pow, div_pow, pow_succ]
    have htn : t ^ n * t⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
    field_simp
    linear_combination (-(s ^ n * (-1) ^ n)) * htn
  · rw [e1, e2]
    field_simp
    ring

/-- Even coefficients: `poleCoef t (2k) = 1/(πi t^{2k+1})`, so
`(2k)! poleCoef t (2k) = (2k)!/(πi t^{2k+1})`, the leading term of `Z_{2k+2}`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem poleCoef_even (t : ℂ) (k : ℕ) : poleCoef t (2 * k) = 1 / (π * I * t ^ (2 * k + 1)) := by
  simp only [poleCoef, pow_mul, neg_one_sq, one_pow]
  rw [show (1 : ℂ) + 1 = 2 by norm_num, mul_assoc 2, mul_assoc 2, div_mul_cancel_left₀ two_ne_zero,
    one_div, mul_assoc]

/-- Odd coefficients vanish.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem poleCoef_odd (t : ℂ) (k : ℕ) : poleCoef t (2 * k + 1) = 0 := by
  simp [poleCoef, pow_succ, pow_mul]

/-! ### S7. Window and ray arithmetic -/

section Windows

variable {A B : ℝ}

/-- **The corollary on the three chambers near the slice**: the ten Stokes rays of one period are strictly increasing,
`B − 2π < A − 3π < B − π < A − 2π < B < A − π < B + π < A < B + 2π < A + π < B + 3π`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem rays_strictMono (h1 : π < A - B) (h2 : A - B < 2 * π) :
    B - 2 * π < A - 3 * π ∧ A - 3 * π < B - π ∧ B - π < A - 2 * π ∧ A - 2 * π < B ∧
      B < A - π ∧ A - π < B + π ∧ B + π < A ∧ A < B + 2 * π ∧ B + 2 * π < A + π ∧
        A + π < B + 3 * π := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The eight exact chambers have positive lengths
`π, A − B − π, 2π − (A − B), A − B − π, π, 2π − (A − B), A − B − π, 2π − (A − B)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem chamber_lengths_pos (h1 : π < A - B) (h2 : A - B < 2 * π) :
    0 < A - B - π ∧ 0 < 2 * π - (A - B) := by
  constructor <;> linarith

/-- The eight lengths add up to the period `5π`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem chamber_lengths_sum :
    π + (A - B - π) + (2 * π - (A - B)) + (A - B - π) + π + (2 * π - (A - B)) + (A - B - π) +
      (2 * π - (A - B)) = 5 * π := by ring

/-- `A − 3π ∈ (B − 2π, B − π)` and `B + π ∈ (A − π, A)`: the rays across which the first and
the fifth formulas persist.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem ray_mem_persist (h1 : π < A - B) (h2 : A - B < 2 * π) :
    A - 3 * π ∈ Set.Ioo (B - 2 * π) (B - π) ∧ B + π ∈ Set.Ioo (A - π) A := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- `A − π ∈ (B, B + π)` (the jump direction is not singular for `B̂⁺`) and
`A + 2π ∈ (B + 3π, B + 4π)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem ray_mem_plus (h1 : π < A - B) (h2 : A - B < 2 * π) :
    A - π ∈ Set.Ioo B (B + π) ∧ A + 2 * π ∈ Set.Ioo (B + 3 * π) (B + 4 * π) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The power-rate chambers (the second to fifth widened by `π/2`) overlap consecutively in
intervals of length `π` centred on the Stokes rays `A − 2π`, `B`, `A − π`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem overlap_rays (h1 : π < A - B) (h2 : A - B < 2 * π) :
    Set.Ioo (B - 3 * π / 2) (A - 3 * π / 2) ∩ Set.Ioo (A - 5 * π / 2) (B + π / 2) =
        Set.Ioo (A - 2 * π - π / 2) (A - 2 * π + π / 2) ∧
      Set.Ioo (A - 5 * π / 2) (B + π / 2) ∩ Set.Ioo (B - π / 2) (A - π / 2) =
        Set.Ioo (B - π / 2) (B + π / 2) ∧
      Set.Ioo (B - π / 2) (A - π / 2) ∩ Set.Ioo (A - 3 * π / 2) (A + π / 2) =
        Set.Ioo (A - π - π / 2) (A - π + π / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp only [Set.mem_inter_iff, Set.mem_Ioo] <;>
    constructor
  all_goals first
    | (rintro ⟨⟨a, b⟩, c, d⟩; constructor <;> linarith)
    | (rintro ⟨a, b⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)

/-- **The covering lemma near the slice**: the gaps `(B − π/2, A − 3π/2)` and `(A + π/2, B + 5π/2)` between the
windows `I₋ = (A − 3π/2, A + π/2)` and `I₊ + 5π` are non-empty, of lengths `A − B − π` and
`2π − (A − B)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cover_gaps (h1 : π < A - B) (h2 : A - B < 2 * π) :
    B - π / 2 < A - 3 * π / 2 ∧ A + π / 2 < B + 5 * π / 2 := by
  constructor <;> linarith

/-- `m₁ = 5π/2 − (A − B)` and `m₂ = A − B − π/2` lie in `(π/2, 3π/2)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem m_bounds (h1 : π < A - B) (h2 : A - B < 2 * π) :
    5 * π / 2 - (A - B) ∈ Set.Ioo (π / 2) (3 * π / 2) ∧
      A - B - π / 2 ∈ Set.Ioo (π / 2) (3 * π / 2) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- `θ₋ = π − (A − B) ∈ (−π, 0)` and `θ₊ = 2π − (A − B) ∈ (0, π)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem theta_bounds (h1 : π < A - B) (h2 : A - B < 2 * π) :
    π - (A - B) ∈ Set.Ioo (-π) 0 ∧ 2 * π - (A - B) ∈ Set.Ioo 0 π := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Step S6: for `0 < η < min(A − B − π, 2π − (A − B))` and `|φ| ≤ η`, `φ ∈ (θ₋, θ₊)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem sector_sub {η φ : ℝ} (hη1 : η < A - B - π) (hη2 : η < 2 * π - (A - B))
    (hφ : |φ| ≤ η) : φ ∈ Set.Ioo (π - (A - B)) (2 * π - (A - B)) := by
  have := abs_le.1 hφ
  constructor <;> linarith

end Windows

/-! ### S8. The coefficient algebra of the lemma on the first quantum periods near the slice -/

section Slice

/-- The second WKB coefficient in exact form: with `q = f^{−1/2}`,
`s₂ = f''q³/8 − (5/32)f'²q⁵ = f''q³/48 + (5/48)(f''q³ − (3/2)f'²q⁵)`, the bracket being
`d(f'f^{−3/2})/dx`; with `f'' = 6x` this gives `Z₂ = (1/8)∮ x f^{−3/2} dx`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem s2_exact {K : Type*} [Field K] [CharZero K] (f₁ f₂ q : K) :
    f₂ * q ^ 3 / 8 - 5 / 32 * f₁ ^ 2 * q ^ 5 =
      f₂ * q ^ 3 / 48 + 5 / 48 * (f₂ * q ^ 3 - 3 / 2 * f₁ ^ 2 * q ^ 5) := by ring

/-- The weight `(m + 1)(6m + 1)/8` of `z_{m+1}` in `Z₂(γ₊)(1, ς) = ∑ (m + 1)(6m + 1)z_{m+1}ςᵐ/8`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
def z2coef (m : ℕ) : ℚ := (m + 1) * (6 * m + 1) / 8

/-- `−½∂_a∂_b(a^{(5−6n)/4}bⁿ) = (n(6n − 5)/8)a^{(1−6n)/4}b^{n−1}`: the exponent arithmetic, at
`n = m + 1`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem z2coef_eq (m : ℕ) :
    -(1 / 2) * (((m : ℚ) + 1) * ((5 - 6 * ((m : ℚ) + 1)) / 4)) = z2coef m := by
  simp only [z2coef]; ring

theorem z2coef_zero : z2coef 0 = 1 / 8 := by norm_num [z2coef]

theorem z2coef_one : z2coef 1 = 7 / 4 := by norm_num [z2coef]

/-- `Γ(1/4)`. -/
noncomputable def G4 : ℝ := Real.Gamma (1 / 4)

/-- `Γ(3/4)`. -/
noncomputable def H4 : ℝ := Real.Gamma (3 / 4)

theorem G4_pos : 0 < G4 := Real.Gamma_pos_of_pos (by norm_num)

theorem H4_pos : 0 < H4 := Real.Gamma_pos_of_pos (by norm_num)

/-- `Γ(1/4)Γ(3/4) = π√2`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem G4_mul_H4 : G4 * H4 = π * √2 := by
  have := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4) = π / 4 by ring,
    Real.sin_pi_div_four] at this
  rw [G4, H4, this]
  have h2 : √2 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- The Beta quotient `B(x, y) = Γ(x)Γ(y)/Γ(x + y)`, the analytic continuation used for the
finite parts.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
noncomputable def Bq (x y : ℝ) : ℝ := Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)

/-- `B(1/4, 1/2) = √π Γ(1/4)/Γ(3/4)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem Bq_quarter_half : Bq (1 / 4) (1 / 2) = √π * G4 / H4 := by
  rw [Bq, show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num, Real.Gamma_one_half_eq, G4, H4]; ring

/-- `B(1/4, 1/2)` is the Beta integral.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem betaIntegral_quarter_half :
    Complex.betaIntegral (1 / 4) (1 / 2) = (Bq (1 / 4) (1 / 2) : ℂ) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1 / 4) (t := 1 / 2)
    (by norm_num) (by norm_num)
  have e1 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have e3 : (1 / 4 : ℂ) + 1 / 2 = ((1 / 4 + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e3, e1, e2, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
  rw [← e1, ← e2] at h
  have hG : (Real.Gamma (1 / 4 + 1 / 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4 + 1 / 2)).ne'
  rw [Bq, ofReal_div, ofReal_mul, eq_div_iff hG]
  linear_combination -h

/-- `B(−1/4, −1/2) = −6√π Γ(3/4)/Γ(1/4)` (`Γ(−1/4) = −4Γ(3/4)`, `Γ(−1/2) = −2√π`,
`Γ(−3/4) = −(4/3)Γ(1/4)`).

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem Bq_neg_quarter_neg_half : Bq (-1 / 4) (-1 / 2) = -6 * √π * H4 / G4 := by
  have h1 : Real.Gamma (3 / 4) = -1 / 4 * Real.Gamma (-1 / 4) := by
    rw [show (3 / 4 : ℝ) = -1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h2 : Real.Gamma (1 / 2) = -1 / 2 * Real.Gamma (-1 / 2) := by
    rw [show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h3 : Real.Gamma (1 / 4) = -3 / 4 * Real.Gamma (-3 / 4) := by
    rw [show (1 / 4 : ℝ) = -3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [Real.Gamma_one_half_eq] at h2
  have hG := G4_pos
  rw [Bq, show (-1 / 4 : ℝ) + -1 / 2 = -3 / 4 by norm_num]
  rw [← G4] at h3
  rw [← H4] at h1
  have e1 : Real.Gamma (-1 / 4) = -4 * H4 := by linarith
  have e2 : Real.Gamma (-1 / 2) = -2 * √π := by linarith
  have e3 : Real.Gamma (-3 / 4) = -4 / 3 * G4 := by linarith
  rw [e1, e2, e3]
  field_simp
  ring

/-- `β = B(3/4, 3/2) = 8√π Γ(3/4)/(5Γ(1/4))`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem betaConst_eq_G4 : DetBetaBound.betaConst = 8 * √π * H4 / (5 * G4) := by
  rw [DetBetaBound.betaConst_eq]
  have hGH := G4_mul_H4
  have hG := G4_pos
  have hpi : (√π) ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hs : √π ≠ 0 := by positivity
  have hs2 : √2 ≠ 0 := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [← H4]
  linear_combination (40 * H4) * hGH - 40 * H4 * √2 * hpi

/-- `c₊ = Γ(1/4)⁴/(64π) + 21π³/(5Γ(1/4)⁴)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
noncomputable def cPlus : ℝ := G4 ^ 4 / (64 * π) + 21 * π ^ 3 / (5 * G4 ^ 4)

/-- `c₋ = Γ(1/4)⁴/(64π) − 21π³/(5Γ(1/4)⁴)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
noncomputable def cMinus : ℝ := G4 ^ 4 / (64 * π) - 21 * π ^ 3 / (5 * G4 ^ 4)

/-- `z₀ = β e^{3πi/4}`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
noncomputable def z0 : ℂ := (DetBetaBound.betaConst : ℂ) * exp (3 * π / 4 * I)

/-- `z₁ = ½ e^{iπ/4} B(1/4, 1/2)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
noncomputable def z1 : ℂ := 1 / 2 * exp (π / 4 * I) * (Bq (1 / 4) (1 / 2) : ℂ)

/-- `z₂ = −⅛ e^{−iπ/4} B(−1/4, −1/2)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
noncomputable def z2 : ℂ := -1 / 8 * exp (-(π / 4 * I)) * (Bq (-1 / 4) (-1 / 2) : ℂ)

theorem exp_three_quarter_mul_quarter : exp (3 * π / 4 * I) * exp (π / 4 * I) = -1 := by
  rw [← exp_add, show 3 * (π : ℂ) / 4 * I + π / 4 * I = π * I by ring, exp_pi_mul_I]

theorem exp_half_pi : exp (π / 2 * I) = I := by
  rw [exp_mul_I, ← ofReal_ofNat, ← ofReal_div, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

theorem exp_quarter_sq : exp (π / 4 * I) ^ 2 = I := by
  rw [sq, ← exp_add, show (π : ℂ) / 4 * I + π / 4 * I = π / 2 * I by ring, exp_half_pi]

theorem exp_three_quarter_mul_neg_quarter : exp (3 * π / 4 * I) * exp (-(π / 4 * I)) = I := by
  rw [← exp_add, show 3 * (π : ℂ) / 4 * I + -(π / 4 * I) = π / 2 * I by ring, exp_half_pi]

theorem conj_exp_neg_quarter : conj (exp (-(π / 4 * I))) = exp (π / 4 * I) := by
  rw [← exp_conj]; congr 1
  simp only [map_neg, map_mul, map_div₀, conj_ofReal, map_ofNat, conj_I]; ring

theorem conj_exp_quarter : conj (exp (π / 4 * I)) = exp (-(π / 4 * I)) := by
  rw [← exp_conj]; congr 1
  simp only [map_mul, map_div₀, conj_ofReal, map_ofNat, conj_I]; ring

theorem beta_mul_B1 : DetBetaBound.betaConst * Bq (1 / 4) (1 / 2) = 8 * π / 5 := by
  rw [betaConst_eq_G4, Bq_quarter_half]
  have hG := G4_pos.ne'
  have hH := H4_pos.ne'
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]

theorem B1_sq : Bq (1 / 4) (1 / 2) ^ 2 = G4 ^ 4 / (2 * π) := by
  rw [Bq_quarter_half]
  have hG := G4_pos.ne'
  have hH := H4_pos.ne'
  have hGH := G4_mul_H4
  have hpi := Real.pi_pos.ne'
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, div_eq_div_iff (by positivity) (by positivity)]
  have : (G4 * H4) ^ 2 = 2 * π ^ 2 := by rw [hGH, mul_pow, h2]; ring
  linear_combination (-G4 ^ 2) * this

theorem beta_mul_B2 :
    DetBetaBound.betaConst * Bq (-1 / 4) (-1 / 2) = -96 * π ^ 3 / (5 * G4 ^ 4) := by
  rw [betaConst_eq_G4, Bq_neg_quarter_neg_half]
  have hG := G4_pos.ne'
  have hGH := G4_mul_H4
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpi : (√π) ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have : (G4 * H4) ^ 2 = 2 * π ^ 2 := by rw [hGH, mul_pow, h2]; ring
  have hH2 : H4 ^ 2 = 2 * π ^ 2 / G4 ^ 2 := by
    rw [eq_div_iff (by positivity)]; linear_combination this
  calc 8 * √π * H4 / (5 * G4) * (-6 * √π * H4 / G4) = -48 * (√π) ^ 2 * H4 ^ 2 / (5 * G4 ^ 2) := by
        field_simp; ring
    _ = -96 * π ^ 3 / (5 * G4 ^ 4) := by
        rw [hpi, hH2]; field_simp; ring

/-- **The lemma on the first quantum periods near the slice**: `z₀z₁ = −4π/5`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem z0_mul_z1 : z0 * z1 = -4 * π / 5 := by
  have h := beta_mul_B1
  have e := exp_three_quarter_mul_quarter
  simp only [z0, z1]
  have hc : (DetBetaBound.betaConst : ℂ) * (Bq (1 / 4) (1 / 2) : ℂ) = 8 * π / 5 := by
    exact_mod_cast h
  linear_combination (1 / 2 * exp (3 * π / 4 * I) * exp (π / 4 * I)) * hc +
    (4 * π / 5) * e

/-- **The lemma on the first quantum periods near the slice**: `z₁² = i|z₁|² = iΓ(1/4)⁴/(8π)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem z1_sq : z1 ^ 2 = I * (G4 ^ 4 / (8 * π) : ℝ) ∧ z1 * conj z1 = (G4 ^ 4 / (8 * π) : ℝ) := by
  have h := B1_sq
  have hc : (Bq (1 / 4) (1 / 2) : ℂ) ^ 2 = (G4 ^ 4 / (2 * π) : ℝ) := by exact_mod_cast h
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hee : exp (π / 4 * I) * exp (-(π / 4 * I)) = 1 := by rw [← exp_add]; simp
  constructor
  · simp only [z1]
    rw [mul_pow, mul_pow, exp_quarter_sq, hc]
    push_cast; field_simp; ring
  · simp only [z1, map_mul, conj_ofReal, map_div₀, map_one, map_ofNat, conj_exp_quarter]
    have : (1 / 2 * exp (π / 4 * I) * (Bq (1 / 4) (1 / 2) : ℂ)) *
        (1 / 2 * exp (-(π / 4 * I)) * (Bq (1 / 4) (1 / 2) : ℂ)) =
        1 / 4 * (exp (π / 4 * I) * exp (-(π / 4 * I))) * (Bq (1 / 4) (1 / 2) : ℂ) ^ 2 := by ring
    rw [this, hee, hc]
    push_cast; field_simp; ring

/-- **The lemma on the first quantum periods near the slice**: `z₀z₂ = 12iπ³/(5Γ(1/4)⁴)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem z0_mul_z2 : z0 * z2 = I * (12 * π ^ 3 / (5 * G4 ^ 4) : ℝ) := by
  have h := beta_mul_B2
  have hc : (DetBetaBound.betaConst : ℂ) * (Bq (-1 / 4) (-1 / 2) : ℂ) =
      ((-96 * π ^ 3 / (5 * G4 ^ 4) : ℝ) : ℂ) := by exact_mod_cast h
  have e := exp_three_quarter_mul_neg_quarter
  simp only [z0, z2]
  have : (DetBetaBound.betaConst : ℂ) * exp (3 * π / 4 * I) *
      (-1 / 8 * exp (-(π / 4 * I)) * (Bq (-1 / 4) (-1 / 2) : ℂ)) =
      -1 / 8 * (exp (3 * π / 4 * I) * exp (-(π / 4 * I))) *
        ((DetBetaBound.betaConst : ℂ) * (Bq (-1 / 4) (-1 / 2) : ℂ)) := by ring
  rw [this, e, hc]
  push_cast; ring

/-- **The lemma on the first quantum periods near the slice**: `z₀z̄₂ = −12π³/(5Γ(1/4)⁴)`, so `z₀z₂ = −i z₀z̄₂`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem z0_mul_conj_z2 : z0 * conj z2 = ((-12 * π ^ 3 / (5 * G4 ^ 4) : ℝ) : ℂ) := by
  have h := beta_mul_B2
  have hc : (DetBetaBound.betaConst : ℂ) * (Bq (-1 / 4) (-1 / 2) : ℂ) =
      ((-96 * π ^ 3 / (5 * G4 ^ 4) : ℝ) : ℂ) := by exact_mod_cast h
  have e := exp_three_quarter_mul_quarter
  simp only [z0, z2, map_mul, conj_ofReal, map_div₀, map_neg, map_one, map_ofNat,
    conj_exp_neg_quarter]
  have : (DetBetaBound.betaConst : ℂ) * exp (3 * π / 4 * I) *
      (-1 / 8 * exp (π / 4 * I) * (Bq (-1 / 4) (-1 / 2) : ℂ)) =
      -1 / 8 * (exp (3 * π / 4 * I) * exp (π / 4 * I)) *
        ((DetBetaBound.betaConst : ℂ) * (Bq (-1 / 4) (-1 / 2) : ℂ)) := by ring
  rw [this, e, hc]
  push_cast; ring

/-- **The lemma on the first quantum periods near the slice**: `ε₁(0) = −z₀ · (1/8)z₁ = π/10`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem eps1_zero : -(z0 * ((z2coef 0 : ℂ) * z1)) = π / 10 := by
  rw [z2coef_zero]
  push_cast
  linear_combination (-1 / 8 : ℂ) * z0_mul_z1

/-- **The lemma on the first quantum periods near the slice**: `ε₁′(0) = −(1/8)z₁² − (7/4)z₀z₂ = −i c₊`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem eps1_deriv : -(z0 * ((z2coef 1 : ℂ) * z2) + z1 * ((z2coef 0 : ℂ) * z1)) = -I * cPlus := by
  rw [z2coef_zero, z2coef_one, cPlus]
  push_cast
  have h1 := z1_sq.1
  have h2 := z0_mul_z2
  push_cast at h1 h2
  linear_combination (-7 / 4 : ℂ) * h2 - (1 / 8 : ℂ) * h1

/-- **The lemma on the first quantum periods near the slice**: `g′(0) = (1/8)|z₁|² + (7/4)z₀z̄₂ = c₋` for
`g = Z₀(γ₊)Z₂(γ₋)` at `(1, ς)`, `Z₂(γ₋)(1, ς) = conj Z₂(γ₊)(1, ς̄)`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem g_deriv : z0 * conj ((z2coef 1 : ℂ) * z2) + z1 * conj ((z2coef 0 : ℂ) * z1) = cMinus := by
  rw [z2coef_zero, z2coef_one, cMinus]
  push_cast
  simp only [map_mul, map_div₀, map_ofNat, map_one]
  have h1 := z1_sq.2
  have h2 := z0_mul_conj_z2
  push_cast at h1 h2
  linear_combination (7 / 4 : ℂ) * h2 + (1 / 8 : ℂ) * h1

/-- **`Γ(1/4)⁸ > (1344/5)π⁴`**, from `Γ(3/4) ≤ 1.22551` (log-convexity,
`K3Atoms.DetBetaBound.Gamma_three_quarters_le`) and `Γ(1/4)Γ(3/4) = π√2`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem Gamma_quarter_pow_eight_gt : 1344 / 5 * π ^ 4 < G4 ^ 8 := by
  have hH := DetBetaBound.Gamma_three_quarters_le
  rw [← H4] at hH
  have hH0 := H4_pos
  have hGH := G4_mul_H4
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h8 : G4 ^ 8 * H4 ^ 8 = 16 * π ^ 8 := by
    rw [← mul_pow, hGH, mul_pow, show (√2) ^ 8 = ((√2) ^ 2) ^ 4 by ring, h2]; ring
  have hH8 : H4 ^ 8 ≤ 1.22551 ^ 8 := pow_le_pow_left₀ hH0.le hH 8
  have hpi := Real.pi_gt_d2
  have hpi4 : (3.14 : ℝ) ^ 4 < π ^ 4 := pow_lt_pow_left₀ hpi (by norm_num) (by norm_num)
  have hkey : 1344 / 5 * H4 ^ 8 < 16 * π ^ 4 := by
    have : (1344 / 5 : ℝ) * 1.22551 ^ 8 < 16 * 3.14 ^ 4 := by norm_num
    nlinarith
  have hH8pos : 0 < H4 ^ 8 := by positivity
  have hpi4pos : 0 < π ^ 4 := by positivity
  have : 1344 / 5 * π ^ 4 * H4 ^ 8 < G4 ^ 8 * H4 ^ 8 := by
    rw [h8]; nlinarith
  exact lt_of_mul_lt_mul_right this hH8pos.le

/-- **The lemma on the first quantum periods near the slice**: `c₋ > 0`.

v3: beyond (cf. thm:det-stokes, l. 8056; rem:det-b-scope, l. 9130) -/
theorem cMinus_pos : 0 < cMinus := by
  have h := Gamma_quarter_pow_eight_gt
  have hG := G4_pos
  have hpi := Real.pi_pos
  rw [cMinus, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem cPlus_pos : 0 < cPlus := by
  have hG := G4_pos
  have hpi := Real.pi_pos
  rw [cPlus]; positivity

end Slice

end StokesB

end K3Atoms.DetTSystem
