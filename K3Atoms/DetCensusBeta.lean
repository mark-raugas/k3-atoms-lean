module

public import Mathlib
public import K3Atoms.DetCensusChart
public import K3Atoms.DetBetaBound

/-!
# The census with the actual period constant `β = B(3/4, 3/2)`

Supports, in arXiv:2608.12191 (v3), Thm. `thm:det-census` and
Prop. `prop:det-zeros-eff`: `wall_census_beta` and `census_beta` are
`K3Atoms.DetCensusWall.wall_census` and `K3Atoms.DetCensusWall.census` with the
hypothesis `0 < β ≤ 0.959` discharged by the enclosure of `K3Atoms.DetBetaBound`. The remaining
inputs are the `T`-system, the reflection, entireness, the leading coefficient
`−iK₀ = βe^{3iπ/4}`, the effective bound `EffBound` (Lemma `lem:det-lg-eff`) and the
small-`|a|` certificate.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace K3Atoms.DetCensusWall

open K3Atoms.SpecialValues K3Atoms.DetTSystem K3Atoms.DetBetaBound

variable {D : ℂ → ℂ} {K : ℕ → ℂ}

/-- **The zeros on the wall sector with `β = B(3/4, 3/2)`**: `wall_census` at `β = betaConst`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem wall_census_beta (hD : Differentiable ℂ D) (hT : TSystem D)
    (hK : -I * K 0 = kap betaConst) (E : EffBound D K betaConst) :
    ∃ z : ℕ → ℂ,
      (∀ n, 1 ≤ n → z n ∈ wallOpen ∧
        Phi betaConst (z n) ∈ ball (wallCentre n) (DetCensusEta.eta betaConst n) ∧
        D (z n) = 0 ∧ deriv D (z n) ≠ 0 ∧ rho0 betaConst ≤ ‖z n‖) ∧
      (∀ n m, 1 ≤ n → 1 ≤ m → z n = z m → n = m) ∧
      (∀ a, a ≠ 0 → 2 * π / 5 ≤ arg a → arg a ≤ 4 * π / 5 → rho0 betaConst ≤ ‖a‖ → D a = 0 →
        ∃ n, 1 ≤ n ∧ a = z n) :=
  wall_census hD hT betaConst_pos betaConst_le hK E

/-- **The census with `β = B(3/4, 3/2)`** (Thm. `thm:det-census`): `census` at `β = betaConst`.

v3: beyond (cf. thm:det-census, l. 9321) -/
theorem census_beta (hD : Differentiable ℂ D) (hT : TSystem D) (hR : Reflection D)
    (hK : -I * K 0 = kap betaConst) (E : EffBound D K betaConst) {a₀ : ℂ}
    (ha₀ : ‖a₀‖ < rho0 betaConst)
    (hcert : ∀ a, ‖a‖ < rho0 betaConst →
      (D a = 0 ↔ a = a₀ ∨ a = ω⁻¹ * (starRingEnd ℂ) a₀)) :
    ∃ z : ℕ → ℂ,
      (∀ n, 1 ≤ n → z n ∈ wallOpen ∧
        Phi betaConst (z n) ∈ ball (wallCentre n) (DetCensusEta.eta betaConst n) ∧
        D (z n) = 0 ∧ deriv D (z n) ≠ 0 ∧ rho0 betaConst ≤ ‖z n‖) ∧
      (∀ n m, 1 ≤ n → 1 ≤ m → z n = z m → n = m) ∧
      ∀ a, D a = 0 ↔ (a = a₀ ∨ a = ω⁻¹ * (starRingEnd ℂ) a₀ ∨
        ∃ n, 1 ≤ n ∧ (a = z n ∨ a = ω⁻¹ * (starRingEnd ℂ) (z n))) :=
  census hD hT hR betaConst_pos betaConst_le hK E ha₀ hcert

end K3Atoms.DetCensusWall
