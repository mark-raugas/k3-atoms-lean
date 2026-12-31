module

public import Mathlib
public import K3Atoms.DetLGUnique
public import K3Atoms.DetLGVolterra

/-!
# Theorem `thm:det-lg` with its analytic input proved

`volterraLG` (`K3Atoms.DetLGVolterra`) proves Olver's Liouville–Green theorem `VolterraLG`, the
analytic input (Step 3) of the proof of Theorem `thm:det-lg` (v3, App.
`app:det-lg`). Here it is discharged from the end-to-end results, so that Prop. `prop:det-log2`
and Cor. `cor:det-golden` rest only on the zero data, the order bound, Sibuya's value `D(0)` and
the geometric input: the Liouville normal form of `D` (Steps 1, 2, 4, 5, 6), in the form
`LiouvilleNormalForm D` or the weaker `RecessiveNormalForm D`.

## Main results

* `det_log2_golden_of_liouville`: from `LiouvilleNormalForm D`;
* `det_log2_golden_of_recessive'`: from `RecessiveNormalForm D`.
-/

@[expose] public section

namespace K3Atoms.DetLG

open Complex SpecialValues K3Atoms.HWKB K3Atoms.ZetaReflection

/-- **Prop. `prop:det-log2` and Cor. `cor:det-golden` from the Liouville normal form.**
`det_log2_golden_of_lg_no_sec` with Olver's theorem `VolterraLG` proved (`volterraLG`).

v3-note: the first upload of v3 assumed (H_WKB); here its leading-order content is derived from the
Liouville normal form of `D`, the geometric input of the v3 proof of Theorem `thm:det-lg`.

v3: eq:det-zeta0, l. 4994; prop:det-log2, l. 5791; cor:det-golden, l. 5824 -/
theorem det_log2_golden_of_liouville {ι : Type*} (Z : ZeroData ι) (hσ : Z.σ₀ < 2)
    {D : ℂ → ℂ} (hD : Differentiable ℂ D) {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10))))
    (N : LiouvilleNormalForm D) :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation Z ζc),
      (∀ s : ℂ, -(5 / 4 : ℝ) < s.re → s ≠ 5 / 4 → s ∈ C.U) ∧
      ζc 0 = 0 ∧ DetHadamard.kappa1 D (ζc 1) = 0 ∧
      (DetHadamard.kappa0 D (deriv ζc 0)).re = Real.log 2 ∧
      (∀ a, ‖D a‖ = 2 * ‖DetHadamard.zetaDet Z.lam (deriv ζc 0) (ζc 1) a‖) ∧
      deriv ζc 0 = -(Real.log Real.goldenRatio : ℂ) ∧
      exp (DetHadamard.kappa0 D (deriv ζc 0)) = 2 * e10 ∧
      ∃ k : ℤ, DetHadamard.kappa0 D (deriv ζc 0) =
        Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) :=
  det_log2_golden_of_lg_no_sec Z hσ hD hρ hDo hzeros hsib N volterraLG

/-- **Prop. `prop:det-log2` and Cor. `cor:det-golden` from one recessive pair per `a`**
(the form in which Step 6 of the v3 proof produces the Liouville normal form), with
`VolterraLG` proved.

v3-note: as `det_log2_golden_of_liouville`, with the weaker input `RecessiveNormalForm D`.

v3: eq:det-zeta0, l. 4994; prop:det-log2, l. 5791; cor:det-golden, l. 5824 -/
theorem det_log2_golden_of_recessive' {ι : Type*} (Z : ZeroData ι) (hσ : Z.σ₀ < 2)
    {D : ℂ → ℂ} (hD : Differentiable ℂ D) {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10))))
    (R : RecessiveNormalForm D) :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation Z ζc),
      (∀ s : ℂ, -(5 / 4 : ℝ) < s.re → s ≠ 5 / 4 → s ∈ C.U) ∧
      ζc 0 = 0 ∧ DetHadamard.kappa1 D (ζc 1) = 0 ∧
      (DetHadamard.kappa0 D (deriv ζc 0)).re = Real.log 2 ∧
      (∀ a, ‖D a‖ = 2 * ‖DetHadamard.zetaDet Z.lam (deriv ζc 0) (ζc 1) a‖) ∧
      deriv ζc 0 = -(Real.log Real.goldenRatio : ℂ) ∧
      exp (DetHadamard.kappa0 D (deriv ζc 0)) = 2 * e10 ∧
      ∃ k : ℤ, DetHadamard.kappa0 D (deriv ζc 0) =
        Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) :=
  det_log2_golden_of_recessive Z hσ hD hρ hDo hzeros hsib R volterraLG

end K3Atoms.DetLG
