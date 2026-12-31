module

public import Mathlib
public import K3Atoms.HWKB

/-!
# Further consequences of `(H_WKB)`, derived from the single structure `HypWKB`

`(H_WKB)` is stated as one structure, `HWKB.HypWKB` (the decomposition
`D = e^{F₀+F₂} W[ψ₋, ψ₊]` with `|W[ψ₋, ψ₊]| = 2` and the all-orders expansion of `F₀ + F₂` in the
powers `a^{5/4 − 5k/2}`). `HWKB` derives from it the three consequences collected in `HWKB.Hyp`
(`HypWKB.toHyp`: no `log a`, no `a¹`, constant of real part `log 2`), hence eq.
`eq:det-zeta0`, Prop. `prop:det-log2`, eq. `eq:det-zeta-real`, Cor. `cor:det-golden` and the
vanishing of the anomaly. This module derives the remaining results of arXiv:2608.12191 (v3)
tagged "under (H_WKB)" that are statements about the same data, again from `HypWKB` alone (with
the classical inputs of `DetAsymp`). Every result except `HypWKB.logD_expansion` needs only the
leading-order form `WKBLead X.D` and is proved for it (`WKBLead.zetanorm_canonical`, …,
`WKBLead.assembly_const`, and `WKBLead.logD_lead`, the leading order of `logD_expansion`); the
`HypWKB` versions are corollaries through `HypWKB.toWKBLead`.

## Main results

* `HypWKB.zetanorm_canonical`: `Δ_ζ` has no `log a`, `a log a`, `a⁰` or `a¹` term in its canonical
  expansion (v3: l. 5712–5715);
* `HypWKB.exp_w_eq`, `HypWKB.wronskian_eq`: `W[ψ₋, ψ₊] = e^{κ₀} = 2e^{iπ/10}` exactly. `(H_WKB)`
  assumes only `|W| = 2`; the phase `e^{iπ/10}` follows from Sibuya's `D(0)` and the reflection;
* `HypWKB.dict2`, `HypWKB.logD_expansion`: eq. `eq:det-dict2` at `ħ = 1`, `b = 0`: on the
  positive axis `D = exp(F₀ + F₂ + κ₀)`, so `log D ∼ Z(γ₋) + κ₀` to all orders, with a continuous
  logarithm (v3: eq:det-dict2, l. 4770; l. 4668–4674);
* `assembly_hadamard` (unconditional): in the `μ₅`-assembly `∏_{k ∈ ℤ₅} D(ω^{−2k} a)` the linear
  ambiguities cancel, `∏ D(ω^{−2k}a) = e^{5κ₀} ∏ Δ_ζ(ω^{−2k}a)` (`∑ ω^{−2k} = 0`)
  (v3: l. 5933–5941);
* `HypWKB.assembly_const`, `HypWKB.assembly_wkb`: under `(H_WKB)` the assembly is canonically
  normalised with constant `5κ₀ ≡ log 32 + iπ/2 (mod 2πi)`, `e^{5κ₀} = 32i`
  (v3: l. 5939–5942; l. 326–327; l. 6091–6092).

## Implementation notes

`toyHypWKB` is an instance of `HypWKB`, so the hypotheses are consistent; the theorems
apply to it, and to its leading-order form `toyHypWKB.toWKBLead` (`toy_logD_lead`).

Not derived here: the `ħ`-expansion of eq. `eq:det-dict2` beyond `ħ = 1` and the first
`ħ`-correction (§`sec:detline`), which need the `ħ`-dependence that `HypWKB` does not record.

## References

* arXiv:2608.12191 (v3), eq. `eq:det-zeta0`, Prop. `prop:det-log2`, eq. `eq:det-zeta-real`,
  Cor. `cor:det-golden`, eq. `eq:det-dict2`, §`sec:detline`;
* Sibuya, for the value of `D(0)`.
-/

@[expose] public section

namespace K3Atoms.HWKB

open Complex Filter Topology Asymptotics SpecialValues

open scoped goldenRatio

/-- **The `μ₅`-assembly cancels the linear ambiguities** (unconditional): with
`D(a) = e^{κ₀ + κ₁a} Δ_ζ(a)`, `∏_{k<5} D(ω^{−2k} a) = e^{5κ₀} ∏_{k<5} Δ_ζ(ω^{−2k} a)`.

v3: l. 5933–5941 -/
theorem assembly_hadamard (X : DetAsymp) (a : ℂ) :
    ∏ k ∈ Finset.range 5, X.D ((ω ^ (-2 : ℤ)) ^ k * a)
      = exp (5 * X.κ₀) * ∏ k ∈ Finset.range 5, X.Δζ ((ω ^ (-2 : ℤ)) ^ k * a) := by
  simp only [X.hadamard]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.sum_add_distrib]
  congr 2
  rw [Finset.sum_const, Finset.card_range]
  have : ∑ k ∈ Finset.range 5, X.κ₁ * ((ω ^ (-2 : ℤ)) ^ k * a)
      = X.κ₁ * a * ∑ k ∈ Finset.range 5, (ω ^ (-2 : ℤ)) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [this, sum_omega_pow.2]
  simp

namespace WKBLead

variable {X : DetAsymp} (H : WKBLead X.D)
include H

/-- **`Δ_ζ` is canonical under `(H_WKB)` at leading order**: no `log a`, `a log a`, `a⁰` or `a¹`
term in the canonical expansion of `log Δ_ζ`.

v3: l. 5712–5715 -/
theorem zetanorm_canonical : X.cLogΔ = 0 ∧ X.dΔ = 0 ∧ X.c0Δ = 0 ∧ X.c1Δ = 0 := by
  obtain ⟨h0, h1⟩ := X.voros_canonical H.det_zeta0_wkb H.dΔ_eq_zero
  exact ⟨H.coeffs.1, H.dΔ_eq_zero, h0, h1⟩

/-- `e^w = e^{κ₀}`.

v3: beyond (cf. l. 7130–7132) -/
theorem exp_w_eq : exp H.w = exp X.κ₀ := by
  obtain ⟨c, hc, h⟩ := H.coeffs.2.2.2
  rw [H.zetanorm_canonical.2.2.1, add_zero] at h
  rw [h, Complex.exp_sub, hc, div_one]

/-- **The constant is `2e^{iπ/10}`**, not only of modulus `2`: `WKBLead` assumes `|e^w| = 2`,
and the phase follows from Sibuya's `D(0)` and the reflection.

v3: beyond (cf. l. 7130–7132) -/
theorem wronskian_eq : exp H.w = 2 * e10 := by
  rw [H.exp_w_eq]; exact H.det_golden_wkb.2.1

/-- **eq. `eq:det-dict2` at `ħ = 1`**: `D = exp(F + κ₀)` on the positive axis.

v3: eq:det-dict2, l. 4770 -/
theorem dict2 (a : ℝ) (ha : 0 < a) : X.D a = exp (H.F a + X.κ₀) := by
  rw [H.wronskian_split a ha, Complex.exp_add, Complex.exp_add, H.exp_w_eq]

/-- **`log D = Z₀ a^{5/4} + κ₀ + O(a^{−η})`, with `e^{κ₀} = 2e^{iπ/10}`**: `L = F + κ₀` is a
continuous logarithm of `D` on the positive axis with this leading-order expansion (the
statement `log D = Z₀(γ₋) + log 2 + iπ/10 + O(a^{−5/4})` up to `2πiℤ`).

v3: eq:det-dict2, l. 4770; l. 4668–4674 -/
theorem logD_lead :
    ∃ L : ℝ → ℂ, ContinuousOn L (Set.Ioi 0) ∧ (∀ a : ℝ, 0 < a → exp (L a) = X.D a) ∧
      exp X.κ₀ = 2 * e10 ∧
      (fun a : ℝ ↦ L a - X.κ₀ - H.Z₀ * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) =O[atTop]
        fun a ↦ a ^ (-H.η) := by
  refine ⟨fun a ↦ H.F a + X.κ₀, H.F_cont.add continuousOn_const,
    fun a ha ↦ (H.dict2 a ha).symm, H.det_golden_wkb.2.1, ?_⟩
  simpa only [add_sub_cancel_right] using H.isBigO_F

/-- **The `μ₅`-assembly under `(H_WKB)` at leading order**: `e^{5κ₀} = 32i` and
`∏_{k<5} D(ω^{−2k}a) = 32i ∏_{k<5} Δ_ζ(ω^{−2k}a)`.

v3: l. 5934–5943 -/
theorem assembly_wkb (a : ℂ) :
    exp (5 * X.κ₀) = 32 * I ∧
      ∏ k ∈ Finset.range 5, X.D ((ω ^ (-2 : ℤ)) ^ k * a)
        = 32 * I * ∏ k ∈ Finset.range 5, X.Δζ ((ω ^ (-2 : ℤ)) ^ k * a) := by
  have h5 : exp (5 * X.κ₀) = 32 * I := by
    rw [show (5 : ℂ) * X.κ₀ = ((5 : ℕ) : ℂ) * X.κ₀ by norm_num, Complex.exp_natCast_mul,
      H.det_golden_wkb.2.1, mul_pow, e10_pow_five]
    norm_num
  exact ⟨h5, by rw [assembly_hadamard, h5]⟩

/-- **The assembly constant under `(H_WKB)` at leading order**: `5κ₀ ≡ log 32 + iπ/2 (mod 2πi)`.

v3: l. 5939–5942 -/
theorem assembly_const :
    ∃ k : ℤ, 5 * X.κ₀ = Real.log 32 + Real.pi * I / 2 + k * (2 * Real.pi * I) := by
  obtain ⟨k, hk⟩ := H.det_golden_wkb.2.2
  refine ⟨5 * k, ?_⟩
  rw [hk, show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
  push_cast; ring

end WKBLead

namespace HypWKB

variable {X : DetAsymp} (H : HypWKB X)
include H

/-- **`Δ_ζ` is canonical under `(H_WKB)`**: no `log a`, `a log a`, `a⁰` or `a¹`
term in the canonical expansion of `log Δ_ζ` (`WKBLead.zetanorm_canonical`).

v3: l. 5712–5715 -/
theorem zetanorm_canonical : X.cLogΔ = 0 ∧ X.dΔ = 0 ∧ X.c0Δ = 0 ∧ X.c1Δ = 0 :=
  H.toWKBLead.zetanorm_canonical

/-- `W[ψ₋, ψ₊] = e^{κ₀}`.

v3: beyond (cf. l. 7130–7132) -/
theorem exp_w_eq : exp H.w = exp X.κ₀ := H.toWKBLead.exp_w_eq

/-- **The Wronskian of the Borel-summed WKB pair is `2e^{iπ/10}`** (not only of modulus `2`).

v3: beyond (cf. l. 7130–7132) -/
theorem wronskian_eq : exp H.w = 2 * e10 := H.toWKBLead.wronskian_eq

/-- **eq. `eq:det-dict2` at `ħ = 1`**: `D = exp(F₀ + F₂ + κ₀)` on the positive axis.

v3: eq:det-dict2, l. 4770 -/
theorem dict2 (a : ℝ) (ha : 0 < a) : X.D a = exp (H.F a + X.κ₀) := H.toWKBLead.dict2 a ha

/-- **`log D ∼ Z(γ₋) + κ₀` to all orders**: `L = F₀ + F₂ + κ₀` is a continuous logarithm of `D` on
the positive axis, and `L − κ₀ − ∑_{k<N} Z_k a^{5/4−5k/2} = O(a^{5/4−5N/2})` for every `N`, with
`e^{κ₀} = 2e^{iπ/10}`. (The one result here that uses the all-orders expansion; its leading
order is `WKBLead.logD_lead`.)

v3: eq:det-dict2, l. 4770; l. 4668–4674 -/
theorem logD_expansion :
    ∃ L : ℝ → ℂ, ContinuousOn L (Set.Ioi 0) ∧ (∀ a : ℝ, 0 < a → exp (L a) = X.D a) ∧
      exp X.κ₀ = 2 * e10 ∧
      ∀ N : ℕ, (fun a : ℝ ↦ L a - X.κ₀ - ∑ k ∈ Finset.range N,
        H.Z k * ((a ^ (5 / 4 - 5 * k / 2 : ℝ) : ℝ) : ℂ)) =O[atTop]
          fun a ↦ a ^ (5 / 4 - 5 * N / 2 : ℝ) := by
  refine ⟨fun a ↦ H.F a + X.κ₀, H.F_cont.add continuousOn_const,
    fun a ha ↦ (H.dict2 a ha).symm, H.det_golden_wkb.2.1, fun N ↦ ?_⟩
  simpa only [add_sub_cancel_right] using H.expansion N

/-- **The `μ₅`-assembly under `(H_WKB)`**: `e^{5κ₀} = 32i` and
`∏_{k<5} D(ω^{−2k}a) = 32i ∏_{k<5} Δ_ζ(ω^{−2k}a)`.

v3: l. 5934–5943 -/
theorem assembly_wkb (a : ℂ) :
    exp (5 * X.κ₀) = 32 * I ∧
      ∏ k ∈ Finset.range 5, X.D ((ω ^ (-2 : ℤ)) ^ k * a)
        = 32 * I * ∏ k ∈ Finset.range 5, X.Δζ ((ω ^ (-2 : ℤ)) ^ k * a) :=
  H.toWKBLead.assembly_wkb a

/-- **The assembly constant**: `5κ₀ ≡ log 32 + iπ/2 (mod 2πi)`.

v3: l. 5939–5942 -/
theorem assembly_const :
    ∃ k : ℤ, 5 * X.κ₀ = Real.log 32 + Real.pi * I / 2 + k * (2 * Real.pi * I) :=
  H.toWKBLead.assembly_const

end HypWKB

/-- **Non-vacuity of `WKBLead` over `DetAsymp`**: the toy data with the leading-order form of
`toyHypWKB`; the leading-order consequences apply to it. -/
theorem toy_logD_lead :
    ∃ L : ℝ → ℂ, ContinuousOn L (Set.Ioi 0) ∧ (∀ a : ℝ, 0 < a → exp (L a) = toyDetAsymp.D a) ∧
      exp toyDetAsymp.κ₀ = 2 * e10 ∧
      (fun a : ℝ ↦ L a - toyDetAsymp.κ₀ - toyHypWKB.toWKBLead.Z₀ * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ))
        =O[atTop] fun a ↦ a ^ (-toyHypWKB.toWKBLead.η) :=
  toyHypWKB.toWKBLead.logD_lead

/-- The consequences apply to the toy instance `toyHypWKB` (consistency). -/
theorem toy_assembly_const :
    ∃ k : ℤ, 5 * toyDetAsymp.κ₀ = Real.log 32 + Real.pi * I / 2 + k * (2 * Real.pi * I) :=
  toyHypWKB.assembly_const

end K3Atoms.HWKB
