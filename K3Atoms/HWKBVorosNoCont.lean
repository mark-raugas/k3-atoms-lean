module

public import Mathlib
public import K3Atoms.HWKBVoros
public import K3Atoms.VorosContinuation

/-!
# Prop. `prop:det-log2` and Cor. `cor:det-golden` with the continuation of `ζ_D` as an output

`K3Atoms.HWKBVoros.det_log2_golden_of_zeros` takes the continuation of `ζ_D` (a
`ZetaContinuation` whose domain contains `{Re s > 0} \ {5/4}`) as an input. Here it is an output:
the WKB form of `D` with a power remainder at first order, `F(a) − Z₀ a^{5/4} = O(a^{−η})`, gives
the canonical expansion of `logCanonProd` with remainder `O(a^{−η})` and no `a log a` term
(Theorem B with a power remainder), and Theorem C (`K3Atoms.VorosContinuation`) turns it into a
continuation of `ζ_D` to `{Re s > −η} \ {5/4}`, regular at `0` and `1`. This is the paper's
"`ζ_D` continues meromorphically …; it is regular at `s = 1` and `s = 0`", up to the first pole.

## Main results

* `logCanonProd_sub_eventuallyEq_of_wkb`, `isBigO_logCanonProd_of_wkb` (Theorem B with a power
  remainder): the remainder of the canonical expansion of `logCanonProd` is eventually the
  remainder `F(a) − Z₀ a^{5/4}` of the WKB form, so it inherits any rate.
* `exists_zetaContinuation_of_wkb`: the continuation of `ζ_D` to `{Re s > −η} \ {5/4}` from the
  WKB form with remainder `O(a^{−η})`.
* `WKBData.isBigO_F`, `WKBData.exists_isBigO_F`: `(H_WKB)` gives the first-order remainder
  `O(a^{−5/4})` (only the first term of the expansion is used).
* `det_log2_golden_of_lead`: the conclusions of `det_log2_golden_of_zeros_lead`, from `(H_WKB)` at
  leading order (`WKBLead D`), for a continuation to `{Re s > −η} \ {5/4}` that is constructed,
  with neither the continuation nor a domain hypothesis among the inputs;
  `assembly_const_of_lead`: the same for the `μ₅`-assembly constant.
* `det_log2_golden_of_wkb`, `assembly_const_of_wkb`: the same under `WKBData D` (corollaries
  through `WKBData.toWKBLead`).

## What is assumed

The inputs of `det_log2_golden_of_lead`, all explicit: a zero family (`σ₀ < 2`, closed sector
`|arg λ_i| ≤ π − δ`), `D` entire of order `< 2` with zeros the `−λ_i`, Sibuya's value of `D(0)`,
and `(H_WKB)` at leading order as `WKBLead D`: the decomposition `D = e^{F + w}` on the positive
axis, `|e^w| = 2` and the remainder `F − Z₀ a^{5/4} = O(a^{−η})`, `η > 0`. In the paper's setting
this leading-order form is a theorem of classical asymptotics (Olver's complex Liouville–Green
theorem, with `η = 5/4`; see `WKBLead`), not formalized here. Joint satisfiability needs an
infinite zero family with a genuine WKB expansion (see `K3Atoms.HWKBVoros`).

## References

* arXiv:2608.12191 (v3), the Mellin dictionary before eq. `eq:det-zeta0`, Prop. `prop:det-log2`,
  Cor. `cor:det-golden`
* A. Voros, *Spectral functions, special functions and the Selberg zeta function*,
  Comm. Math. Phys. **110** (1987)
* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 6 and Ch. 10
-/

@[expose] public section

namespace K3Atoms.HWKB

open Complex Filter Topology Asymptotics SpecialValues
open K3Atoms.VorosSum K3Atoms.VorosMellin K3Atoms.VorosDictionary K3Atoms.ZetaReflection
  K3Atoms.VorosContinuation

open scoped goldenRatio

variable {ι : Type*}

/-! ### Theorem B with a power remainder -/

/-- **Theorem B, exact form**: under the hypotheses of `tendsto_logCanonProd_of_wkb` (without the
limit), for some `n ∈ ℤ` the remainder `logCanonProd λ a − canonTerms Z₀ 0 (−D′(0)/D(0)) 0
(w − log D(0) − 2πin) a` is eventually equal to `F(a) − Z₀ a^{5/4}`.

v3: lem:det-mellin, l. 7271 -/
theorem logCanonProd_sub_eventuallyEq_of_wkb (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ}
    (hδ : 0 < δ) (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {D : ℂ → ℂ}
    (hD : Differentiable ℂ D) {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞)) {w : ℂ}
    {F : ℝ → ℂ} (hF : ContinuousOn F (Set.Ioi 0))
    (hsplit : ∀ a : ℝ, 0 < a → D a = exp (F a + w)) (Z₀ : ℂ) :
    ∃ n : ℤ, (fun a ↦ logCanonProd Z.lam a - canonTerms Z₀ 0 (-(deriv D 0 / D 0)) 0
      (w - log (D 0) - n * (2 * Real.pi * I)) a) =ᶠ[atTop]
        fun a : ℝ ↦ F a - Z₀ * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) := by
  have hH := (DetHadamard.hadamard_of_zeroData Z hσ hD hρ hDo hzeros 0 0).1
  set k₁ := deriv D 0 / D 0 with hk₁
  set h : ℝ → ℂ := fun a ↦ F a + w - (log (D 0) + k₁ * a + logCanonProd Z.lam a) with hh
  have hcont : ContinuousOn h (Set.Ioi 0) :=
    (hF.add continuousOn_const).sub ((continuousOn_const.add
      (continuousOn_const.mul continuous_ofReal.continuousOn)).add
      ((continuousOn_logCanonProd Z hσ hδ hsec).mono Set.Ioi_subset_Ici_self))
  have hexp : ∀ a : ℝ, 0 < a → exp (h a) = 1 := by
    intro a ha
    have hDa : D a = exp (log (D 0) + k₁ * a + logCanonProd Z.lam a) := by
      rw [Complex.exp_add, exp_logCanonProd Z hσ hδ hsec ha.le, hH a]
      simp [DetHadamard.kappa0, DetHadamard.kappa1, DetHadamard.zetaDet, hk₁]
    simp only [hh, Complex.exp_sub, ← hsplit a ha, hDa, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hexp 1 one_pos)
  have hconst : ∀ a : ℝ, 0 < a → h a = n * (2 * Real.pi * I) := fun a ha ↦
    (eq_of_exp_eq_one hcont hexp ha one_pos).trans hn
  refine ⟨n, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with a ha
  have hca := hconst a ha
  simp only [hh] at hca
  simp only [canonTerms]
  linear_combination -hca

/-- **Theorem B with a power remainder**: if moreover `F(a) − Z₀ a^{5/4} = O(a^{−η})`, then for
some `n ∈ ℤ`, `logCanonProd λ a = Z₀ a^{5/4} − (D′(0)/D(0)) a + (w − log D(0) − 2πin) + O(a^{−η})`
(no `a log a` and no `log a` term).

v3: lem:det-mellin, l. 7271 -/
theorem isBigO_logCanonProd_of_wkb (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {D : ℂ → ℂ} (hD : Differentiable ℂ D) {ρ : ℝ}
    (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞)) {w : ℂ}
    {F : ℝ → ℂ} (hF : ContinuousOn F (Set.Ioi 0))
    (hsplit : ∀ a : ℝ, 0 < a → D a = exp (F a + w)) {Z₀ : ℂ} {η : ℝ}
    (hO : (fun a : ℝ ↦ F a - Z₀ * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) =O[atTop] fun a : ℝ ↦ a ^ (-η)) :
    ∃ n : ℤ, (fun a ↦ logCanonProd Z.lam a - canonTerms Z₀ 0 (-(deriv D 0 / D 0)) 0
      (w - log (D 0) - n * (2 * Real.pi * I)) a) =O[atTop] fun a : ℝ ↦ a ^ (-η) := by
  obtain ⟨n, hn⟩ :=
    logCanonProd_sub_eventuallyEq_of_wkb Z hσ hδ hsec hD hρ hDo hzeros hF hsplit Z₀
  exact ⟨n, hO.congr' hn.symm EventuallyEq.rfl⟩

/-- **The continuation of `ζ_D` from the WKB form**: under the hypotheses of
`isBigO_logCanonProd_of_wkb` with `η > 0`, the zeta function of the zeros has a continuation `C`
whose domain contains `{Re s > −η} \ {5/4}` (Theorem C, `zetaContinuationOfLogCanonProd`).

v3-note: only the first-order remainder of the WKB expansion is used, so only the first pole
`5/4` of the paper's `5/4 − 5k/2` is reached; the sector hypothesis on the zeros is added.

v3: l. 4988–4994 -/
theorem exists_zetaContinuation_of_wkb (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {D : ℂ → ℂ} (hD : Differentiable ℂ D) {ρ : ℝ}
    (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞)) {w : ℂ}
    {F : ℝ → ℂ} (hF : ContinuousOn F (Set.Ioi 0))
    (hsplit : ∀ a : ℝ, 0 < a → D a = exp (F a + w)) {Z₀ : ℂ} {η : ℝ} (hη : 0 < η)
    (hO : (fun a : ℝ ↦ F a - Z₀ * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) =O[atTop] fun a : ℝ ↦ a ^ (-η)) :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation Z ζc), ∀ s : ℂ, -η < s.re → s ≠ 5 / 4 → s ∈ C.U := by
  obtain ⟨n, hB⟩ := isBigO_logCanonProd_of_wkb Z hσ hδ hsec hD hρ hDo hzeros hF hsplit hO
  exact exists_zetaContinuation_of_logCanonProd Z hσ hδ hsec hη hB

/-- **The first-order remainder of `(H_WKB)`**: `F₀ + F₂ − Z₀ a^{5/4} = O(a^{−5/4})` (the case
`N = 1` of `WKBData.expansion`). -/
theorem WKBData.isBigO_F {D : ℂ → ℂ} (W : WKBData D) :
    (fun a : ℝ ↦ W.F a - W.Z 0 * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) =O[atTop]
      fun a : ℝ ↦ a ^ (-(5 / 4 : ℝ)) := by
  have h := W.expansion 1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_div, sub_zero,
    Nat.cast_one, mul_one] at h
  rwa [show (5 / 4 - 5 / 2 : ℝ) = -(5 / 4) by norm_num] at h

/-- `(H_WKB)` gives a power remainder at first order: `F₀ + F₂ − Z₀ a^{5/4} = O(a^{−η})` for
some `η > 0`. (The only use of the expansion below.) -/
theorem WKBData.exists_isBigO_F {D : ℂ → ℂ} (W : WKBData D) :
    ∃ η : ℝ, 0 < η ∧ (fun a : ℝ ↦ W.F a - W.Z 0 * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) =O[atTop]
      fun a : ℝ ↦ a ^ (-η) :=
  ⟨5 / 4, by norm_num, W.isBigO_F⟩

/-- **Prop. `prop:det-log2` and Cor. `cor:det-golden` from `(H_WKB)` at leading order, with no
Voros input and no continuation input**. Let `Z` be a zero family with `σ₀ < 2` in a closed
sector `|arg λ_i| ≤ π − δ`, `D` entire of order `< 2` with zeros the `−λ_i` and Sibuya's value
`D(0) = (1 + ω)·2e^{−iπ/10}`, and assume the leading-order WKB form of `D` (`W : WKBLead D`:
`D = e^{F + w}` on the positive axis with `F` continuous, `|e^w| = 2`, and
`F − Z₀ a^{5/4} = O(a^{−η})`, `η > 0`). Then the zeta function of the zeros has a continuation
`ζc` (`C : ZetaContinuation Z ζc`) to a domain containing `{Re s > −η} \ {5/4}`, and for it,
with `Δ_ζ` Voros's product, `κ₀ = log D(0) + ζc′(0)` and `κ₁ = D′(0)/D(0) − ζc(1)`:
`ζc(0) = 0`, `κ₁ = 0`, `Re κ₀ = log 2`, `|D(a)| = 2|Δ_ζ(a)|`, `ζc′(0) = −log φ`,
`e^{κ₀} = 2e^{iπ/10}` and `κ₀ ≡ log 2 + iπ/10 (mod 2πi)`.

The leading-order form is a theorem of classical asymptotics in the paper's setting (the complex
Liouville–Green theorem, Olver, *Asymptotics and Special Functions*, Ch. 6 §11 and Ch. 10, with
`η = 5/4`; see `WKBLead`); it is taken as a hypothesis here.

v3-note: the sector hypothesis on the zeros is added; `(H_WKB)` only at leading order on the
positive axis (`WKBLead`), taken as a hypothesis (v3 proves it, Theorem `thm:det-lg`).

v3: l. 4988–4994; eq:det-zeta0, l. 4994; prop:det-log2, l. 5791; cor:det-golden, l. 5824 -/
theorem det_log2_golden_of_lead (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10)))) (W : WKBLead D) :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation Z ζc),
      (∀ s : ℂ, -W.η < s.re → s ≠ 5 / 4 → s ∈ C.U) ∧
      ζc 0 = 0 ∧ DetHadamard.kappa1 D (ζc 1) = 0 ∧
      (DetHadamard.kappa0 D (deriv ζc 0)).re = Real.log 2 ∧
      (∀ a, ‖D a‖ = 2 * ‖DetHadamard.zetaDet Z.lam (deriv ζc 0) (ζc 1) a‖) ∧
      deriv ζc 0 = -(Real.log φ : ℂ) ∧ exp (DetHadamard.kappa0 D (deriv ζc 0)) = 2 * e10 ∧
      ∃ k : ℤ, DetHadamard.kappa0 D (deriv ζc 0) =
        Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) := by
  obtain ⟨ζc, C, hU⟩ := exists_zetaContinuation_of_wkb Z hσ hδ hsec hD hρ hDo hzeros W.F_cont
    W.wronskian_split W.η_pos W.isBigO_F
  have hdom : ∀ s : ℂ, 0 < s.re → s ≠ 5 / 4 → s ∈ C.U := fun s hs h54 ↦
    hU s (by linarith [W.η_pos]) h54
  exact ⟨ζc, C, hU, det_log2_golden_of_zeros_lead Z hσ hδ hsec C hdom hD hρ hDo hzeros hsib W⟩

/-- **Prop. `prop:det-log2` and Cor. `cor:det-golden` with no Voros input and no continuation
input**. Let `Z` be a zero family with `σ₀ < 2` in a closed sector `|arg λ_i| ≤ π − δ`, `D`
entire of order `< 2` with zeros the `−λ_i` and Sibuya's value `D(0) = (1 + ω)·2e^{−iπ/10}`, and
assume `(H_WKB)` for `D` (`W : WKBData D`). Then the zeta function of the zeros has a
continuation `ζc` (`C : ZetaContinuation Z ζc`) to a domain containing `{Re s > −η} \ {5/4}` for
some `η > 0`, and for it, with `Δ_ζ` Voros's product, `κ₀ = log D(0) + ζc′(0)` and
`κ₁ = D′(0)/D(0) − ζc(1)`: `ζc(0) = 0`, `κ₁ = 0`, `Re κ₀ = log 2`, `|D(a)| = 2|Δ_ζ(a)|`,
`ζc′(0) = −log φ`, `e^{κ₀} = 2e^{iπ/10}` and `κ₀ ≡ log 2 + iπ/10 (mod 2πi)`. A corollary of
`det_log2_golden_of_lead` for `W.toWKBLead` (`η = 5/4`).

v3-note: the sector hypothesis on the zeros is added; of `(H_WKB)` (as in `HypWKB`) only the
decomposition `D = e^{F + w}`, `|e^w| = 2` and the first-order remainder of the expansion are
used.

v3: l. 4988–4994; eq:det-zeta0, l. 4994; prop:det-log2, l. 5791; cor:det-golden, l. 5824 -/
theorem det_log2_golden_of_wkb (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10)))) (W : WKBData D) :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation Z ζc),
      (∃ η : ℝ, 0 < η ∧ ∀ s : ℂ, -η < s.re → s ≠ 5 / 4 → s ∈ C.U) ∧
      ζc 0 = 0 ∧ DetHadamard.kappa1 D (ζc 1) = 0 ∧
      (DetHadamard.kappa0 D (deriv ζc 0)).re = Real.log 2 ∧
      (∀ a, ‖D a‖ = 2 * ‖DetHadamard.zetaDet Z.lam (deriv ζc 0) (ζc 1) a‖) ∧
      deriv ζc 0 = -(Real.log φ : ℂ) ∧ exp (DetHadamard.kappa0 D (deriv ζc 0)) = 2 * e10 ∧
      ∃ k : ℤ, DetHadamard.kappa0 D (deriv ζc 0) =
        Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) := by
  obtain ⟨ζc, C, hU, h⟩ := det_log2_golden_of_lead Z hσ hδ hsec hD hρ hDo hzeros hsib W.toWKBLead
  exact ⟨ζc, C, ⟨_, W.toWKBLead.η_pos, hU⟩, h⟩

/-- **The `μ₅`-assembly constant from `(H_WKB)` at leading order, with no continuation input**:
under the hypotheses of `det_log2_golden_of_lead`, for the continuation constructed there,
`5κ₀ ≡ log 32 + iπ/2 (mod 2πi)` (`assembly_const_of_zeros_lead`).

v3: l. 5939–5942 -/
theorem assembly_const_of_lead (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10)))) (W : WKBLead D) :
    ∃ (ζc : ℂ → ℂ) (_ : ZetaContinuation Z ζc), ∃ k : ℤ,
      5 * DetHadamard.kappa0 D (deriv ζc 0) =
        Real.log 32 + Real.pi * I / 2 + k * (2 * Real.pi * I) := by
  obtain ⟨ζc, C, hU⟩ := exists_zetaContinuation_of_wkb Z hσ hδ hsec hD hρ hDo hzeros W.F_cont
    W.wronskian_split W.η_pos W.isBigO_F
  exact ⟨ζc, C, assembly_const_of_zeros_lead Z hσ hδ hsec C
    (fun s hs h54 ↦ hU s (by linarith [W.η_pos]) h54) hD hρ hDo hzeros hsib W⟩

/-- **The `μ₅`-assembly constant with no continuation input**: under the hypotheses of
`det_log2_golden_of_wkb`, for the continuation constructed there,
`5κ₀ ≡ log 32 + iπ/2 (mod 2πi)`; a corollary of `assembly_const_of_lead`.

v3: l. 5939–5942 -/
theorem assembly_const_of_wkb (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10)))) (W : WKBData D) :
    ∃ (ζc : ℂ → ℂ) (_ : ZetaContinuation Z ζc), ∃ k : ℤ,
      5 * DetHadamard.kappa0 D (deriv ζc 0) =
        Real.log 32 + Real.pi * I / 2 + k * (2 * Real.pi * I) :=
  assembly_const_of_lead Z hσ hδ hsec hD hρ hDo hzeros hsib W.toWKBLead

/-! ### Non-vacuity -/

/-- **Non-vacuity of `exists_zetaContinuation_of_wkb`**: the empty zero family with `D = e^w`,
`F = 0`, `Z₀ = 0` (remainder `0`) satisfies all its hypotheses, for any `w` and `η > 0`. (With
Sibuya's `D(0)` added, the hypotheses of `det_log2_golden_of_wkb` need a genuine infinite zero
family, as for `det_log2_golden_of_zeros`.) -/
theorem exists_zetaContinuation_of_wkb_empty (w : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation emptyZeroData ζc),
      ∀ s : ℂ, -η < s.re → s ≠ 5 / 4 → s ∈ C.U :=
  exists_zetaContinuation_of_wkb emptyZeroData (by norm_num [emptyZeroData]) one_pos
    (fun i ↦ i.elim) (D := fun _ ↦ exp w) (differentiable_const _) (ρ := 0) (by norm_num)
    (TauCeti.orderLE_const _ _)
    (fun z ↦ by
      rw [(analyticAt_const (v := exp w) (x := z)).analyticOrderAt_eq_zero.mpr (exp_ne_zero w),
        Set.eq_empty_of_isEmpty {i | -emptyZeroData.lam i = z}]
      simp)
    (w := w) (F := fun _ ↦ 0) continuousOn_const (fun a _ ↦ by simp) (Z₀ := 0) hη
    (by simpa using isBigO_zero _ _)

/-- **Non-vacuity of `exists_zetaContinuation_of_wkb` from `WKBLead` alone**: the empty zero
family with `D = e^w` and the leading-order data `WKBLead.ofConst w hw` (`|e^w| = 2`) satisfies
all its hypotheses, with `η = 1`. (As above, adding Sibuya's `D(0)` needs an infinite family.) -/
theorem exists_zetaContinuation_of_lead_empty (w : ℂ) (hw : ‖exp w‖ = 2) :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation emptyZeroData ζc),
      ∀ s : ℂ, -(WKBLead.ofConst w hw).η < s.re → s ≠ 5 / 4 → s ∈ C.U :=
  let W := WKBLead.ofConst w hw
  exists_zetaContinuation_of_wkb emptyZeroData (by norm_num [emptyZeroData]) one_pos
    (fun i ↦ i.elim) (D := fun _ ↦ exp w) (differentiable_const _) (ρ := 0) (by norm_num)
    (TauCeti.orderLE_const _ _)
    (fun z ↦ by
      rw [(analyticAt_const (v := exp w) (x := z)).analyticOrderAt_eq_zero.mpr (exp_ne_zero w),
        Set.eq_empty_of_isEmpty {i | -emptyZeroData.lam i = z}]
      simp)
    W.F_cont W.wronskian_split W.η_pos W.isBigO_F

end K3Atoms.HWKB
