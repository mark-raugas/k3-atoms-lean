module

public import Mathlib
public import K3Atoms.HWKBConsequences
public import K3Atoms.VorosDictionary

/-!
# The Voros fields of the determinant data, derived: Theorem B and the faithful constructors

The determinant data of `K3Atoms.HWKB` carry three Voros fields: `voros_expansion` (the canonical
large-`a` expansion of a continuous logarithm `LΔ` of `Δ_ζ`), `voros_log` (its `log a`
coefficient is `ζ_D(0)`) and `voros_canonical` (no `a⁰` and no `a¹` term). Here they are derived
from the zero family, in the pattern of `DetAsympBase.ofZeroData` and `DetAsympCore.ofZeros`:

* `voros_log` and `voros_canonical` from the Voros–Mellin dictionary
  (`K3Atoms.VorosDictionary.voros_log_canonical`), for the pinned branch
  `LΔ := voroLog λ ζ_D′(0) ζ_D(1)` of `log Δ_ζ` (value `−ζ_D′(0)` at `a = 0`). For an arbitrary
  continuous logarithm the constant term is only determined modulo `2πi`, so the field
  `voros_canonical` of `DetAsympBase` is a theorem only for this branch;
* `voros_expansion` from `(H_WKB)`: the WKB form `D = e^{F + w}` on the positive axis with
  `F − Z₀ a^{5/4} → 0`, together with the Hadamard factorisation, gives the canonical expansion
  of `logCanonProd` (Theorem B, `tendsto_logCanonProd_of_wkb`), with no Voros input.

So, on the faithful path, Prop. `prop:det-log2` and Cor. `cor:det-golden` hold with no Voros
input (`det_log2_golden_of_zeros`), and the consequences of `K3Atoms.HWKBConsequences` apply to
`DetAsymp.ofWKB` with `WKBData.toHypWKB`. Only the leading order of `(H_WKB)` is used: the
primary versions take `W : WKBLead D` (`DetAsymp.ofWKBLead`, `det_log2_golden_of_zeros_lead`,
`assembly_const_of_zeros_lead`), and the `WKBData` versions are corollaries through
`WKBData.toWKBLead`. The leading-order form is a theorem of classical asymptotics in the paper's
setting (Olver's complex Liouville–Green theorem; see `WKBLead`), taken as a hypothesis here.

## Main definitions

* `WKBData D`: `(H_WKB)` in the form of `HypWKB`, stated for a function `D` instead of a
  `DetAsymp` (`WKBData.toHypWKB`, `HypWKB.toWKBData`).
* `DetAsympBase.ofVoros`: the data with `Δ_ζ := zetaDet λ ζ_D′(0) ζ_D(1)`, `ζ'₀ := ζ_D′(0)`, the
  paper's `κ₀`, `κ₁`, `LΔ := voroLog`, from a canonical expansion of `voroLog`; `voros_log` and
  `voros_canonical` are derived (and `dΔ = c1Δ = c0Δ = 0`, `ofVoros_coeffs`).
* `DetAsymp.ofVoros`: the same with `DetAsympBase.ofZeroFamily`: every field but
  `voros_expansion` is derived.
* `DetAsymp.ofWKBLead`: under `(H_WKB)` at leading order (`WKBLead D`), every field is derived;
  `DetAsymp.ofWKB`: the same under `WKBData D`, through `WKBData.toWKBLead`.

## Main results

* `tendsto_logCanonProd_of_wkb` (Theorem B): `logCanonProd λ a − canonTerms Z₀ 0 (−D′(0)/D(0)) 0
  (w − log D(0) − 2πin) a → 0` for some `n ∈ ℤ`.
* `voros_of_wkb` (Theorem B with the dictionary): `ζ_D(0) = 0`, `κ₁ = 0`, `κ₀ ∈ w + 2πiℤ`, and
  the canonical expansion of `voroLog` is `Z₀ a^{5/4} + o(1)`.
* `det_log2_golden_of_zeros_lead`: Prop. `prop:det-log2` and Cor. `cor:det-golden` from the
  zero family, its continuation, the sector hypothesis, `D` entire of order `< 2` with those
  zeros, Sibuya's `D(0)` and `(H_WKB)` at leading order (`WKBLead D`);
  `assembly_const_of_zeros_lead`: the same for the `μ₅`-assembly constant of
  `K3Atoms.HWKBConsequences`. `det_log2_golden_of_zeros`, `assembly_const_of_zeros`: the same
  under `WKBData D` (corollaries).
* Non-vacuity: `DetAsymp.ofVoros` for the two-point model (`twoPointDetAsymp`), and
  `voros_of_wkb` for the empty family with `D = e^w` (`voros_of_wkb_empty`).

## What is assumed

The inputs of `det_log2_golden_of_zeros_lead`, all explicit: a zero family (`σ₀ < 2`, closed
sector `|arg λ_i| ≤ π − δ`), the continuation of its zeta function to a domain containing
`{Re s > 0} \ {5/4}` (in the paper `ζ_D` is meromorphic with poles only at `5/4 − 5k/2`), `D`
entire of order `< 2` with zeros the `−λ_i`, Sibuya's value of `D(0)`, and `(H_WKB)` at leading
order as `WKBLead D` (for `det_log2_golden_of_zeros`, as `WKBData D`). The joint satisfiability
of all of them needs an infinite zero family with a genuine WKB expansion (for a finite nonempty
family `log D` has a `log a` term, and for the empty family `|D(0)| = 2` contradicts Sibuya's
`|D(0)| = 2φ`); only the parts without Sibuya's value are checked here.

## References

* arXiv:2608.12191 (v3), the Mellin dictionary before eq. `eq:det-zeta0`, Prop. `prop:det-log2`,
  Cor. `cor:det-golden`
* A. Voros, *Spectral functions, special functions and the Selberg zeta function*,
  Comm. Math. Phys. **110** (1987)
* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 6 and Ch. 10 (for `WKBLead`)
-/

@[expose] public section

namespace K3Atoms.HWKB

open Complex Filter Topology Asymptotics SpecialValues
open K3Atoms.VorosSum K3Atoms.VorosMellin K3Atoms.VorosDictionary K3Atoms.ZetaReflection

open scoped goldenRatio

variable {ι : Type*}

/-! ### Theorem B: the canonical expansion of `log Δ_ζ` from `(H_WKB)` -/

/-- **Theorem B (the expansion of `log Δ_ζ` from the WKB form of `D`)**. Let `Z` be a zero family
with `σ₀ < 2` in a closed sector, `D` entire of order `< 2` with zeros the `−λ_i`, and suppose
`D(a) = e^{F(a) + w}` for `a > 0`, with `F` continuous on `(0, ∞)` and
`F(a) − Z₀ a^{5/4} → 0`. Then for some `n ∈ ℤ`
`logCanonProd λ a = Z₀ a^{5/4} − (D′(0)/D(0)) a + (w − log D(0) − 2πin) + o(1)`.
The `ζ_D` terms of the Hadamard factorisation cancel, so no zeta value enters.

v3: lem:det-mellin, l. 7271 -/
theorem tendsto_logCanonProd_of_wkb (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {D : ℂ → ℂ} (hD : Differentiable ℂ D) {ρ : ℝ}
    (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞)) {w : ℂ}
    {F : ℝ → ℂ} (hF : ContinuousOn F (Set.Ioi 0))
    (hsplit : ∀ a : ℝ, 0 < a → D a = exp (F a + w)) {Z₀ : ℂ}
    (hlim : Tendsto (fun a : ℝ ↦ F a - Z₀ * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) atTop (𝓝 0)) :
    ∃ n : ℤ, Tendsto (fun a ↦ logCanonProd Z.lam a - canonTerms Z₀ 0 (-(deriv D 0 / D 0)) 0
      (w - log (D 0) - n * (2 * Real.pi * I)) a) atTop (𝓝 0) := by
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
  refine ⟨n, hlim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with a ha
  have hca := hconst a ha
  simp only [hh] at hca
  simp only [canonTerms]
  linear_combination hca

/-- **Theorem B with the dictionary (Corollary B′)**: under the hypotheses of
`tendsto_logCanonProd_of_wkb` and those of `voros_dictionary` (a continuation `C` of the zeta
function `ζc` of the zeros to a domain containing `voroStrip`): `ζc(0) = 0`, `κ₁ = 0`,
`κ₀ = w − 2πin` for some `n ∈ ℤ`, and the pinned branch `voroLog λ ζc′(0) ζc(1)` of `log Δ_ζ`
has the canonical expansion `Z₀ a^{5/4} + o(1)` (no `a log a`, `a`, `log a` or `a⁰` term).
This is the argument of step (iii) of the proof of Prop. `prop:det-log2` in the first upload of
v3, with nothing cited; v3 as replaced reaches the same conclusion by Lemma `lem:det-mellin`.

v3-note: the continuation of `ζ_D` and the sector hypothesis are inputs, as for
`voros_dictionary`; the WKB form of `D` enters only at leading order.

v3: l. 4988–4999; lem:det-mellin, l. 7271 -/
theorem voros_of_wkb (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {ζc : ℂ → ℂ} (C : ZetaContinuation Z ζc)
    (hW : voroStrip ⊆ C.U) {D : ℂ → ℂ} (hD : Differentiable ℂ D) {ρ : ℝ}
    (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞)) {w : ℂ}
    {F : ℝ → ℂ} (hF : ContinuousOn F (Set.Ioi 0))
    (hsplit : ∀ a : ℝ, 0 < a → D a = exp (F a + w)) {Z₀ : ℂ}
    (hlim : Tendsto (fun a : ℝ ↦ F a - Z₀ * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) atTop (𝓝 0)) :
    ζc 0 = 0 ∧ DetHadamard.kappa1 D (ζc 1) = 0 ∧
      (∃ n : ℤ, DetHadamard.kappa0 D (deriv ζc 0) = w - n * (2 * Real.pi * I)) ∧
      Tendsto (fun a ↦ voroLog Z.lam (deriv ζc 0) (ζc 1) a - canonTerms Z₀ 0 0 0 0 a) atTop
        (𝓝 0) := by
  obtain ⟨n, hB⟩ := tendsto_logCanonProd_of_wkb Z hσ hδ hsec hD hρ hDo hzeros hF hsplit hlim
  set c₁ : ℂ := ζc 1 - deriv D 0 / D 0
  set c₀ : ℂ := w - log (D 0) - n * (2 * Real.pi * I) - deriv ζc 0
  have hV : Tendsto (fun a ↦ voroLog Z.lam (deriv ζc 0) (ζc 1) a - canonTerms Z₀ 0 c₁ 0 c₀ a)
      atTop (𝓝 0) := by
    refine hB.congr fun a ↦ ?_
    simp only [voroLog, canonTerms, c₁, c₀]
    ring
  obtain ⟨-, h1, h0, hc0⟩ := voros_log_canonical Z hσ hδ hsec C hW hV
  refine ⟨h0.symm, ?_, ⟨n, ?_⟩, ?_⟩
  · simp only [DetHadamard.kappa1]; linear_combination -h1
  · simp only [DetHadamard.kappa0]; linear_combination -hc0
  · rwa [h1, hc0] at hV

/-! ### `(H_WKB)` for a function `D` -/

/-- **`(H_WKB)` for a function `D`**: the fields of `HypWKB` (the decomposition
`D = e^{F₀ + F₂} W[ψ₋, ψ₊]` on the positive axis with `|W[ψ₋, ψ₊]| = 2`, and the all-orders
expansion of `F₀ + F₂` in the powers `a^{5/4 − 5k/2}`), without reference to the determinant
data. `WKBData.toHypWKB` and `HypWKB.toWKBData` pass between the two.

v3-note: as for `HypWKB` (a hypothesis structure; v3 proves its content, Theorem
`thm:det-lg`(ii)).

v3: beyond (cf. thm:det-lg, l. 6978; l. 7246–7248) -/
structure WKBData (D : ℂ → ℂ) where
  /-- A logarithm of `W[ψ₋, ψ₊]`. -/
  w : ℂ
  /-- (i) `|W[ψ₋, ψ₊]| = 2`. -/
  wronskian_norm : ‖exp w‖ = 2
  /-- `F₀ + F₂` (`y₀ = e^{F₀}ψ₋`, `y₂ = e^{F₂}ψ₊`), a continuous choice on the positive axis. -/
  F : ℝ → ℂ
  F_cont : ContinuousOn F (Set.Ioi 0)
  /-- (i) `D = W[y₀, y₂] = e^{F₀ + F₂} W[ψ₋, ψ₊]` on the positive axis. -/
  wronskian_split : ∀ a : ℝ, 0 < a → D a = exp (F a + w)
  /-- The coefficients of the quantum period `Z(γ₋, 1) = ∑ Z_k a^{5/4 − 5k/2}`. -/
  Z : ℕ → ℂ
  /-- (ii)–(iii) The all-orders WKB expansion of `F₀ + F₂` along the positive axis. -/
  expansion : ∀ N : ℕ, (fun a : ℝ ↦ F a - ∑ k ∈ Finset.range N,
      Z k * ((a ^ (5 / 4 - 5 * k / 2 : ℝ) : ℝ) : ℂ)) =O[atTop] fun a ↦ a ^ (5 / 4 - 5 * N / 2 : ℝ)

/-- `WKBData X.D` is `HypWKB X`. -/
def WKBData.toHypWKB {X : DetAsymp} (W : WKBData X.D) : HypWKB X :=
  ⟨W.w, W.wronskian_norm, W.F, W.F_cont, W.wronskian_split, W.Z, W.expansion⟩

/-- `HypWKB X` is `WKBData X.D`. -/
def HypWKB.toWKBData {X : DetAsymp} (H : HypWKB X) : WKBData X.D :=
  ⟨H.w, H.wronskian_norm, H.F, H.F_cont, H.wronskian_split, H.Z, H.expansion⟩

/-- **The all-orders `(H_WKB)` implies its leading-order form** (`Z₀ = Z_0`, `η = 5/4`): only
the first term of the expansion is kept. -/
noncomputable def WKBData.toWKBLead {D : ℂ → ℂ} (W : WKBData D) : WKBLead D :=
  ⟨W.w, W.wronskian_norm, W.F, W.F_cont, W.wronskian_split, W.Z 0, 5 / 4, by norm_num,
    isBigO_lead_of_expansion W.expansion⟩

/-- `HypWKB.toWKBLead` and `WKBData.toWKBLead` agree. -/
theorem HypWKB.toWKBData_toWKBLead {X : DetAsymp} (H : HypWKB X) :
    H.toWKBData.toWKBLead = H.toWKBLead := rfl

/-- The leading order of the expansion: `F₀ + F₂ − Z₀ a^{5/4} → 0`. -/
theorem WKBData.tendsto_F {D : ℂ → ℂ} (W : WKBData D) :
    Tendsto (fun a : ℝ ↦ W.F a - W.Z 0 * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) :=
  W.toWKBLead.tendsto_F

/-! ### The faithful constructors -/

/-- The paper's domain hypothesis (`ζ_D` holomorphic on `{Re s > 0} \ {5/4}`) gives the domain
`voroStrip` of the dictionary. -/
theorem voroStrip_subset_of_dom {U : Set ℂ} (hdom : ∀ s : ℂ, 0 < s.re → s ≠ 5 / 4 → s ∈ U) :
    voroStrip ⊆ U := fun s hs ↦ hdom s hs.1.1 fun h ↦ hs.2 (Or.inr h)

/-- **`voros_log` and `voros_canonical` are not inputs**: determinant data whose `Δ_ζ` is Voros's
product over a zero family `Z` (`σ₀ < 2`, closed sector), with `ζ_D` the continuation `ζc` of the
zeta function of `Z` to a domain containing `voroStrip`, `ζ'₀ := ζc′(0)`, the paper's `κ₀`, `κ₁`,
and the pinned logarithm `LΔ := voroLog λ ζc′(0) ζc(1)` (value `−ζ_D′(0)` at `a = 0`), with a
canonical expansion `LΔ = b a^{5/4} + d a log a + c₁ a + cl log a + c₀ + o(1)` (the input `h`).
Then `voros_log` (`cl = ζc(0)`) and `voros_canonical` (`c₀ = c₁ = 0`, with no hypothesis) hold by
`K3Atoms.VorosDictionary.voros_log_canonical`; also `d = 0` (`ofVoros_coeffs`).

v3-note: the continuation of `ζ_D` to `voroStrip` and the sector hypothesis are inputs, as for
`voros_log_canonical`; the expansion `h` is an input here (derived from `(H_WKB)` in
`DetAsymp.ofWKB`).

v3: l. 4988–4999; l. 5712–5715 -/
noncomputable def DetAsympBase.ofVoros (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {ζc : ℂ → ℂ} (C : ZetaContinuation Z ζc)
    (hW : voroStrip ⊆ C.U) (D : ℂ → ℂ) (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10))))
    {b d c₁ cl c₀ : ℂ}
    (h : Tendsto (fun a ↦ voroLog Z.lam (deriv ζc 0) (ζc 1) a - canonTerms b d c₁ cl c₀ a)
      atTop (𝓝 0)) : DetAsympBase where
  D := D
  Δζ := DetHadamard.zetaDet Z.lam (deriv ζc 0) (ζc 1)
  ζ := ζc
  ζ'₀ := deriv ζc 0
  κ₀ := DetHadamard.kappa0 D (deriv ζc 0)
  κ₁ := DetHadamard.kappa1 D (ζc 1)
  sibuya := hsib
  LΔ := voroLog Z.lam (deriv ζc 0) (ζc 1)
  LΔ_cont := (continuousOn_const.add (continuous_ofReal.continuousOn.mul continuousOn_const)).add
    ((continuousOn_logCanonProd Z hσ hδ hsec).mono Set.Ioi_subset_Ici_self)
  exp_LΔ _ ha := exp_voroLog Z hσ hδ hsec _ _ ha.le
  bΔ := b
  dΔ := d
  c1Δ := c₁
  cLogΔ := cl
  c0Δ := c₀
  voros_expansion := h
  voros_log := (voros_log_canonical Z hσ hδ hsec C hW h).2.2.1
  voros_canonical _ _ :=
    ⟨(voros_log_canonical Z hσ hδ hsec C hW h).2.2.2, (voros_log_canonical Z hσ hδ hsec C hW h).2.1⟩

/-- The coefficients of `DetAsympBase.ofVoros`: no `a log a`, `a¹` or `a⁰` term, and the
`log a` coefficient is `ζ_D(0)`, with no hypothesis on `ζ_D(0)`.

v3: l. 4997–4999 -/
theorem DetAsympBase.ofVoros_coeffs (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {ζc : ℂ → ℂ} (C : ZetaContinuation Z ζc)
    (hW : voroStrip ⊆ C.U) (D : ℂ → ℂ) (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10))))
    {b d c₁ cl c₀ : ℂ}
    (h : Tendsto (fun a ↦ voroLog Z.lam (deriv ζc 0) (ζc 1) a - canonTerms b d c₁ cl c₀ a)
      atTop (𝓝 0)) :
    let X := DetAsympBase.ofVoros Z hσ hδ hsec C hW D hsib h
    X.dΔ = 0 ∧ X.c1Δ = 0 ∧ X.c0Δ = 0 ∧ X.cLogΔ = X.ζ 0 := by
  obtain ⟨hd, h1, hl, h0⟩ := voros_log_canonical Z hσ hδ hsec C hW h
  exact ⟨hd, h1, h0, hl⟩

/-- **Every field but `voros_expansion` from the zero family**: `DetAsympBase.ofVoros` followed
by `DetAsympBase.ofZeroFamily` (`hadamard`, `zetanorm_zero`, `zeta_hasDerivAt`, `zeta_refl`,
`zeta_refl_one`), for `D` entire of order `< 2` with zeros the `−λ_i`.

v3: eq:det-kappa, l. 5034; eq:det-zetanorm, l. 5022; l. 4997–4999 -/
noncomputable def DetAsymp.ofVoros (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {ζc : ℂ → ℂ} (C : ZetaContinuation Z ζc)
    (hW : voroStrip ⊆ C.U) (D : ℂ → ℂ) (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10))))
    (hD : Differentiable ℂ D) {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞)) {b d c₁ cl c₀ : ℂ}
    (h : Tendsto (fun a ↦ voroLog Z.lam (deriv ζc 0) (ζc 1) a - canonTerms b d c₁ cl c₀ a)
      atTop (𝓝 0)) : DetAsymp :=
  (DetAsympBase.ofVoros Z hσ hδ hsec C hW D hsib h).ofZeroFamily Z C hσ hD hρ hDo hzeros rfl rfl
    rfl rfl

/-- **No Voros input under `(H_WKB)` at leading order**: as `DetAsymp.ofVoros`, with the
expansion of `voroLog` derived from `W : WKBLead D` by Theorem B and the dictionary
(`voros_of_wkb`); the canonical coefficients are `bΔ = Z₀` and `dΔ = c1Δ = cLogΔ = c0Δ = 0`.
Every result of `K3Atoms.HWKB` and `K3Atoms.HWKBConsequences` stated for `WKBLead X.D` applies,
with `X.D = D` by definition.

v3: l. 4988–4999; lem:det-mellin, l. 7271 -/
noncomputable def DetAsymp.ofWKBLead (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {ζc : ℂ → ℂ} (C : ZetaContinuation Z ζc)
    (hW : voroStrip ⊆ C.U) (D : ℂ → ℂ) (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10))))
    (hD : Differentiable ℂ D) {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞)) (W : WKBLead D) :
    DetAsymp :=
  DetAsymp.ofVoros Z hσ hδ hsec C hW D hsib hD hρ hDo hzeros
    (voros_of_wkb Z hσ hδ hsec C hW hD hρ hDo hzeros W.F_cont W.wronskian_split
      W.tendsto_F).2.2.2

/-- **No Voros input under `(H_WKB)`**: `DetAsymp.ofWKBLead` for the leading-order form
`W.toWKBLead` of `W : WKBData D`. With `WKBData.toHypWKB`, every result of `K3Atoms.HWKB` and
`K3Atoms.HWKBConsequences` stated for `HypWKB` applies.

v3: l. 4988–4999; lem:det-mellin, l. 7271 -/
noncomputable def DetAsymp.ofWKB (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {ζc : ℂ → ℂ} (C : ZetaContinuation Z ζc)
    (hW : voroStrip ⊆ C.U) (D : ℂ → ℂ) (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10))))
    (hD : Differentiable ℂ D) {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞)) (W : WKBData D) :
    DetAsymp :=
  DetAsymp.ofWKBLead Z hσ hδ hsec C hW D hsib hD hρ hDo hzeros W.toWKBLead

/-- **Prop. `prop:det-log2` and Cor. `cor:det-golden` with no Voros input, from `(H_WKB)` at
leading order**. Let `Z` be a zero family with `σ₀ < 2` in a closed sector `|arg λ_i| ≤ π − δ`,
`C` a continuation of its zeta function `ζc` to a domain containing `{Re s > 0} \ {5/4}`, `D`
entire of order `< 2` with zeros the `−λ_i` and Sibuya's value `D(0) = (1 + ω)·2e^{−iπ/10}`, and
assume the leading-order WKB form of `D` (`W : WKBLead D`: `D = e^{F + w}` on the positive axis,
`|e^w| = 2`, `F − Z₀ a^{5/4} = O(a^{−η})`). With `Δ_ζ` Voros's product,
`κ₀ = log D(0) + ζc′(0)` and `κ₁ = D′(0)/D(0) − ζc(1)`: `ζc(0) = 0`, `κ₁ = 0`, `Re κ₀ = log 2`,
`|D(a)| = 2|Δ_ζ(a)|`, `ζc′(0) = −log φ`, `e^{κ₀} = 2e^{iπ/10}` and
`κ₀ ≡ log 2 + iπ/10 (mod 2πi)`. Only `F − Z₀ a^{5/4} → 0` is used here.

v3-note: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs;
`(H_WKB)` only at leading order on the positive axis (`WKBLead`), a theorem of classical
asymptotics in the paper's setting, taken as a hypothesis.

v3: eq:det-zeta0, l. 4994; prop:det-log2, l. 5791; cor:det-golden, l. 5824 -/
theorem det_log2_golden_of_zeros_lead (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {ζc : ℂ → ℂ} (C : ZetaContinuation Z ζc)
    (hdom : ∀ s : ℂ, 0 < s.re → s ≠ 5 / 4 → s ∈ C.U) {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10)))) (W : WKBLead D) :
    ζc 0 = 0 ∧ DetHadamard.kappa1 D (ζc 1) = 0 ∧
      (DetHadamard.kappa0 D (deriv ζc 0)).re = Real.log 2 ∧
      (∀ a, ‖D a‖ = 2 * ‖DetHadamard.zetaDet Z.lam (deriv ζc 0) (ζc 1) a‖) ∧
      deriv ζc 0 = -(Real.log φ : ℂ) ∧ exp (DetHadamard.kappa0 D (deriv ζc 0)) = 2 * e10 ∧
      ∃ k : ℤ, DetHadamard.kappa0 D (deriv ζc 0) =
        Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) := by
  let X := DetAsymp.ofWKBLead Z hσ hδ hsec C (voroStrip_subset_of_dom hdom) D hsib hD hρ hDo
    hzeros W
  obtain ⟨h1, h0, hD2⟩ := WKBLead.det_log2_wkb (X := X) W
  obtain ⟨hz, he, hk⟩ := WKBLead.det_golden_wkb (X := X) W
  exact ⟨WKBLead.det_zeta0_wkb (X := X) W, h1, h0, hD2, hz, he, hk⟩

/-- **Prop. `prop:det-log2` and Cor. `cor:det-golden` with no Voros input**. Let `Z` be a zero
family with `σ₀ < 2` in a closed sector `|arg λ_i| ≤ π − δ`, `C` a continuation of its zeta
function `ζc` to a domain containing `{Re s > 0} \ {5/4}`, `D` entire of order `< 2` with zeros
the `−λ_i` and Sibuya's value `D(0) = (1 + ω)·2e^{−iπ/10}`, and assume `(H_WKB)` for `D`
(`W : WKBData D`). With `Δ_ζ` Voros's product, `κ₀ = log D(0) + ζc′(0)` and
`κ₁ = D′(0)/D(0) − ζc(1)`: `ζc(0) = 0`, `κ₁ = 0`, `Re κ₀ = log 2`, `|D(a)| = 2|Δ_ζ(a)|`,
`ζc′(0) = −log φ`, `e^{κ₀} = 2e^{iπ/10}` and `κ₀ ≡ log 2 + iπ/10 (mod 2πi)`. A corollary of
`det_log2_golden_of_zeros_lead` (only the leading order of `(H_WKB)` is used).

v3-note: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs;
`(H_WKB)` as in `HypWKB`.

v3: eq:det-zeta0, l. 4994; prop:det-log2, l. 5791; cor:det-golden, l. 5824 -/
theorem det_log2_golden_of_zeros (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {ζc : ℂ → ℂ} (C : ZetaContinuation Z ζc)
    (hdom : ∀ s : ℂ, 0 < s.re → s ≠ 5 / 4 → s ∈ C.U) {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10)))) (W : WKBData D) :
    ζc 0 = 0 ∧ DetHadamard.kappa1 D (ζc 1) = 0 ∧
      (DetHadamard.kappa0 D (deriv ζc 0)).re = Real.log 2 ∧
      (∀ a, ‖D a‖ = 2 * ‖DetHadamard.zetaDet Z.lam (deriv ζc 0) (ζc 1) a‖) ∧
      deriv ζc 0 = -(Real.log φ : ℂ) ∧ exp (DetHadamard.kappa0 D (deriv ζc 0)) = 2 * e10 ∧
      ∃ k : ℤ, DetHadamard.kappa0 D (deriv ζc 0) =
        Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) :=
  det_log2_golden_of_zeros_lead Z hσ hδ hsec C hdom hD hρ hDo hzeros hsib W.toWKBLead

/-- **The `μ₅`-assembly constant with no Voros input, from `(H_WKB)` at leading order**: under
the hypotheses of `det_log2_golden_of_zeros_lead`, `5κ₀ ≡ log 32 + iπ/2 (mod 2πi)`; an instance
of `WKBLead.assembly_const` (`K3Atoms.HWKBConsequences`) for `DetAsymp.ofWKBLead`.

v3: l. 5939–5942 -/
theorem assembly_const_of_zeros_lead (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {ζc : ℂ → ℂ} (C : ZetaContinuation Z ζc)
    (hdom : ∀ s : ℂ, 0 < s.re → s ≠ 5 / 4 → s ∈ C.U) {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10)))) (W : WKBLead D) :
    ∃ k : ℤ, 5 * DetHadamard.kappa0 D (deriv ζc 0) =
      Real.log 32 + Real.pi * I / 2 + k * (2 * Real.pi * I) :=
  WKBLead.assembly_const (X := DetAsymp.ofWKBLead Z hσ hδ hsec C (voroStrip_subset_of_dom hdom) D
    hsib hD hρ hDo hzeros W) W

/-- **The `μ₅`-assembly constant with no Voros input**: under the hypotheses of
`det_log2_golden_of_zeros`, `5κ₀ ≡ log 32 + iπ/2 (mod 2πi)`; a corollary of
`assembly_const_of_zeros_lead`.

v3: l. 5939–5942 -/
theorem assembly_const_of_zeros (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {ζc : ℂ → ℂ} (C : ZetaContinuation Z ζc)
    (hdom : ∀ s : ℂ, 0 < s.re → s ≠ 5 / 4 → s ∈ C.U) {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10)))) (W : WKBData D) :
    ∃ k : ℤ, 5 * DetHadamard.kappa0 D (deriv ζc 0) =
      Real.log 32 + Real.pi * I / 2 + k * (2 * Real.pi * I) :=
  assembly_const_of_zeros_lead Z hσ hδ hsec C hdom hD hρ hDo hzeros hsib W.toWKBLead

/-! ### Non-vacuity -/

/-- **Non-vacuity of `DetAsymp.ofVoros`**: the two-point model `{1, ω⁻¹}` (closed sector
`δ = 3π/5`, continuation to `ℂ`), `D = D(0)·Δ_ζ` with Sibuya's `D(0)` and `ζ'₀ = ζ₁ = 0` in the
product, and the expansion of `voroLog` from `tendsto_logCanonProd_sub_canonTerms`. -/
noncomputable def twoPointDetAsymp : DetAsymp := by
  let Z := ZeroData.twoPoint
  have hσ : Z.σ₀ < 2 := by norm_num [Z, ZeroData.twoPoint, ZeroData.symmetrize]
  have hδ : (0 : ℝ) < 3 * Real.pi / 5 := by positivity
  have hslit : ∀ i, Z.lam i ∈ slitPlane := fun i ↦
    VorosKernel.mem_slitPlane_of_abs_arg_le hδ (Z.lam_ne_zero i) (abs_arg_twoPoint_le i)
  have h2 := Z.summable 2 hσ
  have hΔ : Differentiable ℂ (DetHadamard.zetaDet Z.lam 0 0) :=
    DetHadamard.differentiable_zetaDet h2
  have hc : D00 ≠ 0 := fun h ↦ by
    have := norm_D00; rw [h, norm_zero] at this; linarith [Real.sqrt_nonneg 5]
  let D : ℂ → ℂ := fun a ↦ D00 * DetHadamard.zetaDet Z.lam 0 0 a
  have hzeros (z : ℂ) : analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞) := by
    have ha : AnalyticAt ℂ (fun _ : ℂ ↦ D00) z := analyticAt_const
    rw [show D = (fun _ : ℂ ↦ D00) * DetHadamard.zetaDet Z.lam 0 0 from rfl,
      analyticOrderAt_mul ha (hΔ.analyticAt z), ha.analyticOrderAt_eq_zero.mpr hc, zero_add,
      DetHadamard.analyticOrderAt_zetaDet Z.lam_ne_zero h2 z]
  have hV : Tendsto (fun a ↦ voroLog Z.lam (deriv Z.zeta 0) (Z.zeta 1) a -
      canonTerms 0 0 (Z.zeta 1 - ∑ i, (Z.lam i)⁻¹) (Fintype.card (Bool × Unit))
        (-deriv Z.zeta 0 - ∑ i, Complex.log (Z.lam i)) a) atTop (𝓝 0) :=
    (tendsto_logCanonProd_sub_canonTerms hslit).congr fun a ↦ by
      simp only [voroLog, canonTerms]
      ring
  refine DetAsymp.ofVoros Z hσ hδ abs_arg_twoPoint_le Z.continuationOfFintype
    (Set.subset_univ _) D ?_ (hΔ.const_mul D00) (DetHadamard.orderExponent_lt_two hσ)
    ((DetHadamard.orderLE_zetaDet_of_zeroData Z hσ).const_mul D00) hzeros hV
  simp [D, ← one_add_omega_mul_wronskian]

/-- The empty zero family. -/
def emptyZeroData : ZeroData Empty where
  lam := Empty.elim
  σ₀ := 0
  perm := Equiv.refl _
  lam_perm i := i.elim
  lam_ne_zero i := i.elim
  arg_lt i := i.elim
  summable _ _ := Summable.of_finite

/-- **Non-vacuity of Theorem B with the dictionary** (`voros_of_wkb`): the empty zero family
(continuation to `ℂ`) with `D = e^w`, `F = 0`, `Z₀ = 0` satisfies all its hypotheses, for any
`w`. (With Sibuya's `D(0)` added, the hypotheses of `det_log2_golden_of_zeros` need a genuine
infinite zero family: here `|D(0)| = |e^w| = 2` would contradict `|D(0)| = 2φ`.) -/
theorem voros_of_wkb_empty (w : ℂ) :
    emptyZeroData.zeta 0 = 0 ∧ DetHadamard.kappa1 (fun _ ↦ exp w) (emptyZeroData.zeta 1) = 0 :=
  have hσ : emptyZeroData.σ₀ < 2 := by norm_num [emptyZeroData]
  have h := voros_of_wkb emptyZeroData hσ one_pos (fun i ↦ i.elim)
    emptyZeroData.continuationOfFintype (Set.subset_univ _) (D := fun _ ↦ exp w)
    (differentiable_const _) (ρ := 0) (by norm_num) (TauCeti.orderLE_const _ _)
    (fun z ↦ by
      rw [(analyticAt_const (v := exp w) (x := z)).analyticOrderAt_eq_zero.mpr (exp_ne_zero w),
        Set.eq_empty_of_isEmpty {i | -emptyZeroData.lam i = z}]
      simp)
    (w := w) (F := fun _ ↦ 0) continuousOn_const (fun a _ ↦ by simp) (Z₀ := 0) (by simp)
  ⟨h.1, h.2.1⟩

end K3Atoms.HWKB
