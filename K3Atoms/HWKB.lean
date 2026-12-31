module

public import Mathlib
public import K3Atoms.SpecialValues
public import K3Atoms.ZetaReflection
public import K3Atoms.DetHadamard

/-!
# Results conditional on the hypothesis `(H_WKB)`

Supports, in arXiv:2608.12191 (v3), §`subsec:det-zeta`: eq. `eq:det-zeta0`, Prop.
`prop:det-log2` and Cor. `cor:det-golden`, together with eq. `eq:det-zeta-real`.

`(H_WKB)` is the uniform all-orders WKB hypothesis under which the first upload of v3 stated
these results: on the symmetric slice `b = 0`, `ħ = 1`, the WKB expansion of the
Sibuya-normalised subdominant solutions `y₀`, `y₂` holds to all orders at the points of the strip
`Σ` of Lemma `lem:det-strip`, with actions regularised at infinity in `S₀` and `S₂`. In v3 as
replaced (the text the `v3:` tags cite) it is Theorem `thm:det-lg` (App. `app:det-lg`), and the
results above are unconditional; here it stays a hypothesis, whose leading-order form `WKBLead`
is derived in `K3Atoms.DetLG` and `K3Atoms.DetLGMain`. It is used through three consequences
for the canonical large-`a` expansion of `log D` along the positive axis, which are the fields of
`HWKB.Hyp` (the conclusions `ζ_D(0) = 0`, `κ₁ = 0` and `|e^{κ₀}| = 2` of Prop. `prop:det-log2`):

* `no_log`: no `log a` term (every term of the quantum period is `a`-homogeneous of exponent
  `5/4 − 5k/2`; `κ_log = 0`);
* `no_linear`: no `a¹` term (same reason: `5/4 − 5k/2 ∉ ℤ`);
* `const_re`: the constant term has real part `log 2` (it is `log W[ψ₋, ψ₊]`, and the Wronskian
  of the Borel-summed odd WKB pair has modulus `2`).

## Main definitions

* `DetData`: the determinant data on the symmetric slice with the cited facts about them.
* `Hyp`: `(H_WKB)` through its three consequences.
* `zetaScaled`: the zeta function at `ħ > 0`.
* `DetAsymp`, `HypWKB`: the data with asymptotic statements, and `(H_WKB)` closer to the paper.
* `WKBLead`: `(H_WKB)` at leading order on the positive axis (`D = e^{F + w}`, `|e^w| = 2`,
  `F − Z₀ a^{5/4} = O(a^{−η})`), which is all the proofs use (`HypWKB.toWKBLead`).

## Main results

Under these, with all algebra proved here:

* `det_zeta0`: `ζ_D(0) = 0` (eq. `eq:det-zeta0`);
* `det_log2`: `κ₁ = 0`, `Re κ₀ = log 2`, and `|D(a)| = 2|Δ_ζ(a)|` (Prop. `prop:det-log2`);
* `zeta_deriv_real`: `ζ_D′(0) ∈ ℝ` (eq. `eq:det-zeta-real`);
* `det_golden_re`: the unconditional part (i) of Cor. `cor:det-golden`, on `DetDataCore` under
  `HypBase` (no reflection): `Re ζ_D′(0) = −log φ`, `e^{κ₀ − ζ_D′(0)} = 2φ e^{iπ/10}`;
  `WKBLead.det_golden_re_wkb` from `(H_WKB)` at leading order over `DetAsympCore`;
* `det_golden`: `ζ_D′(0) = −log φ`, `e^{κ₀} = 2e^{iπ/10}`, `κ₀ ≡ log 2 + iπ/10 (mod 2πi)`
  (Cor. `cor:det-golden`, part (ii), with the reflection: `det_golden_re` plus
  `Im ζ_D′(0) = 0`, `det_golden_of_im`);
* `det_anomaly`, `det_anomaly_vanishes`: the scaling anomaly `(4/5) ζ_D(0) log ħ` of
  eq. `eq:det-anomaly`, and its vanishing under `(H_WKB)`.

## Implementation notes

Everything else the argument uses is classical and cited in the paper; it enters as the fields
of `DetData`:

* `sibuya`: `D(0) = C₀(0,0)·W[y₁,y₂] = (1 + ω)·2e^{−iπ/10}` (Sibuya; eq. `eq:det-D0`);
* `hadamard`, `zetanorm_zero`: `D(a) = e^{κ₀ + κ₁a} Δ_ζ(a)` and `Δ_ζ(0) = e^{−ζ_D′(0)}`
  (eqs. `eq:det-kappa`, `eq:det-zetanorm`). These two are **derived** when `Δ_ζ` is Voros's
  product over the zeros: `DetDataBase.ofZeroData` and `DetAsympBase.ofZeroData`
  (`K3Atoms.DetHadamard`) take a zero family with convergence exponent `< 2` and an entire `D` of
  order `< 2` with those zeros, and set `κ₀`, `κ₁` to the paper's values;
* `zeta_hasDerivAt`: `ζ_D` is regular at `0`, with derivative `ζ_D′(0)`; **derived** with the
  reflection below (`ofZeros`, for `ζ'₀ = deriv ζ 0`);
* `zeta_refl`, `zeta_refl_one`: `ζ_D(s) = ω^s conj ζ_D(s̄)` near `0` and at `1`
  (eq. `eq:det-zeta-refl`, from Lemma `lem:det-reflection`). These two are **derived** when `ζ` is
  the continuation of the zeta function of the zeros: `DetDataCore.ofZeros` and
  `DetAsympCore.ofZeros` build the data from an `ι`-invariant zero family
  (`K3Atoms.ZetaReflection`), with only the continuation of `ζ_D` to a connected,
  conjugation-closed domain containing `0`, `1` and the half-plane of convergence as input.
  `DetDataBase.ofZeroFamily` and `DetAsympBase.ofZeroFamily` do both derivations at once;
* `expansion_kappa`: the canonical expansions of `log D` and `log Δ_ζ` differ by `κ₀ + κ₁a`
  (eq. `eq:det-kappa` and uniqueness of asymptotic expansions);
* `voros_log`: `ζ_D(0)` is the coefficient of `log a` in the expansion of `log Δ_ζ` (Voros);
* `voros_canonical`: if `ζ_D(0) = 0` (and `ζ_D` is regular at `0, 1`), the expansion of
  `log Δ_ζ` has no `a⁰` and no `a¹` term (Voros).

The three Voros fields (in `DetAsympBase`: `voros_expansion`, `voros_log`, `voros_canonical`) are
**derived** in `K3Atoms.HWKBVoros`: `DetAsympBase.ofVoros` and `DetAsymp.ofVoros` derive
`voros_log` and `voros_canonical` from the Voros–Mellin dictionary
(`K3Atoms.VorosDictionary.voros_log_canonical`) for the pinned branch `LΔ := voroLog` of
`log Δ_ζ` (value `−ζ_D′(0)` at `0`; for an arbitrary continuous logarithm, as allowed by
`DetAsympBase`, the constant term is only determined modulo `2πi`), with `ζ'₀ = ζ_D′(0)`,
`ζ₁ = ζ_D(1)`; under `(H_WKB)`, `DetAsymp.ofWKB` also derives `voros_expansion` (Theorem B,
`tendsto_logCanonProd_of_wkb`), so `det_log2_golden_of_zeros` states Prop. `prop:det-log2` and
Cor. `cor:det-golden` with no Voros input. The fields of `DetDataBase` are then discharged by
`HypWKB.toDetData`.

The structure `HypWKB` states `(H_WKB)` closer to the paper (the decomposition
`D = e^{F₀ + F₂} W[ψ₋, ψ₊]` with `|W[ψ₋, ψ₊]| = 2`, and the all-orders expansion of `F₀ + F₂` in
the powers `a^{5/4 − 5k/2}`), over `DetAsymp`, in which the expansion of `log Δ_ζ` is an actual
asymptotic statement. `HypWKB.toHyp` derives the three consequences above (uniqueness of
asymptotic expansions, `canonTerms_unique`, and a branch argument, `eq_of_exp_eq_one`), so
`det_zeta0_wkb`, `det_log2_wkb`, `zeta_deriv_real_wkb`, `det_golden_wkb` and
`det_anomaly_vanishes_wkb` hold under `HypWKB`. `toyDetAsymp`, `toyHypWKB`: jointly satisfiable.

Only the leading order of `HypWKB.expansion` is used. The structure `WKBLead D` records exactly
that (`D = e^{F + w}` on the positive axis, `|e^w| = 2`, `F − Z₀ a^{5/4} = O(a^{−η})` with
`η > 0`), and the results above are proved from it (`WKBLead.coeffs`, `WKBLead.toHyp`,
`WKBLead.det_log2_wkb`, …); the `HypWKB` versions are corollaries through `HypWKB.toWKBLead`.
In the paper's setting the leading-order form is a theorem of classical asymptotics: the complex
Liouville–Green theorem with progressive paths and reference points at infinity (F. W. J. Olver,
*Asymptotics and Special Functions*, Ch. 6 §11 and Ch. 10), applied to `Y'' = u²(ξ³ + ξ)Y`,
`u = a^{5/4}`, gives `log D = Z₀(γ₋) + log 2 + iπ/10 + O(a^{−5/4})` on `|arg a| ≤ 2π/5 − η`.
That proof is not formalized; `WKBLead` is a hypothesis in Lean.

`toyDetData` and `toyDetData_hyp` show that the fields are jointly satisfiable (they are not a
model of the actual determinant).

## References

* arXiv:2608.12191 (v3), §`subsec:det-zeta`; eqs. `eq:det-zeta0`, `eq:det-zeta-real`,
  `eq:det-anomaly`; Prop. `prop:det-log2`; Cor. `cor:det-golden`; Lemmas `lem:det-strip`,
  `lem:det-reflection`
* [Nik, Thms. 5.2, 5.12]
* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 6 §11 and Ch. 10 (for `WKBLead`)
* Sibuya, Hadamard, Voros (the classical facts that enter as fields)
-/

@[expose] public section

namespace K3Atoms.HWKB

open Complex ComplexConjugate Filter Topology SpecialValues

open scoped goldenRatio

/-- The determinant data on the symmetric slice and the classical (cited) facts about them, except
the Hadamard factorisation and the normalisation of `Δ_ζ` (see `DetDataCore`) and the
reflection of `ζ_D` (see `DetData`).

v3: eq:det-kappa, l. 5034; eq:det-D0, l. 5658 -/
structure DetDataBase where
  /-- `D(a) = W[y₀, y₂](a, 0)`. -/
  D : ℂ → ℂ
  /-- The zeta-normalised determinant `Δ_ζ`. -/
  Δζ : ℂ → ℂ
  /-- `ζ_D`, continued to a neighbourhood of `0` and `1`. -/
  ζ : ℂ → ℂ
  /-- `ζ_D′(0)`. -/
  ζ'₀ : ℂ
  /-- The constant `κ₀` of `D(a) = e^{κ₀ + κ₁a} Δ_ζ(a)`. -/
  κ₀ : ℂ
  /-- The linear coefficient `κ₁` of `D(a) = e^{κ₀ + κ₁a} Δ_ζ(a)`. -/
  κ₁ : ℂ
  /-- Coefficient of `log a` in the canonical large-`a` expansion of `log D`. -/
  cLogD : ℂ
  /-- Coefficient of `a⁰` in the canonical expansion of `log D`. -/
  c0D : ℂ
  /-- Coefficient of `a¹` in the canonical expansion of `log D`. -/
  c1D : ℂ
  /-- Coefficient of `log a` in the canonical expansion of `log Δ_ζ`. -/
  cLogΔ : ℂ
  /-- Coefficient of `a⁰` in the canonical expansion of `log Δ_ζ`. -/
  c0Δ : ℂ
  /-- Coefficient of `a¹` in the canonical expansion of `log Δ_ζ`. -/
  c1Δ : ℂ
  /-- Sibuya's value `D(0) = (1 + ω)·2e^{−iπ/10}` (eq. `eq:det-D0`). -/
  sibuya : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10)))
  /-- The canonical expansions of `log D` and `log Δ_ζ` differ by `κ₀ + κ₁a`. -/
  expansion_kappa : cLogD = cLogΔ ∧ c0D = κ₀ + c0Δ ∧ c1D = κ₁ + c1Δ
  /-- Voros: the coefficient of `log a` in `log Δ_ζ` is `ζ_D(0)`. -/
  voros_log : cLogΔ = ζ 0
  /-- Voros: if `ζ_D(0) = 0`, the expansion of `log Δ_ζ` has no `a⁰` and no `a¹` term. -/
  voros_canonical : ζ 0 = 0 → c0Δ = 0 ∧ c1Δ = 0

/-- `DetDataBase` with the Hadamard factorisation and the normalisation of `Δ_ζ`; both are derived
from the zeros by `DetDataBase.ofZeroData`.

v3: eq:det-kappa, l. 5034; eq:det-zetanorm, l. 5022 -/
structure DetDataCore extends DetDataBase where
  /-- Hadamard factorisation `D(a) = e^{κ₀ + κ₁a} Δ_ζ(a)` (eq. `eq:det-kappa`). -/
  hadamard : ∀ a, D a = exp (κ₀ + κ₁ * a) * Δζ a
  /-- The normalisation `Δ_ζ(0) = e^{−ζ_D′(0)}` (eq. `eq:det-zetanorm`). -/
  zetanorm_zero : Δζ 0 = exp (-ζ'₀)

/-- **The Hadamard factorisation is not an input**: if `Δ_ζ` is Voros's product
`e^{−ζ_D′(0) + a ζ_D(1)} ∏ (1 + a/λ) e^{−a/λ}` over a zero family `Z` with `σ₀ < 2`
(`K3Atoms.DetHadamard.zetaDet`), `D` is entire of order `< 2` with zeros the `−λ_i` (with
multiplicity), and `κ₀`, `κ₁` are the paper's `log D(0) + ζ_D′(0)` and `D′(0)/D(0) − ζ_D(1)`, then
both `hadamard` and `zetanorm_zero` hold, by `K3Atoms.DetHadamard.hadamard_of_zeroData`.

v3: eq:det-kappa, l. 5034; eq:det-zetanorm, l. 5022 -/
def DetDataBase.ofZeroData (B : DetDataBase) {ι : Type*} (Z : ZetaReflection.ZeroData ι)
    (hσ : Z.σ₀ < 2) (hD : Differentiable ℂ B.D) {ρ : ℝ} (hρ : ρ < 2)
    (hDo : TauCeti.OrderLE B.D ρ)
    (hzeros : ∀ z, analyticOrderAt B.D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hΔ : B.Δζ = DetHadamard.zetaDet Z.lam B.ζ'₀ (B.ζ 1))
    (hκ₀ : B.κ₀ = DetHadamard.kappa0 B.D B.ζ'₀)
    (hκ₁ : B.κ₁ = DetHadamard.kappa1 B.D (B.ζ 1)) : DetDataCore where
  toDetDataBase := B
  hadamard a := by
    rw [hΔ, hκ₀, hκ₁]
    exact (DetHadamard.hadamard_of_zeroData Z hσ hD hρ hDo hzeros _ _).1 a
  zetanorm_zero := by
    rw [hΔ]
    exact (DetHadamard.hadamard_of_zeroData Z hσ hD hρ hDo hzeros _ _).2

/-- The determinant data on the symmetric slice and the classical (cited) facts about them.

v3: eq:det-kappa, l. 5034; eq:det-D0, l. 5658; eq:det-zeta-refl, l. 5687 -/
structure DetData extends DetDataCore where
  /-- `ζ_D` is differentiable at `0`, with derivative `ζ_D′(0)`; derived from the continuation by
  `DetDataCore.ofZeros`. -/
  zeta_hasDerivAt : HasDerivAt ζ ζ'₀ 0
  /-- The reflection `ζ_D(s) = ω^s conj ζ_D(s̄)` near `0` (eq. `eq:det-zeta-refl`); derived
  from the zeros by `DetDataCore.ofZeros`. -/
  zeta_refl : ∀ᶠ s in 𝓝 0, ζ s = omegaPow s * conj (ζ (conj s))
  /-- The reflection at `s = 1` (eq. `eq:det-zeta-refl`). -/
  zeta_refl_one : ζ 1 = omegaPow 1 * conj (ζ 1)

/-- **The reflection of `ζ_D` is not an input**: determinant data whose `ζ` is the continuation of
the zeta function of an `ι`-invariant zero family (`K3Atoms.ZetaReflection.ZeroData`, with the
branch condition `arg λ < 3π/5`) satisfy both reflection fields, by
`K3Atoms.ZetaReflection.ZetaContinuation.zeta_refl_nhds_zero` and `zeta_refl_one`; with
`ζ'₀ = ζ_D′(0)`, the regularity of `ζ_D` at `0` also follows, since the continuation is
holomorphic on an open set containing `0`.

v3: eq:det-zeta-refl, l. 5687; lem:det-reflection, l. 5432 -/
def DetDataCore.ofZeros (X : DetDataCore) {ι : Type*} (Z : ZetaReflection.ZeroData ι)
    (C : ZetaReflection.ZetaContinuation Z X.ζ) (hζ'₀ : X.ζ'₀ = deriv X.ζ 0) :
    DetData where
  toDetDataCore := X
  zeta_hasDerivAt := by
    rw [hζ'₀]
    exact (C.differentiableOn.differentiableAt (C.isOpen.mem_nhds C.zero_mem)).hasDerivAt
  zeta_refl := C.zeta_refl_nhds_zero
  zeta_refl_one := C.zeta_refl_one

/-- **Five fields from the zero family**: `hadamard`, `zetanorm_zero` (`DetDataBase.ofZeroData`),
`zeta_hasDerivAt`, `zeta_refl` and `zeta_refl_one` (`DetDataCore.ofZeros`), for `Δ_ζ` Voros's
product over a zero family `Z` with `σ₀ < 2`, `ζ_D` the continuation of the zeta function of `Z`,
`ζ'₀ = ζ_D′(0)`, the paper's `κ₀`, `κ₁`, and `D` entire of order `< 2` with zeros the `−λ_i`.

v3: eq:det-kappa, l. 5034; eq:det-zetanorm, l. 5022; eq:det-zeta-refl, l. 5687 -/
def DetDataBase.ofZeroFamily (B : DetDataBase) {ι : Type*} (Z : ZetaReflection.ZeroData ι)
    (C : ZetaReflection.ZetaContinuation Z B.ζ) (hσ : Z.σ₀ < 2) (hD : Differentiable ℂ B.D)
    {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE B.D ρ)
    (hzeros : ∀ z, analyticOrderAt B.D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hΔ : B.Δζ = DetHadamard.zetaDet Z.lam B.ζ'₀ (B.ζ 1))
    (hκ₀ : B.κ₀ = DetHadamard.kappa0 B.D B.ζ'₀)
    (hκ₁ : B.κ₁ = DetHadamard.kappa1 B.D (B.ζ 1)) (hζ'₀ : B.ζ'₀ = deriv B.ζ 0) : DetData :=
  (B.ofZeroData Z hσ hD hρ hDo hzeros hΔ hκ₀ hκ₁).ofZeros Z C hζ'₀

/-- **`(H_WKB)`**, through its three consequences, the conclusions `ζ_D(0) = 0`, `κ₁ = 0` and
`|e^{κ₀}| = 2` of Prop. `prop:det-log2` (see the module docstring).

v3: prop:det-log2, l. 5791 -/
structure Hyp (X : DetData) : Prop where
  /-- No `log a` term in the expansion of `log D`. -/
  no_log : X.cLogD = 0
  /-- No `a¹` term in the expansion of `log D`. -/
  no_linear : X.c1D = 0
  /-- The constant term has real part `log 2`. -/
  const_re : X.c0D.re = Real.log 2

/-- **`(H_WKB)` through its three consequences, over `DetDataBase`**: the fields of `Hyp`, stated
for data without the Hadamard factorisation and without the reflection of `ζ_D` (`Hyp.toHypBase`).
The unconditional part of Cor. `cor:det-golden` (`det_golden_re`) is proved from it.

v3: prop:det-log2, l. 5791 -/
structure HypBase (X : DetDataBase) : Prop where
  /-- No `log a` term in the expansion of `log D`. -/
  no_log : X.cLogD = 0
  /-- No `a¹` term in the expansion of `log D`. -/
  no_linear : X.c1D = 0
  /-- The constant term has real part `log 2`. -/
  const_re : X.c0D.re = Real.log 2

/-- `Hyp` restricted to the base data. -/
theorem Hyp.toHypBase {X : DetData} (H : Hyp X) : HypBase X.toDetDataBase :=
  ⟨H.no_log, H.no_linear, H.const_re⟩

/-- **eq. `eq:det-zeta0` from `HypBase`**: `ζ_D(0) = 0`, using only `expansion_kappa` and
`voros_log` (no Hadamard factorisation, no reflection).

v3: eq:det-zeta0, l. 4994 -/
theorem det_zeta0_base {B : DetDataBase} (H : HypBase B) : B.ζ 0 = 0 := by
  rw [← B.voros_log, ← B.expansion_kappa.1, H.no_log]

/-- **Prop. `prop:det-log2` from `HypBase`**: `κ₁ = 0`, `Re κ₀ = log 2`, and
`|D(a)| = 2|Δ_ζ(a)|`, on `DetDataCore` (Hadamard factorisation, no reflection).

v3: prop:det-log2, l. 5791 -/
theorem det_log2_core {Y : DetDataCore} (H : HypBase Y.toDetDataBase) :
    Y.κ₁ = 0 ∧ Y.κ₀.re = Real.log 2 ∧ ∀ a, ‖Y.D a‖ = 2 * ‖Y.Δζ a‖ := by
  obtain ⟨h0, h1⟩ := Y.voros_canonical (det_zeta0_base H)
  obtain ⟨-, hc0, hc1⟩ := Y.expansion_kappa
  have hk1 : Y.κ₁ = 0 := by linear_combination H.no_linear - hc1 - h1
  have hk0 : Y.κ₀.re = Real.log 2 := by
    rw [← H.const_re, hc0, h0, add_zero]
  refine ⟨hk1, hk0, fun a ↦ ?_⟩
  rw [Y.hadamard, hk1, zero_mul, add_zero, norm_mul, norm_exp, hk0, Real.exp_log (by norm_num)]

/-- **Cor. `cor:det-golden`, part (i), without the reflection**: on `DetDataCore` (Sibuya's
`D(0)`, the Hadamard factorisation, `Δ_ζ(0) = e^{−ζ_D′(0)}`, the Voros fields; no `zeta_refl`,
`zeta_refl_one`, `zeta_hasDerivAt`) under `HypBase`: `Re ζ_D′(0) = −log φ`,
`e^{κ₀ − ζ_D′(0)} = D(0) = 2φ e^{iπ/10}`, and
`κ₀ − ζ_D′(0) = log 2 + log φ + iπ/10 + 2πik` for some `k ∈ ℤ`. From `|e^{κ₀}| = 2` and
`κ₁ = 0` (`det_log2_core`), `D(0) = e^{κ₀} e^{−ζ_D′(0)}` and `|D(0)| = |1 + ω|·2 = 2φ`
(`golden_algebra_re`).

v3-note: v3 splits Cor. `cor:det-golden` into (i) this unconditional part and
(ii) the part needing the zero sectors (`det_golden_of_im`, `det_golden`).

v3: cor:det-golden, l. 5824 -/
theorem det_golden_re {Y : DetDataCore} (H : HypBase Y.toDetDataBase) :
    Y.ζ'₀.re = -Real.log φ ∧ exp (Y.κ₀ - Y.ζ'₀) = 2 * φ * e10 ∧
      ∃ k : ℤ, Y.κ₀ - Y.ζ'₀ =
        Real.log 2 + Real.log φ + Real.pi * I / 10 + k * (2 * Real.pi * I) := by
  obtain ⟨hk1, hk0, -⟩ := det_log2_core H
  have hnorm : ‖exp Y.κ₀‖ = 2 := by rw [norm_exp, hk0, Real.exp_log (by norm_num)]
  have hD : D00 = exp Y.κ₀ * exp (-Y.ζ'₀) := by
    rw [← one_add_omega_mul_wronskian, ← Y.sibuya, Y.hadamard, hk1, zero_mul, add_zero,
      Y.zetanorm_zero]
  exact golden_algebra_re hnorm hD

/-- **Cor. `cor:det-golden`, part (ii), given `Im ζ_D′(0) = 0`**: on `DetDataCore` under
`HypBase`, if `ζ_D′(0) ∈ ℝ` then `ζ_D′(0) = −log φ`, `e^{κ₀} = 2e^{iπ/10}`, and
`κ₀ = log 2 + iπ/10 + 2πik` for some `k ∈ ℤ` (`det_golden_re` and `golden_algebra_of_im`). The
reality of `ζ_D′(0)` is where the reflection, i.e. the zero sectors, enters (`det_golden`).

v3-note: v3 splits Cor. `cor:det-golden`; this is part (ii) with the input
`Im ζ_D′(0) = 0` (from the zero sectors) made explicit.

v3: cor:det-golden, l. 5824; eq:det-golden, l. 5832 -/
theorem det_golden_of_im {Y : DetDataCore} (H : HypBase Y.toDetDataBase) (him : Y.ζ'₀.im = 0) :
    Y.ζ'₀ = -(Real.log φ : ℂ) ∧ exp Y.κ₀ = 2 * e10 ∧
      ∃ k : ℤ, Y.κ₀ = Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) := by
  obtain ⟨hre, -, hk⟩ := det_golden_re H
  exact golden_algebra_of_im hre him hk

variable {X : DetData}

/-- **eq. `eq:det-zeta0` under `(H_WKB)`**: `ζ_D(0) = 0`.

v3-note: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is
`HypWKB.det_zeta0_wkb`.

v3: eq:det-zeta0, l. 4994 -/
theorem det_zeta0 (H : Hyp X) : X.ζ 0 = 0 := det_zeta0_base H.toHypBase

/-- **Prop. `prop:det-log2` under `(H_WKB)`**: `κ₁ = 0`, `Re κ₀ = log 2`, and
`|D(a)| = 2|Δ_ζ(a)|` for all `a`.

v3-note: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is
`HypWKB.det_log2_wkb`.

v3: prop:det-log2, l. 5791 -/
theorem det_log2 (H : Hyp X) :
    X.κ₁ = 0 ∧ X.κ₀.re = Real.log 2 ∧ ∀ a, ‖X.D a‖ = 2 * ‖X.Δζ a‖ :=
  det_log2_core H.toHypBase

/-- **eq. `eq:det-zeta-real` under `(H_WKB)`**: `ζ_D′(0) ∈ ℝ`; unconditionally,
`ζ_D(1) ∈ e^{iπ/5} ℝ`.

v3-note: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is
`HypWKB.zeta_deriv_real_wkb`.

v3: eq:det-zeta-real, l. 5708 -/
theorem zeta_deriv_real (H : Hyp X) :
    X.ζ'₀.im = 0 ∧ ∃ r : ℝ, X.ζ 1 = r * e10 ^ 2 := by
  obtain ⟨-, -, h3, h4⟩ :=
    zeta_refl_consequences X.ζ X.zeta_hasDerivAt X.zeta_refl X.zeta_refl_one
  exact ⟨h3 (det_zeta0 H), h4⟩

/-- **Cor. `cor:det-golden` under `(H_WKB)`**: `ζ_D′(0) = −log φ`, `e^{κ₀} = 2e^{iπ/10}`, and
`κ₀ = log 2 + iπ/10 + 2πik` for some `k ∈ ℤ`.

v3-note: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is
`HypWKB.det_golden_wkb`. v3 splits Cor. `cor:det-golden` into (i) an
unconditional part (`det_golden_re`) and (ii) the part needing the zero sectors; this is (ii),
derived as (i) plus `Im ζ_D′(0) = 0` from the reflection (`zeta_deriv_real`,
`det_golden_of_im`).

v3: cor:det-golden, l. 5824; eq:det-golden, l. 5832 -/
theorem det_golden (H : Hyp X) :
    X.ζ'₀ = -(Real.log φ : ℂ) ∧ exp X.κ₀ = 2 * e10 ∧
      ∃ k : ℤ, X.κ₀ = Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) :=
  det_golden_of_im H.toHypBase (zeta_deriv_real H).1

/-! ### eq. `eq:det-anomaly`: the scaling anomaly -/

/-- `ζ_{D,ħ}(s) = ħ^{−4s/5} ζ_{D,1}(s)` for `ħ > 0` (principal branch, `ħ^{w} = e^{w log ħ}`).

v3: l. 5043–5045 -/
noncomputable def zetaScaled (ħ : ℝ) (ζ₁ : ℂ → ℂ) (s : ℂ) : ℂ :=
  exp (-(4 * s / 5) * (Real.log ħ : ℂ)) * ζ₁ s

/-- **eq. `eq:det-anomaly`.** `ζ_{D,ħ}′(0) = ζ_{D,1}′(0) − (4/5) ζ_{D,1}(0) log ħ` and
`ζ_{D,ħ}(1) = ħ^{−4/5} ζ_{D,1}(1)`; so the anomaly vanishes iff `ζ_{D,1}(0) = 0`.

v3: eq:det-anomaly, l. 5047 -/
theorem det_anomaly {ħ : ℝ} (hħ : 0 < ħ) (ζ₁ : ℂ → ℂ) {d : ℂ} (hd : HasDerivAt ζ₁ d 0) :
    HasDerivAt (zetaScaled ħ ζ₁) (d - 4 / 5 * ζ₁ 0 * (Real.log ħ : ℂ)) 0 ∧
      zetaScaled ħ ζ₁ 1 = ((ħ ^ (-(4 / 5 : ℝ)) : ℝ) : ℂ) * ζ₁ 1 := by
  constructor
  · have he : HasDerivAt (fun s : ℂ ↦ exp (-(4 * s / 5) * (Real.log ħ : ℂ)))
        (exp (-(4 * 0 / 5) * (Real.log ħ : ℂ)) * (-(4 / 5) * (Real.log ħ : ℂ))) 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).const_mul (-(4 / 5) * (Real.log ħ : ℂ))).cexp
      convert this using 1
      · funext s; simp; ring_nf
      · simp
    change HasDerivAt (fun s ↦ exp (-(4 * s / 5) * (Real.log ħ : ℂ)) * ζ₁ s) _ 0
    convert he.mul hd using 1
    simp; ring
  · simp only [zetaScaled]
    rw [Real.rpow_def_of_pos hħ, ofReal_exp]
    push_cast; ring_nf

/-- Under `(H_WKB)` the anomaly vanishes: `ζ_{D,ħ}′(0) = ζ_{D,1}′(0)`.

v3-note: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is
`HypWKB.det_anomaly_vanishes_wkb`.

v3: eq:det-anomaly, l. 5047 -/
theorem det_anomaly_vanishes (H : Hyp X) {ħ : ℝ} (hħ : 0 < ħ) :
    HasDerivAt (zetaScaled ħ X.ζ) X.ζ'₀ 0 := by
  have := (det_anomaly hħ X.ζ X.zeta_hasDerivAt).1
  rwa [det_zeta0 H, mul_zero, zero_mul, sub_zero] at this

/-! ### Joint satisfiability of the fields -/

/-- `ζ(s) = −(log φ) s e^{iπs/5}` satisfies the reflection `ζ(s) = ω^s conj ζ(s̄)`. -/
noncomputable def toyZeta (s : ℂ) : ℂ := -(Real.log φ : ℂ) * s * exp (Real.pi * I * s / 5)

theorem toyZeta_refl (s : ℂ) : toyZeta s = omegaPow s * conj (toyZeta (conj s)) := by
  simp only [toyZeta, omegaPow, map_mul, map_neg, conj_ofReal, conj_conj, ← exp_conj, map_div₀,
    conj_I, map_ofNat]
  rw [show -(Real.log φ : ℂ) * s * exp (Real.pi * I * s / 5) =
      -(Real.log φ : ℂ) * s * (exp (2 * Real.pi * I * s / 5) * exp (Real.pi * -I * s / 5)) by
    rw [← Complex.exp_add]; ring_nf]
  ring

theorem toyZeta_hasDerivAt : HasDerivAt toyZeta (-(Real.log φ : ℂ)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ ↦ -(Real.log φ : ℂ) * s) (-(Real.log φ : ℂ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-(Real.log φ : ℂ))
  have h2 : HasDerivAt (fun s : ℂ ↦ exp (Real.pi * I * s / 5))
      (exp (Real.pi * I * 0 / 5) * (Real.pi * I / 5)) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi * I / 5)).cexp
    convert this using 1
    · funext s; simp; ring_nf
    · simp
  have : toyZeta = fun s ↦ (-(Real.log φ : ℂ) * s) * exp (Real.pi * I * s / 5) := by
    funext s; simp only [toyZeta]
  rw [this]
  convert h1.mul h2 using 1
  simp

/-- A data set satisfying every field of `DetData` (constant `Δ_ζ = φ`, `D = 2e^{iπ/10}φ`). -/
noncomputable def toyDetData : DetData where
  D _ := 2 * e10 * φ
  Δζ _ := φ
  ζ := toyZeta
  ζ'₀ := -(Real.log φ : ℂ)
  κ₀ := Real.log 2 + Real.pi * I / 10
  κ₁ := 0
  cLogD := 0
  c0D := Real.log 2 + Real.pi * I / 10
  c1D := 0
  cLogΔ := 0
  c0Δ := 0
  c1Δ := 0
  sibuya := by
    rw [one_add_omega_mul_wronskian, D00, goldenRatio_eq_two_cos]; push_cast; ring
  hadamard _ := by
    rw [zero_mul, add_zero, Complex.exp_add, ← ofReal_exp, Real.exp_log (by norm_num), e10]
    push_cast; ring_nf
  zeta_hasDerivAt := toyZeta_hasDerivAt
  zetanorm_zero := by
    rw [neg_neg, ← ofReal_exp, Real.exp_log Real.goldenRatio_pos]
  zeta_refl := Eventually.of_forall toyZeta_refl
  zeta_refl_one := by simpa only [map_one] using toyZeta_refl 1
  expansion_kappa := ⟨rfl, by ring, by ring⟩
  voros_log := by simp [toyZeta]
  voros_canonical _ := ⟨rfl, rfl⟩

/-- The toy data satisfy `Hyp`, so `DetData` and `Hyp` are jointly satisfiable. -/
theorem toyDetData_hyp : Hyp toyDetData where
  no_log := rfl
  no_linear := rfl
  const_re := by
    change ((Real.log 2 : ℂ) + Real.pi * I / 10).re = Real.log 2
    rw [add_re, ofReal_re]; simp

/-! ### `(H_WKB)` itself, and the passage to the three consequences

`Hyp` above assumes the three consequences of `(H_WKB)` that the proof of Prop. `prop:det-log2`
derives in prose. Here the passage is formalized. `DetAsymp` makes the classical inputs explicit
at the level of functions (a continuous logarithm `LΔ` of `Δ_ζ` on the positive axis and Voros's
canonical expansion of it), and `HypWKB` states `(H_WKB)` in the form the proof uses:

* (i) `D = W[y₀, y₂] = e^{F₀ + F₂} W[ψ₋, ψ₊]` on the positive axis, with `|W[ψ₋, ψ₊]| = 2`
  (Wronskian of the Borel-summed odd WKB pair);
* (ii)–(iii) `F₀ + F₂` has, along the positive axis, the all-orders asymptotic expansion
  `∑_k Z_k a^{5/4 − 5k/2}` (the quantum period `Z(γ₋, 1)`, every term `a`-homogeneous).

From these, by uniqueness of asymptotic expansions in the scale `a^{5/4}, a log a, a, log a, 1`
(`canonTerms_unique`) and a branch argument (`eq_of_exp_eq_one`), `HypWKB.toHyp` derives the three
consequences, so `det_zeta0`, `det_log2`, `zeta_deriv_real`, `det_golden` and
`det_anomaly_vanishes` follow from `HypWKB` (`*_wkb`). Not formalized: that the WKB solutions,
their Borel sums and the quantum period exist with these properties (the analytic content of
`(H_WKB)` and of [Nik, Thms. 5.2, 5.12]). The Mellin dictionary needs the expansion only along
the positive axis, not uniformly in a sector (`K3Atoms.VorosDictionary`); with it the Voros
fields of `DetAsympBase` are derived from the zero family and `(H_WKB)` in `K3Atoms.HWKBVoros`
(`DetAsymp.ofWKB`). -/

open Asymptotics

/-- The terms of a canonical large-`a` expansion that do not tend to `0`:
`b a^{5/4} + d a log a + c₁ a + c_log log a + c₀`. -/
noncomputable def canonTerms (b d c₁ cl c₀ : ℂ) (a : ℝ) : ℂ :=
  b * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) + d * ((a * Real.log a : ℝ) : ℂ) + c₁ * (a : ℂ) +
    cl * (Real.log a : ℂ) + c₀

theorem isLittleO_ofReal_left {f g : ℝ → ℝ} (h : f =o[atTop] g) :
    (fun a ↦ (f a : ℂ)) =o[atTop] g := by
  rw [← isLittleO_norm_left]; simpa [Complex.norm_real] using h.norm_left

/-- A coefficient `c` with `c·g + r = o(g)` and `r = o(g)` vanishes (`g` eventually nonzero). -/
theorem coef_eq_zero_of_isLittleO {g : ℝ → ℝ} {r : ℝ → ℂ} {c : ℂ}
    (hg : ∀ᶠ a in atTop, g a ≠ 0) (hr : r =o[atTop] g)
    (h : (fun a ↦ c * (g a : ℂ) + r a) =o[atTop] g) : c = 0 := by
  by_contra hc
  have h1 : (fun a ↦ c * (g a : ℂ)) =o[atTop] g := by simpa using h.sub hr
  have h2 : (fun a ↦ (g a : ℂ)) =o[atTop] g := by
    simpa [← mul_assoc, inv_mul_cancel₀ hc] using h1.const_mul_left c⁻¹
  have h3 : g =o[atTop] g := by
    rw [← isLittleO_norm_left] at h2 ⊢; simpa [Complex.norm_real] using h2
  exact isLittleO_irrefl hg.frequently h3

theorem one_isLittleO_log : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] Real.log :=
  (isLittleO_one_left_iff (F := ℝ)).mpr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop)

theorem log_isLittleO_id : Real.log =o[atTop] fun a : ℝ ↦ a := Real.isLittleO_log_id_atTop

theorem id_isLittleO_mul_log : (fun a : ℝ ↦ a) =o[atTop] fun a ↦ a * Real.log a := by
  simpa using (isBigO_refl (fun a : ℝ ↦ a) atTop).mul_isLittleO one_isLittleO_log

theorem mul_log_isLittleO_rpow : (fun a : ℝ ↦ a * Real.log a) =o[atTop]
    fun a ↦ a ^ (5 / 4 : ℝ) := by
  have h := (isBigO_refl (fun a : ℝ ↦ a) atTop).mul_isLittleO
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num))
  refine h.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add ha, Real.rpow_one]

/-- **Uniqueness of the canonical expansion**: if `b a^{5/4} + d a log a + c₁ a + c_log log a + c₀`
tends to `0` as `a → +∞`, all five coefficients vanish. -/
theorem canonTerms_unique {b d c₁ cl c₀ : ℂ} (h : Tendsto (canonTerms b d c₁ cl c₀) atTop (𝓝 0)) :
    b = 0 ∧ d = 0 ∧ c₁ = 0 ∧ cl = 0 ∧ c₀ = 0 := by
  have hf : canonTerms b d c₁ cl c₀ =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff (F := ℝ)).mpr h
  have o54 := one_isLittleO_log
  have o43 := log_isLittleO_id
  have o32 := id_isLittleO_mul_log
  have o21 := mul_log_isLittleO_rpow
  have o53 := o54.trans o43
  have o52 := o53.trans o32
  have o51 := o52.trans o21
  have o42 := o43.trans o32
  have o41 := o42.trans o21
  have o31 := o32.trans o21
  have hc : ∀ {g : ℝ → ℝ}, (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] g →
      (fun _ : ℝ ↦ c₀) =o[atTop] g := fun hg ↦ by
    simpa using (isLittleO_ofReal_left hg).const_mul_left c₀
  have ev1 : ∀ᶠ a : ℝ in atTop, 1 < a := eventually_gt_atTop 1
  -- `b`
  have hb : b = 0 := by
    refine coef_eq_zero_of_isLittleO (g := fun a ↦ a ^ (5 / 4 : ℝ))
      (r := fun a ↦ d * ((a * Real.log a : ℝ) : ℂ) + c₁ * (a : ℂ) + cl * (Real.log a : ℂ) + c₀)
      ?_ ?_ ?_
    · filter_upwards [ev1] with a ha using (Real.rpow_pos_of_pos (by linarith) _).ne'
    · exact (((isLittleO_ofReal_left o21).const_mul_left d).add
        ((isLittleO_ofReal_left o31).const_mul_left c₁)).add
        ((isLittleO_ofReal_left o41).const_mul_left cl) |>.add (hc o51)
    · refine (hf.trans o51).congr' ?_ EventuallyEq.rfl
      exact Eventually.of_forall fun a ↦ by simp only [canonTerms]; ring
  subst hb
  have hd : d = 0 := by
    refine coef_eq_zero_of_isLittleO (g := fun a ↦ a * Real.log a)
      (r := fun a ↦ c₁ * (a : ℂ) + cl * (Real.log a : ℂ) + c₀) ?_ ?_ ?_
    · filter_upwards [ev1] with a ha using
        (mul_pos (by linarith) (Real.log_pos ha)).ne'
    · exact (((isLittleO_ofReal_left o32).const_mul_left c₁).add
        ((isLittleO_ofReal_left o42).const_mul_left cl)).add (hc o52)
    · refine (hf.trans o52).congr' ?_ EventuallyEq.rfl
      exact Eventually.of_forall fun a ↦ by simp only [canonTerms]; ring
  subst hd
  have hc₁ : c₁ = 0 := by
    refine coef_eq_zero_of_isLittleO (g := fun a ↦ a)
      (r := fun a ↦ cl * (Real.log a : ℂ) + c₀) ?_ ?_ ?_
    · filter_upwards [ev1] with a ha using (by linarith : (0 : ℝ) < a).ne'
    · exact ((isLittleO_ofReal_left o43).const_mul_left cl).add (hc o53)
    · refine (hf.trans o53).congr' ?_ EventuallyEq.rfl
      exact Eventually.of_forall fun a ↦ by simp only [canonTerms]; ring
  subst hc₁
  have hcl : cl = 0 := by
    refine coef_eq_zero_of_isLittleO (g := Real.log) (r := fun _ ↦ c₀) ?_ (hc o54) ?_
    · filter_upwards [ev1] with a ha using (Real.log_pos ha).ne'
    · refine (hf.trans o54).congr' ?_ EventuallyEq.rfl
      exact Eventually.of_forall fun a ↦ by simp only [canonTerms]; ring
  subst hcl
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have : canonTerms 0 0 0 0 c₀ = fun _ ↦ c₀ := by funext a; simp [canonTerms]
  rw [this] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- **Branch argument.** A continuous `h` on `(0, ∞)` with `exp ∘ h = 1` is constant. -/
theorem eq_of_exp_eq_one {h : ℝ → ℂ} (hc : ContinuousOn h (Set.Ioi 0))
    (he : ∀ a : ℝ, 0 < a → exp (h a) = 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : h a = h b := by
  have hn : ∀ x : ℝ, 0 < x → ∃ n : ℤ, h x = n * (2 * Real.pi * I) := fun x hx ↦
    Complex.exp_eq_one_iff.mp (he x hx)
  set g : ℝ → ℝ := fun x ↦ (h x).im / (2 * Real.pi) with hg
  have hgn : ∀ x : ℝ, 0 < x → ∃ n : ℤ, g x = n ∧ h x = n * (2 * Real.pi * I) := by
    intro x hx
    obtain ⟨n, hn⟩ := hn x hx
    refine ⟨n, ?_, hn⟩
    simp only [hg, hn, mul_im, intCast_re, intCast_im, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      re_ofNat, im_ofNat]
    field_simp
    ring
  have hsub : Set.uIcc a b ⊆ Set.Ioi 0 := fun x hx ↦
    lt_of_lt_of_le (lt_min ha hb) (Set.mem_uIcc.mp hx |>.elim (fun h ↦ min_le_left a b |>.trans h.1)
      (fun h ↦ min_le_right a b |>.trans h.1))
  have hgc : ContinuousOn g (Set.uIcc a b) :=
    ((continuous_im.comp_continuousOn (hc.mono hsub)).div_const _)
  obtain ⟨na, hga, hha⟩ := hgn a ha
  obtain ⟨nb, hgb, hhb⟩ := hgn b hb
  suffices hnab : na = nb by rw [hha, hhb, hnab]
  by_contra hne
  have hmem : ((min na nb : ℤ) : ℝ) + 1 / 2 ∈ Set.uIcc (g a) (g b) := by
    rw [hga, hgb, Set.mem_uIcc]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · left; rw [min_eq_left hlt.le]
      have : (na : ℝ) + 1 ≤ nb := by exact_mod_cast hlt
      constructor <;> linarith
    · right; rw [min_eq_right hlt.le]
      have : (nb : ℝ) + 1 ≤ na := by exact_mod_cast hlt
      constructor <;> linarith
  obtain ⟨x, hx, hgx⟩ := intermediate_value_uIcc hgc hmem
  obtain ⟨m, hm, -⟩ := hgn x (hsub hx)
  rw [hm] at hgx
  have : (2 * m : ℝ) = 2 * (min na nb : ℤ) + 1 := by linarith
  have : (2 * m : ℤ) = 2 * min na nb + 1 := by exact_mod_cast this
  omega

/-- The determinant data with the classical inputs at the level of functions, except the
Hadamard factorisation and the normalisation of `Δ_ζ` (see `DetAsympCore`) and the reflection
of `ζ_D` (see `DetAsymp`).

v3: eq:det-kappa, l. 5034; eq:det-D0, l. 5658 -/
structure DetAsympBase where
  /-- The determinant `D(a) = W[y₀, y₂](a, 0)`. -/
  D : ℂ → ℂ
  /-- The zeta-normalised determinant `Δ_ζ`. -/
  Δζ : ℂ → ℂ
  /-- The zeta function `ζ_D`, continued to a neighbourhood of `0` and `1`. -/
  ζ : ℂ → ℂ
  /-- The derivative `ζ_D′(0)`. -/
  ζ'₀ : ℂ
  /-- The constant `κ₀` of `D(a) = e^{κ₀ + κ₁a} Δ_ζ(a)`. -/
  κ₀ : ℂ
  /-- The linear coefficient `κ₁` of `D(a) = e^{κ₀ + κ₁a} Δ_ζ(a)`. -/
  κ₁ : ℂ
  /-- Sibuya's value `D(0) = (1 + ω)·2e^{−iπ/10}` (eq. `eq:det-D0`). -/
  sibuya : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10)))
  /-- A continuous logarithm of `Δ_ζ` on the positive axis (`Δ_ζ` has no zeros there). -/
  LΔ : ℝ → ℂ
  /-- `LΔ` is continuous on `(0, ∞)`. -/
  LΔ_cont : ContinuousOn LΔ (Set.Ioi 0)
  /-- `LΔ` is a logarithm of `Δ_ζ` on `(0, ∞)`. -/
  exp_LΔ : ∀ a : ℝ, 0 < a → exp (LΔ a) = Δζ a
  /-- Coefficient of `a^{5/4}` in the canonical expansion of `log Δ_ζ`. -/
  bΔ : ℂ
  /-- Coefficient of `a log a` in the canonical expansion of `log Δ_ζ`. -/
  dΔ : ℂ
  /-- Coefficient of `a` in the canonical expansion of `log Δ_ζ`. -/
  c1Δ : ℂ
  /-- Coefficient of `log a` in the canonical expansion of `log Δ_ζ`. -/
  cLogΔ : ℂ
  /-- The constant term of the canonical expansion of `log Δ_ζ`. -/
  c0Δ : ℂ
  /-- Voros: `log Δ_ζ(a) = bΔ a^{5/4} + dΔ a log a + c1Δ a + cLogΔ log a + c0Δ + o(1)`
  as `a → +∞`; derived from `(H_WKB)` by `DetAsymp.ofWKB`. -/
  voros_expansion : Tendsto (fun a ↦ LΔ a - canonTerms bΔ dΔ c1Δ cLogΔ c0Δ a) atTop (𝓝 0)
  /-- Voros: the coefficient of `log a` is `ζ_D(0)`; derived by `DetAsympBase.ofVoros`. -/
  voros_log : cLogΔ = ζ 0
  /-- Voros: if `ζ_D(0) = 0` and there is no `a log a` term (`ζ_D` regular at `1`), the
  zeta-normalised expansion has no `a⁰` and no `a¹` term. For an arbitrary `LΔ` this pins the
  branch (`LΔ + 2πi` satisfies every other field); for `LΔ = voroLog` it is a theorem, with no
  hypothesis (`DetAsympBase.ofVoros` in `K3Atoms.HWKBVoros`). -/
  voros_canonical : ζ 0 = 0 → dΔ = 0 → c0Δ = 0 ∧ c1Δ = 0

/-- `DetAsympBase` with the Hadamard factorisation and the normalisation of `Δ_ζ`; both are derived
from the zeros by `DetAsympBase.ofZeroData`.

v3: eq:det-kappa, l. 5034; eq:det-zetanorm, l. 5022 -/
structure DetAsympCore extends DetAsympBase where
  /-- Hadamard factorisation `D(a) = e^{κ₀ + κ₁a} Δ_ζ(a)` (eq. `eq:det-kappa`). -/
  hadamard : ∀ a, D a = exp (κ₀ + κ₁ * a) * Δζ a
  /-- The normalisation `Δ_ζ(0) = e^{−ζ_D′(0)}` (eq. `eq:det-zetanorm`). -/
  zetanorm_zero : Δζ 0 = exp (-ζ'₀)

/-- **The Hadamard factorisation is not an input**: if `Δ_ζ` is Voros's product
`e^{−ζ_D′(0) + a ζ_D(1)} ∏ (1 + a/λ) e^{−a/λ}` over a zero family `Z` with `σ₀ < 2`
(`K3Atoms.DetHadamard.zetaDet`), `D` is entire of order `< 2` with zeros the `−λ_i` (with
multiplicity), and `κ₀`, `κ₁` are the paper's `log D(0) + ζ_D′(0)` and `D′(0)/D(0) − ζ_D(1)`, then
both `hadamard` and `zetanorm_zero` hold, by `K3Atoms.DetHadamard.hadamard_of_zeroData`.

v3: eq:det-kappa, l. 5034; eq:det-zetanorm, l. 5022 -/
def DetAsympBase.ofZeroData (B : DetAsympBase) {ι : Type*} (Z : ZetaReflection.ZeroData ι)
    (hσ : Z.σ₀ < 2) (hD : Differentiable ℂ B.D) {ρ : ℝ} (hρ : ρ < 2)
    (hDo : TauCeti.OrderLE B.D ρ)
    (hzeros : ∀ z, analyticOrderAt B.D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hΔ : B.Δζ = DetHadamard.zetaDet Z.lam B.ζ'₀ (B.ζ 1))
    (hκ₀ : B.κ₀ = DetHadamard.kappa0 B.D B.ζ'₀)
    (hκ₁ : B.κ₁ = DetHadamard.kappa1 B.D (B.ζ 1)) : DetAsympCore where
  toDetAsympBase := B
  hadamard a := by
    rw [hΔ, hκ₀, hκ₁]
    exact (DetHadamard.hadamard_of_zeroData Z hσ hD hρ hDo hzeros _ _).1 a
  zetanorm_zero := by
    rw [hΔ]
    exact (DetHadamard.hadamard_of_zeroData Z hσ hD hρ hDo hzeros _ _).2

/-- The determinant data, with the classical inputs at the level of functions. As `DetData`, but
the coefficients of `log D` are no longer fields, and the expansion of `log Δ_ζ` is an actual
asymptotic statement about a continuous logarithm `LΔ` of `Δ_ζ`.

v3: eq:det-kappa, l. 5034; eq:det-D0, l. 5658; eq:det-zeta-refl, l. 5687 -/
structure DetAsymp extends DetAsympCore where
  /-- `ζ_D` is differentiable at `0`, with derivative `ζ_D′(0)`; derived from the continuation by
  `DetAsympCore.ofZeros`. -/
  zeta_hasDerivAt : HasDerivAt ζ ζ'₀ 0
  /-- The reflection `ζ_D(s) = ω^s conj ζ_D(s̄)` near `0` (eq. `eq:det-zeta-refl`); derived
  from the zeros by `DetAsympCore.ofZeros`. -/
  zeta_refl : ∀ᶠ s in 𝓝 0, ζ s = omegaPow s * conj (ζ (conj s))
  /-- The reflection at `s = 1` (eq. `eq:det-zeta-refl`). -/
  zeta_refl_one : ζ 1 = omegaPow 1 * conj (ζ 1)

/-- **The reflection of `ζ_D` and its regularity at `0` are not inputs** (as
`DetDataCore.ofZeros`): `DetAsymp` from the zero family and the continuation of its zeta function.

v3: eq:det-zeta-refl, l. 5687; lem:det-reflection, l. 5432 -/
def DetAsympCore.ofZeros (X : DetAsympCore) {ι : Type*} (Z : ZetaReflection.ZeroData ι)
    (C : ZetaReflection.ZetaContinuation Z X.ζ) (hζ'₀ : X.ζ'₀ = deriv X.ζ 0) :
    DetAsymp where
  toDetAsympCore := X
  zeta_hasDerivAt := by
    rw [hζ'₀]
    exact (C.differentiableOn.differentiableAt (C.isOpen.mem_nhds C.zero_mem)).hasDerivAt
  zeta_refl := C.zeta_refl_nhds_zero
  zeta_refl_one := C.zeta_refl_one

/-- **Five fields from the zero family**: `hadamard`, `zetanorm_zero` (`DetAsympBase.ofZeroData`),
`zeta_hasDerivAt`, `zeta_refl` and `zeta_refl_one` (`DetAsympCore.ofZeros`), for `Δ_ζ` Voros's
product over a zero family `Z` with `σ₀ < 2`, `ζ_D` the continuation of the zeta function of `Z`,
`ζ'₀ = ζ_D′(0)`, the paper's `κ₀`, `κ₁`, and `D` entire of order `< 2` with zeros the `−λ_i`.

v3: eq:det-kappa, l. 5034; eq:det-zetanorm, l. 5022; eq:det-zeta-refl, l. 5687 -/
def DetAsympBase.ofZeroFamily (B : DetAsympBase) {ι : Type*} (Z : ZetaReflection.ZeroData ι)
    (C : ZetaReflection.ZetaContinuation Z B.ζ) (hσ : Z.σ₀ < 2) (hD : Differentiable ℂ B.D)
    {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE B.D ρ)
    (hzeros : ∀ z, analyticOrderAt B.D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hΔ : B.Δζ = DetHadamard.zetaDet Z.lam B.ζ'₀ (B.ζ 1))
    (hκ₀ : B.κ₀ = DetHadamard.kappa0 B.D B.ζ'₀)
    (hκ₁ : B.κ₁ = DetHadamard.kappa1 B.D (B.ζ 1)) (hζ'₀ : B.ζ'₀ = deriv B.ζ 0) : DetAsymp :=
  (B.ofZeroData Z hσ hD hρ hDo hzeros hΔ hκ₀ hκ₁).ofZeros Z C hζ'₀

/-- **`(H_WKB)` at leading order**, for a function `D`: on the positive axis
`D(a) = e^{F(a) + w}` with `F` continuous, `|e^w| = 2`, and
`F(a) − Z₀ a^{5/4} = O(a^{−η})` as `a → +∞` for some `η > 0`. This is all that the proofs of
eq. `eq:det-zeta0`, Prop. `prop:det-log2`, Cor. `cor:det-golden`, the continuation of `ζ_D` and
the `μ₅`-assembly constant use (`WKBLead.det_log2_wkb`, `WKBLead.det_golden_wkb`, and
`det_log2_golden_of_lead` in `K3Atoms.HWKBVorosNoCont`); the all-orders expansion of `HypWKB`
and `WKBData` is not needed (`HypWKB.toWKBLead`, `WKBData.toWKBLead`).

In the paper's setting this is a theorem of classical asymptotics, not a hypothesis: after the
scaling `x = a^{1/2}ξ` the equation is `Y'' = u²(ξ³ + ξ)Y` with `u = a^{5/4}` and fixed turning
points, and the complex Liouville–Green theorem with error bounds along progressive paths and
reference points at infinity (F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 6 §11 and
Ch. 10 §§4–5) gives `log D(a) = Z₀(γ₋)(a) + log 2 + iπ/10 + O(|a|^{−5/4})` uniformly on
`|arg a| ≤ 2π/5 − η`, in particular on the positive axis, with `w = log 2 + iπ/10` and
`η = 5/4`. That proof is not formalized: here the leading-order form is a hypothesis. Only
`|e^w| = 2` is assumed; the phase `e^w = 2e^{iπ/10}` is derived (`WKBLead.wronskian_eq`), and
`WKBLead.ofExact` builds the structure from the exact constant.

v3-note: taken as a hypothesis; v3 proves it (Theorem `thm:det-lg`(i), on `|arg a| < 2π/5`), and
its proof of Prop. `prop:det-log2` uses only this leading-order form (Lemma `lem:det-mellin` with
`N = 1`). `WKBLead.ofLG` (`K3Atoms.DetLG`) derives it.

v3: beyond (cf. thm:det-lg, l. 6978; prop:det-log2, l. 5791) -/
structure WKBLead (D : ℂ → ℂ) where
  /-- A logarithm of the constant `D(a) e^{−F(a)}` (the Wronskian of the normalised pair). -/
  w : ℂ
  /-- `|e^w| = 2`. -/
  wronskian_norm : ‖exp w‖ = 2
  /-- A continuous choice of `F = F₀ + F₂` on the positive axis. -/
  F : ℝ → ℂ
  F_cont : ContinuousOn F (Set.Ioi 0)
  /-- `D = e^{F + w}` on the positive axis. -/
  wronskian_split : ∀ a : ℝ, 0 < a → D a = exp (F a + w)
  /-- The leading coefficient of the quantum period `Z(γ₋, 1) = Z₀ a^{5/4} + …`. -/
  Z₀ : ℂ
  /-- The exponent of the remainder (`5/4` in the paper's setting). -/
  η : ℝ
  η_pos : 0 < η
  /-- The leading-order remainder: `F(a) − Z₀ a^{5/4} = O(a^{−η})`. -/
  isBigO_F : (fun a : ℝ ↦ F a - Z₀ * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) =O[atTop] fun a ↦ a ^ (-η)

/-- The first term of an all-orders expansion in the powers `a^{5/4 − 5k/2}` gives the
leading-order remainder `F − Z₀ a^{5/4} = O(a^{−5/4})`. -/
theorem isBigO_lead_of_expansion {F : ℝ → ℂ} {Z : ℕ → ℂ}
    (h : ∀ N : ℕ, (fun a : ℝ ↦ F a - ∑ k ∈ Finset.range N,
      Z k * ((a ^ (5 / 4 - 5 * k / 2 : ℝ) : ℝ) : ℂ)) =O[atTop]
        fun a ↦ a ^ (5 / 4 - 5 * N / 2 : ℝ)) :
    (fun a : ℝ ↦ F a - Z 0 * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) =O[atTop]
      fun a : ℝ ↦ a ^ (-(5 / 4 : ℝ)) := by
  have h1 := h 1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_div, sub_zero,
    Nat.cast_one, mul_one] at h1
  rwa [show (5 / 4 - 5 / 2 : ℝ) = -(5 / 4) by norm_num] at h1

/-- `‖2e^{iπ/10}‖ = 2`. -/
theorem norm_two_mul_e10 : ‖2 * e10‖ = 2 := by
  rw [norm_mul, e10, Complex.norm_exp]
  simp

/-- **`WKBLead` from the exact constant** `e^w = 2e^{iπ/10}` (the form of the leading-order
statement `log D = Z₀(γ₋) + log 2 + iπ/10 + O(a^{−5/4})`). -/
def WKBLead.ofExact {D : ℂ → ℂ} (w : ℂ) (hw : exp w = 2 * e10) (F : ℝ → ℂ)
    (hF : ContinuousOn F (Set.Ioi 0)) (hsplit : ∀ a : ℝ, 0 < a → D a = exp (F a + w))
    (Z₀ : ℂ) {η : ℝ} (hη : 0 < η)
    (hO : (fun a : ℝ ↦ F a - Z₀ * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) =O[atTop] fun a ↦ a ^ (-η)) :
    WKBLead D :=
  ⟨w, by rw [hw, norm_two_mul_e10], F, hF, hsplit, Z₀, η, hη, hO⟩

/-- **Non-vacuity of `WKBLead`**: a constant `D = e^w` with `|e^w| = 2` (`F = 0`, `Z₀ = 0`). -/
def WKBLead.ofConst (w : ℂ) (hw : ‖exp w‖ = 2) : WKBLead fun _ ↦ exp w :=
  ⟨w, hw, fun _ ↦ 0, continuousOn_const, fun a _ ↦ by simp, 0, 1, one_pos,
    by simpa using isBigO_zero _ _⟩

namespace WKBLead

/-- The leading order: `F − Z₀ a^{5/4} → 0`. -/
theorem tendsto_F {D : ℂ → ℂ} (W : WKBLead D) :
    Tendsto (fun a : ℝ ↦ W.F a - W.Z₀ * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) :=
  W.isBigO_F.trans_tendsto (tendsto_rpow_neg_atTop W.η_pos)

section Core

/-! ### Without the reflection: `WKBLead` over `DetAsympCore` -/

variable {Y : DetAsympCore} (W : WKBLead Y.D)
include W

/-- **The coefficients of the canonical expansion under `(H_WKB)` at leading order**, over
`DetAsympCore` (no reflection of `ζ_D`): no `log a` and no `a log a` term, `κ₁ + c1Δ = 0`, and
`κ₀ + c0Δ = w − c` with `e^c = 1`.

v3: lem:det-mellin, l. 7271 -/
theorem coeffs_core : Y.cLogΔ = 0 ∧ Y.dΔ = 0 ∧ Y.κ₁ + Y.c1Δ = 0 ∧
    ∃ c : ℂ, exp c = 1 ∧ Y.κ₀ + Y.c0Δ = W.w - c := by
  set h : ℝ → ℂ := fun a ↦ W.F a + W.w - (Y.κ₀ + Y.κ₁ * a + Y.LΔ a) with hh
  have hcont : ContinuousOn h (Set.Ioi 0) :=
    ((W.F_cont.add continuousOn_const).sub ((continuousOn_const.add
      (continuousOn_const.mul (continuous_ofReal.continuousOn))).add Y.LΔ_cont))
  have hexp : ∀ a : ℝ, 0 < a → exp (h a) = 1 := by
    intro a ha
    have h1 := W.wronskian_split a ha
    rw [Y.hadamard, ← Y.exp_LΔ a ha, ← Complex.exp_add] at h1
    simp only [hh, Complex.exp_sub, ← h1, div_self (Complex.exp_ne_zero _)]
  set c := h 1
  have hconst : ∀ a : ℝ, 0 < a → h a = c := fun a ha ↦ eq_of_exp_eq_one hcont hexp ha one_pos
  have key : Tendsto (canonTerms (W.Z₀ - Y.bΔ) (-Y.dΔ) (-(Y.κ₁ + Y.c1Δ)) (-Y.cLogΔ)
      (W.w - Y.κ₀ - c - Y.c0Δ)) atTop (𝓝 0) := by
    have := Y.voros_expansion.sub W.tendsto_F
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    have hca := hconst a ha
    simp only [hh] at hca
    simp only [canonTerms]
    linear_combination -hca
  obtain ⟨-, hd, h1, hl, h0⟩ := canonTerms_unique key
  refine ⟨neg_eq_zero.mp hl, neg_eq_zero.mp hd, neg_eq_zero.mp h1, c, hexp 1 one_pos, ?_⟩
  linear_combination -h0

/-- The determinant data of `DetDataCore` obtained from `DetAsympCore` under `(H_WKB)` at leading
order (as `WKBLead.toDetData`, without the reflection fields). -/
def toDetDataCore : DetDataCore where
  D := Y.D
  Δζ := Y.Δζ
  ζ := Y.ζ
  ζ'₀ := Y.ζ'₀
  κ₀ := Y.κ₀
  κ₁ := Y.κ₁
  cLogD := Y.cLogΔ
  c0D := Y.κ₀ + Y.c0Δ
  c1D := Y.κ₁ + Y.c1Δ
  cLogΔ := Y.cLogΔ
  c0Δ := Y.c0Δ
  c1Δ := Y.c1Δ
  sibuya := Y.sibuya
  hadamard := Y.hadamard
  zetanorm_zero := Y.zetanorm_zero
  expansion_kappa := ⟨rfl, rfl, rfl⟩
  voros_log := Y.voros_log
  voros_canonical h := Y.voros_canonical h W.coeffs_core.2.1

/-- **`(H_WKB)` at leading order implies `HypBase`**, over `DetAsympCore` (no reflection).

v3: l. 5804–5809; lem:det-mellin, l. 7271 -/
theorem toHypBase : HypBase W.toDetDataCore.toDetDataBase where
  no_log := W.coeffs_core.1
  no_linear := W.coeffs_core.2.2.1
  const_re := by
    obtain ⟨c, hc, h⟩ := W.coeffs_core.2.2.2
    change (Y.κ₀ + Y.c0Δ).re = Real.log 2
    have hw : W.w.re = Real.log 2 := by
      have := W.wronskian_norm
      rw [Complex.norm_exp] at this
      rw [← this, Real.log_exp]
    have hcr : c.re = 0 := by
      have := congrArg (‖·‖) hc
      simp only [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at this
      exact this
    rw [h, sub_re, hw, hcr, sub_zero]

/-- **Cor. `cor:det-golden`, part (i), from `(H_WKB)` at leading order, without the
reflection**: for `Y : DetAsympCore` (Sibuya's `D(0)`, Hadamard factorisation,
`Δ_ζ(0) = e^{−ζ_D′(0)}`, the Voros fields; no reflection of `ζ_D`) and `W : WKBLead Y.D`:
`Re ζ_D′(0) = −log φ`, `e^{κ₀ − ζ_D′(0)} = 2φ e^{iπ/10}`, and
`κ₀ − ζ_D′(0) = log 2 + log φ + iπ/10 + 2πik` for some `k ∈ ℤ` (`det_golden_re`).

v3-note: v3 splits Cor. `cor:det-golden` into (i) this unconditional part and
(ii) the part needing the zero sectors (`WKBLead.det_golden_wkb`).

v3: cor:det-golden, l. 5824 -/
theorem det_golden_re_wkb : Y.ζ'₀.re = -Real.log φ ∧ exp (Y.κ₀ - Y.ζ'₀) = 2 * φ * e10 ∧
    ∃ k : ℤ, Y.κ₀ - Y.ζ'₀ =
      Real.log 2 + Real.log φ + Real.pi * I / 10 + k * (2 * Real.pi * I) :=
  det_golden_re W.toHypBase

end Core

variable {X : DetAsymp} (H : WKBLead X.D)
include H

/-- **The coefficients of the canonical expansion under `(H_WKB)` at leading order**: no `log a`
and no `a log a` term, `κ₁ + c1Δ = 0`, and `κ₀ + c0Δ = w − c` with `e^c = 1` (`coeffs_core`).

v3: lem:det-mellin, l. 7271 -/
theorem coeffs : X.cLogΔ = 0 ∧ X.dΔ = 0 ∧ X.κ₁ + X.c1Δ = 0 ∧
    ∃ c : ℂ, exp c = 1 ∧ X.κ₀ + X.c0Δ = H.w - c :=
  coeffs_core (Y := X.toDetAsympCore) H

theorem dΔ_eq_zero : X.dΔ = 0 := H.coeffs.2.1

/-- The determinant data of `DetData` obtained from `DetAsymp` under `(H_WKB)` at leading order:
the coefficients of `log D = κ₀ + κ₁ a + log Δ_ζ` are `cLogΔ`, `κ₀ + c0Δ`, `κ₁ + c1Δ`; the
regularity of `ζ_D` at `1` needed by `DetData.voros_canonical` is `dΔ = 0`. -/
def toDetData : DetData where
  D := X.D
  Δζ := X.Δζ
  ζ := X.ζ
  ζ'₀ := X.ζ'₀
  κ₀ := X.κ₀
  κ₁ := X.κ₁
  cLogD := X.cLogΔ
  c0D := X.κ₀ + X.c0Δ
  c1D := X.κ₁ + X.c1Δ
  cLogΔ := X.cLogΔ
  c0Δ := X.c0Δ
  c1Δ := X.c1Δ
  sibuya := X.sibuya
  hadamard := X.hadamard
  zeta_hasDerivAt := X.zeta_hasDerivAt
  zetanorm_zero := X.zetanorm_zero
  zeta_refl := X.zeta_refl
  zeta_refl_one := X.zeta_refl_one
  expansion_kappa := ⟨rfl, rfl, rfl⟩
  voros_log := X.voros_log
  voros_canonical h := X.voros_canonical h H.dΔ_eq_zero

/-- **`(H_WKB)` at leading order implies its three consequences** `Hyp`: no `log a` term, no
`a¹` term, and constant term of real part `log 2`.

v3: l. 5804–5809; lem:det-mellin, l. 7271 -/
theorem toHyp : Hyp H.toDetData where
  no_log := H.coeffs.1
  no_linear := H.coeffs.2.2.1
  const_re := by
    obtain ⟨c, hc, h⟩ := H.coeffs.2.2.2
    change (X.κ₀ + X.c0Δ).re = Real.log 2
    have hw : H.w.re = Real.log 2 := by
      have := H.wronskian_norm
      rw [Complex.norm_exp] at this
      rw [← this, Real.log_exp]
    have hcr : c.re = 0 := by
      have := congrArg (‖·‖) hc
      simp only [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at this
      exact this
    rw [h, sub_re, hw, hcr, sub_zero]

/-- **eq. `eq:det-zeta0` from `(H_WKB)` at leading order**.

v3: eq:det-zeta0, l. 4994 -/
theorem det_zeta0_wkb : X.ζ 0 = 0 := det_zeta0 H.toHyp

/-- **Prop. `prop:det-log2` from `(H_WKB)` at leading order**: `κ₁ = 0`, `Re κ₀ = log 2`,
`|D(a)| = 2|Δ_ζ(a)|`.

v3: prop:det-log2, l. 5791 -/
theorem det_log2_wkb : X.κ₁ = 0 ∧ X.κ₀.re = Real.log 2 ∧ ∀ a, ‖X.D a‖ = 2 * ‖X.Δζ a‖ :=
  det_log2 H.toHyp

/-- **eq. `eq:det-zeta-real` from `(H_WKB)` at leading order**.

v3: eq:det-zeta-real, l. 5708 -/
theorem zeta_deriv_real_wkb : X.ζ'₀.im = 0 ∧ ∃ r : ℝ, X.ζ 1 = r * e10 ^ 2 :=
  zeta_deriv_real H.toHyp

/-- **Cor. `cor:det-golden` from `(H_WKB)` at leading order**.

v3-note: v3 splits Cor. `cor:det-golden`; this is part (ii), which uses the
reflection of `ζ_D` (the zero sectors) through `Im ζ_D′(0) = 0`; part (i) is
`WKBLead.det_golden_re_wkb`.

v3: cor:det-golden, l. 5824 -/
theorem det_golden_wkb : X.ζ'₀ = -(Real.log φ : ℂ) ∧ exp X.κ₀ = 2 * e10 ∧
    ∃ k : ℤ, X.κ₀ = Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) :=
  det_golden H.toHyp

/-- **eq. `eq:det-anomaly`: the anomaly vanishes under `(H_WKB)` at leading order**.

v3: eq:det-anomaly, l. 5047 -/
theorem det_anomaly_vanishes_wkb {ħ : ℝ} (hħ : 0 < ħ) : HasDerivAt (zetaScaled ħ X.ζ) X.ζ'₀ 0 :=
  det_anomaly_vanishes H.toHyp hħ

end WKBLead

/-- **`(H_WKB)`**, in the form the proof of Prop. `prop:det-log2` uses (see the section docstring).
This follows the proof in the first upload of v3: `wronskian_norm` (`|W[ψ₋, ψ₊]| = 2`) and
`wronskian_split` are [Nik]-level inputs of its step (i), and `expansion` builds in its step-(ii)
identification of `F₀ + F₂` with the quantum period. In v3 as replaced the content is Theorem
`thm:det-lg`(ii), proved by Liouville–Green expansions with Sibuya's normalisation at both
ends. Only the first term of `expansion` is used by the results below
(`HypWKB.toWKBLead`: the leading-order form `WKBLead X.D` suffices), except by
`HypWKB.logD_expansion` (`K3Atoms.HWKBConsequences`), which is an all-orders statement.

v3-note: a hypothesis structure, with `|W[ψ₋, ψ₊]| = 2` built in; v3 proves its content
(Theorem `thm:det-lg`(ii), with `W = 2e^{iπ/10}`), not formalized here.

v3: beyond (cf. thm:det-lg, l. 6978; l. 7246–7248) -/
structure HypWKB (X : DetAsymp) where
  /-- A logarithm of `W[ψ₋, ψ₊]`. -/
  w : ℂ
  /-- (i) `|W[ψ₋, ψ₊]| = 2`. -/
  wronskian_norm : ‖exp w‖ = 2
  /-- `F₀ + F₂` (`y₀ = e^{F₀}ψ₋`, `y₂ = e^{F₂}ψ₊`), a continuous choice on the positive axis. -/
  F : ℝ → ℂ
  F_cont : ContinuousOn F (Set.Ioi 0)
  /-- (i) `D = W[y₀, y₂] = e^{F₀ + F₂} W[ψ₋, ψ₊]` on the positive axis. -/
  wronskian_split : ∀ a : ℝ, 0 < a → X.D a = exp (F a + w)
  /-- The coefficients of the quantum period `Z(γ₋, 1) = ∑ Z_k a^{5/4 − 5k/2}`. -/
  Z : ℕ → ℂ
  /-- (ii)–(iii) The all-orders WKB expansion of `F₀ + F₂` along the positive axis. -/
  expansion : ∀ N : ℕ, (fun a : ℝ ↦ F a - ∑ k ∈ Finset.range N,
      Z k * ((a ^ (5 / 4 - 5 * k / 2 : ℝ) : ℝ) : ℂ)) =O[atTop] fun a ↦ a ^ (5 / 4 - 5 * N / 2 : ℝ)

namespace HypWKB

variable {X : DetAsymp} (H : HypWKB X)
include H

/-- **The all-orders `(H_WKB)` implies its leading-order form** (`Z₀ = Z_0`, `η = 5/4`). -/
noncomputable def toWKBLead : WKBLead X.D :=
  ⟨H.w, H.wronskian_norm, H.F, H.F_cont, H.wronskian_split, H.Z 0, 5 / 4, by norm_num,
    isBigO_lead_of_expansion H.expansion⟩

/-- The leading order of the expansion: `F₀ + F₂ − Z₀ a^{5/4} → 0`. -/
theorem tendsto_F :
    Tendsto (fun a : ℝ ↦ H.F a - H.Z 0 * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) :=
  H.toWKBLead.tendsto_F

/-- **The coefficients of the canonical expansion under `(H_WKB)`** (`WKBLead.coeffs`): no
`log a` and no `a log a` term, `κ₁ + c1Δ = 0`, and `κ₀ + c0Δ = w − c` with `e^c = 1`.

v3: lem:det-mellin, l. 7271 -/
theorem coeffs : X.cLogΔ = 0 ∧ X.dΔ = 0 ∧ X.κ₁ + X.c1Δ = 0 ∧
    ∃ c : ℂ, exp c = 1 ∧ X.κ₀ + X.c0Δ = H.w - c :=
  H.toWKBLead.coeffs

theorem dΔ_eq_zero : X.dΔ = 0 := H.coeffs.2.1

/-- The determinant data of `DetData` obtained from `DetAsymp` under `(H_WKB)`
(`WKBLead.toDetData`). -/
noncomputable def toDetData : DetData := H.toWKBLead.toDetData

/-- **`(H_WKB)` implies its three consequences** `Hyp`: no `log a` term, no `a¹` term, and
constant term of real part `log 2` (`WKBLead.toHyp`).

v3: l. 5804–5809; lem:det-mellin, l. 7271 -/
theorem toHyp : Hyp H.toDetData := H.toWKBLead.toHyp

/-- **eq. `eq:det-zeta0` from `(H_WKB)`**.

v3: eq:det-zeta0, l. 4994 -/
theorem det_zeta0_wkb : X.ζ 0 = 0 := H.toWKBLead.det_zeta0_wkb

/-- **Prop. `prop:det-log2` from `(H_WKB)`**: `κ₁ = 0`, `Re κ₀ = log 2`, `|D(a)| = 2|Δ_ζ(a)|`.

v3: prop:det-log2, l. 5791 -/
theorem det_log2_wkb : X.κ₁ = 0 ∧ X.κ₀.re = Real.log 2 ∧ ∀ a, ‖X.D a‖ = 2 * ‖X.Δζ a‖ :=
  H.toWKBLead.det_log2_wkb

/-- **eq. `eq:det-zeta-real` from `(H_WKB)`**.

v3: eq:det-zeta-real, l. 5708 -/
theorem zeta_deriv_real_wkb : X.ζ'₀.im = 0 ∧ ∃ r : ℝ, X.ζ 1 = r * e10 ^ 2 :=
  H.toWKBLead.zeta_deriv_real_wkb

/-- **Cor. `cor:det-golden`, part (i), from `(H_WKB)`**: `Re ζ_D′(0) = −log φ`,
`e^{κ₀ − ζ_D′(0)} = 2φ e^{iπ/10}`, `κ₀ − ζ_D′(0) ≡ log 2 + log φ + iπ/10 (mod 2πi)`. The proof
does not use the reflection fields of `X` (`WKBLead.det_golden_re_wkb` over `DetAsympCore`).

v3-note: v3 splits Cor. `cor:det-golden` into (i) this unconditional part and
(ii) the part needing the zero sectors (`HypWKB.det_golden_wkb`).

v3: cor:det-golden, l. 5824 -/
theorem det_golden_re_wkb : X.ζ'₀.re = -Real.log φ ∧ exp (X.κ₀ - X.ζ'₀) = 2 * φ * e10 ∧
    ∃ k : ℤ, X.κ₀ - X.ζ'₀ =
      Real.log 2 + Real.log φ + Real.pi * I / 10 + k * (2 * Real.pi * I) :=
  H.toWKBLead.det_golden_re_wkb

/-- **Cor. `cor:det-golden` from `(H_WKB)`**.

v3-note: v3 splits Cor. `cor:det-golden`; this is part (ii) (uses the
reflection, i.e. the zero sectors); part (i) is `HypWKB.det_golden_re_wkb`.

v3: cor:det-golden, l. 5824 -/
theorem det_golden_wkb : X.ζ'₀ = -(Real.log φ : ℂ) ∧ exp X.κ₀ = 2 * e10 ∧
    ∃ k : ℤ, X.κ₀ = Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) :=
  H.toWKBLead.det_golden_wkb

/-- **eq. `eq:det-anomaly`: the anomaly vanishes under `(H_WKB)`**.

v3: eq:det-anomaly, l. 5047 -/
theorem det_anomaly_vanishes_wkb {ħ : ℝ} (hħ : 0 < ħ) : HasDerivAt (zetaScaled ħ X.ζ) X.ζ'₀ 0 :=
  H.toWKBLead.det_anomaly_vanishes_wkb hħ

end HypWKB

/-! ### Joint satisfiability of `DetAsymp` and `HypWKB`

`Δ_ζ(a) = 1 + (φ − 1)e^{−a}` (so `Δ_ζ(0) = φ` and `log Δ_ζ → 0` along the positive axis, with all
canonical coefficients `0`), `D = 2e^{iπ/10} Δ_ζ`, `ζ = toyZeta`, `W = 2e^{iπ/10}`,
`F₀ + F₂ = log Δ_ζ = O(e^{−a})` and quantum period `0`. Not a model of the actual determinant. -/

/-- The toy `Δ_ζ`. -/
noncomputable def toyΔ (a : ℂ) : ℂ := 1 + ((φ : ℝ) - 1 : ℂ) * exp (-a)

/-- `1 + (φ − 1)e^{−a} > 0`. -/
theorem toyΔ_arg_pos (a : ℝ) : 0 < 1 + (φ - 1) * Real.exp (-a) := by
  have := Real.one_lt_goldenRatio
  positivity

/-- The toy continuous logarithm of `Δ_ζ` on the positive axis. -/
noncomputable def toyLΔ (a : ℝ) : ℂ := (Real.log (1 + (φ - 1) * Real.exp (-a)) : ℝ)

theorem exp_toyκ₀ : exp ((Real.log 2 : ℂ) + Real.pi * I / 10) = 2 * e10 := by
  rw [Complex.exp_add, ← ofReal_exp, Real.exp_log (by norm_num), e10]; push_cast; ring_nf

theorem exp_toyLΔ (a : ℝ) : exp (toyLΔ a) = toyΔ a := by
  rw [toyLΔ, ← ofReal_exp, Real.exp_log (toyΔ_arg_pos a), toyΔ]; push_cast; ring_nf

theorem toyLΔ_continuous : Continuous toyLΔ :=
  continuous_ofReal.comp (Continuous.log (by fun_prop) fun a ↦ (toyΔ_arg_pos a).ne')

theorem toyLΔ_tendsto : Tendsto toyLΔ atTop (𝓝 0) := by
  have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (φ - 1)).const_add 1).log
    (by norm_num)
  simp only [mul_zero, add_zero, Real.log_one] at h
  have h' := (continuous_ofReal.tendsto 0).comp h
  rw [ofReal_zero] at h'
  exact h'

theorem toyLΔ_isBigO (r : ℝ) : toyLΔ =O[atTop] fun a : ℝ ↦ a ^ r := by
  refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop one_pos r).isBigO
  refine IsBigO.of_bound (φ - 1) (Eventually.of_forall fun a ↦ ?_)
  have hx := toyΔ_arg_pos a
  have h0 : 0 ≤ Real.log (1 + (φ - 1) * Real.exp (-a)) := by
    apply Real.log_nonneg
    have := Real.one_lt_goldenRatio
    have := Real.exp_pos (-a)
    nlinarith
  have h1 := Real.log_le_sub_one_of_pos hx
  rw [toyLΔ, Complex.norm_real, Real.norm_of_nonneg h0, neg_one_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  linarith

/-- The toy determinant data. -/
noncomputable def toyDetAsymp : DetAsymp where
  D a := 2 * e10 * toyΔ a
  Δζ := toyΔ
  ζ := toyZeta
  ζ'₀ := -(Real.log φ : ℂ)
  κ₀ := Real.log 2 + Real.pi * I / 10
  κ₁ := 0
  sibuya := by
    have h0 : toyΔ 0 = φ := by simp [toyΔ]
    rw [h0]; exact toyDetData.sibuya
  hadamard a := by rw [zero_mul, add_zero, exp_toyκ₀]
  zeta_hasDerivAt := toyZeta_hasDerivAt
  zetanorm_zero := by
    rw [neg_neg, ← ofReal_exp, Real.exp_log Real.goldenRatio_pos]; simp [toyΔ]
  zeta_refl := Eventually.of_forall toyZeta_refl
  zeta_refl_one := by simpa only [map_one] using toyZeta_refl 1
  LΔ := toyLΔ
  LΔ_cont := toyLΔ_continuous.continuousOn
  exp_LΔ a _ := exp_toyLΔ a
  bΔ := 0
  dΔ := 0
  c1Δ := 0
  cLogΔ := 0
  c0Δ := 0
  voros_expansion := by
    have : (fun a ↦ toyLΔ a - canonTerms 0 0 0 0 0 a) = toyLΔ := by
      funext a; simp [canonTerms]
    rw [this]; exact toyLΔ_tendsto
  voros_log := by simp [toyZeta]
  voros_canonical _ _ := ⟨rfl, rfl⟩

/-- `(H_WKB)` holds for the toy data: `DetAsymp` and `HypWKB` are jointly satisfiable. -/
noncomputable def toyHypWKB : HypWKB toyDetAsymp where
  w := Real.log 2 + Real.pi * I / 10
  wronskian_norm := by
    have : ((Real.log 2 : ℂ) + Real.pi * I / 10).re = Real.log 2 := by
      rw [add_re, ofReal_re]; simp
    rw [Complex.norm_exp, this, Real.exp_log (by norm_num)]
  F := toyLΔ
  F_cont := toyLΔ_continuous.continuousOn
  wronskian_split a _ := by
    change 2 * e10 * toyΔ a = _
    rw [Complex.exp_add, exp_toyLΔ, exp_toyκ₀]; ring
  Z := 0
  expansion N := by
    simpa using toyLΔ_isBigO (5 / 4 - 5 * N / 2)

end K3Atoms.HWKB
