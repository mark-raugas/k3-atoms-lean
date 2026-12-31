module

public import Mathlib
public import K3Atoms.Pentagon
public import QTVendor.Analysis.BorelSummation
public import QTVendor.KnotResurgence.Stokes

/-!
# Conjecture `conj:jumps`: the nonperturbative jumps of the determinant line (a statement)

Supports, in arXiv:2608.12191 (v3): Conjecture `conj:jumps` (Outlook)
(v3: conj:jumps, l. 6302), with eq. `eq:jump`, eq. `eq:pentagon` (§`subsec:wkb`, §`subsec:BM`), the
all-orders determinant–period dictionary eq. `eq:det-dict2` with Prop. `prop:det-allorders`
(§§`subsec:det-qp`–`subsec:det-flat`), the two-term formula eq. `eq:det-twoterm` and Remark
`rem:det-joyce`.

**This module states a conjecture. Nothing about the determinant `D(a,b;ħ)` is proved here.**
`ConjJumps` is a `Prop` over explicit data, not a theorem. The proved lemmas are sanity checks:
the statement is neither vacuous nor automatically true, on the positive-slice data it is
exactly the jump of eq. `eq:det-twoterm`, and its exponentiated form is the `𝕌_γ` of
`K3Atoms.Pentagon` acting on the character `x_{−γ_vis}`.

Fix `ħ > 0`; let `D⁺`, `D⁻` be the lateral Borel sums, just anticlockwise and just clockwise of the
active ray `ℓ_γ = ℝ_{>0} Z(γ)`, of the dictionary `log D ∼ ħ^{−1} Z(γ_vis, ħ) + κ₀`, `γ_vis` the
visible cycle. Then
`log D⁺ − log D⁻ = Ω(γ) ⟨γ_vis, γ⟩ log(1 + e^{−𝒱_γ})`, `𝒱_γ = ħ^{−1} Z(γ, ħ)`.
On the slice at `arg a = π/5`: `γ = −γ₊`, `γ_vis = γ₋`, `⟨γ₋, −γ₊⟩ = ⟨γ₁, γ₂⟩ = 1`, which gives
eq. `eq:det-twoterm`.

## Main definitions

* The charge lattice `Γ = ℤ²` of the `A₂` structure, `γ₁ = (1,0)`, `γ₂ = (0,1)`, with the pairing
  `Pentagon.pair`, `⟨γ₁, γ₂⟩ = 1`; the BPS invariants `Ω` of the two chambers (`omegaTwo`,
  `omegaThree`), as in §`subsec:wkb`; `Ω(−γ) = Ω(γ)` (`omega_neg`).
* `DetJumpData`: at a fixed point `(a,b)` and fixed `ħ > 0`, the classical central charge
  `Z : Γ →+ ℂ`, the quantum-period coefficients `Z_{2k} : Γ →+ ℂ` (linear in `γ`), the constant
  `κ₀`, the visible cycle `γ_vis`, and `Ω`. Explicit parameters; nothing constructs them.
* The dictionary: the perturbative part of `log D` beyond `ħ^{−1}Z(γ_vis) + κ₀` is the formal series
  `∑_{k≥1} Z_{2k}(γ_vis) ħ^{2k−1}` (`detSeries`), and `log D^± := Z(γ_vis)/ħ + κ₀ + s_±` (`logD`).
* The resummed WKB period `𝒱_γ := Z(γ)/ħ + s(∑_{k≥1} Z_{2k}(γ) ħ^{2k−1})(ħ)` (`voros`), whose two
  lateral sums are required to agree (`⟨γ,γ⟩ = 0`: the period of `γ` does not jump on `ℓ_γ`).
* **`ConjJumps`**: for every **generically** active class `γ` (the only active class,
  `DetJumpData.GenericAt`) the lateral sums exist and
  `log D⁺ − log D⁻ = Ω(γ) ⟨γ_vis, γ⟩ log(1 + e^{−𝒱_γ})` (principal `log`).

## Main results

Sanity lemmas for the statement (proved):

* `HasBorelSumAlong.unique`, `HasUpperLateralBorelSum.unique`, `HasLowerLateralBorelSum.unique`:
  Borel sums are unique, so `ConjJumps` does not depend on a choice of sums (`conjAt_iff`).
  `HasBorelSumAlong.neg` and `vorosSeries_neg`: the sums of `−γ` are the negatives.
* `toyData_conj`: data with an active class satisfying `ConjJumps` trivially (all quantum
  corrections zero, `γ_vis = −γ`, so the pairing vanishes: not a model of `D`).
  `toyData'_not_conj`: the same data with `⟨γ_vis, γ⟩ = 1` violate it (`0 ≠ log(1 + e^{−1})`).
* `jumpToy_conj`: data satisfying `ConjJumps` with a **nonzero** jump (the Borel transform of the
  determinant series is `(A/2)(1/(1−w) − 1/(1+w))`; not a model of `D`).
* `slice_conjAt_iff`: on slice data (`γ = −γ₊`, `γ_vis = γ₋`, `⟨γ₋, −γ₊⟩ = 1`, `Ω(−γ₊) = 1`) the
  conjecture is equivalent to `log D⁺ − log D⁻ = log(1 + e^{ħ^{−1}Z(γ₊,ħ)})`, the jump of
  eq. `eq:det-twoterm`.
* `supersededRHS_eq_half`, `superseded_inconsistent`: the variant display
  `log D⁺ − log D⁻ = (Ω(γ)/2) ∑_{γ'∈V(D)} ⟨γ,γ'⟩ log(1 + e^{+𝒱_γ})` contradicts the conjectured
  one wherever the jump is nonzero: it gives half the jump of eq. `eq:det-twoterm` (and the uniform
  weight `Ω/2` breaks the pentagon).

## Implementation notes

### Dependency

The Borel sums are those of the vendored files `QTVendor.Analysis.BorelSummation` and
`QTVendor.KnotResurgence.Stokes` (github.com/formal-math-library/quantum-topology, Apache-2.0;
see `vendor/quantum-topology/VENDORED.md`). There a series `f(τ) = ∑ aₙ τⁿ` has Borel transform
`∑ aₙ ζⁿ/n!`, and its Borel sum at `τ` in the direction `θ` is `∫ e^{−ζ} g(ζτ) dζ` over the ray
`ζ ∈ e^{iθ}ℝ_{≥0}`, `g` the continued transform; with `w = ζτ` this is `τ^{−1} ∫ e^{−w/τ} g(w) dw`
over the ray `arg w = arg τ + θ`. A singularity of `g` at `w = ι` produces `e^{−ι/τ}`, and an
exponential series is `exp(V/(2πiτ)) φ(τ)`. `HasUpperLateralBorelSum f τ s`
(`HasLowerLateralBorelSum`) says the sum is `s` for all small directions `θ > 0` (`θ < 0`).

### The variable `τ = ħ`, the active ray, and `D^±`

The paper's series are power series in `ħ` (`Z(γ,ħ) = ∑ ħ^{2k} Z_{2k}(γ)`), and the jump term is
`e^{−𝒱_γ} = e^{−Z(γ)/ħ}(1 + O(ħ))`. With the vendored kernel `e^{−w/τ}` the identification is
`τ = ħ`, and `e^{−Z(γ)/ħ}` comes from the Borel singular point `ι = Z(γ)`. In the vendored
exponential-family language the leading factor `e^{Z(γ_vis)/ħ}` of `D` is `exp(V/(2πiτ))` with
`V = 2πi Z(γ_vis)` (`DetJumpData.family`); the term `D·e^{−Z(γ)/ħ}` is the member `γ_vis − γ`,
whose singular point is `Z(γ)` (`singularPoint_eq`). The conjecture fixes `ħ > 0`, so the sums
are taken at the real point `τ = ħ`, and `ħ ∈ ℓ_γ = ℝ_{>0}Z(γ)` says exactly that this singular
point lies on the ray of direction `0`: `Z(γ) ∈ ℝ_{>0}` (`DetJumpData.Active`, `onRay_of_active`).
This is the paper's orientation, with no sign change.

**`D⁺` = upper, `D⁻` = lower lateral sum.** The upper sum integrates along `arg w = arg ħ + θ`,
`θ > 0` small, i.e. just anticlockwise of the ray `arg w = arg Z(γ)` that carries the singular
point; the lower sum just clockwise. Equivalently `D⁺` is the continuation of the sum from the
side where `ħ` lies anticlockwise of `ℓ_γ` (`arg ħ > arg Z(γ)`), the standard `S₊`. On the slice,
the side `arg a < π/5`, with Stokes constant `0` in eq. `eq:det-twoterm`, is the side where `ħ` is
anticlockwise of `ℓ_{−γ₊}`.

### Genericity and the branch of `log`

All active classes of one data point share the ray `ℝ_{>0}`. Imposing the single-class identity at
each of two active classes forces their right sides to be equal (`activeClasses_rhs_eq_of_forall`),
which is not expected for the true data on a wall, where one expects the sum of the right sides
over the active classes. So `ConjJumps` asks for the identity only at a generic point of the ray;
it says nothing on walls (the sum form is not formalized). The identity is meant where
`|e^{−𝒱_γ}| < 1` ("exponentially small on `ℓ_γ`"); elsewhere the principal `log` may differ from
the intended branch by `2πi`. `ConjJumpsExpAt` / `ConjJumpsAt.exp` is the branch-free
exponentiated form.

### Choices where the paper is informal

1. `τ = ħ`, and `D^±` = upper/lower lateral sums at `τ = ħ` (above).
2. The jump is stated for `log D`, with the Borel sum applied to the series of `log D`, not of `D`;
   the two agree if Borel summation commutes with `exp`, which the vendored files do not provide.
   `κ₀` and `Z(γ_vis)/ħ` are kept outside the Borel sum (they do not affect the jump).
3. Lateral sums are the sector form `HasUpperLateralBorelSum`/`HasLowerLateralBorelSum` (the `A₂`
   spectrum has finitely many active rays); `hasLateralLimit_of_upper`/`_lower` give the limit
   form `HasLateralLimit` of `Stokes.lean`.
4. "The visible cycle at the ray" is a single class `γ_vis` of the data.

### The "equivalently" clauses

* (i) (linearisation in `ħ` = the Joyce-function identity of `rem:det-joyce`): **not formalized**
  as a clause. The algebra of the remark is proved: `joyce_coeffs`, `joyce_pairing_inverse`.
  The remark's ordering `Z₂(γ_i) = ∑_j ⟨γ_i,γ_j⟩ ∂J/∂θ_j` (transported cycle in the first slot)
  is that of `⟨γ_vis, γ⟩`.
* (ii) (leading instanton ↔ resonance widths): **not formalized**.
* (iii) (composition of the jumps = the pentagon): formalized as a consequence. The exponentiated
  identity says that `D` jumps like the twisted-torus character `x_{−γ_vis}` under `𝕌_γ`
  (`conj_exp`, `xv_U`, `conj_jump_eq_U`), and the composed jump factors over the two chambers
  agree by `Pentagon.pentagon` (`pentagon_factors`). Weight `Ω(γ)` (exponent `1`) is essential:
  the pentagon fails if every `𝕌_γ` is replaced by `𝕌_γ^{1/2}`, for every sign choice
  (checked by computer algebra to order 5; not part of this library).

## References

* arXiv:2608.12191 (v3), Conjecture `conj:jumps`; eqs. `eq:jump`, `eq:pentagon`, `eq:det-dict2`,
  `eq:det-twoterm`; Prop. `prop:det-allorders`; Remark `rem:det-joyce`; §§`subsec:wkb`,
  `subsec:BM`, `subsec:det-qp`–`subsec:det-flat`
* Vendored Borel summation: github.com/formal-math-library/quantum-topology
-/

@[expose] public section

namespace K3Atoms.DetJumps

open PowerSeries Filter Topology Complex
open K3Atoms.Pentagon (pair xv U)

/-! ### Uniqueness of the vendored Borel sums -/

section Uniqueness

/-- **Borel sums are unique.** Two continuations of the Borel transform along the ray agree
there by the identity theorem, so the two Laplace integrals agree for `R ≥ 0`. -/
theorem HasBorelSumAlong.unique {f : PowerSeries ℂ} {τ : ℂ} {θ : ℝ} {s s' : ℂ}
    (h : f.HasBorelSumAlong τ θ s) (h' : f.HasBorelSumAlong τ θ s') : s = s' := by
  obtain ⟨g, hg0, hgan, hglim⟩ := h
  obtain ⟨g', hg0', hgan', hglim'⟩ := h'
  set c : ℂ := (Circle.exp θ : ℂ)
  let ray : Set ℂ := (fun t : ℝ ↦ (t : ℂ) * c * τ) '' Set.Ici 0
  have hpre : IsPreconnected ray :=
    isPreconnected_Ici.image _ (by fun_prop)
  have han : AnalyticOnNhd ℂ (g - g') ray := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hgan t ht).sub (hgan' t ht)
  have h0 : (0 : ℂ) ∈ ray := ⟨0, by simp, by simp⟩
  have hz : (g - g') =ᶠ[𝓝 0] 0 := by
    have h := hg0.sub hg0'
    rw [sub_self] at h
    exact h.eventually_eq_zero
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre h0 hz
  have hfun : (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, c * Complex.exp (-(t * c)) * g (t * c * τ)) =ᶠ[atTop]
      (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, c * Complex.exp (-(t * c)) * g' (t * c * τ)) := by
    filter_upwards [eventually_ge_atTop 0] with R hR
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hR] at ht
    have := heq ⟨t, ht.1, rfl⟩
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    simp only [this]
  exact tendsto_nhds_unique (hglim.congr' hfun) hglim'

/-- Upper lateral Borel sums are unique. -/
theorem HasUpperLateralBorelSum.unique {f : PowerSeries ℂ} {τ s s' : ℂ}
    (h : f.HasUpperLateralBorelSum τ s) (h' : f.HasUpperLateralBorelSum τ s') : s = s' := by
  obtain ⟨θ, hθ, hθ'⟩ := (h.and h').exists
  exact HasBorelSumAlong.unique hθ hθ'

/-- Lower lateral Borel sums are unique. -/
theorem HasLowerLateralBorelSum.unique {f : PowerSeries ℂ} {τ s s' : ℂ}
    (h : f.HasLowerLateralBorelSum τ s) (h' : f.HasLowerLateralBorelSum τ s') : s = s' := by
  obtain ⟨θ, hθ, hθ'⟩ := (h.and h').exists
  exact HasBorelSumAlong.unique hθ hθ'

/-- The sector form of the upper lateral sum gives the limit form of `Stokes.lean`. -/
theorem hasLateralLimit_of_upper {f : PowerSeries ℂ} {τ s : ℂ} (h : f.HasUpperLateralBorelSum τ s) :
    f.HasLateralLimit τ (𝓝[>] 0) s := by
  refine ⟨(h.mono fun θ hθ ↦ ⟨s, hθ⟩).frequently, fun ε hε ↦ ?_⟩
  filter_upwards [h] with θ hθ s' hs'
  rw [HasBorelSumAlong.unique hs' hθ, sub_self, norm_zero]
  exact hε

/-- The sector form of the lower lateral sum gives the limit form of `Stokes.lean`. -/
theorem hasLateralLimit_of_lower {f : PowerSeries ℂ} {τ s : ℂ} (h : f.HasLowerLateralBorelSum τ s) :
    f.HasLateralLimit τ (𝓝[<] 0) s := by
  refine ⟨(h.mono fun θ hθ ↦ ⟨s, hθ⟩).frequently, fun ε hε ↦ ?_⟩
  filter_upwards [h] with θ hθ s' hs'
  rw [HasBorelSumAlong.unique hs' hθ, sub_self, norm_zero]
  exact hε

/-- The zero series has Borel sum `0` in every direction. -/
theorem hasBorelSumAlong_zero (τ : ℂ) (θ : ℝ) : (0 : PowerSeries ℂ).HasBorelSumAlong τ θ 0 := by
  have hB : borelSeries (0 : PowerSeries ℂ) = 0 := by
    unfold borelSeries borelTransform
    rw [FormalMultilinearSeries.ofScalars_series_eq_zero]
    funext n
    simp
  refine ⟨fun _ ↦ 0, ?_, fun _ _ ↦ analyticAt_const, ?_⟩
  · rw [hB, ← constFormalMultilinearSeries_zero]
    exact hasFPowerSeriesAt_const
  · simp

theorem hasUpperLateralBorelSum_zero (τ : ℂ) : (0 : PowerSeries ℂ).HasUpperLateralBorelSum τ 0 :=
  Eventually.of_forall fun θ ↦ hasBorelSumAlong_zero τ θ

theorem hasLowerLateralBorelSum_zero (τ : ℂ) : (0 : PowerSeries ℂ).HasLowerLateralBorelSum τ 0 :=
  Eventually.of_forall fun θ ↦ hasBorelSumAlong_zero τ θ

/-- The Borel transform of `−f` is minus that of `f`. -/
theorem borelSeries_neg (f : PowerSeries ℂ) : borelSeries (-f) = -borelSeries f := by
  have h : (fun n ↦ coeff n (borelTransform (-f))) =
      (-1 : ℂ) • fun n ↦ coeff n (borelTransform f) := by
    funext n
    simp [borelTransform, neg_div]
  rw [borelSeries, borelSeries, h, FormalMultilinearSeries.ofScalars_smul]
  exact neg_one_smul ℂ (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n (borelTransform f))

/-- **Borel summation commutes with `−`.** -/
theorem HasBorelSumAlong.neg {f : PowerSeries ℂ} {τ : ℂ} {θ : ℝ} {s : ℂ}
    (h : f.HasBorelSumAlong τ θ s) : (-f).HasBorelSumAlong τ θ (-s) := by
  obtain ⟨g, hg0, hgan, hglim⟩ := h
  refine ⟨-g, by rw [borelSeries_neg]; exact hg0.neg, fun t ht ↦ (hgan t ht).neg, ?_⟩
  refine hglim.neg.congr fun R ↦ ?_
  rw [← intervalIntegral.integral_neg]
  congr 1
  funext t
  simp only [Pi.neg_apply, mul_neg]

/-- Upper lateral Borel summation commutes with `−`. -/
theorem HasUpperLateralBorelSum.neg {f : PowerSeries ℂ} {τ s : ℂ}
    (h : f.HasUpperLateralBorelSum τ s) : (-f).HasUpperLateralBorelSum τ (-s) :=
  h.mono fun _ hθ ↦ HasBorelSumAlong.neg hθ

/-- Lower lateral Borel summation commutes with `−`. -/
theorem HasLowerLateralBorelSum.neg {f : PowerSeries ℂ} {τ s : ℂ}
    (h : f.HasLowerLateralBorelSum τ s) : (-f).HasLowerLateralBorelSum τ (-s) :=
  h.mono fun _ hθ ↦ HasBorelSumAlong.neg hθ

end Uniqueness

/-! ### The `A₂` charge lattice and BPS spectrum -/

/-- The charge lattice `Γ = ℤγ₁ ⊕ ℤγ₂` of the `A₂` structure, `γ₁ = (1,0)`, `γ₂ = (0,1)`; the
pairing is `Pentagon.pair`, `⟨γ₁, γ₂⟩ = 1`.

v3: l. 4231–4232 -/
abbrev Γ := ℤ × ℤ

/-- `Ω` in the **two-state chamber** (§`subsec:wkb`): `Ω(±γ₁) = Ω(±γ₂) = 1`, else `0`.

v3: l. 4274–4276 -/
def omegaTwo (γ : Γ) : ℤ :=
  if γ = (1, 0) ∨ γ = (-1, 0) ∨ γ = (0, 1) ∨ γ = (0, -1) then 1 else 0

/-- `Ω` in the **three-state chamber**: additionally `Ω(±(γ₁ + γ₂)) = 1`.

v3: l. 4277–4278 -/
def omegaThree (γ : Γ) : ℤ :=
  if γ = (1, 0) ∨ γ = (-1, 0) ∨ γ = (0, 1) ∨ γ = (0, -1) ∨ γ = (1, 1) ∨ γ = (-1, -1) then 1 else 0

theorem omegaTwo_neg (γ : Γ) : omegaTwo (-γ) = omegaTwo γ := by
  obtain ⟨a, b⟩ := γ
  simp only [omegaTwo, Prod.neg_mk, Prod.mk.injEq]
  split_ifs <;> omega

theorem omegaThree_neg (γ : Γ) : omegaThree (-γ) = omegaThree γ := by
  obtain ⟨a, b⟩ := γ
  simp only [omegaThree, Prod.neg_mk, Prod.mk.injEq]
  split_ifs <;> omega

theorem pair_self (γ : Γ) : pair γ γ = 0 := by unfold pair; ring

theorem pair_neg_left (γ β : Γ) : pair (-γ) β = pair β γ := by
  unfold pair; simp only [Prod.fst_neg, Prod.snd_neg]; ring

theorem pair_neg_right (γ β : Γ) : pair γ (-β) = pair β γ := by
  unfold pair; simp only [Prod.fst_neg, Prod.snd_neg]; ring

/-- The formal series `∑_{k≥1} c_k τ^{2k−1}`: the tail `ħ^{−1}Z(γ,ħ) − ħ^{−1}Z₀(γ)` of a quantum
period with coefficients `c_k = Z_{2k}(γ)` (`c₀` is not used).

v3: eq:det-dict2, l. 4770 -/
def qpTail (c : ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ if n % 2 = 1 then c ((n + 1) / 2) else 0

theorem qpTail_zero : qpTail (fun _ ↦ 0) = 0 := by
  ext n; simp [qpTail]

theorem qpTail_neg (c : ℕ → ℂ) : qpTail (fun k ↦ -c k) = -qpTail c := by
  ext n; simp only [qpTail, coeff_mk, map_neg]; split_ifs <;> simp

/-! ### The data of the conjecture -/

/-- **The data of Conjecture `conj:jumps`** at a fixed point `(a,b)` of the unfolding space and
a fixed `ħ > 0`. Every field is a parameter standing for an object of the paper; the module does
not construct any of them.

v3: conj:jumps, l. 6302 -/
structure DetJumpData where
  /-- `ħ > 0`, fixed ("Fix `ħ > 0`"). -/
  ħ : ℝ
  ħ_pos : 0 < ħ
  /-- The classical central charge `Z(γ) = ∮_γ √Q₀ dx` at `(a,b)` (eq. `eq:periods`), additive
  on `Γ`. -/
  Z : Γ →+ ℂ
  /-- The quantum-period coefficients `Z_{2k}(γ)`, `k ≥ 1` (§`subsec:det-qp`,
  Prop. `prop:det-allorders`: `Z_{2k} = α_k A + β_k B`, linear in `γ`); index `0` unused. -/
  Zq : ℕ → Γ →+ ℂ
  /-- The constant `κ₀` of eq. `eq:det-dict2` (`log 2 + iπ/10` on the positive symmetric slice). -/
  κ₀ : ℂ
  /-- The visible cycle `γ_vis` at the ray (`γ₋` on the positive symmetric slice). -/
  γvis : Γ
  /-- The BPS invariants, `Ω(γ) = 1` on the active classes. -/
  Ω : Γ → ℤ
  /-- `Ω` is the `A₂` BPS spectrum in one of the two chambers (§`subsec:wkb`). The chamber is a
  free choice here: it is **not tied to `Z`** by the stability condition on `arg Z(γ₁)`,
  `arg Z(γ₂)`, so unphysical data are allowed. -/
  chamber : Ω = omegaTwo ∨ Ω = omegaThree

namespace DetJumpData

variable (X : DetJumpData)

/-- The BPS invariants of the data are even: `Ω(−γ) = Ω(γ)`. -/
theorem omega_neg (γ : Γ) : X.Ω (-γ) = X.Ω γ := by
  rcases X.chamber with h | h <;> rw [h]
  · exact omegaTwo_neg γ
  · exact omegaThree_neg γ

/-- The formal quantum-period tail of `γ`: `∑_{k≥1} Z_{2k}(γ) ħ^{2k−1}`, i.e. `𝒱_γ − Z(γ)/ħ`.

v3: prop:det-allorders, l. 4862 -/
def vorosSeries (γ : Γ) : PowerSeries ℂ := qpTail fun k ↦ X.Zq k γ

/-- The quantum-period tail is odd in the class: that of `−γ` is minus that of `γ`. -/
theorem vorosSeries_neg (γ : Γ) : X.vorosSeries (-γ) = -X.vorosSeries γ := by
  simp only [vorosSeries, map_neg]
  exact qpTail_neg _

/-- **The all-orders determinant–period dictionary** (eq. `eq:det-dict2`,
Cor. `cor:det-flat`): the formal series of `log D − ħ^{−1}Z(γ_vis) − κ₀` is the quantum-period
tail of the visible cycle.

v3: eq:det-dict2, l. 4770; cor:det-flat, l. 4887 -/
def detSeries : PowerSeries ℂ := X.vorosSeries X.γvis

/-- `log D` from a value `s` of the Borel sum of `detSeries`: `Z(γ_vis)/ħ + κ₀ + s`.

v3: eq:det-dict2, l. 4770 -/
noncomputable def logD (s : ℂ) : ℂ := X.Z X.γvis / X.ħ + X.κ₀ + s

/-- The resummed WKB period `𝒱_γ = ħ^{−1}Z(γ,ħ) = Z(γ)/ħ + v`, `v` the Borel sum of
`vorosSeries γ`; `e^{−𝒱_γ}` is the Voros symbol.

v3: l. 6321–6324 -/
noncomputable def voros (γ : Γ) (v : ℂ) : ℂ := X.Z γ / X.ħ + v

theorem voros_neg (γ : Γ) (v : ℂ) : X.voros (-γ) (-v) = -X.voros γ v := by
  unfold voros; rw [map_neg]; ring

/-- The exponential family of the vendored `Stokes.lean`: member `σ` has exponent
`V_σ = 2πi Z(σ)`, so `exp(V_σ/(2πiτ)) = e^{Z(σ)/ħ}` at `τ = ħ`, and series `vorosSeries σ`. -/
noncomputable def family : Resurgence.ExponentialFamily Γ where
  action σ := 2 * Real.pi * I * X.Z σ
  series := X.vorosSeries

/-- The singular point of the member `γ_vis` belonging to `γ_vis − γ` (the term
`D·e^{−Z(γ)/ħ}`) is `Z(γ)`. -/
theorem singularPoint_eq (γ : Γ) : X.family.singularPoint X.γvis (X.γvis - γ) 0 = X.Z γ := by
  have hπ : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  simp only [Resurgence.ExponentialFamily.singularPoint, family, map_sub, Int.cast_zero, mul_zero,
    add_zero]
  field_simp
  ring

/-- Its exponential at `τ = ħ` is `e^{−Z(γ)/ħ}`, the leading part of `e^{−𝒱_γ}`. -/
theorem exp_singularPoint (γ : Γ) :
    Complex.exp (-X.family.singularPoint X.γvis (X.γvis - γ) 0 / X.ħ) =
      Complex.exp (-X.voros γ 0) := by
  rw [singularPoint_eq, voros, add_zero, neg_div]

/-- `γ` is **active** at `(a,b)`, `ħ`: a BPS class (`Ω(γ) ≠ 0`) with `ħ ∈ ℓ_γ = ℝ_{>0} Z(γ)`,
i.e. its singular point `Z(γ)` lies on the open ray through `τ = ħ > 0`.

v3: l. 6304–6307 -/
def Active (γ : Γ) : Prop :=
  X.Ω γ ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ X.family.singularPoint X.γvis (X.γvis - γ) 0 = t

theorem active_iff (γ : Γ) : X.Active γ ↔ X.Ω γ ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ X.Z γ = t := by
  simp only [Active, singularPoint_eq]

/-- An active class's singular point is on the vendored ray of direction `0` (`onRay`). -/
theorem onRay_of_active {γ : Γ} (h : X.Active γ) :
    (X.γvis - γ, (0 : ℤ)) ∈ X.family.onRay X.γvis 0 := by
  obtain ⟨-, t, ht, he⟩ := h
  exact ⟨t, ht, by simpa using he⟩

/-- The right side of the conjectured display: `Ω(γ) ⟨γ_vis, γ⟩ log(1 + e^{−𝒱_γ})`, with the
principal `log`. This is the intended branch where `|e^{−𝒱_γ}| < 1`; otherwise the identity is to be
read modulo `2πi ℤ`, or exponentiated (`ConjJumpsExpAt`).

v3: conj:jumps, l. 6302 -/
noncomputable def jumpRHS (γ : Γ) (v : ℂ) : ℂ :=
  (X.Ω γ : ℂ) * (pair X.γvis γ : ℂ) * Complex.log (1 + Complex.exp (-X.voros γ v))

/-- **Conjecture `conj:jumps` at the class `γ`**: the lateral Borel sums `D^±` of the
determinant series at `τ = ħ` exist (`D⁺` upper = anticlockwise, `D⁻` lower = clockwise of
`ℓ_γ`), the resummed WKB period of `γ` exists (both lateral sums equal), and
`log D⁺ − log D⁻ = Ω(γ) ⟨γ_vis, γ⟩ log(1 + e^{−𝒱_γ})` (principal `log`, meant where
`|e^{−𝒱_γ}| < 1`). This is the single-class identity; it is the intended statement only when `γ`
is the only active class (`GenericAt`), which `ConjJumps` requires.

v3: conj:jumps, l. 6302 -/
def ConjJumpsAt (γ : Γ) : Prop :=
  ∃ Dp Dm v : ℂ,
    X.detSeries.HasUpperLateralBorelSum X.ħ Dp ∧
    X.detSeries.HasLowerLateralBorelSum X.ħ Dm ∧
    (X.vorosSeries γ).HasUpperLateralBorelSum X.ħ v ∧
    (X.vorosSeries γ).HasLowerLateralBorelSum X.ħ v ∧
    X.logD Dp - X.logD Dm = X.jumpRHS γ v

/-- `γ` is **generic** on its ray: no other class is active. (All active classes of one data point
lie on the same ray `ℝ_{>0}`.)

v3: beyond (cf. conj:jumps, l. 6302) -/
def GenericAt (γ : Γ) : Prop := ∀ γ' : Γ, X.Active γ' → γ' = γ

/-- The exponentiated, branch-free form of `ConjJumpsAt`:
`D⁺/D⁻ = (1 + e^{−𝒱_γ})^{Ω(γ)⟨γ_vis, γ⟩}`.

v3: beyond (cf. conj:jumps, l. 6302) -/
def ConjJumpsExpAt (γ : Γ) : Prop :=
  ∃ Dp Dm v : ℂ,
    X.detSeries.HasUpperLateralBorelSum X.ħ Dp ∧
    X.detSeries.HasLowerLateralBorelSum X.ħ Dm ∧
    (X.vorosSeries γ).HasUpperLateralBorelSum X.ħ v ∧
    (X.vorosSeries γ).HasLowerLateralBorelSum X.ħ v ∧
    Complex.exp (X.logD Dp - X.logD Dm) =
      (1 + Complex.exp (-X.voros γ v)) ^ (X.Ω γ * pair X.γvis γ)

end DetJumpData

open DetJumpData

/-- **Conjecture `conj:jumps`** (arXiv:2608.12191, Outlook), at the data `X`:
for every active BPS class `γ` (`ħ ∈ ℓ_γ = ℝ_{>0} Z(γ)`) that is the only active class
(genericity, `DetJumpData.GenericAt`), the lateral Borel resummations `D⁺`
(anticlockwise) and `D⁻` (clockwise) of the all-orders determinant–period dictionary satisfy
`log D⁺ − log D⁻ = Ω(γ) ⟨γ_vis, γ⟩ log(1 + e^{−𝒱_γ})`, `𝒱_γ = ħ^{−1}Z(γ,ħ)` the resummed WKB
period. A statement, not a theorem. Genericity is needed: see
`DetJumpData.activeClasses_rhs_eq_of_forall`. On a wall, where several classes are active, the
expected right side is the sum over the active classes; this predicate says nothing there.

v3-note: Generic points of the active ray only (`GenericAt`: `γ` the only active class); the wall
form (sum over active classes) is not formalised. Principal `log`, meant where `|e^{−𝒱_γ}| < 1`.

v3: conj:jumps, l. 6302 -/
def ConjJumps (X : DetJumpData) : Prop :=
  ∀ γ : Γ, X.Active γ → X.GenericAt γ → X.ConjJumpsAt γ

namespace DetJumpData

variable (X : DetJumpData)

theorem logD_sub (Dp Dm : ℂ) : X.logD Dp - X.logD Dm = Dp - Dm := by
  unfold logD; ring

/-- `ConjJumpsAt` does not depend on the choice of sums: any lateral sums satisfy the identity. -/
theorem ConjJumpsAt.identity {γ : Γ} (h : X.ConjJumpsAt γ) {Dp Dm v : ℂ}
    (hp : X.detSeries.HasUpperLateralBorelSum X.ħ Dp)
    (hm : X.detSeries.HasLowerLateralBorelSum X.ħ Dm)
    (hv : (X.vorosSeries γ).HasUpperLateralBorelSum X.ħ v) :
    X.logD Dp - X.logD Dm = X.jumpRHS γ v := by
  obtain ⟨Dp', Dm', v', hp', hm', hv', -, hid⟩ := h
  rw [HasUpperLateralBorelSum.unique hp hp', HasLowerLateralBorelSum.unique hm hm',
    HasUpperLateralBorelSum.unique hv hv']
  exact hid

/-- **The conjecture at `γ`, given the sums.** When the lateral sums exist, `ConjJumpsAt γ` is
the single identity `log D⁺ − log D⁻ = Ω(γ) ⟨γ_vis, γ⟩ log(1 + e^{−𝒱_γ})` for them. -/
theorem conjAt_iff {γ : Γ} {Dp Dm v : ℂ}
    (hp : X.detSeries.HasUpperLateralBorelSum X.ħ Dp)
    (hm : X.detSeries.HasLowerLateralBorelSum X.ħ Dm)
    (hv : (X.vorosSeries γ).HasUpperLateralBorelSum X.ħ v)
    (hv' : (X.vorosSeries γ).HasLowerLateralBorelSum X.ħ v) :
    X.ConjJumpsAt γ ↔ X.logD Dp - X.logD Dm = X.jumpRHS γ v :=
  ⟨fun h ↦ h.identity X hp hm hv, fun h ↦ ⟨Dp, Dm, v, hp, hm, hv, hv', h⟩⟩

/-- At a generic active class, `ConjJumps` is exactly the identity at that class (there is no other
generic active class).

v3: beyond (cf. conj:jumps, l. 6302) -/
theorem conjJumps_iff_of_generic {γ : Γ} (ha : X.Active γ) (hg : X.GenericAt γ) :
    ConjJumps X ↔ X.ConjJumpsAt γ := by
  refine ⟨fun h ↦ h γ ha hg, fun h γ' _ hg' ↦ ?_⟩
  obtain rfl := hg' γ ha
  exact h

/-- **Why `ConjJumps` requires genericity.** If the single-class identity were imposed at every
active class, then any two active classes `γ`, `γ'` would have equal right sides, since both equal
the one discontinuity `log D⁺ − log D⁻`. For the true data this fails on a wall (classes with
different `Ω⟨γ_vis, ·⟩` active together), where the expected right side is the **sum** over the
active classes.

v3: beyond (cf. conj:jumps, l. 6302) -/
theorem activeClasses_rhs_eq_of_forall (h : ∀ γ, X.Active γ → X.ConjJumpsAt γ) {γ γ' : Γ}
    (hγ : X.Active γ) (hγ' : X.Active γ') {v v' : ℂ}
    (hv : (X.vorosSeries γ).HasUpperLateralBorelSum X.ħ v)
    (hv' : (X.vorosSeries γ').HasUpperLateralBorelSum X.ħ v') :
    X.jumpRHS γ v = X.jumpRHS γ' v' := by
  obtain ⟨Dp, Dm, -, hp, hm, -⟩ := h γ hγ
  rw [← (h γ hγ).identity X hp hm hv, ← (h γ' hγ').identity X hp hm hv']

/-- The single-class identity implies its exponentiated form, when `1 + e^{−𝒱_γ} ≠ 0`.

v3: beyond (cf. conj:jumps, l. 6302) -/
theorem ConjJumpsAt.exp {γ : Γ} (h : X.ConjJumpsAt γ) {v : ℂ}
    (hv : (X.vorosSeries γ).HasUpperLateralBorelSum X.ħ v)
    (h0 : 1 + Complex.exp (-X.voros γ v) ≠ 0) : X.ConjJumpsExpAt γ := by
  obtain ⟨Dp, Dm, v', hp, hm, hv1, hv2, hid⟩ := h
  obtain rfl := HasUpperLateralBorelSum.unique hv1 hv
  refine ⟨Dp, Dm, v', hp, hm, hv1, hv2, ?_⟩
  have e : (X.Ω γ : ℂ) * (pair X.γvis γ : ℂ) * Complex.log (1 + Complex.exp (-X.voros γ v')) =
      ((X.Ω γ * pair X.γvis γ : ℤ) : ℂ) * Complex.log (1 + Complex.exp (-X.voros γ v')) := by
    push_cast; ring
  rw [hid, DetJumpData.jumpRHS, e, Complex.exp_intCast_mul, Complex.exp_log h0]

/-! ### Consistency with eq. `eq:det-twoterm` on the positive symmetric slice -/

/-- **The slice: the conjecture is the jump of eq. `eq:det-twoterm`.** Take `γ = −γ₊` (active on
`arg a = π/5`, where `Z(γ₊) < 0`), `γ_vis = γ₋`, `⟨γ₋, −γ₊⟩ = 1` and `Ω(−γ₊) = 1`. Given the
lateral sums `D^±` of the determinant series and the sum `w` of the quantum-period tail of `γ₊`
(both lateral sums equal), the conjecture at `−γ₊` holds iff
`log D⁺ − log D⁻ = log(1 + e^{ħ^{−1}Z(γ₊,ħ)})`, `ħ^{−1}Z(γ₊,ħ) = Z(γ₊)/ħ + w = voros γ₊ w`.
(The tail of `−γ₊` sums to `−w`: `vorosSeries_neg`, `HasUpperLateralBorelSum.neg`.)

v3: l. 6330–6337; eq:det-twoterm, l. 5364 -/
theorem slice_conjAt_iff {γp γm : Γ} {Dp Dm w : ℂ}
    (hvis : X.γvis = γm) (hpair : pair γm (-γp) = 1) (hΩ : X.Ω (-γp) = 1)
    (hp : X.detSeries.HasUpperLateralBorelSum X.ħ Dp)
    (hm : X.detSeries.HasLowerLateralBorelSum X.ħ Dm)
    (hw : (X.vorosSeries γp).HasUpperLateralBorelSum X.ħ w)
    (hw' : (X.vorosSeries γp).HasLowerLateralBorelSum X.ħ w) :
    X.ConjJumpsAt (-γp) ↔
      X.logD Dp - X.logD Dm = Complex.log (1 + Complex.exp (X.voros γp w)) := by
  have hv : (X.vorosSeries (-γp)).HasUpperLateralBorelSum X.ħ (-w) := by
    rw [vorosSeries_neg]; exact HasUpperLateralBorelSum.neg hw
  have hv' : (X.vorosSeries (-γp)).HasLowerLateralBorelSum X.ħ (-w) := by
    rw [vorosSeries_neg]; exact HasLowerLateralBorelSum.neg hw'
  rw [X.conjAt_iff hp hm hv hv', jumpRHS, voros_neg, neg_neg, hΩ, hvis, hpair]
  push_cast
  rw [one_mul, one_mul]

/-! ### A variant display with weight `Ω/2`, and why it is inconsistent -/

/-- The right side of the variant display (weight `Ω/2`, summed over `V(D)`, with `e^{+𝒱}`), at the
class `γ'` with set `V(D)` and tail sum `w`:
`(Ω(γ')/2) ∑_{γ''∈V(D)} ⟨γ',γ''⟩ log(1 + e^{𝒱_{γ'}})`, `𝒱_{γ'} = Z(γ')/ħ + w`.

v3: beyond (cf. conj:jumps, l. 6302) -/
noncomputable def supersededRHS (VD : Finset Γ) (γ' : Γ) (w : ℂ) : ℂ :=
  ((X.Ω γ' : ℂ) / 2) * ∑ γ'' ∈ VD, (pair γ' γ'' : ℂ) * Complex.log (1 + Complex.exp (X.voros γ' w))

/-- **The variant right side is exactly half the conjectured one**, unconditionally: with the
orientation of the variant (`γ' = −γ`, tail `−v`) and `V(D) = {−γ, γ_vis}`
(eq. `eq:det-hbcorr`), `⟨γ', γ'⟩ = 0` kills one term and the weight is `Ω/2`. (If `−γ = γ_vis`
both sides vanish.)

v3: beyond (cf. conj:jumps, l. 6302) -/
theorem supersededRHS_eq_half (γ : Γ) (v : ℂ) :
    X.supersededRHS {-γ, X.γvis} (-γ) (-v) = X.jumpRHS γ v / 2 := by
  unfold jumpRHS supersededRHS
  by_cases hne : -γ = X.γvis
  · have h0 : pair X.γvis γ = 0 := by
      rw [← hne]; unfold pair; simp only [Prod.fst_neg, Prod.snd_neg]; ring
    rw [← hne, Finset.pair_eq_singleton, Finset.sum_singleton, pair_self, hne, h0]
    simp
  · rw [Finset.sum_pair hne, pair_self, pair_neg_left, X.omega_neg, X.voros_neg]
    push_cast; ring

/-- **The variant display is inconsistent with the conjectured one**: wherever the conjectured
identity holds at a class `γ` with a nonzero jump, the variant identity at `γ' = −γ` fails. This is
a consequence of `supersededRHS_eq_half` (variant right side = half the conjectured one).

v3: beyond (cf. conj:jumps, l. 6302) -/
theorem superseded_inconsistent {γ : Γ} {Dp Dm v : ℂ} (_hne : -γ ≠ X.γvis) (h : X.ConjJumpsAt γ)
    (hp : X.detSeries.HasUpperLateralBorelSum X.ħ Dp)
    (hm : X.detSeries.HasLowerLateralBorelSum X.ħ Dm)
    (hv : (X.vorosSeries γ).HasUpperLateralBorelSum X.ħ v)
    (hΩ : X.Ω γ ≠ 0) (hpair : pair X.γvis γ ≠ 0)
    (hL : Complex.log (1 + Complex.exp (-X.voros γ v)) ≠ 0) :
    X.logD Dp - X.logD Dm ≠ X.supersededRHS {-γ, X.γvis} (-γ) (-v) := by
  have h0 : X.jumpRHS γ v ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hΩ) (by exact_mod_cast hpair)) hL
  rw [h.identity X hp hm hv, supersededRHS_eq_half]
  intro heq
  exact h0 (by linear_combination 2 * heq)

/-- Alias for compatibility with the copy in the arXiv v3 ancillary files. -/
@[deprecated supersededRHS (since := "2026-12-25")]
alias printedV3RHS := supersededRHS

/-- Alias for compatibility with the copy in the arXiv v3 ancillary files. -/
@[deprecated superseded_inconsistent (since := "2026-12-25")]
alias printedV3_inconsistent := superseded_inconsistent

end DetJumpData

/-! ### Non-vacuity: a toy instance and a counter-instance -/

/-- A central charge with `Z(γ₁) = −1`, `Z(γ₂) = i`: `Z(m,n) = −m + n i`. -/
def toyZ : Γ →+ ℂ where
  toFun γ := -(γ.1 : ℂ) + γ.2 * I
  map_zero' := by simp
  map_add' γ β := by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

/-- Toy data (not a model of `D`): all quantum corrections zero, `ħ = 1`, two-state chamber,
and `γ_vis = g`. -/
noncomputable def toyData (g : Γ) : DetJumpData where
  ħ := 1
  ħ_pos := one_pos
  Z := toyZ
  Zq := fun _ ↦ 0
  κ₀ := Real.log 2
  γvis := g
  Ω := omegaTwo
  chamber := Or.inl rfl

theorem toyData_vorosSeries (g γ : Γ) : (toyData g).vorosSeries γ = 0 := by
  simp [DetJumpData.vorosSeries, toyData, qpTail_zero]

/-- The active classes of the toy data: exactly `−γ₁` (`Z(−γ₁) = 1 > 0`). -/
theorem toyData_active_iff (g γ : Γ) : (toyData g).Active γ ↔ γ = (-1, 0) := by
  rw [DetJumpData.active_iff]
  constructor
  · rintro ⟨hΩ, t, ht, hZ⟩
    have hΩ' : γ = (1, 0) ∨ γ = (-1, 0) ∨ γ = (0, 1) ∨ γ = (0, -1) := by
      by_contra hc
      exact hΩ (by simp [toyData, omegaTwo, hc])
    have hre := congrArg Complex.re hZ
    have him := congrArg Complex.im hZ
    rcases hΩ' with rfl | rfl | rfl | rfl
    · simp [toyData, toyZ] at hre; linarith
    · rfl
    · simp [toyData, toyZ] at him
    · simp [toyData, toyZ] at him
  · rintro rfl
    refine ⟨by simp [toyData, omegaTwo], 1, one_pos, ?_⟩
    simp [toyData, toyZ]

/-- **The hypotheses are jointly satisfiable and the conjecture can hold**, here satisfied
trivially (zero pairing; for a nonzero jump see `jumpToy_conj`): the toy data with
`γ_vis = γ₁` has an active class (`−γ₁`) and satisfies `ConjJumps` (all sums vanish, and
`⟨γ₁, −γ₁⟩ = 0`: the active class is minus the visible cycle, as on the ray `θ = 9π/5` of the
slice, where no jump is predicted).

v3: beyond (cf. conj:jumps, l. 6302) -/
theorem toyData_conj : (toyData (1, 0)).Active (-1, 0) ∧ ConjJumps (toyData (1, 0)) := by
  refine ⟨(toyData_active_iff _ _).2 rfl, fun γ hγ _ ↦ ?_⟩
  rw [toyData_active_iff] at hγ
  subst hγ
  refine ⟨0, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [DetJumpData.detSeries, toyData_vorosSeries]; exact hasUpperLateralBorelSum_zero _
  · rw [DetJumpData.detSeries, toyData_vorosSeries]; exact hasLowerLateralBorelSum_zero _
  · rw [toyData_vorosSeries]; exact hasUpperLateralBorelSum_zero _
  · rw [toyData_vorosSeries]; exact hasLowerLateralBorelSum_zero _
  · rw [DetJumpData.logD_sub]
    simp [DetJumpData.jumpRHS, toyData, pair]

/-- **The conjecture is a genuine constraint**: with `γ_vis = γ₂` (`⟨γ₂, −γ₁⟩ = 1`) the same sums
(all zero) give `log D⁺ − log D⁻ = 0 ≠ log(1 + e^{−1})`, so `ConjJumps` fails (the active class
is unique, so genericity holds).

v3: beyond (cf. conj:jumps, l. 6302) -/
theorem toyData'_not_conj : ¬ ConjJumps (toyData (0, 1)) := by
  intro h
  have h1 := h (-1, 0) ((toyData_active_iff _ _).2 rfl)
    (fun γ' hγ' ↦ (toyData_active_iff _ _).1 hγ')
  have hid := h1.identity (toyData (0, 1))
    (by rw [DetJumpData.detSeries, toyData_vorosSeries]; exact hasUpperLateralBorelSum_zero _)
    (by rw [DetJumpData.detSeries, toyData_vorosSeries]; exact hasLowerLateralBorelSum_zero _)
    (by rw [toyData_vorosSeries]; exact hasUpperLateralBorelSum_zero _)
  rw [DetJumpData.logD_sub, sub_self] at hid
  have hv : -(toyData (0, 1)).voros (-1, 0) 0 = ((-1 : ℝ) : ℂ) := by
    simp [DetJumpData.voros, toyData, toyZ]
  have hpos : (1 : ℝ) < 1 + Real.exp (-1) := by linarith [Real.exp_pos (-1)]
  have hlog : Complex.log (1 + Complex.exp (-(toyData (0, 1)).voros (-1, 0) 0)) =
      ((Real.log (1 + Real.exp (-1)) : ℝ) : ℂ) := by
    rw [hv, ← ofReal_exp, ← ofReal_one, ← ofReal_add, ofReal_log (by linarith)]
  have hlogpos : 0 < Real.log (1 + Real.exp (-1)) := Real.log_pos hpos
  simp only [DetJumpData.jumpRHS, hlog] at hid
  have hΩ : (toyData (0, 1)).Ω (-1, 0) = 1 := by simp [toyData, omegaTwo]
  have hvis : (toyData (0, 1)).γvis = (0, 1) := rfl
  have hp : pair (0, 1) (-1, 0) = 1 := by simp [pair]
  rw [hΩ, hvis, hp] at hid
  push_cast at hid
  have h2 : ((Real.log (1 + Real.exp (-1)) : ℝ) : ℂ) = 0 := by
    linear_combination -hid
  have := Complex.ofReal_eq_zero.1 h2
  linarith

/-! ### A toy instance with a nonzero jump

The Borel transform `(A/2)(1/(1−w) − 1/(1+w))` has one singularity on the ray `arg w = 0`, at
`w = 1 = Z(−γ₁)`. Its two lateral Laplace integrals differ by the residue `2πi e^{−1}`. -/

section JumpToy

/-- The Laplace integrand `e^{−w}(1/(1−w) − 1/(1+w))`. -/
private noncomputable def phi (w : ℂ) : ℂ := Complex.exp (-w) * ((1 - w)⁻¹ - (1 + w)⁻¹)

/-- The point `R e^{iθ}`. -/
private noncomputable def pt (R θ : ℝ) : ℂ := R * (Circle.exp θ : ℂ)

private theorem pt_re (R θ : ℝ) : (pt R θ).re = R * Real.cos θ := by
  simp [pt, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

private theorem pt_im (R θ : ℝ) : (pt R θ).im = R * Real.sin θ := by
  simp [pt, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

private theorem norm_pt {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖pt R θ‖ = R := by
  simp [pt, abs_of_nonneg hR]

private theorem one_sub_ne {w : ℂ} (h : w.im ≠ 0) : 1 - w ≠ 0 := by
  intro h0
  exact h (by rw [← sub_eq_zero.1 h0]; simp)

private theorem one_add_ne {w : ℂ} (h : -1 < w.re) : 1 + w ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp at this
  linarith

/-- The part of `phi` without the pole at `1`, `phi w − e^{−1}/(1−w)`, has a primitive on the disk
`|w − R| < R + 1/2`. -/
private theorem exists_primitive (R : ℝ) :
    ∃ H : ℂ → ℂ, ∀ w ∈ Metric.ball (R : ℂ) (R + 1 / 2), w ≠ 1 →
      HasDerivAt H (phi w - Complex.exp (-1) * (1 - w)⁻¹) w := by
  set e : ℂ → ℂ := fun z ↦ Complex.exp (-z) with he
  set h : ℂ → ℂ := fun w ↦ -dslope e 1 w - Complex.exp (-w) * (1 + w)⁻¹ with hh
  have hre : ∀ w ∈ Metric.ball (R : ℂ) (R + 1 / 2), -1 < w.re := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have := (abs_le.1 (Complex.abs_re_le_norm (w - R))).1
    simp at this
    linarith
  have hed : Differentiable ℂ e := by rw [he]; fun_prop
  have hdiff : DifferentiableOn ℂ h (Metric.ball (R : ℂ) (R + 1 / 2)) := by
    refine DifferentiableOn.sub (DifferentiableOn.neg ?_) ?_
    · intro w _
      rcases eq_or_ne w 1 with rfl | hw
      · have : DifferentiableOn ℂ (dslope e 1) Set.univ :=
          (Complex.differentiableOn_dslope Filter.univ_mem).2 hed.differentiableOn
        exact (this.differentiableAt Filter.univ_mem).differentiableWithinAt
      · exact ((differentiableAt_dslope_of_ne hw).2 (hed w)).differentiableWithinAt
    · intro w hw
      refine DifferentiableAt.differentiableWithinAt ?_
      exact (hed w).mul (((differentiableAt_const _).add differentiableAt_id).inv
        (one_add_ne (hre w hw)))
  obtain ⟨H, hH⟩ := hdiff.isExactOn_ball
  refine ⟨H, fun w hw hw1 ↦ ?_⟩
  have : phi w - Complex.exp (-1) * (1 - w)⁻¹ = h w := by
    have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw1)
    have h2 : w - 1 ≠ 0 := sub_ne_zero.2 hw1
    simp only [hh, dslope_of_ne _ hw1, slope_def_field, phi, he]
    field_simp
    ring
  rw [this]
  exact hH w hw

private theorem pt_mem {R θ : ℝ} (hR : 0 ≤ R) (hθ : |θ| ≤ 1 / 2) {t : ℝ} (ht : t ∈ Set.Icc 0 R) :
    pt t θ ∈ Metric.ball (R : ℂ) (R + 1 / 2) := by
  have hseg : pt R θ ∈ Metric.ball (R : ℂ) (R + 1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : pt R θ - R = R * (Complex.exp (I * θ) - 1) := by
      rw [pt, Circle.coe_exp, mul_comm I]; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
    have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    rw [Real.norm_eq_abs] at h2
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans hθ) hR]
  have h0 : (0 : ℂ) ∈ Metric.ball (R : ℂ) (R + 1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hR]
    linarith
  rcases eq_or_lt_of_le hR with rfl | hR'
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simp [pt]
  have := (convex_ball (R : ℂ) (R + 1 / 2)) h0 hseg
    (a := 1 - t / R) (b := t / R) (by rw [sub_nonneg, div_le_one hR']; exact ht.2)
    (div_nonneg ht.1 hR) (by ring)
  have e : (1 - t / R) • (0 : ℂ) + (t / R) • pt R θ = pt t θ := by
    have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR'.ne'
    simp only [smul_zero, zero_add, pt, Complex.real_smul]
    push_cast
    field_simp
  rwa [e] at this

private theorem sin_ne {θ : ℝ} (h0 : θ ≠ 0) (hθ : |θ| ≤ 1 / 2) : Real.sin θ ≠ 0 := by
  have hπ := Real.pi_gt_three
  have := abs_le.1 hθ
  intro h
  exact h0 ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h)

private theorem cos_pos' {θ : ℝ} (hθ : |θ| ≤ 1 / 2) : 0 < Real.cos θ := by
  have hπ := Real.pi_gt_three
  have := abs_le.1 hθ
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- The truncated Laplace integral along direction `θ`. -/
private noncomputable def F (θ R : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..R, (Circle.exp θ : ℂ) * phi (pt t θ)

private theorem pt_one_sub_ne {θ : ℝ} (h0 : θ ≠ 0) (hθ : |θ| ≤ 1 / 2) (t : ℝ) : 1 - pt t θ ≠ 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [pt]
  exact one_sub_ne (by rw [pt_im]; exact mul_ne_zero ht (sin_ne h0 hθ))

private theorem continuous_pt (θ : ℝ) : Continuous fun t : ℝ ↦ pt t θ := by
  unfold pt; fun_prop

private theorem continuousOn_integrand {θ : ℝ} (h0 : θ ≠ 0) (hθ : |θ| ≤ 1 / 2) :
    ContinuousOn (fun t : ℝ ↦ (Circle.exp θ : ℂ) * phi (pt t θ)) (Set.Ici 0) := by
  have hc := continuous_pt θ
  unfold phi
  refine continuousOn_const.mul ((Complex.continuous_exp.comp hc.neg).continuousOn.mul
    (ContinuousOn.sub ?_ ?_))
  · exact (continuousOn_const.sub hc.continuousOn).inv₀ fun t _ ↦ pt_one_sub_ne h0 hθ t
  · refine (continuousOn_const.add hc.continuousOn).inv₀ fun t ht ↦ one_add_ne ?_
    rw [pt_re]
    have := mul_nonneg (Set.mem_Ici.1 ht) (cos_pos' hθ).le
    linarith

private theorem norm_phi_le {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ ‖1 - w‖) (h2 : 1 ≤ ‖1 + w‖) :
    ‖phi w‖ ≤ Real.exp (-w.re) * (δ⁻¹ + 1) := by
  rw [phi, norm_mul, Complex.norm_exp, Complex.neg_re]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Real.exp_pos _).le
  rw [norm_inv, norm_inv]
  exact add_le_add (inv_anti₀ hδ h1) (inv_le_one_of_one_le₀ h2)

private theorem tendsto_F {θ : ℝ} (h0 : θ ≠ 0) (hθ : |θ| ≤ 1 / 2) :
    Tendsto (F θ) atTop (𝓝 (∫ t in Set.Ioi 0, (Circle.exp θ : ℂ) * phi (pt t θ))) := by
  refine MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 ?_ tendsto_id
  have hs : 0 < |Real.sin θ| := abs_pos.2 (sin_ne h0 hθ)
  refine MeasureTheory.Integrable.mono' (g := fun t ↦
    Real.exp (-Real.cos θ * t) * (|Real.sin θ|⁻¹ + 1))
    ((exp_neg_integrableOn_Ioi 0 (cos_pos' hθ)).mul_const _)
    (((continuousOn_integrand h0 hθ).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
  have ht' : (0 : ℝ) < t := ht
  have h1 : |Real.sin θ| ≤ ‖1 - pt t θ‖ := by
    -- the distance from `1` to the line `ℝ e^{iθ}` is `|sin θ|`
    have key : ‖1 - pt t θ‖ ^ 2 = (t - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, pt_re, pt_im]
      linear_combination (t ^ 2 - 1) * Real.sin_sq_add_cos_sq θ
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [key]
    nlinarith [sq_nonneg (t - Real.cos θ)]
  have h2 : 1 ≤ ‖1 + pt t θ‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re, pt_re]
    linarith [mul_nonneg ht'.le (cos_pos' hθ).le]
  rw [norm_mul, Circle.norm_coe, one_mul]
  refine (norm_phi_le hs h1 h2).trans (le_of_eq ?_)
  rw [pt_re]; ring_nf

/-- `F θ R` through the primitive `H` and the logarithm of the pole term. -/
private theorem F_eq {R θ : ℝ} (hR : 0 ≤ R) (h0 : θ ≠ 0) (hθ : |θ| ≤ 1 / 2) {H : ℂ → ℂ}
    (hH : ∀ w ∈ Metric.ball (R : ℂ) (R + 1 / 2), w ≠ 1 →
      HasDerivAt H (phi w - Complex.exp (-1) * (1 - w)⁻¹) w) :
    F θ R = H (pt R θ) - Complex.exp (-1) * Complex.log (1 - pt R θ) - H 0 := by
  have hd : ∀ t ∈ Set.uIcc 0 R, HasDerivAt
      (fun t : ℝ ↦ H (pt t θ) - Complex.exp (-1) * Complex.log (1 - pt t θ))
      ((Circle.exp θ : ℂ) * phi (pt t θ)) t := by
    intro t ht
    rw [Set.uIcc_of_le hR] at ht
    have hne := pt_one_sub_ne h0 hθ t
    have hpt : HasDerivAt (fun t : ℝ ↦ pt t θ) (Circle.exp θ : ℂ) t := by
      simpa [pt] using (hasDerivAt_id t).ofReal_comp.mul_const (Circle.exp θ : ℂ)
    have hslit : 1 - pt t θ ∈ Complex.slitPlane := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [pt]
      refine Or.inr ?_
      simp [pt_im, ht0, sin_ne h0 hθ]
    have h1 := (hH _ (pt_mem hR hθ ht) (fun h ↦ hne (by rw [h, sub_self]))).comp t hpt
    have h2 := ((hpt.const_sub 1).clog_real hslit).const_mul (Complex.exp (-1))
    refine (h1.sub h2).congr_deriv ?_
    rw [div_eq_mul_inv]; ring
  have hi : IntervalIntegrable (fun t : ℝ ↦ (Circle.exp θ : ℂ) * phi (pt t θ))
      MeasureTheory.volume 0 R := by
    refine ContinuousOn.intervalIntegrable ((continuousOn_integrand h0 hθ).mono ?_)
    rw [Set.uIcc_of_le hR]; exact Set.Icc_subset_Ici_self
  rw [F, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have : pt 0 θ = 0 := by simp [pt]
  simp [this]

/-- The arc at radius `R`: `G(α) = H(Re^{iα}) − e^{−1} log(Re^{iα} − 1)` has derivative
`iRe^{iα} phi(Re^{iα})`, which is small, so `G` is almost constant across `α = 0`. -/
private theorem arc_le {R θ θ' : ℝ} (hR : 2 ≤ R) (hθ : |θ| ≤ 1 / 2) (hθ' : |θ'| ≤ 1 / 2) {H : ℂ → ℂ}
    (hH : ∀ w ∈ Metric.ball (R : ℂ) (R + 1 / 2), w ≠ 1 →
      HasDerivAt H (phi w - Complex.exp (-1) * (1 - w)⁻¹) w) :
    ‖(H (pt R θ) - Complex.exp (-1) * Complex.log (pt R θ - 1)) -
      (H (pt R θ') - Complex.exp (-1) * Complex.log (pt R θ' - 1))‖ ≤
      (2 * R * Real.exp (-(R * (1 / 2)))) * ‖θ - θ'‖ := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hcos : ∀ α : ℝ, |α| ≤ 1 / 2 → 3 / 4 ≤ Real.cos α := by
    intro α hα
    have h := Real.one_sub_sq_div_two_le_cos (x := α)
    have := abs_le.1 hα
    nlinarith
  have hd : ∀ α ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivWithinAt
      (fun α : ℝ ↦ H (pt R α) - Complex.exp (-1) * Complex.log (pt R α - 1))
      (pt R α * I * phi (pt R α)) (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) α := by
    intro α hα
    have hα' : |α| ≤ 1 / 2 := abs_le.2 hα
    have hne : pt R α ≠ 1 := by
      intro h
      have := congrArg norm h
      rw [norm_pt hR0, norm_one] at this
      linarith
    have hpt : HasDerivAt (fun α : ℝ ↦ pt R α) (pt R α * I) α := by
      have h1 : HasDerivAt (fun α : ℝ ↦ Complex.exp (α * I)) (Complex.exp (α * I) * I) α := by
        simpa using ((hasDerivAt_id α).ofReal_comp.mul_const I).cexp
      have h2 := h1.const_mul (R : ℂ)
      simp only [pt, Circle.coe_exp]
      exact h2.congr_deriv (by ring)
    have hslit : pt R α - 1 ∈ Complex.slitPlane := by
      refine Or.inl ?_
      rw [Complex.sub_re, Complex.one_re, pt_re]
      nlinarith [mul_le_mul hR (hcos α hα') (by norm_num) hR0]
    have h1 := (hH _ (pt_mem hR0 hα' ⟨hR0, le_rfl⟩) hne).comp α hpt
    have h2 := ((hpt.sub_const 1).clog_real hslit).const_mul (Complex.exp (-1))
    refine ((h1.sub h2).congr_deriv ?_).hasDerivWithinAt
    have e : (pt R α - 1)⁻¹ = -(1 - pt R α)⁻¹ := by rw [← inv_neg, neg_sub]
    rw [div_eq_mul_inv, e]; ring
  have bound : ∀ α ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      ‖pt R α * I * phi (pt R α)‖ ≤ 2 * R * Real.exp (-(R * (1 / 2))) := by
    intro α hα
    have hα' : |α| ≤ 1 / 2 := abs_le.2 hα
    have h1 : (1 : ℝ) ≤ ‖1 - pt R α‖ := by
      have := norm_sub_norm_le (pt R α) 1
      rw [norm_pt hR0, norm_one, norm_sub_rev] at this
      linarith
    have h2 : 1 ≤ ‖1 + pt R α‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.one_re, pt_re]
      nlinarith [mul_le_mul_of_nonneg_left (hcos α hα') hR0]
    have h3 := norm_phi_le one_pos h1 h2
    rw [pt_re, inv_one] at h3
    have h4 : Real.exp (-(R * Real.cos α)) ≤ Real.exp (-(R * (1 / 2))) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (hcos α hα') hR0])
    rw [norm_mul, norm_mul, norm_pt hR0, Complex.norm_I, mul_one]
    calc R * ‖phi (pt R α)‖ ≤ R * (Real.exp (-(R * (1 / 2))) * (1 + 1)) :=
          mul_le_mul_of_nonneg_left
            (h3.trans (mul_le_mul_of_nonneg_right h4 (by norm_num))) hR0
      _ = 2 * R * Real.exp (-(R * (1 / 2))) := by ring
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := θ') (y := θ)
    (C := 2 * R * Real.exp (-(R * (1 / 2)))) hd bound (convex_Icc (-(1 / 2) : ℝ) (1 / 2))
    (abs_le.1 hθ') (abs_le.1 hθ)

private theorem arc_tendsto (c : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * R * Real.exp (-(R * (1 / 2)))) * c) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 2) (by norm_num)).const_mul (2 * c)
  rw [mul_zero] at h
  refine h.congr fun R ↦ ?_
  rw [Real.rpow_one, show -(1 / 2) * R = -(R * (1 / 2)) by ring]
  ring

private theorem log_neg_of_im_pos {z : ℂ} (h : 0 < z.im) :
    Complex.log (-z) = Complex.log z - Real.pi * I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]

private theorem log_neg_of_im_neg {z : ℂ} (h : z.im < 0) :
    Complex.log (-z) = Complex.log z + Real.pi * I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg h]

/-- **The two lateral Laplace integrals of `phi`** differ by `2πi e^{−1}`. -/
private theorem exists_laplace_jump : ∃ s : ℂ,
    (∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → Tendsto (F θ) atTop (𝓝 s)) ∧
    (∀ θ : ℝ, θ < 0 → -(1 / 2) ≤ θ →
      Tendsto (F θ) atTop (𝓝 (s - 2 * Real.pi * I * Complex.exp (-1)))) := by
  have h4 : |(1 / 4 : ℝ)| ≤ 1 / 2 := by rw [abs_of_pos] <;> norm_num
  set s : ℂ := ∫ t in Set.Ioi 0, (Circle.exp (1 / 4) : ℂ) * phi (pt t (1 / 4)) with hs
  have hs4 : Tendsto (F (1 / 4)) atTop (𝓝 s) := tendsto_F (by norm_num) h4
  have key : ∀ θ : ℝ, θ ≠ 0 → |θ| ≤ 1 / 2 → ∀ c : ℂ,
      (∀ R : ℝ, 2 ≤ R → ∀ H : ℂ → ℂ,
        F θ R - F (1 / 4) R + c =
          (H (pt R θ) - Complex.exp (-1) * Complex.log (1 - pt R θ) - H 0) -
          (H (pt R (1 / 4)) - Complex.exp (-1) * Complex.log (1 - pt R (1 / 4)) - H 0) + c →
        F θ R - F (1 / 4) R + c =
          (H (pt R θ) - Complex.exp (-1) * Complex.log (pt R θ - 1)) -
          (H (pt R (1 / 4)) - Complex.exp (-1) * Complex.log (pt R (1 / 4) - 1))) →
      Tendsto (F θ) atTop (𝓝 (s - c)) := by
    intro θ h0 hθ c hc
    have hlim : Tendsto (fun R ↦ F θ R - F (1 / 4) R + c) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (arc_tendsto ‖θ - 1 / 4‖)
      filter_upwards [eventually_ge_atTop 2] with R hR
      obtain ⟨H, hH⟩ := exists_primitive R
      have hR0 : (0 : ℝ) ≤ R := by linarith
      rw [hc R hR H (by rw [F_eq hR0 h0 hθ hH, F_eq hR0 (by norm_num) h4 hH])]
      exact arc_le hR hθ h4 hH
    have := (hlim.add hs4).sub_const c
    rw [zero_add] at this
    exact this.congr fun R ↦ by ring
  have hlog : ∀ R : ℝ, 2 ≤ R → Complex.log (1 - pt R (1 / 4)) =
      Complex.log (pt R (1 / 4) - 1) - Real.pi * I := by
    intro R hR
    rw [← neg_sub, log_neg_of_im_pos]
    rw [Complex.sub_im, Complex.one_im, sub_zero, pt_im]
    exact mul_pos (by linarith)
      (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three]))
  refine ⟨s, fun θ h0 hθ ↦ ?_, fun θ h0 hθ ↦ ?_⟩
  · have hθ' : |θ| ≤ 1 / 2 := by rw [abs_of_pos h0]; exact hθ
    have := key θ h0.ne' hθ' 0 fun R hR H h ↦ by
      rw [h, hlog R hR]
      have : Complex.log (1 - pt R θ) = Complex.log (pt R θ - 1) - Real.pi * I := by
        rw [← neg_sub, log_neg_of_im_pos]
        rw [Complex.sub_im, Complex.one_im, sub_zero, pt_im]
        exact mul_pos (by linarith)
          (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_gt_three]))
      rw [this]; ring
    rwa [sub_zero] at this
  · have hθ' : |θ| ≤ 1 / 2 := by rw [abs_of_neg h0]; linarith
    refine key θ h0.ne hθ' _ fun R hR H h ↦ ?_
    rw [h, hlog R hR]
    have : Complex.log (1 - pt R θ) = Complex.log (pt R θ - 1) + Real.pi * I := by
      rw [← neg_sub, log_neg_of_im_neg]
      rw [Complex.sub_im, Complex.one_im, sub_zero, pt_im]
      exact mul_neg_of_pos_of_neg (by linarith)
        (Real.sin_neg_of_neg_of_neg_pi_lt h0 (by linarith [Real.pi_gt_three]))
    rw [this]; ring

/-- The series `A ∑_{n odd} n! τⁿ` has Borel transform `(A/2)(1/(1−w) − 1/(1+w))`, so its Borel sum
in a direction where the integrals of `phi` converge is `A/2` times their limit. -/
private theorem hasBorelSumAlong_odd (A s : ℂ) {θ : ℝ} (h0 : θ ≠ 0) (hθ : |θ| ≤ 1 / 2)
    (hF : Tendsto (F θ) atTop (𝓝 s)) :
    (qpTail fun k ↦ A * ((2 * k - 1).factorial : ℂ)).HasBorelSumAlong 1 θ (A / 2 * s) := by
  set g : ℂ → ℂ := fun w ↦ A / 2 * ((1 - w)⁻¹ - (1 + w)⁻¹) with hg
  refine ⟨g, ?_, fun t ht ↦ ?_, ?_⟩
  · have hcoef : (fun n ↦ coeff n (borelTransform
        (qpTail fun k ↦ A * ((2 * k - 1).factorial : ℂ)))) =
        fun n ↦ A / 2 * (1 - (-1) ^ n) := by
      funext n
      have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      simp only [borelTransform, qpTail, coeff_mk]
      rcases Nat.even_or_odd n with he | ho
      · rw [ite_eq_right (by rw [Nat.even_iff.1 he]; omega), he.neg_one_pow]; simp
      · have h1 := Nat.odd_iff.1 ho
        rw [ite_eq_left h1, ho.neg_one_pow, show 2 * ((n + 1) / 2) - 1 = n by omega]
        field_simp
        ring
    rw [hasFPowerSeriesAt_iff]
    have hsmall : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
      simpa using hz
    filter_upwards [hsmall] with z hz
    have h1 := hasSum_geometric_of_norm_lt_one hz
    have h2 := hasSum_geometric_of_norm_lt_one (ξ := -z) (by rwa [norm_neg])
    rw [sub_neg_eq_add] at h2
    have h3 := (h1.sub h2).mul_left (A / 2)
    rw [zero_add]
    convert h3 using 1
    funext n
    rw [borelSeries, FormalMultilinearSeries.coeff_ofScalars, congrFun hcoef n, smul_eq_mul,
      neg_pow z]
    ring
  · have e : (t : ℂ) * Circle.exp θ * 1 = pt t θ := by rw [mul_one]; rfl
    rw [e, hg]
    have h1 := pt_one_sub_ne h0 hθ t
    have h2 : 1 + pt t θ ≠ 0 := one_add_ne (by
      rw [pt_re]; linarith [mul_nonneg ht (cos_pos' hθ).le])
    exact analyticAt_const.mul (((analyticAt_const.sub analyticAt_id).inv h1).sub
      ((analyticAt_const.add analyticAt_id).inv h2))
  · refine (hF.const_mul (A / 2)).congr fun R ↦ ?_
    rw [F, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have e : (t : ℂ) * Circle.exp θ = pt t θ := rfl
    simp only [hg, phi, mul_one, e]
    ring

/-- The normalisation making the jump of the toy series equal to `log(1 + e^{−1})`. -/
private noncomputable def jumpA : ℂ :=
  Complex.log (1 + Complex.exp (-1)) * Complex.exp 1 / (Real.pi * I)

/-- Toy data with a nonzero jump (not a model of `D`): `ħ = 1`, `γ_vis = γ₂`,
`Z_{2k}(m,n) = n A (2k−1)!`, so the period of `−γ₁` has no quantum correction and the determinant
series is `A ∑_{n odd} n! ħⁿ`.

v3: beyond (cf. conj:jumps, l. 6302) -/
@[no_expose] noncomputable def jumpToy : DetJumpData where
  ħ := 1
  ħ_pos := one_pos
  Z := toyZ
  Zq := fun k ↦
    { toFun := fun γ ↦ (γ.2 : ℂ) * (jumpA * ((2 * k - 1).factorial : ℂ))
      map_zero' := by simp
      map_add' := fun γ β ↦ by simp only [Prod.snd_add, Int.cast_add]; ring }
  κ₀ := 0
  γvis := (0, 1)
  Ω := omegaTwo
  chamber := Or.inl rfl

/-- **The conjectured identity can hold with a nonzero jump**: `jumpToy` has `−γ₁` as its only
active class, satisfies `ConjJumps`, and the right side there is `log(1 + e^{−1}) ≠ 0`.

v3: beyond (cf. conj:jumps, l. 6302) -/
theorem jumpToy_conj : jumpToy.Active (-1, 0) ∧ jumpToy.GenericAt (-1, 0) ∧ ConjJumps jumpToy ∧
    jumpToy.jumpRHS (-1, 0) 0 ≠ 0 := by
  have hact : ∀ γ, jumpToy.Active γ ↔ γ = (-1, 0) := fun γ ↦ by
    rw [← toyData_active_iff (0, 1), DetJumpData.active_iff, DetJumpData.active_iff]; rfl
  have ha := (hact _).2 rfl
  have hg : jumpToy.GenericAt (-1, 0) := fun γ h ↦ (hact γ).1 h
  have hv : jumpToy.vorosSeries (-1, 0) = 0 := by
    rw [DetJumpData.vorosSeries, ← qpTail_zero]; simp [jumpToy]
  have hdet : jumpToy.detSeries = qpTail fun k ↦ jumpA * ((2 * k - 1).factorial : ℂ) := by
    simp [DetJumpData.detSeries, DetJumpData.vorosSeries, jumpToy]
  have hrhs : jumpToy.jumpRHS (-1, 0) 0 = Complex.log (1 + Complex.exp (-1)) := by
    simp [DetJumpData.jumpRHS, DetJumpData.voros, jumpToy, toyZ, omegaTwo, pair]
  have hne : Complex.log (1 + Complex.exp (-1)) ≠ 0 := by
    have hpos : (1 : ℝ) < 1 + Real.exp (-1) := by linarith [Real.exp_pos (-1)]
    have e : (1 : ℂ) + Complex.exp (-1) = ((1 + Real.exp (-1) : ℝ) : ℂ) := by simp
    rw [e, ← ofReal_log (by linarith)]
    exact_mod_cast (Real.log_pos hpos).ne'
  refine ⟨ha, hg, (jumpToy.conjJumps_iff_of_generic ha hg).2 ?_, by rw [hrhs]; exact hne⟩
  obtain ⟨s, hup, hlo⟩ := exists_laplace_jump
  have hp : jumpToy.detSeries.HasUpperLateralBorelSum jumpToy.ħ (jumpA / 2 * s) := by
    rw [hdet]
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with θ hθ
    have h := hasBorelSumAlong_odd jumpA s hθ.1.ne'
      (by rw [abs_of_pos hθ.1]; exact hθ.2.le) (hup θ hθ.1 hθ.2.le)
    simpa [jumpToy] using h
  have hm : jumpToy.detSeries.HasLowerLateralBorelSum jumpToy.ħ
      (jumpA / 2 * (s - 2 * Real.pi * I * Complex.exp (-1))) := by
    rw [hdet]
    filter_upwards [Ioo_mem_nhdsLT (show (-(1 / 2) : ℝ) < 0 by norm_num)] with θ hθ
    have h := hasBorelSumAlong_odd jumpA _ hθ.2.ne
      (by rw [abs_of_neg hθ.2]; linarith [hθ.1]) (hlo θ hθ.2 hθ.1.le)
    simpa [jumpToy] using h
  refine (jumpToy.conjAt_iff hp hm (by rw [hv]; exact hasUpperLateralBorelSum_zero _)
    (by rw [hv]; exact hasLowerLateralBorelSum_zero _)).2 ?_
  rw [DetJumpData.logD_sub, hrhs, jumpA]
  have hπ : (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have he : Complex.exp 1 * Complex.exp (-1) = 1 := by rw [← Complex.exp_add]; simp
  field_simp
  linear_combination (2 * Real.pi * I) * he

end JumpToy

/-! ### (iii): the exponentiated jump is `𝕌_γ` on the twisted-torus character `x_{−γ_vis}` -/

section Torus

variable {F : Type*} [Field F]

/-- **`𝕌_γ` on characters.** On the twisted torus, `x_β ∘ 𝕌_γ = x_β (1 − x_γ)^{⟨γ,β⟩}`, i.e.
eq. `eq:jump` with `Ω = 1` for every `β` (not only the generators), where `1 − x_γ ≠ 0`.

v3: eq:jump, l. 4357 -/
theorem xv_U (γ β : Γ) (p : F × F) (hu : 1 - xv true p γ ≠ 0) :
    xv true (U true γ p) β = xv true p β * (1 - xv true p γ) ^ pair γ β := by
  set u := 1 - xv true p γ with hu_def
  simp only [U, ← hu_def]
  simp only [xv, ↓reduceIte]
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
  have hexp : pair γ β = pair γ (1, 0) * β.1 + pair γ (0, 1) * β.2 := by
    unfold pair; ring
  rw [hexp, zpow_add₀ hu]
  ring

/-- **The exponentiated conjecture.** The jump identity gives
`D⁺/D⁻ = exp(log D⁺ − log D⁻) = (1 + e^{−𝒱_γ})^{Ω(γ)⟨γ_vis, γ⟩}`.

v3: conj:jumps, l. 6302 -/
theorem conj_exp (X : DetJumpData) {γ : Γ} {Dp Dm v : ℂ}
    (hid : X.logD Dp - X.logD Dm = X.jumpRHS γ v)
    (h0 : 1 + Complex.exp (-X.voros γ v) ≠ 0) :
    Complex.exp (X.logD Dp - X.logD Dm) =
      (1 + Complex.exp (-X.voros γ v)) ^ (X.Ω γ * pair X.γvis γ) := by
  rw [hid, DetJumpData.jumpRHS]
  have : (X.Ω γ : ℂ) * (pair X.γvis γ : ℂ) * Complex.log (1 + Complex.exp (-X.voros γ v)) =
      ((X.Ω γ * pair X.γvis γ : ℤ) : ℂ) * Complex.log (1 + Complex.exp (-X.voros γ v)) := by
    push_cast; ring
  rw [this, Complex.exp_intCast_mul, Complex.exp_log h0]

/-- **The jump of `D` is `𝕌_γ` on the character `x_{−γ_vis}`.** `D ∼ e^{Z(γ_vis)/ħ}` and
`x_{−γ_vis} ∼ e^{+Z(γ_vis)/ħ}` (eq. `eq:jump`: `x_γ ∼ e^{−Z(γ)/ħ}`). At a point `p` of the twisted
torus (over `ℂ`) with `x_γ(p) = −e^{−𝒱_γ}` (the twisted-torus sign that turns `1 − x_γ` of
eq. `eq:jump` into `1 + e^{−𝒱_γ}`) and `Ω(γ) = 1`, the identity of the conjecture gives
`exp(log D⁺ − log D⁻) · x_{−γ_vis}(p) = x_{−γ_vis}(𝕌_γ p)`, since `⟨γ, −γ_vis⟩ = ⟨γ_vis, γ⟩`.

v3: l. 6327–6330; eq:jump, l. 4357 -/
theorem conj_jump_eq_U (X : DetJumpData) {γ : Γ} {Dp Dm v : ℂ} (p : ℂ × ℂ)
    (hid : X.logD Dp - X.logD Dm = X.jumpRHS γ v) (hΩ : X.Ω γ = 1)
    (hx : xv true p γ = -Complex.exp (-X.voros γ v)) (h0 : 1 + Complex.exp (-X.voros γ v) ≠ 0) :
    Complex.exp (X.logD Dp - X.logD Dm) * xv true p (-X.γvis) =
      xv true (U true γ p) (-X.γvis) := by
  have hu : 1 - xv true p γ = 1 + Complex.exp (-X.voros γ v) := by rw [hx]; ring
  rw [xv_U γ _ p (by rw [hu]; exact h0), conj_exp X hid h0, hΩ, one_mul, hu, pair_neg_right]
  ring

/-- **(iii) Composition around a generic point is the pentagon.** For every character `x_σ`, the
jump factors composed over the two-state chamber (`𝕌_{γ₁}` then `𝕌_{γ₂}` on points) equal those
composed over the three-state chamber (`𝕌_{γ₂}`, `𝕌_{γ₁+γ₂}`, `𝕌_{γ₁}`), by `Pentagon.pentagon`,
wherever the factors are defined. The exponents are `1` (weight `Ω = 1`); with every factor
replaced by `𝕌_γ^{1/2}` (the uniform weight `Ω/2`) the pentagon fails for every sign choice
(checked by computer algebra to order 5; not part of this library).

v3: l. 6344–6346; eq:pentagon, l. 4287 -/
theorem pentagon_factors (x y : F) (σ : Γ) (h1 : 1 - y ≠ 0) (h2 : 1 - y + x * y ≠ 0)
    (hxσ : xv true (x, y) σ ≠ 0)
    (ha : 1 - xv true (x, y) (1, 0) ≠ 0) (hb : 1 - xv true (U true (1, 0) (x, y)) (0, 1) ≠ 0)
    (hc : 1 - xv true (x, y) (0, 1) ≠ 0) (hd : 1 - xv true (U true (0, 1) (x, y)) (1, 1) ≠ 0)
    (he : 1 - xv true (U true (1, 1) (U true (0, 1) (x, y))) (1, 0) ≠ 0) :
    (1 - xv true (x, y) (1, 0)) ^ pair (1, 0) σ *
        (1 - xv true (U true (1, 0) (x, y)) (0, 1)) ^ pair (0, 1) σ =
      (1 - xv true (x, y) (0, 1)) ^ pair (0, 1) σ *
        (1 - xv true (U true (0, 1) (x, y)) (1, 1)) ^ pair (1, 1) σ *
        (1 - xv true (U true (1, 1) (U true (0, 1) (x, y))) (1, 0)) ^ pair (1, 0) σ := by
  have hP : xv true (U true (0, 1) (U true (1, 0) (x, y))) σ =
      xv true (U true (1, 0) (U true (1, 1) (U true (0, 1) (x, y)))) σ := by
    rw [Pentagon.pentagon x y h1 h2]
  rw [xv_U _ _ _ hb, xv_U _ _ _ ha, xv_U _ _ _ he, xv_U _ _ _ hd, xv_U _ _ _ hc] at hP
  apply mul_left_cancel₀ hxσ
  linear_combination hP

end Torus

/-! ### Remark `rem:det-joyce`: the algebra -/

/-- **The coefficient pair.** `(1/24)∇ log Δ = (12a², 54b)/(24Δ) = (2a², 9b)/(4Δ)`.

v3: rem:det-joyce, l. 4836 -/
theorem joyce_coeffs {K : Type*} [Field K] [CharZero K] (a b : K)
    (_hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    1 / 24 * (12 * a ^ 2 / (4 * a ^ 3 + 27 * b ^ 2)) = 2 * a ^ 2 / (4 * (4 * a ^ 3 + 27 * b ^ 2)) ∧
      1 / 24 * (54 * b / (4 * a ^ 3 + 27 * b ^ 2)) = 9 * b / (4 * (4 * a ^ 3 + 27 * b ^ 2)) := by
  constructor <;> field_simp <;> ring

/-- **The display of `rem:det-joyce` determines the Joyce derivatives.** With
`⟨γ₁, γ₂⟩ = 1`, `Z₂(γ_i) = ∑_j ⟨γ_i, γ_j⟩ J_j` holds iff `J₁ = −Z₂(γ₂)` and `J₂ = Z₂(γ₁)`.

v3: rem:det-joyce, l. 4836 -/
theorem joyce_pairing_inverse {K : Type*} [CommRing K] (z₁ z₂ J₁ J₂ : K) :
    (z₁ = (pair (1, 0) (1, 0) : K) * J₁ + (pair (1, 0) (0, 1) : K) * J₂ ∧
      z₂ = (pair (0, 1) (1, 0) : K) * J₁ + (pair (0, 1) (0, 1) : K) * J₂) ↔
      (J₁ = -z₂ ∧ J₂ = z₁) := by
  simp only [pair]
  norm_num
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h2]; ring, h1.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2.symm, by rw [h1]; ring⟩

end K3Atoms.DetJumps
