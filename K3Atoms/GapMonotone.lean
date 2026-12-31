module

public import Mathlib
public import K3Atoms.EntryTime

/-!
# The minimum-principle step of Lemma `lem:gap-monotone`

Supports, in arXiv:2608.12191 (v3), Lemma `lem:gap-monotone` (exact entry time), and through it
Prop. `prop:P1-entry`(2), Prop. `prop:prod-entry` and Lemma `lem:prod-path`.

`EntryTime.GapHyp` takes `Re F > 0` along the ray as a hypothesis. This module **proves** that
positivity from the inputs the paper's proof uses, by the paper's argument (Phragmén–Lindelöf / the
minimum principle for the harmonic function `Re F`, run through `|exp(−F)| = exp(−Re F)` and
Mathlib's `PhragmenLindelof.right_half_plane_of_bounded_on_real` and the strict maximum modulus
principle).

## Main definitions

* `ray`: the point `τe^{iψ}`;
* `BesselGapInput`, `K0Input`: the analytic inputs, resp. the classical facts about `K₀`, `I₀`,
  as structure fields.

## Main results

* `re_nonneg_upperHalfPlane`: if `F` is holomorphic on the open upper half-plane and continuous on
  its closure, `Re F ≥ 0` on `ℝ`, and `Re F` is bounded below on the half-plane, then `Re F ≥ 0`
  on the closed half-plane;
* `re_pos_upperHalfPlane`: if moreover `Re F` is somewhere nonzero, then `Re F > 0` on the open
  half-plane;
* `re_boundary`: the boundary value `Re (1/(K (K + iπI))) = 1/(K² + π²I²) > 0` for real `K > 0`
  (`K = K₀(x)`, `I = I₀(x)`, using `K₀(xe^{−iπ}) = K₀(x) + iπI₀(x)`);
* `BesselGapInput`, `BesselGapInput.toGapHyp`: the remaining inputs (holomorphy and continuity of
  `F`, the boundary sign, the lower bound from the asymptotics, `dg/dτ = Re F/τ` from the
  Wronskian, `g < 1` near `0` and `g > 1` somewhere) give `EntryTime.GapHyp`; the nonconstancy of
  `Re F` is **derived** (otherwise `g` would be constant);
* `entry_time_t`, `resonance_single_wall`: Prop. `prop:P1-entry`(2) and Prop. `prop:prod-entry`
  from these inputs;
* `re_reflect`, `gap_eq_of_reflect`: `F(−w̄) = conj F(w)` gives the same `Re F` on the rays `ψ`
  and `π − ψ`; with `g → 0` at `0⁺` on both, the gaps and the crossing times agree,
  `τ₀(π − ψ) = τ₀(ψ)` (`gap_eq_of_reflect_upper` needs both only on the open half-plane);
* `K0Input.K0_reflect`, `K0Input.F_reflect`, `K0Input.τ₀_reflect`: the reflection
  `F(−w̄) = conj F(w)` is **derived** from the `K0Input` fields (Schwarz reflection: `K₀` is
  holomorphic on the slit plane and real on `(0, ∞)`, identity theorem), so the symmetry
  `τ₀(π − ψ) = τ₀(ψ)` holds conditionally on exactly the `K₀`/`I₀` properties the paper lists.

## Implementation notes

`K0Input` takes the classical facts about `K₀`, `I₀` themselves as fields (abstract
functions; Mathlib itself has `besselJ` but no `K₀`, no Wronskian, no asymptotics) and derives every
field of `BesselGapInput` (`K0Input.toBesselGapInput`): holomorphy of `F` from holomorphy and
zero-freeness of `K₀`; the boundary sign from the continuation formula and `K₀(x) > 0`; the lower
bound from the asymptotics of `F` and compactness; `dg/dτ = Re F/τ` from the Wronskian
(`hasDerivAt_arg_lift`, the derivative of a continuous argument); `g < 1` near `0` from the
normalisation of the lift; and `g > 1` somewhere from the asymptotics of `F` by the mean value
theorem. Still assumed as analytic facts about `F` rather than `K₀`: continuity of `F` up to the
real axis with `F(0) = 0`, and `F(w) = −(2i/π)w + O(1)` at infinity (consequences of
`K₀(z) → ∞` at `0`, the continuation formula on the axis, and `K₀(z) ∼ √(π/2z)e^{−z}`; for the
actual `K₀` both are proved, `BesselK0Input.continuousOn_gapF'`, `BesselK0Input.gapF_asymp`).
`K0Input.gap_monotone`, `K0Input.entry_time_t`, `K0Input.resonance_single_wall`,
`K0Input.τ₀_reflect`.

The `K0Input` fields are DLMF 10.25 (holomorphy, `I₀` entire), 10.28.2 (Wronskian), 10.34.2 with
`m = −1` (continuation), 10.42 (no zeros of `K₀` in `|ph z| < π`) and 10.40.2 (asymptotics, for
`F_asymp`), all true of the principal-branch `K₀`, `I₀`. They are **proved** for
`K₀ := Complex.besselK₀`, `I₀ := Complex.besselI 0` (`K3Atoms.Mathlib.BesselK0`,
`K3Atoms.Mathlib.BesselK0Integral`, `K3Atoms.Mathlib.BesselK0Uniform`) with `F := gapF`
(`K3Atoms.BesselK0Input`): `K0Input.ofBessel` builds a `K0Input` from the three fields that concern
the gap `g` itself (`lift`, `g_cont`, `g_zero`), and `K0Input.gap_monotone_besselK₀` is the lemma
for the actual `K₀`. `K3Atoms.BesselK0Gap` constructs the gap (`exists_gap_lift`) and proves the
asymptote `g = (2/π)τ sin ψ + 1/2 + O(1/τ)` with the constant `1/2` (`abs_gap_sub_le_besselK₀`) and
real-analyticity of `g` (`analyticOnNhd_gap`, via `analyticAt_arg_lift`), so
`K0Input.gap_monotone_besselK₀'` is the lemma unconditionally. `BesselGapInput` alone is satisfiable
by elementary data (`F w = −(2i/π)w`).

`resonance_single_wall` (in all three forms) takes `γ₁ = γ₂ = g` as hypotheses: that both gaps equal
the one-factor gap is part of what Prop. `prop:prod-entry` asserts (from the factorisation eq:prodZ
/ eq:locking). `K3Atoms.ProdResonance` derives it from eq:prodZ with lifted phases
(`ProdPhaseData.γ_eq_gap`) and restates the single wall without it
(`ProdPhaseData.resonance_single_wall`, `resonance_single_wall_K0`). Only the wall-time and
selection-region bookkeeping of `prop:prod-entry`(2)–(3) is formalised; part (1) (geometric before
`t₀`) and the degenerate heart at `t₀` are not.

## References

* arXiv:2608.12191 (v3), Lemma `lem:gap-monotone`, Props. `prop:P1-entry`, `prop:prod-entry`,
  Lemma `lem:prod-path`
* DLMF 10.25, 10.28.2, 10.30.3, 10.34.2, 10.40.2, 10.42
-/

@[expose] public section

namespace K3Atoms.GapMonotone

open Complex Set Filter Topology Asymptotics
open scoped Real

/-- **Minimum principle in the upper half-plane (weak form).**

v3: l. 1543–1547 -/
theorem re_nonneg_upperHalfPlane {F : ℂ → ℂ} (hd : DiffContOnCl ℂ F {z | 0 < z.im})
    (hbdry : ∀ x : ℝ, 0 ≤ (F x).re) (hbelow : ∃ C, ∀ z : ℂ, 0 < z.im → -C ≤ (F z).re)
    {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (F z).re := by
  obtain ⟨C, hC⟩ := hbelow
  set h : ℂ → ℂ := fun w ↦ exp (-F (I * w)) with hh
  have hmap : ∀ w : ℂ, (I * w).im = w.re := by intro w; simp
  have hlin : DiffContOnCl ℂ (fun w : ℂ ↦ I * w) {w : ℂ | 0 < w.re} :=
    (differentiable_id.const_mul I).diffContOnCl
  have hcomp : DiffContOnCl ℂ (F ∘ fun w : ℂ ↦ I * w) {w : ℂ | 0 < w.re} :=
    hd.comp hlin (fun w hw ↦ by simpa [hmap] using hw)
  have hd' : DiffContOnCl ℂ h {w | 0 < w.re} := by
    have := hcomp.neg
    exact ⟨this.differentiableOn.cexp, this.continuousOn.cexp⟩
  have hnorm : ∀ w, ‖h w‖ = Real.exp (-(F (I * w)).re) := by
    intro w; simp [hh, norm_exp]
  have hbd : ∀ w : ℂ, 0 < w.re → ‖h w‖ ≤ Real.exp C := by
    intro w hw
    rw [hnorm]
    exact Real.exp_le_exp.mpr (by linarith [hC (I * w) (by simpa [hmap] using hw)])
  have hexp : ∃ c < (2 : ℝ), ∃ B,
      h =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}] fun z ↦ Real.exp (B * ‖z‖ ^ c) := by
    refine ⟨0, by norm_num, 0, IsBigO.of_bound (Real.exp C) ?_⟩
    refine eventually_inf_principal.2 (Eventually.of_forall fun w hw ↦ ?_)
    simpa using hbd w hw
  have hre : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ ↦ ‖h x‖ := by
    refine ⟨Real.exp C, ?_⟩
    rw [eventually_map]
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact hbd x (by simpa using hx)
  have him : ∀ x : ℝ, ‖h (x * I)‖ ≤ 1 := by
    intro x
    rw [hnorm, Real.exp_le_one_iff, neg_nonpos]
    have : I * (x * I) = ((-x : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [this]; exact hbdry _
  have key := PhragmenLindelof.right_half_plane_of_bounded_on_real hd' hexp hre him
    (z := -I * z) (by simpa using hz)
  rw [hnorm, Real.exp_le_one_iff, neg_nonpos] at key
  have : I * (-I * z) = z := by ring_nf; rw [I_sq]; ring
  rwa [this] at key

/-- **Minimum principle in the upper half-plane (strict form).** If in addition `Re F` is not
identically zero on the open half-plane, then `Re F > 0` there.

v3: l. 1543–1547 -/
theorem re_pos_upperHalfPlane {F : ℂ → ℂ} (hd : DiffContOnCl ℂ F {z | 0 < z.im})
    (hbdry : ∀ x : ℝ, 0 ≤ (F x).re) (hbelow : ∃ C, ∀ z : ℂ, 0 < z.im → -C ≤ (F z).re)
    (hne : ∃ z₀ : ℂ, 0 < z₀.im ∧ (F z₀).re ≠ 0) {z : ℂ} (hz : 0 < z.im) : 0 < (F z).re := by
  rcases (re_nonneg_upperHalfPlane hd hbdry hbelow hz.le).lt_or_eq with h | h
  · exact h
  exfalso
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  have hconn : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hdiff : DifferentiableOn ℂ (fun w ↦ exp (-F w)) {w : ℂ | 0 < w.im} :=
    hd.differentiableOn.neg.cexp
  have hmax : IsMaxOn (norm ∘ fun w ↦ exp (-F w)) {w : ℂ | 0 < w.im} z := by
    intro w hw
    simp only [mem_ofPred_eq, Function.comp_apply, norm_exp, neg_re, ← h, neg_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (re_nonneg_upperHalfPlane hd hbdry hbelow
      (le_of_lt hw)))
  obtain ⟨z₀, hz₀, hne⟩ := hne
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn hopen hdiff hz hmax hz₀
  have := congrArg norm heq
  simp only [Function.const_apply, norm_exp, neg_re, ← h, neg_zero, Real.exp_zero,
    Real.exp_eq_one_iff, neg_eq_zero] at this
  exact hne this

/-- **Boundary value** on the positive half-axis: for real `K > 0` and `I`,
`Re (1/(K(K + iπI))) = 1/(K² + π²I²) > 0`. With `K = K₀(x)`, `I = I₀(x)` and
`K₀(xe^{−iπ}) = K₀(x) + iπI₀(x)` this is `Re F(x) = |K₀(x) + iπI₀(x)|^{−2}`.

v3: l. 1538–1540 -/
theorem re_boundary (K J : ℝ) (hK : 0 < K) :
    (1 / ((K : ℂ) * (K + π * J * I))).re = 1 / (K ^ 2 + π ^ 2 * J ^ 2) ∧
      0 < (1 / ((K : ℂ) * (K + π * J * I))).re := by
  have hpos : 0 < K ^ 2 + π ^ 2 * J ^ 2 := by positivity
  have h : (1 / ((K : ℂ) * (K + π * J * I))).re = 1 / (K ^ 2 + π ^ 2 * J ^ 2) := by
    have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    have hden : ((K : ℂ) + π * J * I) ≠ 0 := by
      intro h0
      have := congrArg re h0
      simp at this
      linarith
    rw [one_div, mul_inv, ← ofReal_inv, re_ofReal_mul, inv_re]
    have hn : normSq ((K : ℂ) + π * J * I) = K ^ 2 + π ^ 2 * J ^ 2 := by
      rw [normSq_apply]; simp; ring
    rw [hn]
    simp
    field_simp
  exact ⟨h, h ▸ one_div_pos.mpr hpos⟩

/-- The point `τ e^{iψ}` of the ray of angle `ψ`. -/
noncomputable def ray (ψ τ : ℝ) : ℂ := τ * exp (ψ * I)

theorem ray_im (ψ τ : ℝ) : (ray ψ τ).im = τ * Real.sin ψ := by
  simp [ray, exp_re, exp_im, mul_comm]

theorem ray_im_pos {ψ τ : ℝ} (hψ₀ : 0 < ψ) (hψ₁ : ψ < π) (hτ : 0 < τ) : 0 < (ray ψ τ).im := by
  rw [ray_im]; exact mul_pos hτ (Real.sin_pos_of_pos_of_lt_pi hψ₀ hψ₁)

/-- The inputs of the proof of Lemma `lem:gap-monotone` other than the minimum principle, for the
gap `g` along the ray of angle `ψ ∈ (0, π)` (`ψ = −θ`). For the paper's
`F = 1/(K₀(w)K₀(we^{−iπ}))` these are the classical Bessel facts listed in the module docstring.

v3: lem:gap-monotone, l. 1512 -/
structure BesselGapInput (g : ℝ → ℝ) (ψ : ℝ) where
  /-- The function `F`, `1/(K₀(w)K₀(we^{−iπ}))` in the paper. -/
  F : ℂ → ℂ
  ψ_pos : 0 < ψ
  ψ_lt : ψ < π
  /-- `F` holomorphic on the open upper half-plane, continuous on its closure (`F(0) = 0`). -/
  diffContOnCl : DiffContOnCl ℂ F {z | 0 < z.im}
  /-- `Re F ≥ 0` on `ℝ` (`= |K₀(|x|) + iπI₀(|x|)|^{−2}` for `x ≠ 0`, see `re_boundary`). -/
  boundary : ∀ x : ℝ, 0 ≤ (F x).re
  /-- `Re F` bounded below on the half-plane (from `F = −(2i/π)w + O(1/w)` and continuity). -/
  bounded_below : ∃ C, ∀ z : ℂ, 0 < z.im → -C ≤ (F z).re
  /-- `dg/dτ = Re F(τe^{iψ})/τ` (from the Wronskian). -/
  hasDerivAt : ∀ τ, 0 < τ → HasDerivAt g ((F (ray ψ τ)).re / τ) τ
  /-- `g < 1` near `0⁺` (from `g → 0⁺`). -/
  small : ∃ ε, 0 < ε ∧ g ε < 1
  /-- `g > 1` somewhere (from `g = (2/π) Im w + 1/2 + O(1/τ)`). -/
  large : ∃ T, 0 < T ∧ 1 < g T

namespace BesselGapInput

variable {g : ℝ → ℝ} {ψ : ℝ} (H : BesselGapInput g ψ)
include H

/-- `Re F` is not identically zero on the half-plane: otherwise `g′ = 0` on `(0, ∞)`, so `g` is
constant, contradicting `g(ε) < 1 < g(T)`.

v3: l. 1543–1546 -/
theorem exists_re_ne_zero : ∃ z₀ : ℂ, 0 < z₀.im ∧ (H.F z₀).re ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hzero : ∀ τ, 0 < τ → (H.F (ray ψ τ)).re = 0 := fun τ hτ ↦
    hcon _ (ray_im_pos H.ψ_pos H.ψ_lt hτ)
  have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hdiff : DifferentiableOn ℝ g (Ioi 0) := fun τ hτ ↦
    (H.hasDerivAt τ hτ).differentiableAt.differentiableWithinAt
  have hd0 : (Ioi (0 : ℝ)).EqOn (deriv g) 0 := by
    intro τ hτ
    rw [(H.hasDerivAt τ hτ).deriv, hzero τ hτ, zero_div]; rfl
  obtain ⟨ε, hε, hgε⟩ := H.small
  obtain ⟨T, hT, hgT⟩ := H.large
  have := hopen.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected hdiff hd0
    (mem_Ioi.mpr hε) (mem_Ioi.mpr hT)
  linarith

/-- `Re F > 0` on the ray (Lemma `lem:gap-monotone`, the minimum-principle step).

v3: lem:gap-monotone, l. 1512; l. 1543–1548 -/
theorem reF_pos {τ : ℝ} (hτ : 0 < τ) : 0 < (H.F (ray ψ τ)).re :=
  re_pos_upperHalfPlane H.diffContOnCl H.boundary H.bounded_below H.exists_re_ne_zero
    (ray_im_pos H.ψ_pos H.ψ_lt hτ)

/-- The hypothesis `GapHyp` of `EntryTime`, derived from the Bessel inputs. -/
noncomputable def toGapHyp : EntryTime.GapHyp g where
  ReF τ := (H.F (ray ψ τ)).re
  hasDerivAt := H.hasDerivAt
  ReF_pos _ hτ := H.reF_pos hτ
  small := H.small
  large := H.large

/-- **Prop. `prop:P1-entry`(2)** from the Bessel inputs: unique transversal crossing,
`t₀ = τ₀/(2m)`.

v3: prop:P1-entry, l. 1619 -/
theorem entry_time_t {m : ℝ} (hm : 0 < m) :
    ∀ t, 0 < t → ((g (2 * m * t) = 1 ↔ t = H.toGapHyp.τ₀ / (2 * m)) ∧
      (1 < g (2 * m * t) ↔ H.toGapHyp.τ₀ / (2 * m) < t)) :=
  EntryTime.entry_time_t H.toGapHyp hm

/-- **Prop. `prop:prod-entry` / Lemma `lem:prod-path`** from the Bessel inputs: at resonance the
walls occur at the single time `τ₀` and the selection region is `τ > τ₀`.

v3-note: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases
normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is
`ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region
bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.

v3: prop:prod-entry, l. 2047; lem:prod-path, l. 1824 -/
theorem resonance_single_wall {γ₁ γ₂ : ℝ → ℝ} (h₁ : γ₁ = g) (h₂ : γ₂ = g) :
    {τ | 0 < τ ∧ (γ₁ τ = 1 ∨ γ₂ τ = 1)} = {H.toGapHyp.τ₀} ∧
      {τ | 0 < τ ∧ 1 < γ₁ τ ∧ 1 < γ₂ τ} = Ioi H.toGapHyp.τ₀ :=
  EntryTime.resonance_single_wall H.toGapHyp h₁ h₂

end BesselGapInput

/-! ### The reflection `ψ ↦ π − ψ` -/

theorem ray_reflect (ψ τ : ℝ) : ray (π - ψ) τ = -(starRingEnd ℂ) (ray ψ τ) := by
  apply Complex.ext <;>
    simp [ray, exp_re, exp_im, Real.cos_pi_sub, Real.sin_pi_sub, mul_comm]

/-- If `F(−w̄) = conj F(w)`, then `Re F` agrees on the rays `ψ` and `π − ψ`.

v3: l. 1587–1589 -/
theorem re_reflect {F : ℂ → ℂ} (hF : ∀ w, F (-(starRingEnd ℂ) w) = starRingEnd ℂ (F w))
    (ψ τ : ℝ) : (F (ray (π - ψ) τ)).re = (F (ray ψ τ)).re := by
  rw [ray_reflect, hF, conj_re]

/-- **`τ₀(π − ψ) = τ₀(ψ)`**, with the reflection and the agreement of the two `F`s needed only on
the open upper half-plane. If `F(−w̄) = conj F(w)` there and the gaps on the rays `ψ` and `π − ψ`
both tend to `0` at `0⁺`, they coincide on `(0, ∞)`, and so do their crossing times. For the
actual `F` the reflection is derived, not assumed: see `K0Input.F_reflect`, `K0Input.τ₀_reflect`.

v3-note: Takes the reflection as a hypothesis; for the actual `F` it is derived
(`K0Input.F_reflect`, `K0Input.τ₀_reflect`).

v3: lem:gap-monotone, l. 1512; l. 1587–1589 -/
theorem gap_eq_of_reflect_upper {g₁ g₂ : ℝ → ℝ} {ψ : ℝ} (H₁ : BesselGapInput g₁ ψ)
    (H₂ : BesselGapInput g₂ (π - ψ)) (hF : ∀ w : ℂ, 0 < w.im → H₂.F w = H₁.F w)
    (hsym : ∀ w : ℂ, 0 < w.im → H₁.F (-(starRingEnd ℂ) w) = starRingEnd ℂ (H₁.F w))
    (h₁ : Tendsto g₁ (𝓝[>] 0) (𝓝 0)) (h₂ : Tendsto g₂ (𝓝[>] 0) (𝓝 0)) :
    (∀ τ, 0 < τ → g₂ τ = g₁ τ) ∧ H₂.toGapHyp.τ₀ = H₁.toGapHyp.τ₀ := by
  have hd : ∀ τ, 0 < τ → HasDerivAt (fun τ ↦ g₂ τ - g₁ τ) 0 τ := by
    intro τ hτ
    have := (H₂.hasDerivAt τ hτ).sub (H₁.hasDerivAt τ hτ)
    have hr : (H₂.F (ray (π - ψ) τ)).re = (H₁.F (ray ψ τ)).re := by
      have hpos : 0 < (ray ψ τ).im := ray_im_pos H₁.ψ_pos H₁.ψ_lt hτ
      rw [hF _ (ray_im_pos H₂.ψ_pos H₂.ψ_lt hτ), ray_reflect, hsym _ hpos, conj_re]
    rwa [hr, sub_self] at this
  have hdiff : DifferentiableOn ℝ (fun τ ↦ g₂ τ - g₁ τ) (Ioi 0) := fun τ hτ ↦
    (hd τ hτ).differentiableAt.differentiableWithinAt
  have hd0 : (Ioi (0 : ℝ)).EqOn (deriv fun τ ↦ g₂ τ - g₁ τ) 0 := fun τ hτ ↦ (hd τ hτ).deriv
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    hdiff hd0
  have hlim : Tendsto (fun τ ↦ g₂ τ - g₁ τ) (𝓝[>] 0) (𝓝 0) := by simpa using h₂.sub h₁
  have hlimc : Tendsto (fun τ ↦ g₂ τ - g₁ τ) (𝓝[>] 0) (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hc τ hτ).symm)
  have hc0 : c = 0 := tendsto_nhds_unique hlimc hlim
  have heq : ∀ τ, 0 < τ → g₂ τ = g₁ τ := fun τ hτ ↦ by
    have := hc τ hτ; rw [hc0] at this; linarith
  refine ⟨heq, ?_⟩
  have h1 := H₂.toGapHyp.τ₀_spec
  rw [← H₁.toGapHyp.eq_one_iff h1.1, ← heq _ h1.1]
  exact h1.2.1

/-- `gap_eq_of_reflect_upper` with the hypotheses stated on all of `ℂ`.

v3-note: Takes the reflection as a hypothesis; for the actual `F` it is derived
(`K0Input.F_reflect`, `K0Input.τ₀_reflect`).

v3: lem:gap-monotone, l. 1512; l. 1587–1589 -/
theorem gap_eq_of_reflect {g₁ g₂ : ℝ → ℝ} {ψ : ℝ} (H₁ : BesselGapInput g₁ ψ)
    (H₂ : BesselGapInput g₂ (π - ψ)) (hF : H₂.F = H₁.F)
    (hsym : ∀ w, H₁.F (-(starRingEnd ℂ) w) = starRingEnd ℂ (H₁.F w))
    (h₁ : Tendsto g₁ (𝓝[>] 0) (𝓝 0)) (h₂ : Tendsto g₂ (𝓝[>] 0) (𝓝 0)) :
    (∀ τ, 0 < τ → g₂ τ = g₁ τ) ∧ H₂.toGapHyp.τ₀ = H₁.toGapHyp.τ₀ :=
  gap_eq_of_reflect_upper H₁ H₂ (fun w _ ↦ by rw [hF]) (fun w _ ↦ hsym w) h₁ h₂

/-! ### The classical facts about `K₀`

`BesselGapInput` assumes analytic consequences of the Bessel facts. `K0Input` assumes instead the
classical facts themselves, for abstract functions `K₀`, `I₀` (Mathlib has neither), and derives
the fields of `BesselGapInput` (`K0Input.toBesselGapInput`):

* `K₀` is holomorphic and zero-free on `ℂ ∖ (−∞, 0]` (DLMF 10.25, 10.42), `I₀` is entire and even,
  `K₀(x) > 0` and `I₀(x) ∈ ℝ` for `x > 0`;
* the continuation formula `K₀(ze^{−iπ}) = K₀(z) + iπI₀(z)` (DLMF 10.34.2), for `z` in the upper
  half-plane, where `ze^{−iπ} = −z`;
* the Wronskian `I₀′K₀ − I₀K₀′ = 1/z` (DLMF 10.28.2);
* `F = 1/(K₀(w)K₀(−w))` on the upper half-plane extends continuously to its closure with `F(0) = 0`
  (from `K₀(z) → ∞` as `z → 0`, DLMF 10.30.3, and the continuation formula on the real axis);
* `F(w) + (2i/π)w = O(1)` as `w → ∞` in the upper half-plane (from `K₀(z) ∼ √(π/2z) e^{−z}`,
  DLMF 10.40.2);
* `g` is the continuous lift of `(1/π) arg (K₀(we^{−iπ})/K₀(w))` along the ray with `g → 0` at
  `0⁺` (the definition of `g`, eq. `eq:gap`).

Derived: holomorphy of `F` and the boundary values `Re F(x) = |K₀(|x|) ± iπI₀(|x|)|^{−2} ≥ 0`
(by continuity, `eq_of_continuousWithinAt`); `dg/dτ = Re F/τ` (from the Wronskian and
`hasDerivAt_arg_lift`); the lower bound for `Re F` (asymptotics plus compactness); `g < 1` near
`0`; and `g > 1` somewhere (from `dg/dτ ≥ (2/π) sin ψ − O(1/τ)`, by the mean value theorem, without
the constant `1/2` of the paper's asymptotics; that constant is proved for the actual `K₀` in
`K3Atoms.BesselK0Gap`, `abs_gap_sub_le_besselK₀`). -/

/-- **A continuous argument is a branch of `log`.** If `γ` is continuous at `τ`, `γ(τ) ≠ 0`, and
`θ` is a continuous argument of `γ` near `τ` (`γ = |γ| e^{iθ}`), then
`θ(s) = θ(τ) + Im log (γ(s)/γ(τ))` near `τ`. -/
theorem eventually_eq_log_im_of_arg_lift {γ : ℝ → ℂ} {θ : ℝ → ℝ} {τ : ℝ}
    (hγc : ContinuousAt γ τ) (hγ0 : γ τ ≠ 0) (hθ : ContinuousAt θ τ)
    (hlift : ∀ᶠ s in 𝓝 τ, γ s = ‖γ s‖ * exp (θ s * I)) :
    ∀ᶠ s in 𝓝 τ, θ s = θ τ + (log (γ s / γ τ)).im := by
  have hne : ∀ᶠ s in 𝓝 τ, γ s ≠ 0 := hγc.eventually_ne hγ0
  have hnear : ∀ᶠ s in 𝓝 τ, |θ s - θ τ| < π := by
    have hc : ContinuousAt (fun s ↦ θ s - θ τ) τ := hθ.sub continuousAt_const
    have := hc.eventually (Metric.ball_mem_nhds ((fun s ↦ θ s - θ τ) τ) Real.pi_pos)
    filter_upwards [this] with s hs
    simpa [Real.dist_eq] using hs
  have hτ := hlift.self_of_nhds
  filter_upwards [hlift, hne, hnear] with s hs hs0 hsn
  rw [log_im]
  have hq : γ s / γ τ = ((‖γ s‖ / ‖γ τ‖ : ℝ) : ℂ) * (cos (θ s - θ τ) + sin (θ s - θ τ) * I) := by
    have h1 : γ s / γ τ = (‖γ s‖ * exp (θ s * I)) / (‖γ τ‖ * exp (θ τ * I)) := by
      rw [← hs, ← hτ]
    rw [h1, ← exp_mul_I]
    have : ((θ s : ℂ) - θ τ) * I = θ s * I - θ τ * I := by ring
    rw [this, Complex.exp_sub]
    have hn : (‖γ τ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hγ0)
    push_cast
    field_simp
  rw [hq, arg_ofReal_mul (div_pos (norm_pos_iff.mpr hs0) (norm_pos_iff.mpr hγ0))]
  rw [show cos (θ s - θ τ) + sin (θ s - θ τ) * I =
      Complex.cos ((θ s - θ τ : ℝ) : ℂ) + Complex.sin ((θ s - θ τ : ℝ) : ℂ) * I by push_cast; ring]
  rw [arg_cos_add_sin_mul_I ⟨by linarith [(abs_lt.mp hsn).1], by linarith [(abs_lt.mp hsn).2]⟩]
  ring

/-- **Derivative of a continuous argument.** If `γ` is differentiable at `τ`, `γ(τ) ≠ 0`, and `θ` is
a continuous argument of `γ` near `τ` (`γ = |γ| e^{iθ}`), then `θ′(τ) = Im (γ′(τ)/γ(τ))`. -/
theorem hasDerivAt_arg_lift {γ : ℝ → ℂ} {θ : ℝ → ℝ} {τ : ℝ} {γ' : ℂ} (hγ : HasDerivAt γ γ' τ)
    (hγ0 : γ τ ≠ 0) (hθ : ContinuousAt θ τ)
    (hlift : ∀ᶠ s in 𝓝 τ, γ s = ‖γ s‖ * exp (θ s * I)) :
    HasDerivAt θ (γ' / γ τ).im τ := by
  have heq := eventually_eq_log_im_of_arg_lift hγ.continuousAt hγ0 hθ hlift
  have hd : HasDerivAt (fun s ↦ γ s / γ τ) (γ' / γ τ) τ := hγ.div_const _
  have h1 : (fun s ↦ γ s / γ τ) τ ∈ slitPlane := by
    simp only [div_self hγ0]; exact one_mem_slitPlane
  have hlog := hd.clog_real h1
  simp only [div_self hγ0, div_one] at hlog
  have him : HasDerivAt (fun s ↦ (log (γ s / γ τ)).im) (γ' / γ τ).im τ := by
    have := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt τ hlog
    simpa [Function.comp_def] using this
  exact (him.const_add (θ τ)).congr_of_eventuallyEq heq

/-- **A continuous argument of a real-analytic function is real-analytic.** If `γ` is
real-analytic at `τ`, `γ(τ) ≠ 0`, and `θ` is a continuous argument of `γ` near `τ`, then `θ` is
real-analytic at `τ` (it is `θ(τ) + Im log (γ/γ(τ))` near `τ`). -/
theorem analyticAt_arg_lift {γ : ℝ → ℂ} {θ : ℝ → ℝ} {τ : ℝ} (hγ : AnalyticAt ℝ γ τ)
    (hγ0 : γ τ ≠ 0) (hθ : ContinuousAt θ τ)
    (hlift : ∀ᶠ s in 𝓝 τ, γ s = ‖γ s‖ * exp (θ s * I)) :
    AnalyticAt ℝ θ τ := by
  have heq := eventually_eq_log_im_of_arg_lift hγ.continuousAt hγ0 hθ hlift
  have h1 : γ τ / γ τ ∈ slitPlane := by rw [div_self hγ0]; exact one_mem_slitPlane
  have hlog : AnalyticAt ℝ (fun s ↦ log (γ s / γ τ)) τ :=
    AnalyticAt.comp (g := log) (f := fun s ↦ γ s / γ τ)
      ((analyticAt_clog h1).restrictScalars (𝕜 := ℝ)) (hγ.div analyticAt_const hγ0)
  have him : AnalyticAt ℝ (fun s ↦ (log (γ s / γ τ)).im) τ :=
    Complex.imCLM.analyticAt _ |>.comp hlog
  exact (analyticAt_const.add him).congr (heq.mono fun s hs ↦ hs.symm)

theorem mem_slitPlane_of_im_pos {z : ℂ} (h : 0 < z.im) : z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr h.ne')

theorem conj_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : starRingEnd ℂ z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢; simpa using hz

theorem neg_mem_slitPlane_of_im_pos {z : ℂ} (h : 0 < z.im) : -z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (by simp only [neg_im, ne_eq, neg_eq_zero]; exact h.ne'))

/-- **Boundary values by continuity.** If `F` is continuous on the closed upper half-plane at the
real point `x`, `G` is continuous at `x`, and `F = G` on the open half-plane, then `F x = G x`. -/
theorem eq_of_continuousWithinAt {F G : ℂ → ℂ} (x : ℝ)
    (hF : ContinuousWithinAt F {w | 0 ≤ w.im} x) (hG : ContinuousAt G x)
    (heq : ∀ w : ℂ, 0 < w.im → F w = G w) : F x = G x := by
  have hcl : (x : ℂ) ∈ closure {w : ℂ | 0 < w.im} := by
    rw [closure_setOfPred_lt_im]; simp
  have := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have h1 : Tendsto F (𝓝[{w | 0 < w.im}] x) (𝓝 (F x)) :=
    (hF.mono (show {w : ℂ | 0 < w.im} ⊆ {w | 0 ≤ w.im} from
      fun w (hw : 0 < w.im) ↦ show 0 ≤ w.im from le_of_lt hw)).tendsto
  have h2 : Tendsto F (𝓝[{w | 0 < w.im}] x) (𝓝 (G x)) :=
    (hG.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun w hw ↦ (heq w hw).symm)
  exact tendsto_nhds_unique h1 h2

theorem norm_ray {ψ τ : ℝ} (hτ : 0 < τ) : ‖ray ψ τ‖ = τ := by
  rw [ray, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hτ.le]

theorem hasDerivAt_ray (ψ τ : ℝ) : HasDerivAt (ray ψ) (exp (ψ * I)) τ := by
  have := ((hasDerivAt_id τ).ofReal_comp).mul_const (exp (ψ * I))
  have hr : ray ψ = fun y : ℝ ↦ (y : ℂ) * exp (ψ * I) := rfl
  rw [hr]; simpa using this

/-- The classical facts about `K₀` used in the proof of Lemma `lem:gap-monotone` (see the section
docstring), for the gap `g` along the ray of angle `ψ ∈ (0, π)`.

v3-note: The fields are DLMF facts true of the principal-branch `K₀`, `I₀`. All are proved for
`Complex.besselK₀`, `Complex.besselI 0`, `F := gapF`: all but `lift`, `g_cont`, `g_zero` in
`K3Atoms.BesselK0Input` (`K0Input.ofBessel`), and the existence of a gap `g` with those three in
`K3Atoms.BesselK0Gap` (`exists_gap_lift`, `K0Input.gap_monotone_besselK₀'`, which also gives the
asymptote with the constant `1/2` and real-analyticity of `g`).

v3: lem:gap-monotone, l. 1512; eq:gap, l. 1448 -/
structure K0Input (g : ℝ → ℝ) (ψ : ℝ) where
  ψ_pos : 0 < ψ
  ψ_lt : ψ < π
  /-- The function `K₀`. -/
  K0 : ℂ → ℂ
  /-- The function `I₀`. -/
  I0 : ℂ → ℂ
  /-- `K₀` is holomorphic on `|arg z| < π`. -/
  K0_diff : DifferentiableOn ℂ K0 slitPlane
  /-- `I₀` is entire. -/
  I0_diff : Differentiable ℂ I0
  /-- `K₀` has no zeros in `|arg z| < π`. -/
  K0_ne_zero : ∀ z ∈ slitPlane, K0 z ≠ 0
  /-- `K₀(x) > 0` for `x > 0`. -/
  K0_pos : ∀ x : ℝ, 0 < x → (K0 x).im = 0 ∧ 0 < (K0 x).re
  /-- `I₀` is real on the real axis and even. -/
  I0_real : ∀ x : ℝ, (I0 x).im = 0
  I0_even : ∀ z, I0 (-z) = I0 z
  /-- The continuation formula `K₀(ze^{−iπ}) = K₀(z) + iπI₀(z)`, `Im z > 0`. -/
  continuation : ∀ w : ℂ, 0 < w.im → K0 (-w) = K0 w + π * I * I0 w
  /-- The Wronskian `I₀′K₀ − I₀K₀′ = 1/z`. -/
  wronskian : ∀ z ∈ slitPlane, deriv I0 z * K0 z - I0 z * deriv K0 z = 1 / z
  /-- `F = 1/(K₀(w)K₀(we^{−iπ}))` on the upper half-plane. -/
  F : ℂ → ℂ
  F_eq : ∀ w : ℂ, 0 < w.im → F w = 1 / (K0 w * K0 (-w))
  /-- `F` is continuous on the closed half-plane, with `F(0) = 0`. -/
  F_cont : ContinuousOn F {w | 0 ≤ w.im}
  F_zero : F 0 = 0
  /-- `F(w) = −(2i/π)w + O(1)` as `w → ∞` in the upper half-plane. -/
  F_asymp : ∃ C R : ℝ, ∀ w : ℂ, 0 < w.im → R ≤ ‖w‖ → ‖F w + 2 * I / π * w‖ ≤ C
  /-- `g` is a continuous lift of `(1/π) arg (K₀(we^{−iπ})/K₀(w))` along the ray. -/
  lift : ∀ τ : ℝ, 0 < τ → K0 (-ray ψ τ) / K0 (ray ψ τ) =
    ‖K0 (-ray ψ τ) / K0 (ray ψ τ)‖ * exp ((π * g τ : ℝ) * I)
  g_cont : ContinuousOn g (Ioi 0)
  /-- normalised by `g → 0` at `0⁺`. -/
  g_zero : Tendsto g (𝓝[>] 0) (𝓝 0)

namespace K0Input

variable {g : ℝ → ℝ} {ψ : ℝ} (H : K0Input g ψ)
include H

theorem K0_diffAt {z : ℂ} (hz : z ∈ slitPlane) : DifferentiableAt ℂ H.K0 z :=
  H.K0_diff.differentiableAt (isOpen_slitPlane.mem_nhds hz)

/-- `F` is holomorphic on the open upper half-plane.

v3: l. 1535–1538 -/
theorem differentiableOn_F : DifferentiableOn ℂ H.F {w | 0 < w.im} := by
  have hG : DifferentiableOn ℂ (fun w ↦ 1 / (H.K0 w * H.K0 (-w))) {w | 0 < w.im} := by
    intro w (hw : 0 < w.im)
    have h1 := H.K0_diffAt (mem_slitPlane_of_im_pos hw)
    have h2 : DifferentiableAt ℂ (fun w ↦ H.K0 (-w)) w :=
      (H.K0_diffAt (neg_mem_slitPlane_of_im_pos hw)).comp w differentiableAt_id.neg
    exact ((differentiableAt_const _).div (h1.mul h2) (mul_ne_zero
      (H.K0_ne_zero _ (mem_slitPlane_of_im_pos hw))
      (H.K0_ne_zero _ (neg_mem_slitPlane_of_im_pos hw)))).differentiableWithinAt
  exact hG.congr fun w hw ↦ H.F_eq w hw

theorem diffContOnCl : DiffContOnCl ℂ H.F {z | 0 < z.im} :=
  ⟨H.differentiableOn_F, by rw [closure_setOfPred_lt_im]; exact H.F_cont⟩

/-- **The boundary values**: `Re F(x) = |K₀(|x|) ± iπI₀(|x|)|^{−2} ≥ 0` on `ℝ ∖ 0`, and
`F(0) = 0`.

v3: l. 1538–1540 -/
theorem boundary (x : ℝ) : 0 ≤ (H.F x).re := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · -- negative axis: `F(x) = 1/((K₀(−x) − iπI₀(x)) K₀(−x))`
    have hnx : (0 : ℝ) < -x := by linarith
    have hneg : -(x : ℂ) = ((-x : ℝ) : ℂ) := by push_cast; ring
    have hmem : -(x : ℂ) ∈ slitPlane := by rw [hneg]; exact ofReal_mem_slitPlane.mpr hnx
    obtain ⟨hk0, hk⟩ := H.K0_pos (-x) hnx
    have hKx : H.K0 (-(x : ℂ)) = ((H.K0 ((-x : ℝ) : ℂ)).re : ℂ) := by
      rw [hneg]; exact Complex.ext (by rw [ofReal_re]) (by rw [ofReal_im]; exact hk0)
    have hIx : H.I0 x = ((H.I0 x).re : ℂ) :=
      Complex.ext (by rw [ofReal_re]) (by rw [ofReal_im]; exact H.I0_real x)
    generalize (H.K0 ((-x : ℝ) : ℂ)).re = k at hKx hk
    generalize (H.I0 x).re = j at hIx
    have hden : (H.K0 (-(x : ℂ)) - π * I * H.I0 x) * H.K0 (-(x : ℂ)) ≠ 0 := by
      rw [hKx, hIx]
      apply mul_ne_zero
      · intro h; have := congrArg re h; simp at this; linarith
      · exact_mod_cast hk.ne'
    have hc1 : ContinuousAt (fun w : ℂ ↦ H.K0 (-w)) (x : ℂ) :=
      ContinuousAt.comp_of_eq (g := H.K0) (f := fun w : ℂ ↦ -w) (H.K0_diffAt hmem).continuousAt
        continuousAt_neg rfl
    have hc2 : ContinuousAt (fun w : ℂ ↦ (π : ℂ) * I * H.I0 w) (x : ℂ) :=
      continuousAt_const.mul H.I0_diff.continuous.continuousAt
    have hc3 : ContinuousAt (fun w : ℂ ↦ (H.K0 (-w) - π * I * H.I0 w) * H.K0 (-w)) (x : ℂ) :=
      (hc1.sub hc2).mul hc1
    have hGc : ContinuousAt (fun w : ℂ ↦ 1 / ((H.K0 (-w) - π * I * H.I0 w) * H.K0 (-w)))
        (x : ℂ) := ContinuousAt.div (f := fun _ ↦ (1 : ℂ)) continuousAt_const hc3 hden
    have heq := eq_of_continuousWithinAt x (H.F_cont x (by simp)) hGc fun w hw ↦ by
      have hc : H.K0 w = H.K0 (-w) - π * I * H.I0 w := by rw [H.continuation w hw]; ring
      rw [H.F_eq w hw, hc]
    rw [heq]
    rw [hKx, hIx]
    have e : (1 : ℂ) / (((k : ℂ) - π * I * (j : ℂ)) * (k : ℂ)) =
        1 / ((k : ℂ) * ((k : ℂ) + π * ((-j : ℝ) : ℂ) * I)) := by
      push_cast; ring
    rw [e]
    exact (re_boundary k (-j) hk).2.le
  · simp [H.F_zero]
  · -- positive axis: `F(x) = 1/(K₀(x)(K₀(x) + iπI₀(x)))`
    have hmem : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx
    obtain ⟨hk0, hk⟩ := H.K0_pos x hx
    have hKx : H.K0 x = ((H.K0 x).re : ℂ) :=
      Complex.ext (by rw [ofReal_re]) (by rw [ofReal_im]; exact hk0)
    have hIx : H.I0 x = ((H.I0 x).re : ℂ) :=
      Complex.ext (by rw [ofReal_re]) (by rw [ofReal_im]; exact H.I0_real x)
    generalize (H.K0 x).re = k at hKx hk
    generalize (H.I0 x).re = j at hIx
    have hden : H.K0 x * (H.K0 x + π * I * H.I0 x) ≠ 0 := by
      rw [hKx, hIx]
      apply mul_ne_zero
      · exact_mod_cast hk.ne'
      · intro h; have := congrArg re h; simp at this; linarith
    have hc1 : ContinuousAt H.K0 (x : ℂ) := (H.K0_diffAt hmem).continuousAt
    have hc2 : ContinuousAt (fun w : ℂ ↦ (π : ℂ) * I * H.I0 w) (x : ℂ) :=
      continuousAt_const.mul H.I0_diff.continuous.continuousAt
    have hc3 : ContinuousAt (fun w : ℂ ↦ H.K0 w * (H.K0 w + π * I * H.I0 w)) (x : ℂ) :=
      hc1.mul (hc1.add hc2)
    have hGc : ContinuousAt (fun w : ℂ ↦ 1 / (H.K0 w * (H.K0 w + π * I * H.I0 w))) (x : ℂ) :=
      ContinuousAt.div (f := fun _ ↦ (1 : ℂ)) continuousAt_const hc3 hden
    have heq := eq_of_continuousWithinAt x (H.F_cont x (by simp)) hGc fun w hw ↦ by
      rw [H.F_eq w hw, H.continuation w hw]
    rw [heq]
    rw [hKx, hIx]
    have e : (1 : ℂ) / ((k : ℂ) * ((k : ℂ) + π * I * (j : ℂ))) =
        1 / ((k : ℂ) * ((k : ℂ) + π * (j : ℂ) * I)) := by ring
    rw [e]
    exact (re_boundary k j hk).2.le

/-- **`dg/dτ = Re F(τe^{iψ})/τ`**, from the Wronskian.

v3: l. 1528–1534 -/
theorem hasDerivAt (τ : ℝ) (hτ : 0 < τ) : HasDerivAt g ((H.F (ray ψ τ)).re / τ) τ := by
  set w := ray ψ τ with hw
  have hwim : 0 < w.im := ray_im_pos H.ψ_pos H.ψ_lt hτ
  have hK : H.K0 w ≠ 0 := H.K0_ne_zero _ (mem_slitPlane_of_im_pos hwim)
  have hKn : H.K0 (-w) ≠ 0 := H.K0_ne_zero _ (neg_mem_slitPlane_of_im_pos hwim)
  -- `ρ = K₀(−z)/K₀(z) = 1 + iπ I₀/K₀` near `w`
  set ρ : ℂ → ℂ := fun z ↦ H.K0 (-z) / H.K0 z with hρ
  have hKd : HasDerivAt H.K0 (deriv H.K0 w) w :=
    (H.K0_diffAt (mem_slitPlane_of_im_pos hwim)).hasDerivAt
  have hId : HasDerivAt H.I0 (deriv H.I0 w) w := (H.I0_diff w).hasDerivAt
  have hρd : HasDerivAt ρ (π * I * (1 / w) / H.K0 w ^ 2) w := by
    have h1 := ((hId.div hKd hK).const_mul (π * I)).const_add 1
    rw [mul_div_assoc', H.wronskian w (mem_slitPlane_of_im_pos hwim)] at h1
    refine h1.congr_of_eventuallyEq ?_
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
    filter_upwards [hopen.mem_nhds hwim] with z (hz : 0 < z.im)
    have hKz : H.K0 z ≠ 0 := H.K0_ne_zero _ (mem_slitPlane_of_im_pos hz)
    simp only [hρ, H.continuation z hz, Pi.div_apply]
    field_simp
  have hγ := hρd.comp τ (hasDerivAt_ray ψ τ)
  have hθc : ContinuousAt (fun s ↦ π * g s) τ :=
    continuousAt_const.mul (H.g_cont.continuousAt (Ioi_mem_nhds hτ))
  have hlift : ∀ᶠ s in 𝓝 τ, (ρ ∘ ray ψ) s = ‖(ρ ∘ ray ψ) s‖ * exp ((π * g s : ℝ) * I) := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs using H.lift s hs
  have hθ := hasDerivAt_arg_lift hγ (div_ne_zero hKn hK) hθc hlift
  have hg := hθ.const_mul (1 / π)
  have hfun : (fun s ↦ 1 / π * (π * g s)) = g := by
    funext s; field_simp
  rw [hfun] at hg
  convert hg using 1
  -- the value: `Im (ρ′ e^{iψ}/ρ)/π = Re F/τ`
  have hτ0 : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have he : exp (ψ * I) ≠ 0 := Complex.exp_ne_zero _
  have hwe : w = τ * exp (ψ * I) := rfl
  have hw0 : w ≠ 0 := by rw [hwe]; exact mul_ne_zero hτ0 he
  have hval : π * I * (1 / w) / H.K0 w ^ 2 * exp (ψ * I) / ρ w =
      ((π / τ : ℝ) : ℂ) * (I * H.F w) := by
    rw [H.F_eq w hwim, hρ]
    simp only
    rw [hwe] at hK hKn ⊢
    push_cast
    field_simp
  have hρw : (ρ ∘ ray ψ) τ = ρ w := rfl
  rw [hρw, hval, im_ofReal_mul, I_mul_im]
  field_simp

/-- `g < 1` near `0⁺`.

v3: l. 1549–1550 -/
theorem small : ∃ ε, 0 < ε ∧ g ε < 1 := by
  obtain ⟨ε, h1, h2⟩ := ((H.g_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
    self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

theorem re_F_ge {C R : ℝ} (hCR : ∀ w : ℂ, 0 < w.im → R ≤ ‖w‖ → ‖H.F w + 2 * I / π * w‖ ≤ C)
    {w : ℂ} (hw : 0 < w.im) (hR : R ≤ ‖w‖) : 2 / π * w.im - C ≤ (H.F w).re := by
  have hsplit : (H.F w).re = (H.F w + 2 * I / π * w).re + 2 / π * w.im := by
    have : 2 * I / π * w = ((2 / π : ℝ) : ℂ) * (I * w) := by push_cast; ring
    rw [add_re, this, re_ofReal_mul, I_mul_re]; ring
  have := (re_le_norm (H.F w + 2 * I / π * w)).trans (hCR w hw hR)
  have h2 := neg_le_of_abs_le ((abs_re_le_norm _).trans (hCR w hw hR))
  linarith

/-- `Re F` is bounded below on the half-plane (asymptotics outside a half-disc, compactness
inside).

v3: l. 1540–1545 -/
theorem bounded_below : ∃ C, ∀ z : ℂ, 0 < z.im → -C ≤ (H.F z).re := by
  obtain ⟨C, R, hCR⟩ := H.F_asymp
  have hK : IsCompact ({w : ℂ | 0 ≤ w.im} ∩ Metric.closedBall 0 R) :=
    (isCompact_closedBall 0 R).inter_left (isClosed_le continuous_const continuous_im)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (H.F_cont.mono Set.inter_subset_left)
  refine ⟨max B (|C|), fun z hz ↦ ?_⟩
  by_cases hR : R ≤ ‖z‖
  · have h1 := H.re_F_ge hCR hz hR
    have h2 : 0 ≤ 2 / π * z.im := by positivity
    have h3 := le_abs_self C
    have h4 := le_max_right B (|C|)
    linarith
  · have hz' : z ∈ {w : ℂ | 0 ≤ w.im} ∩ Metric.closedBall 0 R :=
      ⟨le_of_lt hz, by rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩
    have h1 := hB z hz'
    have h2 := neg_le_of_abs_le ((abs_re_le_norm (H.F z)).trans h1)
    have h4 := le_max_left B (|C|)
    linarith

/-- `g > 1` somewhere: `dg/dτ ≥ (1/π) sin ψ` for large `τ`, by the asymptotics of `F`.

v3: l. 1550–1553; l. 1586–1587 -/
theorem large : ∃ T, 0 < T ∧ 1 < g T := by
  obtain ⟨C, R, hCR⟩ := H.F_asymp
  set sψ := Real.sin ψ
  have hs : 0 < sψ := Real.sin_pos_of_pos_of_lt_pi H.ψ_pos H.ψ_lt
  set T₀ := max R (π * |C| / sψ) + 1 with hT₀
  have hT₀pos : 0 < T₀ := by
    have : 0 ≤ π * |C| / sψ := by positivity
    have := le_max_right R (π * |C| / sψ)
    linarith
  -- the derivative bound on `[T₀, ∞)`
  have hder : ∀ x ∈ interior (Ici T₀), sψ / π ≤ deriv g x := by
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans hT₀pos hx
    rw [(H.hasDerivAt x hx0).deriv]
    have hR : R ≤ ‖ray ψ x‖ := by
      rw [norm_ray hx0]; have := le_max_left R (π * |C| / sψ); linarith [hT₀]
    have h1 := H.re_F_ge hCR (ray_im_pos H.ψ_pos H.ψ_lt hx0) hR
    rw [ray_im] at h1
    have hxC : π * |C| / sψ ≤ x := by have := le_max_right R (π * |C| / sψ); linarith [hT₀]
    have hCx : |C| ≤ x * sψ / π := by
      rw [div_le_iff₀ hs] at hxC; rw [le_div_iff₀ Real.pi_pos]; linarith
    rw [le_div_iff₀ hx0]
    have := le_abs_self C
    have hπ := Real.pi_pos
    have e1 : 2 / π * (x * sψ) = 2 * (x * sψ / π) := by ring
    have e2 : sψ / π * x = x * sψ / π := by ring
    linarith
  have hcont : ContinuousOn g (Ici T₀) := H.g_cont.mono fun x hx ↦ lt_of_lt_of_le hT₀pos hx
  have hdiff : DifferentiableOn ℝ g (interior (Ici T₀)) := by
    rw [interior_Ici]
    exact fun x hx ↦ (H.hasDerivAt x (lt_trans hT₀pos hx)).differentiableAt.differentiableWithinAt
  have hmvt := (convex_Ici T₀).mul_sub_le_image_sub_of_le_deriv hcont hdiff hder
  set T := T₀ + π / sψ * (|1 - g T₀| + 1)
  have hTT : T₀ ≤ T := by
    have : 0 ≤ π / sψ * (|1 - g T₀| + 1) := by positivity
    linarith
  have h := hmvt T₀ (Set.mem_Ici.mpr le_rfl) T hTT hTT
  have hcalc : sψ / π * (T - T₀) = |1 - g T₀| + 1 := by
    simp only [T]; field_simp; ring
  rw [hcalc] at h
  refine ⟨T, lt_of_lt_of_le hT₀pos hTT, ?_⟩
  have := le_abs_self (1 - g T₀)
  linarith

/-- **The inputs of `BesselGapInput`, derived from the classical facts about `K₀`.** -/
def toBesselGapInput : BesselGapInput g ψ where
  F := H.F
  ψ_pos := H.ψ_pos
  ψ_lt := H.ψ_lt
  diffContOnCl := H.diffContOnCl
  boundary := H.boundary
  bounded_below := H.bounded_below
  hasDerivAt := H.hasDerivAt
  small := H.small
  large := H.large

/-- **Lemma `lem:gap-monotone`, unique transversal crossing, from the classical facts about `K₀`**:
`g` is strictly increasing on `(0, ∞)` and crosses `1` exactly once, transversally.

v3: lem:gap-monotone, l. 1512 -/
theorem gap_monotone : StrictMonoOn g (Ioi 0) ∧
    ∃! τ₀, 0 < τ₀ ∧ g τ₀ = 1 ∧ (∀ τ, 0 < τ → τ < τ₀ → g τ < 1) ∧ (∀ τ, τ₀ < τ → 1 < g τ) ∧
      0 < deriv g τ₀ :=
  ⟨H.toBesselGapInput.toGapHyp.strictMonoOn, H.toBesselGapInput.toGapHyp.exists_unique_crossing⟩

/-- **Prop. `prop:P1-entry`(2)** from the classical facts about `K₀`.

v3: prop:P1-entry, l. 1619 -/
theorem entry_time_t {m : ℝ} (hm : 0 < m) :
    ∀ t, 0 < t → ((g (2 * m * t) = 1 ↔ t = H.toBesselGapInput.toGapHyp.τ₀ / (2 * m)) ∧
      (1 < g (2 * m * t) ↔ H.toBesselGapInput.toGapHyp.τ₀ / (2 * m) < t)) :=
  H.toBesselGapInput.entry_time_t hm

/-- **Prop. `prop:prod-entry` / Lemma `lem:prod-path`** from the classical facts about `K₀`.

v3-note: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases
normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is
`ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region
bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.

v3: prop:prod-entry, l. 2047; lem:prod-path, l. 1824 -/
theorem resonance_single_wall {γ₁ γ₂ : ℝ → ℝ} (h₁ : γ₁ = g) (h₂ : γ₂ = g) :
    {τ | 0 < τ ∧ (γ₁ τ = 1 ∨ γ₂ τ = 1)} = {H.toBesselGapInput.toGapHyp.τ₀} ∧
      {τ | 0 < τ ∧ 1 < γ₁ τ ∧ 1 < γ₂ τ} = Ioi H.toBesselGapInput.toGapHyp.τ₀ :=
  H.toBesselGapInput.resonance_single_wall h₁ h₂

/-! #### The reflection `F(−w̄) = conj F(w)`, derived -/

/-- **Schwarz reflection for `K₀`**: `K₀(z̄) = conj K₀(z)` on `|arg z| < π`. Both sides are
holomorphic on the (connected) slit plane and agree on `(0, ∞)`, where `K₀` is real
(`K0_pos`), so they agree everywhere by the identity theorem
(`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`).

v3: l. 1587–1589 -/
theorem K0_reflect : ∀ z ∈ slitPlane, H.K0 (starRingEnd ℂ z) = starRingEnd ℂ (H.K0 z) := by
  set G : ℂ → ℂ := starRingEnd ℂ ∘ H.K0 ∘ starRingEnd ℂ with hGdef
  have hG : DifferentiableOn ℂ G slitPlane := by
    intro z hz
    have h1 : DifferentiableAt ℂ H.K0 (starRingEnd ℂ z) := H.K0_diffAt (conj_mem_slitPlane hz)
    have := h1.conj_conj
    simp only [RCLike.conj_conj] at this
    exact this.differentiableWithinAt
  have hpre : IsPreconnected slitPlane :=
    (starConvex_one_slitPlane.isPathConnected
      (by simp [mem_slitPlane_iff])).isConnected.isPreconnected
  have heq : EqOn H.K0 G slitPlane := by
    refine (H.K0_diff.analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_frequently_eq
      (hG.analyticOnNhd isOpen_slitPlane) hpre (z₀ := 1) (by simp [mem_slitPlane_iff]) ?_
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), H.K0 x = G x := by
      have : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds one_pos
      filter_upwards [nhdsWithin_le_nhds this] with x hx
      simp only [hGdef, Function.comp_apply, conj_ofReal]
      apply Complex.ext <;> simp [(H.K0_pos x hx).1]
    have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (continuous_ofReal.tendsto (1 : ℝ))
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa [Complex.ofReal_eq_one] using hx
    exact ht.frequently hev.frequently
  intro z hz
  have := heq (conj_mem_slitPlane hz)
  simp only [hGdef, Function.comp_apply, RCLike.conj_conj] at this
  rw [this]

/-- **`F(−w̄) = conj F(w)`** on the open upper half-plane, derived from `K0_reflect` and `F_eq`
(not an extra input).

v3: l. 1587–1589 -/
theorem F_reflect : ∀ w : ℂ, 0 < w.im →
    H.F (-(starRingEnd ℂ) w) = starRingEnd ℂ (H.F w) := by
  intro w hw
  have hw' : 0 < (-(starRingEnd ℂ) w).im := by simpa using hw
  rw [H.F_eq _ hw', H.F_eq _ hw, neg_neg, map_div₀, map_one, map_mul,
    ← H.K0_reflect _ (mem_slitPlane_of_im_pos hw),
    ← H.K0_reflect _ (neg_mem_slitPlane_of_im_pos hw), map_neg]
  ring_nf

end K0Input

/-- **`τ₀(π − ψ) = τ₀(ψ)` from the classical facts about `K₀`** (the symmetry of
Lemma `lem:gap-monotone`): for the same `K₀`, the gaps on the rays
`ψ` and `π − ψ` coincide on `(0, ∞)`, and so do the crossing times. The reflection is
`K0Input.F_reflect`, and `g → 0` at `0⁺` is the field `g_zero`.

v3: lem:gap-monotone, l. 1512; l. 1587–1589 -/
theorem K0Input.τ₀_reflect {g₁ g₂ : ℝ → ℝ} {ψ : ℝ} (H₁ : K0Input g₁ ψ) (H₂ : K0Input g₂ (π - ψ))
    (hK : H₂.K0 = H₁.K0) :
    (∀ τ, 0 < τ → g₂ τ = g₁ τ) ∧
      H₂.toBesselGapInput.toGapHyp.τ₀ = H₁.toBesselGapInput.toGapHyp.τ₀ :=
  gap_eq_of_reflect_upper H₁.toBesselGapInput H₂.toBesselGapInput
    (fun w hw ↦ by
      change H₂.F w = H₁.F w
      rw [H₂.F_eq w hw, H₁.F_eq w hw, hK])
    H₁.F_reflect H₁.g_zero H₂.g_zero

end K3Atoms.GapMonotone
