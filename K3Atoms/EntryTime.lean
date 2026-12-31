module

public import Mathlib

/-!
# The exact entry time on `ℙ¹` and the single wall of `ℙ¹ × ℙ¹` at resonance

Supports, in arXiv:2608.12191 (v3), Prop. `prop:P1-entry`(2) (the exact `t₀`, unique and
transversal) and Prop. `prop:prod-entry` with
Lemma `lem:prod-path` (one wall time at resonance, two for `ε ≠ 0`).

The analytic input is taken as a hypothesis (Mathlib has no complex Bessel `K₀`): along a ray,
the lifted gap `g` of `ℙ¹`, as a function of `τ = |w| = 2mt`, satisfies
`dg/dτ = Re F(w)/τ` with `Re F > 0` (minimum principle for `F = 1/(K₀(w)K₀(we^{−iπ}))`),
`g → 0` as `τ → 0⁺` (or merely `g < 1` near `0`), and `g > 1` somewhere (from
`g = (2/π) Im w + 1/2 + O(1/τ)`).

## Main definitions

* `GapHyp`: these analytic inputs, as fields;
* `GapHyp.τ₀`: the crossing time.

## Main results

From the fields of `GapHyp`:

* `GapHyp.strictMonoOn`: `g` is strictly increasing on `(0, ∞)`;
* `GapHyp.exists_unique_crossing`: there is a unique `τ₀ > 0` with `g(τ₀) = 1`; `g < 1` before
  it, `g > 1` after it, and `g′(τ₀) = Re F(τ₀)/τ₀ > 0` (transversal crossing);
* `entry_time_t`: in the path parameter `t = τ/(2m)`, `t₀ = τ₀/(2m)`;
* `resonance_single_wall`: for `ℙ¹ × ℙ¹` at resonance (`γ₁ ≡ γ₂ ≡ g`, a hypothesis here, derived
  from eq. `eq:prodZ` in `K3Atoms.ProdResonance`), all line-sheaf walls
  `{γ₁ = 1} ∪ {γ₂ = 1}` occur at the single time `τ₀`, and the selection region
  `{γ₁ > 1, γ₂ > 1}` is entered exactly at `τ₀` and never left;
* `detuned_two_walls`: for `ε ≠ 0` (two gap functions, each satisfying `GapHyp`), the walls occur
  exactly at the two crossing times, and the selection region is `τ > max(τ₀⁽¹⁾, τ₀⁽²⁾)`.

## References

* arXiv:2608.12191 (v3), Props. `prop:P1-entry`, `prop:prod-entry`, Lemma `lem:prod-path`
-/

@[expose] public section

namespace K3Atoms.EntryTime

open Set Filter Topology

/-- The analytic input for a lifted gap `g(τ)` on `τ > 0` (see the module docstring).

v3: lem:gap-monotone, l. 1512 -/
structure GapHyp (g : ℝ → ℝ) where
  /-- `Re F(w)` along the ray, as a function of `τ = |w|`. -/
  ReF : ℝ → ℝ
  /-- `dg/dτ = Re F/τ`. -/
  hasDerivAt : ∀ τ, 0 < τ → HasDerivAt g (ReF τ / τ) τ
  /-- `Re F > 0` on the open ray (minimum principle). -/
  ReF_pos : ∀ τ, 0 < τ → 0 < ReF τ
  /-- `g < 1` near `τ = 0⁺` (from `g → 0⁺`). -/
  small : ∃ ε, 0 < ε ∧ g ε < 1
  /-- `g > 1` somewhere (from `g ~ (2/π) Im w + 1/2`). -/
  large : ∃ T, 0 < T ∧ 1 < g T

namespace GapHyp

variable {g : ℝ → ℝ} (H : GapHyp g)
include H

theorem continuousOn : ContinuousOn g (Ioi 0) := fun τ hτ ↦
  (H.hasDerivAt τ hτ).continuousAt.continuousWithinAt

/-- **`g` is strictly increasing** on `(0, ∞)`.

v3: lem:gap-monotone, l. 1512 -/
theorem strictMonoOn : StrictMonoOn g (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) H.continuousOn
  intro τ hτ
  rw [interior_Ioi] at hτ
  rw [(H.hasDerivAt τ hτ).deriv]
  exact div_pos (H.ReF_pos τ hτ) hτ

/-- **Unique transversal crossing.** There is exactly one `τ₀ > 0` with `g(τ₀) = 1`; `g < 1` on
`(0, τ₀)`, `g > 1` on `(τ₀, ∞)`, and `g′(τ₀) > 0`.

v3: lem:gap-monotone, l. 1512 -/
theorem exists_unique_crossing :
    ∃! τ₀, 0 < τ₀ ∧ g τ₀ = 1 ∧ (∀ τ, 0 < τ → τ < τ₀ → g τ < 1) ∧ (∀ τ, τ₀ < τ → 1 < g τ) ∧
      0 < deriv g τ₀ := by
  obtain ⟨ε, hε, hgε⟩ := H.small
  obtain ⟨T, hT, hgT⟩ := H.large
  have hεT : ε < T := by
    by_contra h
    push Not at h
    have := H.strictMonoOn.monotoneOn hT hε h
    linarith
  -- intermediate value theorem on `[ε, T]`
  have hcont : ContinuousOn g (Icc ε T) :=
    H.continuousOn.mono fun x hx ↦ lt_of_lt_of_le hε hx.1
  obtain ⟨τ₀, hτ₀, hg₀⟩ := intermediate_value_Icc hεT.le hcont ⟨hgε.le, hgT.le⟩
  have hpos : 0 < τ₀ := lt_of_lt_of_le hε hτ₀.1
  have hmono := H.strictMonoOn
  refine ⟨τ₀, ⟨hpos, hg₀, fun τ hτ hlt ↦ ?_, fun τ hlt ↦ ?_, ?_⟩, ?_⟩
  · rw [← hg₀]; exact hmono hτ hpos hlt
  · rw [← hg₀]; exact hmono hpos (hpos.trans hlt) hlt
  · rw [(H.hasDerivAt τ₀ hpos).deriv]; exact div_pos (H.ReF_pos τ₀ hpos) hpos
  · rintro τ ⟨hτ, hgτ, -⟩
    exact hmono.injOn hτ hpos (hgτ.trans hg₀.symm)

/-- The crossing time `τ₀`.

v3: lem:gap-monotone, l. 1512 -/
noncomputable def τ₀ : ℝ := H.exists_unique_crossing.exists.choose

theorem τ₀_spec : 0 < H.τ₀ ∧ g H.τ₀ = 1 ∧ (∀ τ, 0 < τ → τ < H.τ₀ → g τ < 1) ∧
    (∀ τ, H.τ₀ < τ → 1 < g τ) ∧ 0 < deriv g H.τ₀ :=
  H.exists_unique_crossing.exists.choose_spec

/-- On `τ > 0`, `g(τ) = 1` iff `τ = τ₀`. -/
theorem eq_one_iff {τ : ℝ} (hτ : 0 < τ) : g τ = 1 ↔ τ = H.τ₀ := by
  obtain ⟨h0, h1, hlt, hgt, -⟩ := H.τ₀_spec
  constructor
  · intro h
    rcases lt_trichotomy τ H.τ₀ with h' | h' | h'
    · linarith [hlt τ hτ h']
    · exact h'
    · linarith [hgt τ h']
  · rintro rfl; exact h1

/-- On `τ > 0`, `g(τ) > 1` iff `τ > τ₀`. -/
theorem one_lt_iff {τ : ℝ} (hτ : 0 < τ) : 1 < g τ ↔ H.τ₀ < τ := by
  obtain ⟨h0, h1, hlt, hgt, -⟩ := H.τ₀_spec
  constructor
  · intro h
    by_contra h'
    push Not at h'
    rcases h'.lt_or_eq with h'' | h''
    · linarith [hlt τ hτ h'']
    · rw [h'', h1] at h; exact lt_irrefl _ h
  · exact hgt τ

/-- If two gaps coincide, so do their crossing times (a helper; the reflection symmetry
`τ₀(π − ψ) = τ₀(ψ)` itself is `GapMonotone.K0Input.τ₀_reflect`). -/
theorem τ₀_congr {g' : ℝ → ℝ} (H' : GapHyp g') (h : g = g') : H.τ₀ = H'.τ₀ := by
  subst h
  exact (H'.eq_one_iff H.τ₀_spec.1).mp H.τ₀_spec.2.1

end GapHyp

/-- `GapHyp` is satisfiable: `g(τ) = τ`, `Re F(τ) = τ` (crossing at `τ₀ = 1`). -/
def gapHypId : GapHyp id where
  ReF := id
  hasDerivAt τ hτ := by simpa [div_self hτ.ne'] using hasDerivAt_id τ
  ReF_pos _ h := h
  small := ⟨1 / 2, by norm_num, by norm_num⟩
  large := ⟨2, by norm_num, by norm_num⟩

theorem gapHypId_τ₀ : gapHypId.τ₀ = 1 :=
  ((gapHypId.eq_one_iff one_pos).mp rfl).symm

/-- **Prop. `prop:P1-entry`(2) in the path parameter.** With `τ = 2mt` (`m > 0`), the gap
`t ↦ g(2mt)` equals `1` at the unique time `t₀ = τ₀/(2m)`, is below `1` before and above `1`
after.

v3: lem:gap-monotone, l. 1512; prop:P1-entry, l. 1619 -/
theorem entry_time_t {g : ℝ → ℝ} (H : GapHyp g) {m : ℝ} (hm : 0 < m) :
    ∀ t, 0 < t → ((g (2 * m * t) = 1 ↔ t = H.τ₀ / (2 * m)) ∧
      (1 < g (2 * m * t) ↔ H.τ₀ / (2 * m) < t)) := by
  intro t ht
  have hτ : 0 < 2 * m * t := by positivity
  have h2m : 0 < 2 * m := by positivity
  refine ⟨?_, ?_⟩
  · rw [H.eq_one_iff hτ, eq_div_iff h2m.ne']
    constructor <;> intro h <;> linarith
  · rw [H.one_lt_iff hτ, div_lt_iff₀ h2m]
    constructor <;> intro h <;> linarith

/-- **`ℙ¹ × ℙ¹` at resonance** (Prop. `prop:prod-entry`, Lemma `lem:prod-path`): with
`γ₁ ≡ γ₂ ≡ g`, the walls `{γ₁ = 1} ∪ {γ₂ = 1}` occur at the single time `τ₀`, and the region
`{γ₁ > 1 ∧ γ₂ > 1}` of Lemma `lem:prod-extent` (split sectorial, no binding objects) is exactly
`τ > τ₀`. The selection region is this set minus the single instant `g = 3/2` where the path
meets the hypersurface `H`; that instant is not modelled here.

v3-note: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases
normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is
`ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region
bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.

v3: prop:prod-entry, l. 2047; lem:prod-path, l. 1824; l. 2078–2080 -/
theorem resonance_single_wall {g γ₁ γ₂ : ℝ → ℝ} (H : GapHyp g) (h₁ : γ₁ = g) (h₂ : γ₂ = g) :
    {τ | 0 < τ ∧ (γ₁ τ = 1 ∨ γ₂ τ = 1)} = {H.τ₀} ∧
      {τ | 0 < τ ∧ 1 < γ₁ τ ∧ 1 < γ₂ τ} = Ioi H.τ₀ := by
  subst h₁ h₂
  have h0 := H.τ₀_spec.1
  refine ⟨?_, ?_⟩
  · ext τ
    simp only [mem_ofPred_eq, or_self, mem_singleton_iff]
    constructor
    · rintro ⟨hτ, h⟩; exact (H.eq_one_iff hτ).mp h
    · rintro rfl; exact ⟨h0, H.τ₀_spec.2.1⟩
  · ext τ
    simp only [mem_ofPred_eq, and_self, mem_Ioi]
    constructor
    · rintro ⟨hτ, h⟩; exact (H.one_lt_iff hτ).mp h
    · intro h; exact ⟨h0.trans h, (H.one_lt_iff (h0.trans h)).mpr h⟩

/-- **`ℙ¹ × ℙ¹` detuned** (`ε ≠ 0`, `q₁ = qe^{iε}`): with gaps `γ₁ = g_{ψ+ε/2}` and `γ₂ = g_ψ`, each
satisfying `GapHyp`, the walls `{γ₁ = 1} ∪ {γ₂ = 1}` occur exactly at the two crossing times, and
the region `{γ₁ > 1 ∧ γ₂ > 1}` is `τ > max(τ₀⁽¹⁾, τ₀⁽²⁾)`. Which objects destabilise at each wall
is not modelled: in the paper each wall is a double wall carrying one channel-1 and one channel-2
destabilization.

v3: l. 2227–2236; l. 6689–6693 -/
theorem detuned_two_walls {γ₁ γ₂ : ℝ → ℝ} (H₁ : GapHyp γ₁) (H₂ : GapHyp γ₂) :
    {τ | 0 < τ ∧ (γ₁ τ = 1 ∨ γ₂ τ = 1)} = {H₁.τ₀, H₂.τ₀} ∧
      (∀ τ, 0 < τ → (γ₁ τ = 1 ↔ τ = H₁.τ₀) ∧ (γ₂ τ = 1 ↔ τ = H₂.τ₀)) ∧
      {τ | 0 < τ ∧ 1 < γ₁ τ ∧ 1 < γ₂ τ} = Ioi (max H₁.τ₀ H₂.τ₀) := by
  have p₁ := H₁.τ₀_spec.1
  have p₂ := H₂.τ₀_spec.1
  refine ⟨?_, fun τ hτ ↦ ⟨H₁.eq_one_iff hτ, H₂.eq_one_iff hτ⟩, ?_⟩
  · ext τ
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hτ, h | h⟩
      · exact Or.inl ((H₁.eq_one_iff hτ).mp h)
      · exact Or.inr ((H₂.eq_one_iff hτ).mp h)
    · rintro (rfl | rfl)
      · exact ⟨p₁, Or.inl H₁.τ₀_spec.2.1⟩
      · exact ⟨p₂, Or.inr H₂.τ₀_spec.2.1⟩
  · ext τ
    simp only [mem_ofPred_eq, mem_Ioi, max_lt_iff]
    constructor
    · rintro ⟨hτ, h1, h2⟩; exact ⟨(H₁.one_lt_iff hτ).mp h1, (H₂.one_lt_iff hτ).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨p₁.trans h1, (H₁.one_lt_iff (p₁.trans h1)).mpr h1,
        (H₂.one_lt_iff (p₂.trans h2)).mpr h2⟩

end K3Atoms.EntryTime
