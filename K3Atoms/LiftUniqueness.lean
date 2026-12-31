module

public import Mathlib

/-!
# Uniqueness of lifts of central-charge paths

A path of central charges has at most one continuous lift through a given point, because the
central-charge map is a local homeomorphism from a Hausdorff space.

## Main results

Supports, in arXiv:2608.12191v3:

* §`subsec:paths` (v3: l. 1116–1119): "A path of central charges has at most one continuous lift to
  `Stab(D^b(X))` through a given point, since `Z` is a local homeomorphism [Bri07, Thm. 1.2] and
  `Stab(D^b(X))` is Hausdorff, so a lift is fixed by one end" (`lift_unique`, and for the rays
  `[t₀, ∞)`, `(t₁, ∞)` and `(0, ∞)`: `lift_unique_Ici`, `lift_unique_Ioi`);
* Lemma `lem:prod-path`(4) (v3: l. 1907–1909) (uniqueness once `log c_t` is chosen):
  `lift_unique_Ioi`;
* Lemma `lem:swap`(2) (v3: l. 1947–1952): an automorphism `τ` of `Stab` covering a map `τ_V` on
  charges that fixes the path `Z_t`, and fixing `σ_t` at one time, fixes `σ_t` for all times
  (`lift_symm`). This is how phase-locking `φ_t(O(0,1)) = φ_t(O(1,0))` follows from
  swap-invariance at small `t`.

## Implementation notes

Model: `Stab` is any Hausdorff space `S`, the central-charge map is any local homeomorphism
`Z : S → V` (Mathlib's `IsLocalHomeomorph`, i.e. a local homeomorphism onto open subsets, as in
Bridgeland's theorem; the paper states it on the relevant component). These two properties are the
cited inputs. The proof is Mathlib's `IsSeparatedMap.eqOn_of_comp_eqOn`: in a Hausdorff space
every map is separated (`T2Space.isSeparatedMap`), a local homeomorphism is locally injective
(`IsLocalHomeomorph.isLocallyInjective`), and on a preconnected parameter set the locus where two
lifts agree is clopen.

## References

* arXiv:2608.12191 (v3), §`subsec:paths`, Lemmas `lem:prod-path`(4) and `lem:swap`(2)
* [Bri07, Thm. 1.2]
-/

@[expose] public section

namespace K3Atoms.LiftUniqueness

variable {A S V : Type*} [TopologicalSpace A] [TopologicalSpace S] [TopologicalSpace V]
  [T2Space S] {Z : S → V}

/-- **Uniqueness of lifts.** Two continuous lifts of the same path of central charges
through a local homeomorphism `Z` into a Hausdorff space, agreeing at one time, agree on the whole
(preconnected) parameter set.

v3: l. 1116–1119 -/
theorem lift_unique (hZ : IsLocalHomeomorph Z) {s : Set A} (hs : IsPreconnected s)
    {σ₁ σ₂ : A → S} (h₁ : ContinuousOn σ₁ s) (h₂ : ContinuousOn σ₂ s)
    (he : ∀ t ∈ s, Z (σ₁ t) = Z (σ₂ t)) {t₀ : A} (ht₀ : t₀ ∈ s) (h0 : σ₁ t₀ = σ₂ t₀) :
    ∀ t ∈ s, σ₁ t = σ₂ t :=
  (T2Space.isSeparatedMap Z).eqOn_of_comp_eqOn hZ.isLocallyInjective hs h₁ h₂
    (fun t ht ↦ he t ht) ht₀ h0

/-- Lifts of a given path `z`: `Z ∘ σᵢ = z` on `s`. -/
theorem lift_unique_of_path (hZ : IsLocalHomeomorph Z) {s : Set A} (hs : IsPreconnected s)
    {z : A → V} {σ₁ σ₂ : A → S} (h₁ : ContinuousOn σ₁ s) (h₂ : ContinuousOn σ₂ s)
    (l₁ : ∀ t ∈ s, Z (σ₁ t) = z t) (l₂ : ∀ t ∈ s, Z (σ₂ t) = z t) {t₀ : A} (ht₀ : t₀ ∈ s)
    (h0 : σ₁ t₀ = σ₂ t₀) : ∀ t ∈ s, σ₁ t = σ₂ t :=
  lift_unique hZ hs h₁ h₂ (fun t ht ↦ (l₁ t ht).trans (l₂ t ht).symm) ht₀ h0

/-- **A lift along the ray `[t₀, ∞)` is fixed by one point** (in particular by its end `t₀`).

v3: l. 1116–1119 -/
theorem lift_unique_Ici (hZ : IsLocalHomeomorph Z) {t₀ t₁ : ℝ} {z : ℝ → V} {σ₁ σ₂ : ℝ → S}
    (h₁ : ContinuousOn σ₁ (Set.Ici t₀)) (h₂ : ContinuousOn σ₂ (Set.Ici t₀))
    (l₁ : ∀ t ≥ t₀, Z (σ₁ t) = z t) (l₂ : ∀ t ≥ t₀, Z (σ₂ t) = z t) (ht₁ : t₀ ≤ t₁)
    (h0 : σ₁ t₁ = σ₂ t₁) : ∀ t ≥ t₀, σ₁ t = σ₂ t :=
  lift_unique_of_path hZ isPreconnected_Ici h₁ h₂ l₁ l₂ ht₁ h0

/-- **A lift along `(t₁, ∞)` is fixed by one point** (`t₁ = 0`: the whole ray of
Lemma `lem:prod-path`(4)).

v3: lem:prod-path, l. 1824; l. 1907–1909 -/
theorem lift_unique_Ioi (hZ : IsLocalHomeomorph Z) {t₁ t₂ : ℝ} {z : ℝ → V} {σ₁ σ₂ : ℝ → S}
    (h₁ : ContinuousOn σ₁ (Set.Ioi t₁)) (h₂ : ContinuousOn σ₂ (Set.Ioi t₁))
    (l₁ : ∀ t > t₁, Z (σ₁ t) = z t) (l₂ : ∀ t > t₁, Z (σ₂ t) = z t) (ht₂ : t₁ < t₂)
    (h0 : σ₁ t₂ = σ₂ t₂) : ∀ t > t₁, σ₁ t = σ₂ t :=
  lift_unique_of_path hZ isPreconnected_Ioi h₁ h₂ l₁ l₂ ht₂ h0

/-- **Symmetric paths have symmetric lifts (Lemma `lem:swap`(2)).** Let `τ : S → S` be continuous
and cover `τ_V : V → V` (`Z ∘ τ = τ_V ∘ Z`), and let the path of charges be `τ_V`-invariant. If a
continuous lift `σ` satisfies `τ σ_{t₀} = σ_{t₀}` at one time, then `τ σ_t = σ_t` for all `t`.

v3-note: Proves `τ σ_t = σ_t`; the step from it to the equal phases `φ_t(O(0,1)) = φ_t(O(1,0))` of
`lem:swap`(2) is not modelled (the equal phases themselves are derived from eq:prodZ, by another
route, in `ProdResonance.ProdPhaseData.phase_locked`).

v3: lem:swap, l. 1917; l. 1947–1952 -/
theorem lift_symm (hZ : IsLocalHomeomorph Z) {τ : S → S} {τV : V → V} (hτ : Continuous τ)
    (hcov : ∀ x, Z (τ x) = τV (Z x)) {s : Set A} (hs : IsPreconnected s) {z : A → V}
    (hz : ∀ t ∈ s, τV (z t) = z t) {σ : A → S} (hσ : ContinuousOn σ s)
    (hl : ∀ t ∈ s, Z (σ t) = z t) {t₀ : A} (ht₀ : t₀ ∈ s) (h0 : τ (σ t₀) = σ t₀) :
    ∀ t ∈ s, τ (σ t) = σ t :=
  lift_unique_of_path hZ hs (hτ.comp_continuousOn hσ) hσ
    (fun t ht ↦ by rw [hcov, hl t ht, hz t ht]) hl ht₀ h0

/-- Consistency: the hypotheses are satisfiable, e.g. by the identity of `ℝ`; then the lift through
a point is the path itself. -/
theorem lift_unique_example {s : Set ℝ} (hs : IsPreconnected s) {σ : ℝ → ℝ}
    (hσ : ContinuousOn σ s) (hl : ∀ t ∈ s, σ t = t) {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    ∀ t ∈ s, σ t = id t :=
  lift_unique_of_path (Z := id) (Homeomorph.refl ℝ).isLocalHomeomorph hs hσ continuousOn_id
    (fun t ht ↦ hl t ht) (fun _ _ ↦ rfl) ht₀ (hl t₀ ht₀)

end K3Atoms.LiftUniqueness
