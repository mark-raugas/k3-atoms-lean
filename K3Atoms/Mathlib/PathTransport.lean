module

public import Mathlib

/-!
# Transport of local sections along the unit interval (Mathlib candidate)

Path lifting for families of properties on a space, locally given by continuous sections, and
continuous `n`-th roots of paths in `ℂ*`.

## Main results

* `exists_continuous_section`: a global continuous section through a given starting point.
* `exists_continuous_pow_eq`: continuous `n`-th roots of a path in `ℂ*`.

## Implementation notes

Let `P t x` be a family of properties of points `x` of a space `V`, indexed by `t ∈ [0, 1]`, and
let a type `G` act on `V` by continuous maps such that, at each `t`, any two points with `P t`
differ by the action (`htrans`) and the action preserves `P t` (`hstab`). If `[0, 1]` is covered
by open sets carrying continuous local sections of `P`, then there is a global continuous section
through any given starting point (`exists_continuous_section`). Also: continuous
`n`-th roots of a path in `ℂ*` (`exists_continuous_pow_eq`), a direct corollary of
Mathlib's path lifting for the covering `z ↦ zⁿ`. Intended Mathlib names:
`unitInterval.exists_continuous_section`, `unitInterval.exists_continuous_pow_eq`.

This is path lifting for a "locally constant" structure in its most elementary form: no group
structure on `G` and no topology on it are needed. The proof uses
`exists_monotone_Icc_subset_open_cover_unitInterval` and glues one piece at a time, correcting the
next local section by the action at the junction.

Used in arXiv:2608.12191 (v3), App. `app:det` (v3: beyond (cf. eq:app-symp, l. 6849)), through
`K3Atoms.LegendreMonodromy` (transport of a basis of periods along a path of roots, the action
being that of `SL₂(ℤ)`).

## References

* arXiv:2608.12191 (v3), App. `app:det`
-/

@[expose] public section

open Set Topology unitInterval

namespace K3Atoms.PathTransport

/-- **Global continuous section from local ones**, under a transitive action by continuous maps.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_continuous_section {V G ι : Type*} [TopologicalSpace V] (P : I → V → Prop)
    (act : G → V → V) (hact : ∀ g, Continuous (act g))
    (htrans : ∀ t x y, P t x → P t y → ∃ g, x = act g y)
    (hstab : ∀ t g y, P t y → P t (act g y))
    (W : ι → Set I) (hW : ∀ i, IsOpen (W i)) (hcov : ∀ t, ∃ i, t ∈ W i) (b : ι → I → V)
    (hb : ∀ i, ContinuousOn (b i) (W i)) (hbP : ∀ i, ∀ t ∈ W i, P t (b i t))
    (x₀ : V) (hx₀ : P 0 x₀) :
    ∃ g : I → V, Continuous g ∧ (∀ t, P t (g t)) ∧ g 0 = x₀ := by
  obtain ⟨τ, τ0, τmono, ⟨N, hN⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hW
    (fun t _ ↦ mem_iUnion.mpr (hcov t))
  have key : ∀ n : ℕ, ∃ g : I → V, ContinuousOn g (Icc 0 (τ n)) ∧
      (∀ t ∈ Icc 0 (τ n), P t (g t)) ∧ g 0 = x₀ := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ x₀, continuousOn_const, fun t ht ↦ ?_, rfl⟩
      rw [τ0] at ht
      have : t = 0 := le_antisymm ht.2 ht.1
      rw [this]
      exact hx₀
    | succ n ih =>
      obtain ⟨g, hgc, hgP, hg0⟩ := ih
      obtain ⟨i, hi⟩ := hsub n
      have hn : τ n ∈ Icc (τ n) (τ (n + 1)) := ⟨le_rfl, τmono (Nat.le_succ n)⟩
      have hle : (0 : I) ≤ τ n := (τ n).property.1
      obtain ⟨m, hm⟩ := htrans (τ n) (g (τ n)) (b i (τ n)) (hgP _ ⟨hle, le_rfl⟩) (hbP i _ (hi hn))
      refine ⟨fun t ↦ if t ≤ τ n then g t else act m (b i t), ?_, ?_, ?_⟩
      · apply ContinuousOn.if
        · intro t ht
          have hfr := frontier_le_subset_eq continuous_id continuous_const ht.2
          simp only [id] at hfr
          rw [hfr]
          exact hm
        · refine hgc.mono fun t ht ↦ ⟨ht.1.1, ?_⟩
          exact closure_minimal (show {a | a ≤ τ n} ⊆ Iic (τ n) from fun _ ha ↦ ha) isClosed_Iic
            ht.2
        · refine ((hact m).comp_continuousOn ((hb i).mono hi)).mono fun t ht ↦ ?_
          have h2 : τ n ≤ t := closure_minimal
            (show {a | ¬a ≤ τ n} ⊆ Ici (τ n) from fun _ ha ↦ (not_le.mp ha).le) isClosed_Ici ht.2
          exact ⟨h2, ht.1.2⟩
      · intro t ht
        by_cases h : t ≤ τ n
        · simp only [h, ite_true]
          exact hgP t ⟨ht.1, h⟩
        · simp only [h, ite_false]
          exact hstab t m _ (hbP i t (hi ⟨(not_le.mp h).le, ht.2⟩))
      · simp only [hle, ite_true]
        exact hg0
  obtain ⟨g, hgc, hgP, hg0⟩ := key N
  have hN1 : τ N = 1 := hN N le_rfl
  rw [hN1] at hgc hgP
  have hall : Icc (0 : I) 1 = univ := eq_univ_of_forall fun t ↦ ⟨t.property.1, t.property.2⟩
  rw [hall] at hgc hgP
  exact ⟨g, continuousOn_univ.mp hgc, fun t ↦ hgP t trivial, hg0⟩

/-- **Continuous `n`-th roots along a path in `ℂ*`**: a continuous `d : [0, 1] → ℂ` without zeros
has a continuous `n`-th root (`n ≠ 0`), by path lifting for the covering `z ↦ zⁿ` of `ℂ*`
(`isCoveringMap_npow`, `IsCoveringMap.exists_path_lifts`).

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_continuous_pow_eq (d : C(I, ℂ)) (hd : ∀ t, d t ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ s : I → ℂ, Continuous s ∧ ∀ t, s t ^ n = d t := by
  obtain ⟨e₀, he₀⟩ := IsAlgClosed.exists_pow_nat_eq (d 0) (Nat.pos_of_ne_zero hn)
  have he₀0 : e₀ ≠ 0 := fun h0 ↦ hd 0 (by rw [← he₀, h0, zero_pow hn])
  let D : C(I, {z : ℂ // z ≠ 0}) := ⟨fun t ↦ ⟨d t, hd t⟩, d.continuous.subtype_mk _⟩
  have cov := isCoveringMap_npow (𝕜 := ℂ) n (Nat.cast_ne_zero.mpr hn)
  obtain ⟨Γ, hΓ, -⟩ := cov.exists_path_lifts D ⟨e₀, he₀0⟩ (Subtype.ext he₀.symm)
  refine ⟨fun t ↦ (Γ t : ℂ), continuous_subtypeVal.comp Γ.continuous, fun t ↦ ?_⟩
  have := congrArg Subtype.val (congrFun hΓ t)
  exact this

end K3Atoms.PathTransport
