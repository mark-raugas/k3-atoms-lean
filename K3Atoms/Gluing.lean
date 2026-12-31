module

public import Mathlib
public import K3Atoms.MirrorModels

/-!
# Orthogonal gluing and the entry criterion: the order-theoretic core

Supports Lemma `lem:orth`, Prop. `prop:entry-criterion`, Thm `thm:entry`(1), (3) and the key step
of Lemma `lem:serre-rotation` of arXiv:2608.12191 (v3). Mathlib has neither Bridgeland stability
conditions nor gluing of t-structures, so the statements are proved in abstract models whose fields
are exactly the homological facts the paper's proofs use, each documented at the field.

## Main definitions

* `GluedHeart`: objects with finite direct sums indexed by the factors, the factor hearts
  `𝒜_i`, short exact sequences, `Ext¹`-vanishing, subobjects and phases. The heart `𝒜` is
  the extension closure (`GluedHeart.InHeart`), as in the paper's proof.
* `EntryEnv`: objects with the vanishing predicate `Hom(X, Y[d]) = 0`, the factor `𝒯` with
  Harder–Narasimhan phase bounds `φ^±_τ`, the exceptional objects `E_j` with their phases,
  the adjunction isomorphisms for `i^*`, `i^!`, and the integers `d_ij`.
* `GluedHeart.ExactProj`: the projections to the factors, exact on the glued heart.
* `EntryGlue`: the dictionary between `EntryEnv` and `GluedHeart`.
* `SerreRotation`: the inputs of the key step of Lemma `lem:serre-rotation`.

## Main results

* Lemma `lem:orth` (orthogonal gluing): if `Ext¹(𝒜_i, 𝒜_j) = 0` for `i < j`, every object of
  the glued heart `𝒜` is a direct sum `⊕ m_i` with `m_i ∈ 𝒜_i` (`orth_decomp`), the
  `σ`-stable objects are exactly the `σ_i`-stable objects (`orth_stable_iff`), and every stable
  object lies in a single factor, so `σ` is sectorial and has no binding objects
  (`orth_sectorial`). The semistable objects are the direct sums of `σ_i`-semistable objects of
  equal phase (`SectorialityLemma.orth_semistable_iff`), so `σ` is split sectorial
  (`SectorialityLemma.orth_heartSplitSectorial`);
* Prop. `prop:entry-criterion`: the phase inequalities (a)–(c) imply the hypothesis of
  Lemma `lem:orth` (`entry_criterion`), by exactly the paper's three estimates;
* Thm `thm:entry`(1), (3): along a path on which the phases of the exceptional objects separate
  from the `τ_t`-phases of the finitely many objects `i^!E_j`, `i^*E_j` in the right directions
  and all gaps diverge, (a)–(c) hold for all large `t` (`entry_eventually`); in particular for
  linear rates `c_j t + O(1)` against `c_𝒜 t + O(1)` with `c_j > c_𝒜` after `𝒜_X`, `c_j < c_𝒜`
  before it and `c_i < c_j` (`entry_eventually_linear`, statement (3) in a form that covers the
  twisted path). Hence the hypothesis of
  Lemma `lem:orth` (`entry_orth_eventually`) and the decomposition of the heart
  (`entry_decomp_eventually`), with split sectoriality given the dictionary
  (`SectorialityLemma.entry_splitSectorial_eventually`);
* from `GluedHeart.ExactProj`, each factor heart is closed under subobjects
  (`sub_mem_of_exactProj`) and `σ_i`-stable objects are `σ`-stable (`stableA_of_stableI`), with no
  `Ext¹`-vanishing: the step of Prop. `prop:krz-selection` and Lemma `lem:serre-rotation`.
  `toyHeartProj` is an instance;
* from the dictionary `EntryGlue` (which factor is `𝒯`, which are the `⟨E_j⟩`, in which order;
  `Ext¹ = Hom(−, −[1])` on factor hearts) the bridge hypothesis (that the `Ext¹`-vanishing of the
  entry data is that of the glued heart) is proved (`EntryGlue.orthHyp`), giving
  `entry_decomp_eventually_of_glue`. `bridge_not_derivable`: the bridge does not follow from the
  fields of `EntryEnv` and `GluedHeart` alone;
* consistency: `toyEntry` satisfies all fields of `EntryEnv` for arbitrary phase data; there the
  hypothesis of Lemma `lem:orth` can fail (`toyEntry_not_orthHyp`), the criterion can hold
  (`toyEntry_criterion`), and `entry_orth_eventually` applies along a path
  (`toyEntry_path_orthHyp`). `toyEntryGlue` is an instance of `EntryGlue`;
* `SerreRotation.gluing_condition`: the key step of Lemma `lem:serre-rotation`,
  `Hom^{≤0}(S(E), 𝒫(ψ − 1, ψ] ∩ 𝒞) = 0`, from the inputs named in its proof.

## Implementation notes

The heart shifts are `k_j = 1 − ⌈φ(E_j)⌉` (`MirrorModels.heartShift`).

## References

* arXiv:2608.12191 (v3), Lemma `lem:orth`, Prop. `prop:entry-criterion`, Thm `thm:entry`,
  Prop. `prop:krz-selection`, Lemma `lem:serre-rotation`
-/

@[expose] public section

namespace K3Atoms.Gluing

open Filter Topology

universe u v

/-! ### Lemma `lem:orth` -/

/-- A glued heart `𝒜` with factor hearts `𝒜_i`, `i ∈ ι` (ordered as in the decomposition
`⟨𝒟_1, …, 𝒟_ℓ⟩`).

v3: lem:orth, l. 1288 -/
structure GluedHeart (ι : Type*) [LinearOrder ι] where
  /-- Objects of `𝒟` (up to isomorphism). -/
  Obj : Type u
  /-- The zero object. -/
  zero : Obj
  /-- The direct sum `⊕_i Y_i` of a family indexed by the factors. -/
  dsum : (ι → Obj) → Obj
  /-- `mem X i`: `X` lies in the heart `𝒜_i` of `σ_i`. -/
  mem : Obj → ι → Prop
  /-- `IsExt E X Y`: a short exact sequence `0 → Y → E → X → 0` in `𝒜`. -/
  IsExt : Obj → Obj → Obj → Prop
  /-- `Ext1Zero X Y`: `Ext¹(X, Y) = 0`. -/
  Ext1Zero : Obj → Obj → Prop
  /-- `Sub S E`: `S` is a subobject of `E` in `𝒜`. -/
  Sub : Obj → Obj → Prop
  /-- `HomZero X Y`: `Hom(X, Y) = 0`. -/
  HomZero : Obj → Obj → Prop
  /-- The phase `φ = (1/π) arg Z` (the same function on `𝒜_i`: `Z` restricts to `Z_i`). -/
  phase : Obj → ℝ
  zero_mem : ∀ i, mem zero i
  /-- A family that vanishes off `k` sums to its `k`-th member. -/
  dsum_single : ∀ (k : ι) (X : Obj), dsum (Function.update (fun _ ↦ zero) k X) = X
  /-- `𝒜_k` is closed under extensions in `𝒜` (the middle term lies in `𝒟_k ∩ 𝒜 = 𝒜_k`). -/
  mem_ext : ∀ {k : ι} {E X Y : Obj}, mem X k → mem Y k → IsExt E X Y → mem E k
  /-- `Ext¹(X, ⊕ Y_i) = ⊕ Ext¹(X, Y_i)`: an extension of `X` by `⊕ Y_i` whose class has no
  component in `Ext¹(X, Y_i)` for `i ≠ k` is `(⊕_{i≠k} Y_i) ⊕ E_k` with `E_k` an extension of
  `X` by `Y_k`. -/
  split : ∀ {k : ι} {E X : Obj} {Y : ι → Obj}, IsExt E X (dsum Y) →
    (∀ i, i ≠ k → Ext1Zero X (Y i)) →
    ∃ Ek, IsExt Ek X (Y k) ∧ E = dsum (Function.update Y k Ek)
  /-- Semiorthogonality: `Ext¹(𝒜_i, 𝒜_j) = Hom(𝒜_i, 𝒜_j[1]) = 0` for `i > j`. -/
  semiorth_ext : ∀ {i j : ι} {X Y : Obj}, j < i → mem X i → mem Y j → Ext1Zero X Y
  /-- Semiorthogonality: `Hom(𝒜_i, 𝒜_j) = 0` for `i > j`. -/
  semiorth_hom : ∀ {i j : ι} {X Y : Obj}, j < i → mem X i → mem Y j → HomZero X Y
  /-- The gluing condition `Hom^{≤0}(𝒜_i, 𝒜_j) = 0` for `i < j`. -/
  glue_hom : ∀ {i j : ι} {X Y : Obj}, i < j → mem X i → mem Y j → HomZero X Y
  /-- A summand of a subobject that maps to zero is zero (a monomorphism restricted to a
  summand is a monomorphism). -/
  sub_summand_zero : ∀ {X : Obj} {G : ι → Obj} {j : ι}, Sub (dsum G) X → HomZero (G j) X →
    G j = zero
  /-- Direct sums are destabilised by a summand: if two summands are nonzero, some nonzero
  proper summand (a subobject) has phase at least that of the sum (`Z` is additive, so
  `arg Z(⊕ F_i)` lies between the arguments of the summands). This is why a stable object
  is indecomposable. -/
  decomp_destab : ∀ {F : ι → Obj} {i j : ι}, i ≠ j → F i ≠ zero → F j ≠ zero →
    ∃ l, F l ≠ zero ∧ F l ≠ dsum F ∧ Sub (F l) (dsum F) ∧ phase (dsum F) ≤ phase (F l)
  /-- A composite of monomorphisms is a monomorphism. -/
  sub_trans : ∀ {S T E : Obj}, Sub S T → Sub T E → Sub S E
  /-- Each summand of a direct sum is a subobject of the sum. -/
  sub_dsum : ∀ {F : ι → Obj}, (∀ i, mem (F i) i) → ∀ k, Sub (F k) (dsum F)
  /-- A nonzero subobject `X ∈ 𝒜_k` of `⊕ F_i` (`F_i ∈ 𝒜_i`) is a subobject of `F_k`, which is
  therefore nonzero: `Hom(X, F_i) = 0` for `i ≠ k` (gluing condition and semiorthogonality). -/
  sub_summand : ∀ {X : Obj} {k : ι} {F : ι → Obj}, mem X k → (∀ i, mem (F i) i) →
    Sub X (dsum F) → X ≠ zero → F k ≠ zero ∧ Sub X (F k)
  /-- `Z` is additive: if the nonzero summands have phase at most `c`, so does the nonzero sum,
  with equality exactly when every nonzero summand has phase `c`. -/
  phase_dsum : ∀ {F : ι → Obj} {c : ℝ}, (∀ i, mem (F i) i) → dsum F ≠ zero →
    (∀ i, F i ≠ zero → phase (F i) ≤ c) →
    phase (dsum F) ≤ c ∧ (phase (dsum F) = c ↔ ∀ i, F i ≠ zero → phase (F i) = c)
  /-- The split short exact sequence `0 → ⊕ G_i → (⊕ G_i) ⊕ X → X → 0`, for `X ∈ 𝒜_k` added in
  the empty slot `k`. -/
  isExt_dsum : ∀ {G : ι → Obj} {k : ι} {X : Obj}, (∀ i, mem (G i) i) → mem X k → G k = zero →
    IsExt (dsum (Function.update G k X)) X (dsum G)

namespace GluedHeart

variable {ι : Type*} [LinearOrder ι] (M : GluedHeart.{u} ι)

/-- The heart `𝒜` of the glued condition: the extension closure of the `𝒜_i`. An object with a
filtration whose factors lie in the `𝒜_i` is an extension of its top factor by the rest.

v3: l. 1308–1310 -/
inductive InHeart : M.Obj → Prop
  | base {k : ι} {X : M.Obj} : M.mem X k → InHeart X
  | ext {k : ι} {E X Y : M.Obj} : InHeart Y → M.mem X k → M.IsExt E X Y → InHeart E

/-- The hypothesis of Lemma `lem:orth`: `Ext¹(𝒜_i, 𝒜_j) = 0` for `i < j`.

v3: lem:orth, l. 1288 -/
def OrthHyp : Prop := ∀ {i j : ι} {X Y : M.Obj}, i < j → M.mem X i → M.mem Y j → M.Ext1Zero X Y

theorem mem_update_single {k : ι} {X : M.Obj} (hX : M.mem X k) :
    ∀ i, M.mem (Function.update (fun _ ↦ M.zero) k X i) i := by
  intro i
  by_cases h : i = k
  · subst h; simpa using hX
  · simp [Function.update_of_ne h, M.zero_mem]

/-- **Lemma `lem:orth`, decomposition.** Under `Ext¹(𝒜_i, 𝒜_j) = 0` for `i < j`, every object
of `𝒜` is a direct sum `⊕ m_i` with `m_i ∈ 𝒜_i`. The proof is the paper's induction on the
length of the filtration.

v3: lem:orth, l. 1288; l. 1311–1317 -/
theorem orth_decomp (hyp : M.OrthHyp) {E : M.Obj} (hE : M.InHeart E) :
    ∃ F : ι → M.Obj, (∀ i, M.mem (F i) i) ∧ E = M.dsum F := by
  induction hE with
  | @base k X hX =>
    exact ⟨_, M.mem_update_single hX, (M.dsum_single k X).symm⟩
  | @ext k E X Y _ hX hext ih =>
    obtain ⟨G, hG, rfl⟩ := ih
    have hvan : ∀ i, i ≠ k → M.Ext1Zero X (G i) := by
      intro i hik
      rcases lt_or_gt_of_ne hik with h | h
      · exact M.semiorth_ext h hX (hG i)
      · exact hyp h hX (hG i)
    obtain ⟨Ek, hEk, rfl⟩ := M.split hext hvan
    refine ⟨_, fun i ↦ ?_, rfl⟩
    by_cases h : i = k
    · subst h; simpa using M.mem_ext hX (hG i) hEk
    · simpa [Function.update_of_ne h] using hG i

/-- `σ`-stability in `𝒜`: nonzero, and every proper nonzero subobject in `𝒜` has smaller
phase. -/
def StableA (E : M.Obj) : Prop :=
  M.InHeart E ∧ E ≠ M.zero ∧ ∀ S, M.InHeart S → M.Sub S E →
    S ≠ M.zero → S ≠ E → M.phase S < M.phase E

/-- `σ_i`-stability in `𝒜_i`, with `Z_i = Z|_{𝒜_i}`. -/
def StableI (i : ι) (E : M.Obj) : Prop :=
  M.mem E i ∧ E ≠ M.zero ∧ ∀ S, M.mem S i → M.Sub S E → S ≠ M.zero → S ≠ E → M.phase S < M.phase E

/-- A subobject in `𝒜` of an object of `𝒜_i` lies in `𝒜_i` (no nonzero morphisms between
distinct summands).

v3: l. 1317–1324 -/
theorem sub_mem (hyp : M.OrthHyp) {i : ι} {X S : M.Obj} (hX : M.mem X i) (hS : M.InHeart S)
    (hsub : M.Sub S X) : M.mem S i := by
  obtain ⟨G, hG, rfl⟩ := M.orth_decomp hyp hS
  have hz : ∀ j, j ≠ i → G j = M.zero := by
    intro j hji
    apply M.sub_summand_zero hsub
    rcases lt_or_gt_of_ne hji with h | h
    · exact M.glue_hom h (hG j) hX
    · exact M.semiorth_hom h (hG j) hX
  have : G = Function.update (fun _ ↦ M.zero) i (G i) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h, hz j h]
  rw [this, M.dsum_single]
  exact hG i

/-- **Lemma `lem:orth`, stable objects.** An object of `𝒜_i` is `σ`-stable iff it is
`σ_i`-stable.

v3: lem:orth, l. 1288; l. 1324–1326 -/
theorem stableA_iff_stableI (hyp : M.OrthHyp) {i : ι} {E : M.Obj} (hE : M.mem E i) :
    M.StableA E ↔ M.StableI i E := by
  constructor
  · rintro ⟨-, hne, h⟩
    exact ⟨hE, hne, fun S hS hsub hS0 hSE ↦ h S (InHeart.base hS) hsub hS0 hSE⟩
  · rintro ⟨-, hne, h⟩
    exact ⟨InHeart.base hE, hne, fun S hS hsub hS0 hSE ↦
      h S (M.sub_mem hyp hE hS hsub) hsub hS0 hSE⟩

theorem dsum_zero [Nonempty ι] : M.dsum (fun _ ↦ M.zero) = M.zero := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  have := M.dsum_single k M.zero
  rwa [Function.update_eq_self_iff.mpr rfl] at this

/-- A direct sum `⊕ F_i` with `F_i ∈ 𝒜_i` lies in the glued heart `𝒜`.

v3: lem:orth, l. 1288 -/
theorem dsum_inHeart [Fintype ι] [Nonempty ι] {F : ι → M.Obj} (hF : ∀ i, M.mem (F i) i) :
    M.InHeart (M.dsum F) := by
  classical
  have key : ∀ s : Finset ι, M.InHeart (M.dsum fun i ↦ if i ∈ s then F i else M.zero) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨k⟩ := ‹Nonempty ι›
      simp only [Finset.notMem_empty, ite_false]
      rw [M.dsum_zero]
      exact InHeart.base (M.zero_mem k)
    | @insert k s hk ih =>
      have hG : ∀ i, M.mem (if i ∈ s then F i else M.zero) i := by
        intro i
        split
        · exact hF i
        · exact M.zero_mem i
      have hupd : (fun i ↦ if i ∈ insert k s then F i else M.zero) =
          Function.update (fun i ↦ if i ∈ s then F i else M.zero) k (F k) := by
        funext i
        by_cases h : i = k
        · subst h; simp
        · simp [h]
      rw [hupd]
      exact InHeart.ext ih (hF k) (M.isExt_dsum hG (hF k) (ite_eq_right hk))
  simpa using key Finset.univ

/-- **Lemma `lem:orth`, sectoriality.** Every `σ`-stable object lies in a single `𝒜_i` (hence no
binding objects).

v3: lem:orth, l. 1288; l. 1326–1327 -/
theorem orth_sectorial [Nonempty ι] (hyp : M.OrthHyp) {E : M.Obj} (hE : M.StableA E) :
    ∃ i, M.mem E i := by
  obtain ⟨hH, hne, hst⟩ := hE
  obtain ⟨F, hF, rfl⟩ := M.orth_decomp hyp hH
  -- at most one summand is nonzero
  have hone : ∀ i j, F i ≠ M.zero → F j ≠ M.zero → i = j := by
    intro i j hi hj
    by_contra hij
    obtain ⟨l, hl0, hlE, hsub, hph⟩ := M.decomp_destab hij hi hj
    exact absurd (hst (F l) (InHeart.base (hF l)) hsub hl0 hlE) (not_lt.mpr hph)
  by_cases hall : ∀ i, F i = M.zero
  · exact absurd (by rw [show F = fun _ ↦ M.zero from funext hall, M.dsum_zero]) hne
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    have : F = Function.update (fun _ ↦ M.zero) k (F k) := by
      funext j
      by_cases h : j = k
      · subst h; simp
      · rw [Function.update_of_ne h]
        by_contra hj
        exact h (hone j k hj hk)
    refine ⟨k, ?_⟩
    rw [this, M.dsum_single]
    exact hF k

/-- **Lemma `lem:orth`, the stable objects** are exactly the `σ_i`-stable objects.

v3: lem:orth, l. 1288 -/
theorem orth_stable_iff [Nonempty ι] (hyp : M.OrthHyp) {E : M.Obj} :
    M.StableA E ↔ ∃ i, M.StableI i E := by
  constructor
  · intro hE
    obtain ⟨i, hi⟩ := M.orth_sectorial hyp hE
    exact ⟨i, (M.stableA_iff_stableI hyp hi).mp hE⟩
  · rintro ⟨i, hE⟩
    exact (M.stableA_iff_stableI hyp hE.1).mpr hE

/-! ### Exact projections: the factor hearts are closed under subobjects

This is the step "in a glued heart each factor heart is closed under subobjects and quotients,
because the projections to the factors are exact on it" of Prop. `prop:krz-selection` (and of
Lemma `lem:serre-rotation`). It needs no `Ext¹`-vanishing, unlike `sub_mem`. -/

/-- The projections of a glued heart to its factors. For `𝒟 = ⟨𝒟_1, …, 𝒟_ℓ⟩` the `i`-th graded
piece of the semiorthogonal filtration is a triangulated functor `gr_i : 𝒟 → 𝒟_i`; an object
lies in the glued heart iff every `gr_i` of it lies in `𝒜_i`, so `gr_i` maps `𝒜` to `𝒜_i`, is
exact there, and preserves monomorphisms.

v3: l. 3543–3545 -/
structure ExactProj where
  /-- The graded piece `gr_i X ∈ 𝒟_i`. -/
  gr : ι → M.Obj → M.Obj
  /-- `gr_j` vanishes on `𝒟_i` for `i ≠ j`. -/
  gr_of_mem : ∀ {X : M.Obj} {i j : ι}, M.mem X i → j ≠ i → gr j X = M.zero
  /-- `gr_j` is exact on `𝒜`, so it maps subobjects to subobjects. -/
  gr_sub : ∀ {S X : M.Obj} (j : ι), M.InHeart S → M.InHeart X → M.Sub S X →
    M.Sub (gr j S) (gr j X)
  /-- The only subobject of `0` is `0`. -/
  sub_zero : ∀ {S : M.Obj}, M.Sub S M.zero → S = M.zero
  /-- An object of `𝒜` whose graded pieces vanish off `i` lies in `𝒜_i`. -/
  mem_of_gr : ∀ {S : M.Obj} {i : ι}, M.InHeart S → (∀ j, j ≠ i → gr j S = M.zero) → M.mem S i

variable {M}

/-- **The factor hearts are closed under subobjects** in a glued heart with exact projections.

v3: l. 3543–3545 -/
theorem sub_mem_of_exactProj (P : M.ExactProj) {i : ι} {X S : M.Obj} (hX : M.mem X i)
    (hS : M.InHeart S) (hsub : M.Sub S X) : M.mem S i := by
  refine P.mem_of_gr hS fun j hj ↦ P.sub_zero ?_
  have := P.gr_sub j hS (InHeart.base hX) hsub
  rwa [P.gr_of_mem hX hj] at this

/-- **A `σ_i`-stable object is `σ`-stable** in a glued heart with exact projections.

v3: l. 3543–3546 -/
theorem stableA_of_stableI (P : M.ExactProj) {i : ι} {E : M.Obj} (hE : M.StableI i E) :
    M.StableA E :=
  ⟨InHeart.base hE.1, hE.2.1, fun S hS hsub h0 hne ↦
    hE.2.2 S (sub_mem_of_exactProj P hE.1 hS hsub) hsub h0 hne⟩

/-- In a glued heart with exact projections, an object of `𝒜_i` is `σ`-stable iff it is
`σ_i`-stable (no `Ext¹`-vanishing needed; compare `stableA_iff_stableI`).

v3: l. 3543–3546 -/
theorem stableA_iff_stableI_of_exactProj (P : M.ExactProj) {i : ι} {E : M.Obj}
    (hE : M.mem E i) : M.StableA E ↔ M.StableI i E :=
  ⟨fun h ↦ ⟨hE, h.2.1, fun S hS hsub h0 hne ↦ h.2.2 S (InHeart.base hS) hsub h0 hne⟩,
    stableA_of_stableI P⟩

end GluedHeart

/-! ### A semisimple toy model of `GluedHeart`

Two factors, one simple object `S_i` in each, all of phase `0`; objects are multiplicity vectors
`Fin 2 → ℕ`, every extension splits, and the `Hom`-vanishing predicates are the honest ones. All
fields hold, so the axioms of `GluedHeart` are consistent; `orth_stable_iff` then says the stable
objects are `S_0` and `S_1`. -/

/-- The toy glued heart.

v3: beyond (cf. lem:orth, l. 1288) -/
def toyHeart : GluedHeart.{0} (Fin 2) where
  Obj := Fin 2 → ℕ
  zero := 0
  dsum F := F 0 + F 1
  mem X i := ∀ j, j ≠ i → X j = 0
  IsExt E X Y := E = X + Y
  Ext1Zero _ _ := True
  Sub S E := S ≤ E
  HomZero X Y := ∀ l, X l = 0 ∨ Y l = 0
  phase _ := 0
  zero_mem _ _ _ := rfl
  dsum_single k X := by
    funext l; fin_cases k <;> simp
  mem_ext {k E X Y} hX hY hE := by
    intro j hj; rw [hE]; simp [hX j hj, hY j hj]
  split {k E X Y} hE _ := by
    refine ⟨X + Y k, rfl, ?_⟩
    rw [hE]; funext l
    fin_cases k <;> simp <;> ring
  semiorth_ext _ _ _ := trivial
  semiorth_hom {i j X Y} hji hX hY := by
    intro l
    by_cases hl : l = i
    · subst hl; right; exact hY l (ne_of_gt hji)
    · left; exact hX l hl
  glue_hom {i j X Y} hij hX hY := by
    intro l
    by_cases hl : l = i
    · subst hl; right; exact hY l (ne_of_lt hij)
    · left; exact hX l hl
  sub_summand_zero {X G j} hsub hhom := by
    funext l
    have hle : G j l ≤ (G 0 + G 1) l := by
      fin_cases j <;> simp
    have h2 : (G 0 + G 1) l ≤ X l := hsub l
    rcases hhom l with h | h
    · simpa using h
    · simp only [Pi.zero_apply]; omega
  decomp_destab {F i j} hij hi _ := by
    refine ⟨i, hi, ?_, ?_, le_refl _⟩
    · intro h
      have hj0 : F j = 0 := by
        funext l
        have := congrFun h l
        fin_cases i <;> fin_cases j <;> simp_all
      exact ‹F j ≠ 0› hj0
    · intro l; fin_cases i <;> simp
  sub_trans h₁ h₂ := le_trans h₁ h₂
  sub_dsum {F} _ k := by
    intro l; fin_cases k <;> simp
  sub_summand {X k F} hX hF hsub h0 := by
    have hle : X ≤ F k := by
      intro l
      by_cases hl : l = k
      · have h := hsub l
        fin_cases k
        · have : F 1 l = 0 := hF 1 l (by rw [hl]; decide)
          simpa [this] using h
        · have : F 0 l = 0 := hF 0 l (by rw [hl]; decide)
          simpa [this] using h
      · simp [hX l hl]
    exact ⟨fun hF0 ↦ h0 (le_antisymm (hF0 ▸ hle) (fun _ ↦ Nat.zero_le _)), hle⟩
  phase_dsum {F c} _ h0 h := by
    have hex : ∃ i, F i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 (by simp [hc])
    obtain ⟨i, hi⟩ := hex
    exact ⟨h i hi, fun hc _ _ ↦ hc, fun hc ↦ hc i hi⟩
  isExt_dsum {G k X} _ _ hk := by
    fin_cases k
    · have : G 0 = 0 := hk
      simp [this]
    · have : G 1 = 0 := hk
      simp [this, add_comm]

theorem toyHeart_orthHyp : toyHeart.OrthHyp := fun _ _ _ ↦ trivial

/-- The multiplicity vector `m·S_j` of the toy heart. -/
def e2 (j : Fin 2) (m : ℕ) : Fin 2 → ℕ := Pi.single j m

@[simp] theorem e2_self (j : Fin 2) (m : ℕ) : e2 j m j = m := by simp [e2]

theorem e2_ne {j l : Fin 2} (m : ℕ) (h : l ≠ j) : e2 j m l = 0 := by simp [e2, h]

/-- The projections of the toy glued heart: `gr_j X` is the `j`-th multiplicity.

v3: beyond (cf. l. 3543–3545) -/
def toyHeartProj : toyHeart.ExactProj where
  gr j X := e2 j ((X : Fin 2 → ℕ) j)
  gr_of_mem {X i j} hX hji := by
    change e2 j ((X : Fin 2 → ℕ) j) = (0 : Fin 2 → ℕ)
    rw [hX j hji]; funext l; simp [e2]
  gr_sub {S X} j _ _ h := by
    intro l
    change e2 j ((S : Fin 2 → ℕ) j) l ≤ e2 j ((X : Fin 2 → ℕ) j) l
    by_cases hl : l = j
    · subst hl; simpa using h l
    · simp [e2_ne _ hl]
  sub_zero {S} h := by
    funext l
    have : (S : Fin 2 → ℕ) l ≤ 0 := h l
    change (S : Fin 2 → ℕ) l = 0
    omega
  mem_of_gr {S i} _ h := by
    intro j hj
    have h' : e2 j ((S : Fin 2 → ℕ) j) j = (0 : Fin 2 → ℕ) j := congrFun (h j hj) j
    simpa using h'

/-- Every multiplicity vector lies in the toy heart (`S = S₀·e₀ + S₁·e₁` is an extension). -/
theorem toyHeart_inHeart (X : toyHeart.Obj) : toyHeart.InHeart X := by
  have h0 : toyHeart.mem (e2 0 ((X : Fin 2 → ℕ) 0)) 0 := fun j hj ↦ e2_ne _ hj
  have h1 : toyHeart.mem (e2 1 ((X : Fin 2 → ℕ) 1)) 1 := fun j hj ↦ e2_ne _ hj
  refine GluedHeart.InHeart.ext (GluedHeart.InHeart.base h0) h1 ?_
  change (X : Fin 2 → ℕ) = e2 1 ((X : Fin 2 → ℕ) 1) + e2 0 ((X : Fin 2 → ℕ) 0)
  funext l; fin_cases l <;> simp [e2]

/-- The simple object `S_i` of the toy heart is `σ_i`-stable. -/
theorem toyHeart_stableI_single (i : Fin 2) : toyHeart.StableI i (e2 i 1) := by
  refine ⟨fun j hj ↦ e2_ne _ hj, fun h ↦ ?_, fun S hS hsub h0 hne ↦ ?_⟩
  · have h' : e2 i 1 i = (0 : Fin 2 → ℕ) i := congrFun h i
    simp at h'
  · exfalso; apply hne
    have hle : (S : Fin 2 → ℕ) i ≤ 1 := by simpa using hsub i
    have hne0 : (S : Fin 2 → ℕ) i ≠ 0 := by
      intro hz; apply h0; funext j
      by_cases hj : j = i
      · subst hj; exact hz
      · exact hS j hj
    funext j
    by_cases hj : j = i
    · subst hj; show (S : Fin 2 → ℕ) j = e2 j 1 j; simp; omega
    · show (S : Fin 2 → ℕ) j = e2 i 1 j; rw [e2_ne _ hj]; exact hS j hj

/-! ### Prop. `prop:entry-criterion` -/

open MirrorModels

/-- The data of Prop. `prop:entry-criterion` for
`𝒟 = ⟨E_0, …, E_{p−1}, 𝒯, E_p, …, E_{n−1}⟩` (0-indexed), and the homological facts its proof
uses. `HomZero X Y d` means `Hom(X, Y[d]) = 0`.

v3: prop:entry-criterion, l. 1343 -/
structure EntryEnv (n : ℕ) where
  /-- Objects of `𝒟` (up to isomorphism). -/
  Obj : Type u
  /-- `HomZero X Y d`: `Hom(X, Y[d]) = 0`. -/
  HomZero : Obj → Obj → ℤ → Prop
  /-- `IsZero X`: `X` is a zero object. -/
  IsZero : Obj → Prop
  /-- Objects of the admissible factor `𝒯`. -/
  InT : Obj → Prop
  /-- Largest phase of the Harder–Narasimhan factors of an object of `𝒯` (for `τ`). -/
  phiPlus : Obj → ℝ
  /-- Smallest phase of the Harder–Narasimhan factors of an object of `𝒯` (for `τ`). -/
  phiMinus : Obj → ℝ
  /-- The exceptional objects `E_j`. -/
  E : Fin n → Obj
  /-- The phases of the `E_j` in `σ`. -/
  phi : Fin n → ℝ
  /-- The number of exceptional objects preceding `𝒯`. -/
  p : ℕ
  /-- `i^! E_j` (an object of `𝒯`). -/
  shriek : Fin n → Obj
  /-- `i^* E_j` (an object of `𝒯`). -/
  star : Fin n → Obj
  shriek_inT : ∀ j, InT (shriek j)
  star_inT : ∀ j, InT (star j)
  /-- `Hom(B, B') = 0` whenever `φ⁻_τ(B) > φ⁺_τ(B')`; for `B'[d]` the phases move by `d`. -/
  homZero_of_phase : ∀ {B B' : Obj} {d : ℤ}, InT B → InT B' → ¬ IsZero B → ¬ IsZero B' →
    phiPlus B' + d < phiMinus B → HomZero B B' d
  homZero_of_isZero_right : ∀ {B B' : Obj} {d : ℤ}, IsZero B' → HomZero B B' d
  homZero_of_isZero_left : ∀ {B B' : Obj} {d : ℤ}, IsZero B → HomZero B B' d
  /-- Adjunction `i ⊣ i^!`: `Hom(a, E_j[d]) = Hom_𝒯(a, (i^!E_j)[d])` for `a ∈ 𝒯`. -/
  adj_shriek : ∀ {a : Obj} (j : Fin n) (d : ℤ), InT a → (HomZero a (E j) d ↔ HomZero a (shriek j) d)
  /-- Adjunction `i^* ⊣ i`: `Hom(E_j, a[d]) = Hom_𝒯((i^*E_j), a[d])` for `a ∈ 𝒯`. -/
  adj_star : ∀ {a : Obj} (j : Fin n) (d : ℤ), InT a → (HomZero (E j) a d ↔ HomZero (star j) a d)
  /-- `RHomNZ i j`: `RHom(E_i, E_j) ≠ 0`. -/
  RHomNZ : Fin n → Fin n → Prop
  /-- `d_ij`, the least `d` with `Hom^d(E_i, E_j) ≠ 0`. -/
  dmin : Fin n → Fin n → ℤ
  homZero_below_dmin : ∀ {i j : Fin n} {d : ℤ}, RHomNZ i j → d < dmin i j → HomZero (E i) (E j) d
  homZero_of_RHom_zero : ∀ {i j : Fin n} {d : ℤ}, ¬ RHomNZ i j → HomZero (E i) (E j) d

namespace EntryEnv

variable {n : ℕ} (V : EntryEnv.{u} n)

/-- The heart shift `k_j = 1 − ⌈φ(E_j)⌉`.

v3: l. 1350–1352; l. 1370 -/
noncomputable def k (j : Fin n) : ℤ := heartShift (V.phi j)

/-- `a ∈ 𝒫_τ(0,1]`: a nonzero object of `𝒯` with all HN phases in `(0,1]`.

v3: l. 1370–1372 -/
def InHeartT (a : V.Obj) : Prop :=
  V.InT a ∧ ¬ V.IsZero a ∧ 0 < V.phiMinus a ∧ V.phiMinus a ≤ V.phiPlus a ∧ V.phiPlus a ≤ 1

/-- The inequalities (a)–(c) of Prop. `prop:entry-criterion`.

v3: prop:entry-criterion, l. 1343 -/
def Criterion : Prop :=
  (∀ j : Fin n, V.p ≤ j.val → ¬ V.IsZero (V.shriek j) → V.phi j > V.phiPlus (V.shriek j) + 2) ∧
  (∀ j : Fin n, j.val < V.p → ¬ V.IsZero (V.star j) → V.phi j < V.phiMinus (V.star j) - 2) ∧
  (∀ i j : Fin n, i < j → V.RHomNZ i j → V.phi j - V.phi i > 2 - V.dmin i j)

/-- The hypothesis of Lemma `lem:orth` for the glued heart, i.e. `Ext¹` vanishing from every
factor to every later factor:
* `Ext¹(a, E_j[k_j]) = Hom(a, E_j[k_j + 1]) = 0` for `a ∈ 𝒫_τ(0,1]` and `E_j` after `𝒯`;
* `Ext¹(E_j[k_j], a) = Hom(E_j, a[1 − k_j]) = 0` for `E_j` before `𝒯`;
* `Ext¹(E_i[k_i], E_j[k_j]) = Hom^{1 + k_j − k_i}(E_i, E_j) = 0` for `i < j`.

v3: lem:orth, l. 1288; l. 1376–1391 -/
def OrthHyp : Prop :=
  (∀ a, V.InHeartT a → ∀ j : Fin n, V.p ≤ j.val → V.HomZero a (V.E j) (V.k j + 1)) ∧
  (∀ a, V.InHeartT a → ∀ j : Fin n, j.val < V.p → V.HomZero (V.E j) a (1 - V.k j)) ∧
  (∀ i j : Fin n, i < j → V.HomZero (V.E i) (V.E j) (1 + V.k j - V.k i))

/-- The bounds `−φ(E_j) < k_j ≤ 1 − φ(E_j)` on the heart shift.

v3: l. 1370 -/
theorem k_bounds (j : Fin n) : -V.phi j < V.k j ∧ (V.k j : ℝ) ≤ 1 - V.phi j := by
  have := heartShift_spec (V.phi j)
  simp only [k]
  constructor <;> linarith [this.1, this.2]

/-- **Prop. `prop:entry-criterion`.** The inequalities (a)–(c) imply the hypothesis of
Lemma `lem:orth`. The three cases are the three estimates of the paper's proof.

v3: prop:entry-criterion, l. 1343 -/
theorem entry_criterion (h : V.Criterion) : V.OrthHyp := by
  obtain ⟨ha, hb, hc⟩ := h
  refine ⟨fun a hA j hj ↦ ?_, fun a hA j hj ↦ ?_, fun i j hij ↦ ?_⟩
  · -- `j > p`: `Hom(a, (i^!E_j)[k_j + 1])`, phases `≤ φ⁺(i^!E_j) + 2 − φ(E_j) < 0 < φ⁻(a)`
    obtain ⟨hT, hnz, hpos, -, -⟩ := hA
    rw [V.adj_shriek j _ hT]
    by_cases hz : V.IsZero (V.shriek j)
    · exact V.homZero_of_isZero_right hz
    · apply V.homZero_of_phase hT (V.shriek_inT j) hnz hz
      have := ha j hj hz
      have := (V.k_bounds j).2
      push_cast
      linarith
  · -- `j ≤ p`: `Hom(i^*E_j, a[1 − k_j])`, phases of `a[1 − k_j]` `< 2 + φ(E_j) < φ⁻(i^*E_j)`
    obtain ⟨hT, hnz, -, -, hle⟩ := hA
    rw [V.adj_star j _ hT]
    by_cases hz : V.IsZero (V.star j)
    · exact V.homZero_of_isZero_left hz
    · apply V.homZero_of_phase (V.star_inT j) hT hz hnz
      have := hb j hj hz
      have := (V.k_bounds j).1
      push_cast
      linarith
  · -- exceptional pairs: `1 + k_j − k_i < 2 − (φ(E_j) − φ(E_i)) < d_ij`
    by_cases hR : V.RHomNZ i j
    · apply V.homZero_below_dmin hR
      have h1 := hc i j hij hR
      have h2 := (V.k_bounds j).2
      have h3 := (V.k_bounds i).1
      have : ((1 + V.k j - V.k i : ℤ) : ℝ) < V.dmin i j := by push_cast; linarith
      exact_mod_cast this
    · exact V.homZero_of_RHom_zero hR

/-- `Hom^{≤1}`-vanishing from every factor heart to every later one (the first assertion of
Prop. `prop:natural-tail`(1)): `Hom^m(a, E_j[k_j]) = 0`, `Hom^m(E_j[k_j], a) = 0` and
`Hom^m(E_i[k_i], E_j[k_j]) = 0` for every `m ≤ 1`. `OrthHyp` is the case `m = 1`.

v3: prop:natural-tail, l. 3183; l. 3261–3275 -/
def OrthHypLe : Prop :=
  ∀ m : ℤ, m ≤ 1 →
    (∀ a, V.InHeartT a → ∀ j : Fin n, V.p ≤ j.val → V.HomZero a (V.E j) (V.k j + m)) ∧
    (∀ a, V.InHeartT a → ∀ j : Fin n, j.val < V.p → V.HomZero (V.E j) a (m - V.k j)) ∧
    (∀ i j : Fin n, i < j → V.HomZero (V.E i) (V.E j) (m + V.k j - V.k i))

/-- **The inequalities (a)–(c) give `Hom^{≤1}`-vanishing**, by the estimates of
`entry_criterion`, each monotone in the degree `m ≤ 1` (the step "Thus the gaps give
`Hom^{≤1}(𝒜_i, 𝒜_j) = 0`" of the proof of Prop. `prop:natural-tail`).

v3: prop:natural-tail, l. 3183; l. 3261–3275 -/
theorem entry_criterion_le (h : V.Criterion) : V.OrthHypLe := by
  obtain ⟨ha, hb, hc⟩ := h
  intro m hm
  have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast hm
  refine ⟨fun a hA j hj ↦ ?_, fun a hA j hj ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨hT, hnz, hpos, -, -⟩ := hA
    rw [V.adj_shriek j _ hT]
    by_cases hz : V.IsZero (V.shriek j)
    · exact V.homZero_of_isZero_right hz
    · apply V.homZero_of_phase hT (V.shriek_inT j) hnz hz
      have := ha j hj hz
      have := (V.k_bounds j).2
      push_cast
      linarith
  · obtain ⟨hT, hnz, -, -, hle⟩ := hA
    rw [V.adj_star j _ hT]
    by_cases hz : V.IsZero (V.star j)
    · exact V.homZero_of_isZero_left hz
    · apply V.homZero_of_phase (V.star_inT j) hT hz hnz
      have := hb j hj hz
      have := (V.k_bounds j).1
      push_cast
      linarith
  · by_cases hR : V.RHomNZ i j
    · apply V.homZero_below_dmin hR
      have h1 := hc i j hij hR
      have h2 := (V.k_bounds j).2
      have h3 := (V.k_bounds i).1
      have : ((m + V.k j - V.k i : ℤ) : ℝ) < V.dmin i j := by push_cast; linarith
      exact_mod_cast this
    · exact V.homZero_of_RHom_zero hR

end EntryEnv

/-! ### The dictionary between `EntryEnv` and `GluedHeart`

`EntryEnv.OrthHyp` is stated with `Hom(−, −[d])` in `𝒟`; `GluedHeart.OrthHyp` with `Ext¹` in the
glued heart. They share no data, so neither implies the other (`bridge_not_derivable` below). The
dictionary `EntryGlue` says which factor of the glued heart is `𝒯` and which are the `⟨E_j⟩`, in
the order of `𝒟 = ⟨E_0, …, E_{p−1}, 𝒯, E_p, …, E_{n−1}⟩`, and that on each pair of factor hearts
(`𝒫_τ(0,1]` and the `E_j[k_j]^{⊕m}`) `Ext¹` is computed by `Hom(−, −[1])`. From it the bridge is
proved (`EntryGlue.orthHyp`). -/

/-- The dictionary between the entry data `V` and a glued heart `M` with factors indexed by `ι`.

v3: l. 1376–1391 -/
structure EntryGlue {n : ℕ} {ι : Type*} [LinearOrder ι] (V : EntryEnv.{u} n)
    (M : GluedHeart.{v} ι) where
  /-- The factor of `M` that is `𝒯` (`none`) or `⟨E_j⟩` (`some j`). -/
  pos : Option (Fin n) → ι
  pos_surj : Function.Surjective pos
  /-- The factors are in the order of `𝒟 = ⟨E_0, …, E_{p−1}, 𝒯, E_p, …, E_{n−1}⟩`. -/
  order_TE : ∀ j : Fin n, pos none < pos (some j) → V.p ≤ j.val
  order_ET : ∀ j : Fin n, pos (some j) < pos none → j.val < V.p
  order_EE : ∀ i j : Fin n, pos (some i) < pos (some j) → i < j
  /-- `Ext¹(a, E_j[k_j]^{⊕m}) = Hom(a, E_j[k_j + 1])^{⊕m}` for `a ∈ 𝒫_τ(0,1]`. -/
  ext_TE : ∀ j : Fin n, (∀ a, V.InHeartT a → V.HomZero a (V.E j) (V.k j + 1)) →
    ∀ {X Y : M.Obj}, M.mem X (pos none) → M.mem Y (pos (some j)) → M.Ext1Zero X Y
  /-- `Ext¹(E_j[k_j]^{⊕m}, a) = Hom(E_j, a[1 − k_j])^{⊕m}`. -/
  ext_ET : ∀ j : Fin n, (∀ a, V.InHeartT a → V.HomZero (V.E j) a (1 - V.k j)) →
    ∀ {X Y : M.Obj}, M.mem X (pos (some j)) → M.mem Y (pos none) → M.Ext1Zero X Y
  /-- `Ext¹(E_i[k_i]^{⊕m}, E_j[k_j]^{⊕m'}) = Hom^{1 + k_j − k_i}(E_i, E_j)^{⊕mm'}`. -/
  ext_EE : ∀ i j : Fin n, V.HomZero (V.E i) (V.E j) (1 + V.k j - V.k i) →
    ∀ {X Y : M.Obj}, M.mem X (pos (some i)) → M.mem Y (pos (some j)) → M.Ext1Zero X Y

/-- **The bridge, proved from the dictionary**: the `Ext¹`-vanishing of the entry data is the
hypothesis of Lemma `lem:orth` for the glued heart.

v3: prop:entry-criterion, l. 1343 -/
theorem EntryGlue.orthHyp {n : ℕ} {ι : Type*} [LinearOrder ι] {V : EntryEnv.{u} n}
    {M : GluedHeart.{v} ι} (G : EntryGlue V M) (h : V.OrthHyp) : M.OrthHyp := by
  intro i j X Y hij hX hY
  obtain ⟨a, rfl⟩ := G.pos_surj i
  obtain ⟨b, rfl⟩ := G.pos_surj j
  obtain ⟨h1, h2, h3⟩ := h
  rcases a with _ | a <;> rcases b with _ | b
  · exact absurd hij (lt_irrefl _)
  · exact G.ext_TE b (fun x hx ↦ h1 x hx b (G.order_TE b hij)) hX hY
  · exact G.ext_ET a (fun x hx ↦ h2 x hx a (G.order_ET a hij)) hX hY
  · exact G.ext_EE a b (h3 a b (G.order_EE a b hij)) hX hY

/-! ### Thm `thm:entry`(1), (3): eventual entry along a path -/

/-- **Thm `thm:entry`(3), relative form.** If, along the path, `φ_t(E_j) − φ⁺_{τ_t}(i^!E_j) → +∞`
for the `E_j` after `𝒯`, `φ⁻_{τ_t}(i^*E_j) − φ_t(E_j) → +∞` for those before `𝒯`, and all gaps
`φ_t(E_j) − φ_t(E_i)` (`i < j`) tend to `+∞`, then (a)–(c) hold for all large `t`. (The
right-hand sides `2 − d_ij` of (c) are constants.) This is the form needed on the twisted path,
where the `τ_t`-phases drift.

v3: thm:entry, l. 3326; l. 3396–3402 -/
theorem entry_eventually {n p : ℕ} (phi : ℝ → Fin n → ℝ) (Bplus Bminus : ℝ → Fin n → ℝ)
    (dmin : Fin n → Fin n → ℤ)
    (h_after : ∀ j : Fin n, p ≤ j.val → Tendsto (fun t ↦ phi t j - Bplus t j) atTop atTop)
    (h_before : ∀ j : Fin n, j.val < p → Tendsto (fun t ↦ Bminus t j - phi t j) atTop atTop)
    (h_gap : ∀ i j : Fin n, i < j → Tendsto (fun t ↦ phi t j - phi t i) atTop atTop) :
    ∀ᶠ t in atTop, (∀ j : Fin n, p ≤ j.val → phi t j > Bplus t j + 2) ∧
      (∀ j : Fin n, j.val < p → phi t j < Bminus t j - 2) ∧
      (∀ i j : Fin n, i < j → phi t j - phi t i > 2 - dmin i j) := by
  refine ((eventually_all.2 fun j ↦ ?_).and ((eventually_all.2 fun j ↦ ?_).and
    (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_)))
  · by_cases hj : p ≤ j.val
    · filter_upwards [(h_after j hj).eventually_gt_atTop 2] with t ht _
      linarith
    · exact Eventually.of_forall fun t h ↦ absurd h hj
  · by_cases hj : j.val < p
    · filter_upwards [(h_before j hj).eventually_gt_atTop 2] with t ht _
      linarith
    · exact Eventually.of_forall fun t h ↦ absurd h hj
  · by_cases hij : i < j
    · filter_upwards [(h_gap i j hij).eventually_gt_atTop (2 - dmin i j)] with t ht _
      exact ht
    · exact Eventually.of_forall fun t h ↦ absurd h hij

theorem tendsto_of_linear_lower {f : ℝ → ℝ} {r C : ℝ} (hr : 0 < r) (h : ∀ t, r * t - C ≤ f t) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop_mono h
  exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hr)

/-- **Thm `thm:entry`(3), linear rates.** If `φ_t(E_j) = c_j t + O(1)` and the `τ_t`-phase bounds
are `c_𝒜 t + O(1)` (`c_𝒜 = 0` on the untwisted path), with `c_j > c_𝒜` after `𝒯`, `c_j < c_𝒜` before
`𝒯`, and `c_i < c_j` for `i < j`, then (a)–(c) hold for all large `t`.

v3-note: The `O(1)` bounds are required for all real `t`, not only as `t → ∞` (stronger than needed;
harmless after changing the functions for small `t`).

v3: thm:entry, l. 3326; l. 3351–3357 -/
theorem entry_eventually_linear {n p : ℕ} (phi : ℝ → Fin n → ℝ) (Bplus Bminus : ℝ → Fin n → ℝ)
    (dmin : Fin n → Fin n → ℤ) (c : Fin n → ℝ) (cA C : ℝ)
    (hphi : ∀ t j, |phi t j - c j * t| ≤ C) (hBp : ∀ t j, |Bplus t j - cA * t| ≤ C)
    (hBm : ∀ t j, |Bminus t j - cA * t| ≤ C)
    (h_after : ∀ j : Fin n, p ≤ j.val → cA < c j) (h_before : ∀ j : Fin n, j.val < p → c j < cA)
    (h_gap : ∀ i j : Fin n, i < j → c i < c j) :
    ∀ᶠ t in atTop, (∀ j : Fin n, p ≤ j.val → phi t j > Bplus t j + 2) ∧
      (∀ j : Fin n, j.val < p → phi t j < Bminus t j - 2) ∧
      (∀ i j : Fin n, i < j → phi t j - phi t i > 2 - dmin i j) := by
  apply entry_eventually phi Bplus Bminus dmin
  · intro j hj
    refine tendsto_of_linear_lower (sub_pos.mpr (h_after j hj)) (C := 2 * C) fun t ↦ ?_
    have h1 := (abs_le.mp (hphi t j)).1
    have h2 := (abs_le.mp (hBp t j)).2
    nlinarith
  · intro j hj
    refine tendsto_of_linear_lower (sub_pos.mpr (h_before j hj)) (C := 2 * C) fun t ↦ ?_
    have h1 := (abs_le.mp (hphi t j)).2
    have h2 := (abs_le.mp (hBm t j)).1
    nlinarith
  · intro i j hij
    refine tendsto_of_linear_lower (sub_pos.mpr (h_gap i j hij)) (C := 2 * C) fun t ↦ ?_
    have h1 := (abs_le.mp (hphi t j)).1
    have h2 := (abs_le.mp (hphi t i)).2
    nlinarith

/-- **Thm `thm:entry`(1), in the models.** For a path of entry data `V t` satisfying the
hypotheses of `entry_eventually`, the hypothesis of Lemma `lem:orth` holds for all large `t`.

v3: thm:entry, l. 3326 -/
theorem entry_orth_eventually {n : ℕ} (V : ℝ → EntryEnv.{u} n) (p : ℕ) (hp : ∀ t, (V t).p = p)
    (dmin : Fin n → Fin n → ℤ) (hd : ∀ t, (V t).dmin = dmin)
    (h_after : ∀ j : Fin n, p ≤ j.val →
      Tendsto (fun t ↦ (V t).phi j - (V t).phiPlus ((V t).shriek j)) atTop atTop)
    (h_before : ∀ j : Fin n, j.val < p →
      Tendsto (fun t ↦ (V t).phiMinus ((V t).star j) - (V t).phi j) atTop atTop)
    (h_gap : ∀ i j : Fin n, i < j → Tendsto (fun t ↦ (V t).phi j - (V t).phi i) atTop atTop) :
    ∀ᶠ t in atTop, (V t).OrthHyp := by
  filter_upwards [entry_eventually (fun t ↦ (V t).phi) (fun t j ↦ (V t).phiPlus ((V t).shriek j))
    (fun t j ↦ (V t).phiMinus ((V t).star j)) dmin h_after h_before h_gap]
    with t ⟨ha, hb, hc⟩
  apply EntryEnv.entry_criterion
  refine ⟨fun j hj _ ↦ ha j (hp t ▸ hj), fun j hj _ ↦ hb j (hp t ▸ hj), fun i j hij _ ↦ ?_⟩
  rw [hd t]; exact hc i j hij

/-- **`Hom^{≤1}`-vanishing along a path.** Under the hypotheses of `entry_orth_eventually`,
`Hom^{≤1}(𝒜_i, 𝒜_j) = 0` for `i < j` holds for all large `t`.

v3: prop:natural-tail, l. 3183; l. 3261–3275 -/
theorem entry_orthLe_eventually {n : ℕ} (V : ℝ → EntryEnv.{u} n) (p : ℕ) (hp : ∀ t, (V t).p = p)
    (dmin : Fin n → Fin n → ℤ) (hd : ∀ t, (V t).dmin = dmin)
    (h_after : ∀ j : Fin n, p ≤ j.val →
      Tendsto (fun t ↦ (V t).phi j - (V t).phiPlus ((V t).shriek j)) atTop atTop)
    (h_before : ∀ j : Fin n, j.val < p →
      Tendsto (fun t ↦ (V t).phiMinus ((V t).star j) - (V t).phi j) atTop atTop)
    (h_gap : ∀ i j : Fin n, i < j → Tendsto (fun t ↦ (V t).phi j - (V t).phi i) atTop atTop) :
    ∀ᶠ t in atTop, (V t).OrthHypLe := by
  filter_upwards [entry_eventually (fun t ↦ (V t).phi) (fun t j ↦ (V t).phiPlus ((V t).shriek j))
    (fun t j ↦ (V t).phiMinus ((V t).star j)) dmin h_after h_before h_gap]
    with t ⟨ha, hb, hc⟩
  apply EntryEnv.entry_criterion_le
  refine ⟨fun j hj _ ↦ ha j (hp t ▸ hj), fun j hj _ ↦ hb j (hp t ▸ hj), fun i j hij _ ↦ ?_⟩
  rw [hd t]; exact hc i j hij

/-- **Thm `thm:entry`(1), decomposition.** If, for each large `t`, the `Ext¹`-vanishing of the
entry data is the hypothesis of Lemma `lem:orth` for the glued heart `M t` (`bridge`), then for
all large `t` every object of the heart of `σ_t` is a direct sum of objects of the factor
hearts.

v3: thm:entry, l. 3326 -/
theorem entry_decomp_eventually {ι : Type*} [LinearOrder ι] {n : ℕ}
    (V : ℝ → EntryEnv.{u} n) (M : ℝ → GluedHeart.{u} ι)
    (bridge : ∀ t, (V t).OrthHyp → (M t).OrthHyp) (hV : ∀ᶠ t in atTop, (V t).OrthHyp) :
    ∀ᶠ t in atTop, ∀ E, (M t).InHeart E →
      ∃ F : ι → (M t).Obj, (∀ i, (M t).mem (F i) i) ∧ E = (M t).dsum F := by
  filter_upwards [hV] with t ht E hE
  exact (M t).orth_decomp (bridge t ht) hE

/-- **Thm `thm:entry`(1), decomposition, without the bridge hypothesis.** If for each `t` the glued
heart `M t` and the entry data `V t` are related by the dictionary `EntryGlue`, and the paths
satisfy the hypotheses of `entry_orth_eventually`, then for all large `t` every object of the
heart of `σ_t` is a direct sum of objects of the factor hearts.

v3: thm:entry, l. 3326 -/
theorem entry_decomp_eventually_of_glue {ι : Type*} [LinearOrder ι] {n : ℕ}
    (V : ℝ → EntryEnv.{u} n) (M : ℝ → GluedHeart.{v} ι) (G : ∀ t, EntryGlue (V t) (M t))
    (p : ℕ) (hp : ∀ t, (V t).p = p) (dmin : Fin n → Fin n → ℤ) (hd : ∀ t, (V t).dmin = dmin)
    (h_after : ∀ j : Fin n, p ≤ j.val →
      Tendsto (fun t ↦ (V t).phi j - (V t).phiPlus ((V t).shriek j)) atTop atTop)
    (h_before : ∀ j : Fin n, j.val < p →
      Tendsto (fun t ↦ (V t).phiMinus ((V t).star j) - (V t).phi j) atTop atTop)
    (h_gap : ∀ i j : Fin n, i < j → Tendsto (fun t ↦ (V t).phi j - (V t).phi i) atTop atTop) :
    ∀ᶠ t in atTop, ∀ E, (M t).InHeart E →
      ∃ F : ι → (M t).Obj, (∀ i, (M t).mem (F i) i) ∧ E = (M t).dsum F := by
  filter_upwards [entry_orth_eventually V p hp dmin hd h_after h_before h_gap] with t ht E hE
  exact (M t).orth_decomp ((G t).orthHyp ht) hE

/-! ### Consistency of `EntryEnv` and `EntryGlue`

`toyEntry`: the factor `𝒯` is modelled by objects `T_φ` of every real phase `φ` with
`Hom(T_φ, T_{φ'}[d]) ≠ 0` iff `φ = φ' + d` (as in `D^b(pt)`); the exceptional objects `E_j` have
`i^!E_j = T_{s_j}`, `i^*E_j = T_{r_j}` and `Hom^d(E_i, E_j) ≠ 0` iff `i = j, d = 0` or
`i < j, d = δ_ij`. Every field of `EntryEnv` holds for all data `(φ_j, s_j, r_j, δ_ij, p)`. The
criterion and the hypothesis of Lemma `lem:orth` are genuine constraints there:
`toyEntry_not_orthHyp` violates the hypothesis, `toyEntry_criterion` satisfies the criterion, and
`toyEntry_path_orthHyp` runs `entry_orth_eventually` along a path with diverging phases. -/

/-- `Hom(X, Y[d]) = 0` in the toy entry model (`none` is the zero object). -/
def ToyHom {n : ℕ} (s r : Fin n → ℝ) (δ : Fin n → Fin n → ℤ) :
    Option (ℝ ⊕ Fin n) → Option (ℝ ⊕ Fin n) → ℤ → Prop
  | none, _, _ => True
  | some _, none, _ => True
  | some (.inl φ), some (.inl φ'), d => φ ≠ φ' + d
  | some (.inl φ), some (.inr j), d => φ ≠ s j + d
  | some (.inr j), some (.inl φ), d => r j ≠ φ + d
  | some (.inr i), some (.inr j), d => ¬ ((i = j ∧ d = 0) ∨ (i < j ∧ d = δ i j))

/-- Objects of `𝒯` in the toy model. -/
def ToyInT {n : ℕ} : Option (ℝ ⊕ Fin n) → Prop
  | some (.inr _) => False
  | _ => True

/-- The phase of `T_φ` (and `0` for the other objects). -/
def toyPhase {n : ℕ} : Option (ℝ ⊕ Fin n) → ℝ
  | some (.inl φ) => φ
  | _ => 0

/-- The toy entry data. -/
def toyEntry (n : ℕ) (phi s r : Fin n → ℝ) (δ : Fin n → Fin n → ℤ) (p : ℕ) :
    EntryEnv.{0} n where
  Obj := Option (ℝ ⊕ Fin n)
  HomZero := ToyHom s r δ
  IsZero x := x = none
  InT := ToyInT
  phiPlus := toyPhase
  phiMinus := toyPhase
  E j := some (.inr j)
  phi := phi
  p := p
  shriek j := some (.inl (s j))
  star j := some (.inl (r j))
  shriek_inT _ := trivial
  star_inT _ := trivial
  homZero_of_phase {B B' d} hB hB' hB0 hB0' h := by
    rcases B with _ | B | B
    · exact absurd rfl hB0
    · rcases B' with _ | B' | B'
      · exact absurd rfl hB0'
      · exact ne_of_gt h
      · exact hB'.elim
    · exact hB.elim
  homZero_of_isZero_right {B B' d} h := by
    subst h; rcases B with _ | B | B <;> trivial
  homZero_of_isZero_left {B B' d} h := by subst h; trivial
  adj_shriek {a} j d ha := by
    rcases a with _ | a | a
    · exact Iff.rfl
    · exact Iff.rfl
    · exact ha.elim
  adj_star {a} j d ha := by
    rcases a with _ | a | a
    · exact Iff.rfl
    · exact Iff.rfl
    · exact ha.elim
  RHomNZ i j := i ≤ j
  dmin i j := if i = j then 0 else δ i j
  homZero_below_dmin {i j d} _ hd := by
    change ¬ ((i = j ∧ d = 0) ∨ (i < j ∧ d = δ i j))
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte] at hd; rintro (⟨-, h⟩ | ⟨h, -⟩)
      · omega
      · exact lt_irrefl _ h
    · simp only [hij, ↓reduceIte] at hd; rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact hij h
      · omega
  homZero_of_RHom_zero {i j d} h := by
    change ¬ ((i = j ∧ d = 0) ∨ (i < j ∧ d = δ i j))
    rintro (⟨rfl, -⟩ | ⟨hlt, -⟩)
    · exact h le_rfl
    · exact h hlt.le

/-- The hypothesis of Lemma `lem:orth` fails in the toy model when `T_{1/2}` sits at the phase
`s_0 + k_0 + 1` of `i^!E_0[k_0 + 1]` (`φ(E_0) = 0`, so `k_0 = 1`, and `s_0 = −3/2`).

v3: beyond (cf. prop:entry-criterion, l. 1343) -/
theorem toyEntry_not_orthHyp :
    ¬ (toyEntry 1 (fun _ ↦ 0) (fun _ ↦ -3 / 2) (fun _ ↦ 0) (fun _ _ ↦ 0) 0).OrthHyp := by
  rintro ⟨h1, -, -⟩
  have hk : (toyEntry 1 (fun _ ↦ 0) (fun _ ↦ -3 / 2) (fun _ ↦ 0) (fun _ _ ↦ 0) 0).k 0 = 1 := by
    simp [EntryEnv.k, heartShift, toyEntry]
  have ha : (toyEntry 1 (fun _ ↦ 0) (fun _ ↦ -3 / 2) (fun _ ↦ 0) (fun _ _ ↦ 0) 0).InHeartT
      (some (.inl (1 / 2))) := by
    refine ⟨trivial, by simp [toyEntry], ?_, le_rfl, ?_⟩
    · change (0 : ℝ) < toyPhase (some (.inl (1 / 2)) : Option (ℝ ⊕ Fin 1)); norm_num [toyPhase]
    · change toyPhase (some (.inl (1 / 2)) : Option (ℝ ⊕ Fin 1)) ≤ 1; norm_num [toyPhase]
  have := h1 _ ha 0 (Nat.zero_le _)
  rw [hk] at this
  apply this
  norm_num

/-- The criterion (a)–(c) holds in the toy model for `φ(E_0) = 10`, `i^!E_0 = T_0`, so the
hypothesis of Lemma `lem:orth` follows by `entry_criterion`.

v3: beyond (cf. prop:entry-criterion, l. 1343) -/
theorem toyEntry_criterion :
    (toyEntry 1 (fun _ ↦ 10) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) 0).Criterion := by
  refine ⟨fun j _ _ ↦ ?_, fun j hj _ ↦ absurd hj (Nat.not_lt_zero _), fun i j hij _ ↦ ?_⟩
  · change (10 : ℝ) > toyPhase (some (.inl 0) : Option (ℝ ⊕ Fin 1)) + 2
    simp [toyPhase]; norm_num
  · exact absurd hij (by omega)

/-- `entry_orth_eventually` in the toy model along the path `φ_t(E_j) = (j + 1)t`, `i^!E_j = T_0`
(`𝒯` first): the hypotheses hold, so the hypothesis of Lemma `lem:orth` holds for all large `t`.

v3: beyond (cf. thm:entry, l. 3326) -/
theorem toyEntry_path_orthHyp :
    ∀ᶠ t in atTop, (toyEntry 2 (fun j ↦ ((j : ℕ) + 1 : ℝ) * t) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ 0) 0).OrthHyp := by
  refine entry_orth_eventually _ 0 (fun _ ↦ rfl) (fun i j ↦ if i = j then 0 else 0)
    (fun _ ↦ rfl) (fun j _ ↦ ?_) (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) (fun i j hij ↦ ?_)
  · change Tendsto (fun t : ℝ ↦ ((j : ℕ) + 1 : ℝ) * t -
        toyPhase (some (.inl 0) : Option (ℝ ⊕ Fin 2)))
      atTop atTop
    simp only [toyPhase, sub_zero]
    exact tendsto_id.const_mul_atTop (by positivity)
  · change Tendsto (fun t : ℝ ↦ ((j : ℕ) + 1 : ℝ) * t - ((i : ℕ) + 1 : ℝ) * t) atTop atTop
    have hlt : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    have : (fun t : ℝ ↦ ((j : ℕ) + 1 : ℝ) * t - ((i : ℕ) + 1 : ℝ) * t) =
        fun t ↦ (((j : ℕ) : ℝ) - (i : ℕ)) * t := by funext t; ring
    rw [this]
    exact tendsto_id.const_mul_atTop (by linarith)

/-- `EntryGlue` is consistent: the toy entry data with `𝒯` first and one exceptional object, and
the toy glued heart (factor `0` is `𝒯`, factor `1` is `⟨E_0⟩`).

v3: beyond (cf. prop:entry-criterion, l. 1343) -/
noncomputable def toyEntryGlue (phi s r : Fin 1 → ℝ) (δ : Fin 1 → Fin 1 → ℤ) :
    EntryGlue (toyEntry 1 phi s r δ 0) toyHeart where
  pos o := o.elim 0 fun _ ↦ 1
  pos_surj i := by
    fin_cases i
    · exact ⟨none, rfl⟩
    · exact ⟨some 0, rfl⟩
  order_TE _ _ := Nat.zero_le _
  order_ET j h := absurd h (by simp)
  order_EE i j h := absurd h (by simp)
  ext_TE _ _ _ _ _ _ := trivial
  ext_ET _ _ _ _ _ _ := trivial
  ext_EE _ _ _ _ _ _ _ := trivial

/-- **The bridge is not a consequence of the other fields.** There are entry data satisfying the
hypothesis of Lemma `lem:orth` and a glued heart violating it: the toy heart with
`Ext¹(S_0, S_1) ≠ 0` (allowed, since `S_0` precedes `S_1`).

v3: beyond (cf. prop:entry-criterion, l. 1343) -/
def toyHeartExt : GluedHeart.{0} (Fin 2) where
  Obj := Fin 2 → ℕ
  zero := 0
  dsum F := F 0 + F 1
  mem X i := ∀ j, j ≠ i → X j = 0
  IsExt E X Y := E = X + Y
  Ext1Zero X Y := X 0 = 0 ∨ Y 1 = 0
  Sub S E := S ≤ E
  HomZero X Y := ∀ l, X l = 0 ∨ Y l = 0
  phase _ := 0
  zero_mem := toyHeart.zero_mem
  dsum_single := toyHeart.dsum_single
  mem_ext := toyHeart.mem_ext
  split {k E X Y} hE _ := toyHeart.split (k := k) (E := E) (X := X) (Y := Y) hE
    (fun _ _ ↦ trivial)
  semiorth_ext {i j X Y} hji hX _ := by
    left
    have hi : i = 1 := by fin_cases i <;> fin_cases j <;> simp_all
    exact hX 0 (by rw [hi]; decide)
  semiorth_hom := toyHeart.semiorth_hom
  glue_hom := toyHeart.glue_hom
  sub_summand_zero := toyHeart.sub_summand_zero
  decomp_destab := toyHeart.decomp_destab
  sub_trans := toyHeart.sub_trans
  sub_dsum := toyHeart.sub_dsum
  sub_summand := toyHeart.sub_summand
  phase_dsum := toyHeart.phase_dsum
  isExt_dsum := toyHeart.isExt_dsum

theorem bridge_not_derivable :
    ∃ (V : EntryEnv.{0} 1) (M : GluedHeart.{0} (Fin 2)), V.OrthHyp ∧ ¬ M.OrthHyp := by
  refine ⟨toyEntry 1 (fun _ ↦ 10) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) 0, toyHeartExt,
    EntryEnv.entry_criterion _ toyEntry_criterion, fun h ↦ ?_⟩
  have := @h 0 1 (e2 0 1) (e2 1 1) (by decide) (fun j hj ↦ e2_ne _ hj) (fun j hj ↦ e2_ne _ hj)
  simp [toyHeartExt, e2] at this

/-! ### Lemma `lem:serre-rotation`: the key step

For `⟨𝒞, E⟩` with `E` exceptional, `σ` glued from it and `S(E)` `σ`-stable of phase `ψ`, the
delicate step of the proof is the Collins–Polishchuk gluing condition
`Hom^{≤0}(S(E), 𝒫(ψ − 1, ψ] ∩ 𝒞) = 0`. `SerreRotation` records the facts the paper's proof uses
and `SerreRotation.gluing_condition` derives the condition from them. The fields are the inputs
named in the proof: `S(E)` is simple in the abelian category `𝒫(ψ)` and not in `𝒞`; `𝒫(φ) ∩ 𝒞` is
closed under subobjects in `𝒫(φ)` (because `σ` is glued; compare
`GluedHeart.sub_mem_of_exactProj`); phases kill `Hom(S(E), F[k])`, `k < 0`; and a morphism
`S(E) → F` factors through the phase-`ψ` Harder–Narasimhan factor of `F`, which lies in `𝒞` when
`F` does (`𝒫(φ) ∩ 𝒞` is the slicing of `σ|_𝒞`). The remaining assertions of the lemma (the glued
heart is contained in `𝒫(ψ − 1, ψ]`, hence equal to it) are not formalized. -/

/-- The inputs of the key step of Lemma `lem:serre-rotation`. `HomZero X Y k` means
`Hom(X, Y[k]) = 0`; `InP φ X` means `X ∈ 𝒫(φ)`; `InSlab X` means `X ∈ 𝒫(ψ − 1, ψ]`; `Mono X Y`
means `X ↪ Y` in `𝒫(ψ)`.

v3: lem:serre-rotation, l. 3622; l. 3634–3645 -/
structure SerreRotation where
  /-- Objects of `𝒟` (up to isomorphism). -/
  Obj : Type u
  /-- `HomZero X Y k`: `Hom(X, Y[k]) = 0`. -/
  HomZero : Obj → Obj → ℤ → Prop
  /-- Membership in `𝒞 = ^⊥S(E)`. -/
  InC : Obj → Prop
  /-- `InP φ X`: `X` lies in the slice `𝒫(φ)`. -/
  InP : ℝ → Obj → Prop
  /-- Membership in `𝒫(ψ − 1, ψ]`. -/
  InSlab : Obj → Prop
  /-- `Mono X Y`: there is a monomorphism `X → Y` in `𝒫(ψ)`. -/
  Mono : Obj → Obj → Prop
  /-- The object `S(E)`. -/
  S : Obj
  /-- The phase of `S(E)`. -/
  ψ : ℝ
  S_mem : InP ψ S
  /-- `S(E) ∉ 𝒞 = ^⊥S(E)` (`RHom(S(E), S(E)) ≠ 0`). -/
  S_not_mem : ¬ InC S
  /-- `S(E)` is simple in `𝒫(ψ)`: a nonzero morphism from it in `𝒫(ψ)` is a monomorphism. -/
  simple : ∀ {Y}, InP ψ Y → ¬ HomZero S Y 0 → Mono S Y
  /-- `𝒫(ψ) ∩ 𝒞` is closed under subobjects in `𝒫(ψ)`. -/
  sub_closed : ∀ {X Y}, InP ψ X → InP ψ Y → InC Y → Mono X Y → InC X
  /-- `Hom(𝒫(ψ), 𝒫(ψ − 1, ψ][k]) = 0` for `k < 0`. -/
  hom_neg : ∀ {F}, InSlab F → ∀ k : ℤ, k < 0 → HomZero S F k
  /-- A nonzero `S(E) → F`, `F ∈ 𝒫(ψ − 1, ψ] ∩ 𝒞`, gives a nonzero `S(E) → F_ψ` to the phase-`ψ`
  Harder–Narasimhan factor of `F`, which lies in `𝒞`. -/
  hn_factor : ∀ {F}, InSlab F → InC F → ¬ HomZero S F 0 →
    ∃ Fψ, InP ψ Fψ ∧ InC Fψ ∧ ¬ HomZero S Fψ 0

/-- **Lemma `lem:serre-rotation`, the key step**: `Hom^{≤0}(S(E), 𝒫(ψ − 1, ψ] ∩ 𝒞) = 0`, the
Collins–Polishchuk gluing condition for `⟨S(E), 𝒞⟩`.

v3: lem:serre-rotation, l. 3622; l. 3639–3645 -/
theorem SerreRotation.gluing_condition (L : SerreRotation.{u}) {F : L.Obj} (hF : L.InSlab F)
    (hC : L.InC F) : ∀ k : ℤ, k ≤ 0 → L.HomZero L.S F k := by
  intro k hk
  rcases hk.lt_or_eq with hk | rfl
  · exact L.hom_neg hF k hk
  · by_contra h
    obtain ⟨Fψ, hP, hCψ, hne⟩ := L.hn_factor hF hC h
    exact L.S_not_mem (L.sub_closed L.S_mem hP hCψ (L.simple hP hne))

/-- `SerreRotation` is consistent: `D^b(pt) ⊕ D^b(pt)`-like data with `𝒞 = ⟨T⟩`, `S(E) = S` of
phase `0`, `T` of phase `−1/2`, and `Hom(X, Y[k]) ≠ 0` only for `X = Y`, `k = 0`.

v3: beyond (cf. lem:serre-rotation, l. 3622) -/
def toySerreRotation : SerreRotation.{0} where
  Obj := Option Bool
  HomZero X Y k := ¬ (X = Y ∧ X ≠ none ∧ k = 0)
  InC X := X ≠ some true
  InP φ X := X = none ∨ (X = some true ∧ φ = 0) ∨ (X = some false ∧ φ = -1 / 2)
  InSlab X := X = none ∨ X = some true ∨ X = some false
  Mono X Y := X = none ∨ X = Y
  S := some true
  ψ := 0
  S_mem := Or.inr (Or.inl ⟨rfl, rfl⟩)
  S_not_mem h := h rfl
  simple {Y} _ h := by
    right; by_contra hne; exact h fun ⟨h1, _, _⟩ ↦ hne h1
  sub_closed {X Y} _ _ hY hXY := by
    rcases hXY with rfl | rfl
    · simp
    · exact hY
  hom_neg {F} _ k hk := fun ⟨_, _, h⟩ ↦ by omega
  hn_factor {F} _ hC h := by
    exfalso; apply h
    rintro ⟨rfl, -, -⟩
    exact hC rfl

end K3Atoms.Gluing
