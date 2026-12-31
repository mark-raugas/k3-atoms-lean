module

public import Mathlib
public import K3Atoms.Gluing
public import K3Atoms.Sectoriality

/-!
# The Sectoriality Lemma in the glued-heart model

Supports Lemma `lem:sectoriality` of arXiv:2608.12191 (v3: lem:sectoriality, l. 1229): if the
phase windows `W_i` of the factors, measured in the glued heart `𝒜`, are separated in the order of
the decomposition, then every `σ`-semistable object of `𝒜` lies in a single factor heart `𝒜_i`.
The model is `Gluing.GluedHeart` with exact projections `Gluing.GluedHeart.ExactProj`, plus the
structure `SectData` whose fields are the inputs of the paper's proof.

## Main definitions

* `SemistableA`, `SemistableI`: semistability in `𝒜` and in `𝒜_i`;
* `window`, `Separated`: the windows `W_i` and their separation;
* `SectData`: the inputs of the proof;
* `HeartSplitSectorial`, `Binding`: split sectoriality of the heart and binding objects;
* `toySect`, `toySectData`: a toy instance.

## Main results

* `semistable_mem_factor`: every `σ`-semistable object of `𝒜` lies in a single factor heart;
* `stable_stableI`: every `σ`-stable object is `σ_i`-stable in a single factor;
* `semistable_semistableI`: every semistable object is `σ_i`-semistable in a single factor;
* `heartSplitSectorial`, `no_binding`: `𝒜` is split sectorial and there are no binding objects;
* `sectorial_of_heart`, `splitSectorial_of_heart`: transfer of the conclusions to the abstract
  `Sectoriality.Model` (Def. `def:sectorial`), given the dictionary that every (semi)stable object
  of `𝒟` is a shift of a (semi)stable object of the heart and that `𝒜_i ⊂ 𝒟_i`;
* Lemma `lem:orth` (v3: lem:orth, l. 1288), from `Ext¹`-vanishing alone: the `σ`-semistable
  objects are the direct sums of `σ_i`-semistable objects of equal phase (`orth_semistable_iff`),
  so `𝒜` is split sectorial (`orth_heartSplitSectorial`). With the dictionary `Gluing.EntryGlue`
  this gives the split sectoriality of Thm `thm:entry`(1) along a path (v3: thm:entry, l. 3326;
  `entry_splitSectorial_eventually`);
* consistency: `toySect p` (two factors, semisimple, phases `p₀`, `p₁`) satisfies every field; for
  `p₀ < p₁` the hypothesis holds (`toySect_separated`), and for `p₀ = p₁` the conclusion fails
  (`toySect_not_sectorial`: `S₀ ⊕ S₁` is semistable and in no factor), so the separation
  hypothesis cannot be dropped.

## Implementation notes

The inputs recorded in `SectData`:

* the glued heart is `𝒫(ψ, ψ + 1]` for some `ψ` (`phase_mem`); the windows are measured in this
  chosen heart (the lemma holds for every choice of `ψ` for which its hypothesis holds);
* `gr_i` maps `𝒜` to `𝒜_i` (`gr_mem`);
* the decomposition filtration: if `gr_i E = 0` for `i > j`, then `0 → gr_j E → E → Q → 0` in `𝒜`
  with `gr_i Q = gr_i E` for `i < j` and `gr_i Q = 0` for `i ≥ j` (`filt`) (v3: l. 1222–1227);
* the sub of a short exact sequence is a subobject (`ext_sub`);
* the see-saw `φ(Y) ≤ φ(E) ⇒ φ(E) ≤ φ(X)` for `0 → Y → E → X → 0` (`seesaw`; `Z` additive);
* `Z = ∑ Z_i ∘ gr_i`, so `φ(X)` is at most the largest phase of a nonzero graded piece
  (`phase_le_gr`; note that `E/S` need not be semistable);
* Harder–Narasimhan bounds in `σ_i`: a nonzero `X ∈ 𝒜_i` has `φ(A) ≤ φ(X) ≤ φ(B)` with `A`, `B`
  `σ_i`-semistable (`hn_bounds`).

The hypothesis is used in the pointwise form `x < y` for `x ∈ W_i`, `y ∈ W_j`, `i < j`
(`Separated`), which the paper's `sup W_i < inf W_j` implies (`separated_of_sup_lt_inf`). So the
Lean statement is slightly stronger than the paper's. The proof compares `φ(gr_j E)` with
`φ(E/S)` directly; the paper's maximal-phase HN factor `S′` is not needed.

## References

* arXiv:2608.12191 (v3), Lemma `lem:sectoriality`, Def. `def:sectorial`, Lemma `lem:orth`,
  Thm `thm:entry`
-/

@[expose] public section

namespace K3Atoms.SectorialityLemma

open Gluing Gluing.GluedHeart

universe u v

variable {ι : Type*} [LinearOrder ι]

/-- `σ`-semistability in `𝒜`. -/
def SemistableA (M : GluedHeart.{u} ι) (E : M.Obj) : Prop :=
  M.InHeart E ∧ E ≠ M.zero ∧ ∀ S, M.InHeart S → M.Sub S E → S ≠ M.zero → M.phase S ≤ M.phase E

/-- `σ_i`-semistability in `𝒜_i`. -/
def SemistableI (M : GluedHeart.{u} ι) (i : ι) (E : M.Obj) : Prop :=
  M.mem E i ∧ E ≠ M.zero ∧ ∀ S, M.mem S i → M.Sub S E → S ≠ M.zero → M.phase S ≤ M.phase E

/-- The window `W_i`: the phases of `σ_i`-semistable objects of `𝒜_i`.

v3: lem:sectoriality, l. 1229 -/
def window (M : GluedHeart.{u} ι) (i : ι) : Set ℝ := {x | ∃ E, SemistableI M i E ∧ M.phase E = x}

/-- The windows are separated in the order of the decomposition (pointwise form).

v3: lem:sectoriality, l. 1229 -/
def Separated (M : GluedHeart.{u} ι) : Prop :=
  ∀ i j, i < j → ∀ x ∈ window M i, ∀ y ∈ window M j, x < y

/-- The inputs of the proof of Lemma `lem:sectoriality` (see the module docstring).

v3: lem:sectoriality, l. 1229; l. 1222–1227 -/
structure SectData (M : GluedHeart.{u} ι) (P : M.ExactProj) where
  /-- The glued heart is `𝒫(ψ, ψ + 1]`. -/
  ψ : ℝ
  phase_mem : ∀ {X : M.Obj}, M.InHeart X → X ≠ M.zero → ψ < M.phase X ∧ M.phase X ≤ ψ + 1
  gr_mem : ∀ {X : M.Obj} (i : ι), M.InHeart X → M.mem (P.gr i X) i
  /-- The decomposition filtration: the top graded piece is a subobject. -/
  filt : ∀ {E : M.Obj} (j : ι), M.InHeart E → (∀ i, j < i → P.gr i E = M.zero) →
    ∃ Q, M.InHeart Q ∧ M.IsExt E Q (P.gr j E) ∧ (∀ i, i < j → P.gr i Q = P.gr i E) ∧
      ∀ i, j ≤ i → P.gr i Q = M.zero
  ext_sub : ∀ {E X Y : M.Obj}, M.IsExt E X Y → M.Sub Y E
  seesaw : ∀ {E X Y : M.Obj}, M.IsExt E X Y → X ≠ M.zero → Y ≠ M.zero →
    M.phase Y ≤ M.phase E → M.phase E ≤ M.phase X
  phase_le_gr : ∀ {X : M.Obj}, M.InHeart X → X ≠ M.zero →
    ∃ i, P.gr i X ≠ M.zero ∧ M.phase X ≤ M.phase (P.gr i X)
  hn_bounds : ∀ {X : M.Obj} {i : ι}, M.mem X i → X ≠ M.zero →
    ∃ A B, SemistableI M i A ∧ SemistableI M i B ∧ M.phase A ≤ M.phase X ∧ M.phase X ≤ M.phase B

variable {M : GluedHeart.{u} ι} {P : M.ExactProj}

/-- The paper's hypothesis `sup W_i < inf W_j` implies the pointwise one (the windows lie in
`(ψ, ψ + 1]`, so they are bounded). The hypothesis is required only for nonempty windows: in
Lean `sSup ∅ = sInf ∅ = 0`, whereas the paper's sup/inf over `∅` are `∓∞`, so an unconditional
hypothesis could fail where the paper's holds (a window is empty only when `𝒜_i = 0`).

v3: lem:sectoriality, l. 1229 -/
theorem separated_of_sup_lt_inf (D : SectData M P)
    (h : ∀ i j, i < j → (window M i).Nonempty → (window M j).Nonempty →
      sSup (window M i) < sInf (window M j)) : Separated M := by
  have hbdd : ∀ i, BddAbove (window M i) ∧ BddBelow (window M i) := fun i ↦
    ⟨⟨D.ψ + 1, by rintro _ ⟨E, hE, rfl⟩; exact (D.phase_mem (InHeart.base hE.1) hE.2.1).2⟩,
     ⟨D.ψ, by rintro _ ⟨E, hE, rfl⟩; exact (D.phase_mem (InHeart.base hE.1) hE.2.1).1.le⟩⟩
  intro i j hij x hx y hy
  calc x ≤ sSup (window M i) := le_csSup (hbdd i).1 hx
    _ < sInf (window M j) := h i j hij ⟨x, hx⟩ ⟨y, hy⟩
    _ ≤ y := csInf_le (hbdd j).2 hy

theorem gr_zero (i j : ι) (hij : i ≠ j) : P.gr i M.zero = M.zero :=
  P.gr_of_mem (M.zero_mem j) hij

/-- **Lemma `lem:sectoriality`, core.** With separated windows, every `σ`-semistable object of the
glued heart lies in a single factor heart.

v3: lem:sectoriality, l. 1229 -/
theorem semistable_mem_factor [Fintype ι] [Nonempty ι] (D : SectData M P) (hsep : Separated M)
    {E : M.Obj} (hE : SemistableA M E) : ∃ i, M.mem E i := by
  classical
  obtain ⟨hH, hne, hss⟩ := hE
  by_contra hnot
  push Not at hnot
  -- the support of `E` is nonempty
  have hsupp : (Finset.univ.filter fun i ↦ P.gr i E ≠ M.zero).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h0
    obtain ⟨k⟩ := ‹Nonempty ι›
    exact hnot k (P.mem_of_gr hH fun i _ ↦ by simpa using h0 (Finset.mem_univ i))
  set j := (Finset.univ.filter fun i ↦ P.gr i E ≠ M.zero).max' hsupp
  have hjmax : ∀ i, j < i → P.gr i E = M.zero := by
    intro i hi
    by_contra h
    have := Finset.le_max' (Finset.univ.filter fun i ↦ P.gr i E ≠ M.zero) i (by simp [h])
    exact absurd hi (not_lt.mpr this)
  have hSj : P.gr j E ≠ M.zero := by
    have := Finset.max'_mem _ hsupp
    simpa using this
  -- some lower piece is nonzero
  obtain ⟨i₀, hi₀j, hi₀⟩ : ∃ i, i < j ∧ P.gr i E ≠ M.zero := by
    by_contra h
    push Not at h
    apply hnot j
    refine P.mem_of_gr hH fun i hij ↦ ?_
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact h i h1
    · exact hjmax i h1
  obtain ⟨Q, hQ, hext, hQlow, hQhigh⟩ := D.filt j hH hjmax
  have hQne : Q ≠ M.zero := by
    rintro rfl
    rw [← hQlow i₀ hi₀j, gr_zero i₀ j (ne_of_lt hi₀j)] at hi₀
    exact hi₀ rfl
  set S := P.gr j E
  have hSmem : M.mem S j := D.gr_mem j hH
  -- `φ(S) ≤ φ(E) ≤ φ(Q)`
  have h1 : M.phase S ≤ M.phase E := hss S (InHeart.base hSmem) (D.ext_sub hext) hSj
  have h2 : M.phase E ≤ M.phase Q := D.seesaw hext hQne hSj h1
  -- `φ(Q) < φ(S)` by separation
  obtain ⟨i, hiQ, hφQ⟩ := D.phase_le_gr hQ hQne
  have hij : i < j := by
    by_contra h
    exact hiQ (hQhigh i (not_lt.mp h))
  have hgi : P.gr i Q = P.gr i E := hQlow i hij
  obtain ⟨-, B, -, hB, -, hXB⟩ := D.hn_bounds (D.gr_mem i hQ) hiQ
  obtain ⟨A, -, hA, -, hAS, -⟩ := D.hn_bounds hSmem hSj
  have hlt := hsep i j hij _ ⟨B, hB, rfl⟩ _ ⟨A, hA, rfl⟩
  linarith

theorem semistableA_of_stableA {E : M.Obj} (hE : M.StableA E) : SemistableA M E := by
  refine ⟨hE.1, hE.2.1, fun S hS hsub h0 ↦ ?_⟩
  by_cases hSE : S = E
  · rw [hSE]
  · exact (hE.2.2 S hS hsub h0 hSE).le

/-- **Lemma `lem:sectoriality`: stable objects.** Every `σ`-stable object lies in a single factor
heart and is `σ_i`-stable there.

v3: lem:sectoriality, l. 1229 -/
theorem stable_stableI [Fintype ι] [Nonempty ι] (D : SectData M P) (hsep : Separated M)
    {E : M.Obj} (hE : M.StableA E) : ∃ i, M.StableI i E := by
  obtain ⟨i, hi⟩ := semistable_mem_factor D hsep (semistableA_of_stableA hE)
  exact ⟨i, (stableA_iff_stableI_of_exactProj P hi).mp hE⟩

/-- **Lemma `lem:sectoriality`: semistable objects.** Every `σ`-semistable object is
`σ_i`-semistable in a single factor heart (so its Jordan–Hölder factors are `σ_i`-stable of one
`i` and equal phase).

v3: lem:sectoriality, l. 1229 -/
theorem semistable_semistableI [Fintype ι] [Nonempty ι] (D : SectData M P) (hsep : Separated M)
    {E : M.Obj} (hE : SemistableA M E) : ∃ i, SemistableI M i E := by
  obtain ⟨i, hi⟩ := semistable_mem_factor D hsep hE
  exact ⟨i, hi, hE.2.1, fun S hS hsub h0 ↦ hE.2.2 S (InHeart.base hS) hsub h0⟩

/-- Split sectoriality at the level of the heart: every semistable object is a direct sum, over
the factors, of semistable objects of its phase lying in the factor hearts.

v3: def:sectorial, l. 1184 -/
def HeartSplitSectorial (M : GluedHeart.{u} ι) : Prop :=
  ∀ E, SemistableA M E → ∃ F : ι → M.Obj, E = M.dsum F ∧
    ∀ i, F i = M.zero ∨ (SemistableA M (F i) ∧ M.phase (F i) = M.phase E ∧ M.mem (F i) i)

/-- **Lemma `lem:sectoriality`: `σ` is split sectorial** (with a single summand).

v3: lem:sectoriality, l. 1229 -/
theorem heartSplitSectorial [Fintype ι] [Nonempty ι] (D : SectData M P) (hsep : Separated M) :
    HeartSplitSectorial M := by
  intro E hE
  obtain ⟨k, hk⟩ := semistable_mem_factor D hsep hE
  refine ⟨Function.update (fun _ ↦ M.zero) k E, (M.dsum_single k E).symm, fun i ↦ ?_⟩
  by_cases h : i = k
  · subst h; right; simpa using ⟨hE, hk⟩
  · left; simp [Function.update_of_ne h]

/-- A binding object: `σ`-stable with class not supported on a single factor; the components of
the class in `⊕ K₀(𝒟_i)` are the classes of the graded pieces.

v3: l. 1205–1211 -/
def Binding (P : M.ExactProj) {V : Type*} [Zero V] (cls : M.Obj → V) (E : M.Obj) : Prop :=
  M.StableA E ∧ ∀ i, ∃ j, j ≠ i ∧ cls (P.gr j E) ≠ 0

/-- **Lemma `lem:sectoriality`: no binding objects.**

v3: lem:sectoriality, l. 1229 -/
theorem no_binding [Fintype ι] [Nonempty ι] (D : SectData M P) (hsep : Separated M)
    {V : Type*} [Zero V] (cls : M.Obj → V) (hcls : cls M.zero = 0) (E : M.Obj) :
    ¬ Binding P cls E := by
  rintro ⟨hE, hb⟩
  obtain ⟨i, hi⟩ := semistable_mem_factor D hsep (semistableA_of_stableA hE)
  obtain ⟨j, hji, hj⟩ := hb i
  exact hj (by rw [P.gr_of_mem hi hji, hcls])

/-! ### Lemma `lem:orth`: semistable objects and split sectoriality

No `ExactProj` or `SectData` here: only the hypothesis `M.OrthHyp` of Lemma `lem:orth`. -/

/-- Under the hypothesis of Lemma `lem:orth`, an object of `𝒜_i` is `σ`-semistable iff it is
`σ_i`-semistable.

v3: lem:orth, l. 1288 -/
theorem orth_semistableA_iff_semistableI (hyp : M.OrthHyp) {i : ι} {E : M.Obj}
    (hE : M.mem E i) : SemistableA M E ↔ SemistableI M i E :=
  ⟨fun h ↦ ⟨hE, h.2.1, fun S hS hsub h0 ↦ h.2.2 S (InHeart.base hS) hsub h0⟩,
    fun h ↦ ⟨InHeart.base hE, h.2.1, fun S hS hsub h0 ↦
      h.2.2 S (M.sub_mem hyp hE hS hsub) hsub h0⟩⟩

/-- **Lemma `lem:orth`: `σ` is split sectorial.** Every `σ`-semistable object is a direct sum of
`σ`-semistable objects of its phase lying in the factor hearts.

v3: lem:orth, l. 1288 -/
theorem orth_heartSplitSectorial (hyp : M.OrthHyp) : HeartSplitSectorial M := by
  rintro E ⟨hH, hne, hss⟩
  obtain ⟨F, hF, rfl⟩ := M.orth_decomp hyp hH
  have hle : ∀ i, F i ≠ M.zero → M.phase (F i) ≤ M.phase (M.dsum F) := fun i hi ↦
    hss (F i) (InHeart.base (hF i)) (M.sub_dsum hF i) hi
  have heq := (M.phase_dsum hF hne hle).2.mp rfl
  refine ⟨F, rfl, fun i ↦ ?_⟩
  by_cases hi : F i = M.zero
  · exact Or.inl hi
  refine Or.inr ⟨⟨InHeart.base (hF i), hi, fun S hS hsub h0 ↦ ?_⟩, heq i hi, hF i⟩
  rw [heq i hi]
  exact hss S hS (M.sub_trans hsub (M.sub_dsum hF i)) h0

/-- **Lemma `lem:orth`, semistable objects:** the `σ`-semistable objects are exactly the nonzero
direct sums of `σ_i`-semistable objects of equal phase.

v3: lem:orth, l. 1288 -/
theorem orth_semistable_iff [Fintype ι] [Nonempty ι] (hyp : M.OrthHyp) {E : M.Obj} :
    SemistableA M E ↔ E ≠ M.zero ∧ ∃ F : ι → M.Obj, E = M.dsum F ∧
      ∀ i, F i = M.zero ∨ (SemistableI M i (F i) ∧ M.phase (F i) = M.phase E) := by
  constructor
  · intro hE
    obtain ⟨F, hEF, hF⟩ := orth_heartSplitSectorial hyp E hE
    refine ⟨hE.2.1, F, hEF, fun i ↦ (hF i).imp_right fun h ↦ ?_⟩
    exact ⟨(orth_semistableA_iff_semistableI hyp h.2.2).mp h.1, h.2.1⟩
  · rintro ⟨hne, F, rfl, hF⟩
    have hmem : ∀ i, M.mem (F i) i := fun i ↦ by
      rcases hF i with h | h
      · rw [h]; exact M.zero_mem i
      · exact h.1.1
    refine ⟨M.dsum_inHeart hmem, hne, fun S hS hsub h0 ↦ ?_⟩
    obtain ⟨G, hG, rfl⟩ := M.orth_decomp hyp hS
    refine (M.phase_dsum hG h0 fun i hi ↦ ?_).1
    obtain ⟨hFi, hGF⟩ := M.sub_summand (hG i) hmem (M.sub_trans (M.sub_dsum hG i) hsub) hi
    obtain ⟨hss, hph⟩ := (hF i).resolve_left hFi
    exact (hss.2.2 (G i) (hG i) hGF hi).trans_eq hph

/-- **Thm `thm:entry`(1), in the models:** if for each `t` the glued heart `M t` and the entry
data `V t` are related by the dictionary `EntryGlue`, and the paths satisfy the hypotheses of
`entry_orth_eventually`, then for all large `t` every object of the heart of `σ_t` is a direct sum
of objects of the factor hearts and `σ_t` is split sectorial.

v3: thm:entry, l. 3326 -/
theorem entry_splitSectorial_eventually {n : ℕ}
    (V : ℝ → EntryEnv.{u} n) (M : ℝ → GluedHeart.{v} ι) (G : ∀ t, EntryGlue (V t) (M t))
    (p : ℕ) (hp : ∀ t, (V t).p = p) (dmin : Fin n → Fin n → ℤ) (hd : ∀ t, (V t).dmin = dmin)
    (h_after : ∀ j : Fin n, p ≤ j.val →
      Filter.Tendsto (fun t ↦ (V t).phi j - (V t).phiPlus ((V t).shriek j))
        Filter.atTop Filter.atTop)
    (h_before : ∀ j : Fin n, j.val < p →
      Filter.Tendsto (fun t ↦ (V t).phiMinus ((V t).star j) - (V t).phi j)
        Filter.atTop Filter.atTop)
    (h_gap : ∀ i j : Fin n, i < j →
      Filter.Tendsto (fun t ↦ (V t).phi j - (V t).phi i) Filter.atTop Filter.atTop) :
    ∀ᶠ t in Filter.atTop, (∀ E, (M t).InHeart E →
      ∃ F : ι → (M t).Obj, (∀ i, (M t).mem (F i) i) ∧ E = (M t).dsum F) ∧
      HeartSplitSectorial (M t) := by
  filter_upwards [entry_orth_eventually V p hp dmin hd h_after h_before h_gap] with t ht
  have hM : (M t).OrthHyp := (G t).orthHyp ht
  exact ⟨fun E hE ↦ (M t).orth_decomp hM hE, orth_heartSplitSectorial hM⟩

/-! ### Transfer to `Sectoriality.Model` (Def. `def:sectorial`) -/

/-- If every stable object of `𝒟` is a shift of a stable object of the heart, and `𝒜_i ⊂ 𝒟_i`,
heart-level sectoriality gives `Sectoriality.Sectorial`. -/
theorem sectorial_of_heart (N : Sectoriality.Model ι) (emb : M.Obj → N.Obj)
    (hst : ∀ E, N.stable E → ∃ X k, M.StableA X ∧ E = N.shift (emb X) k)
    (hfac : ∀ X i, M.mem X i → N.inFactor (emb X) i)
    (H : ∀ X, M.StableA X → ∃ i, M.mem X i) : Sectoriality.Sectorial N := by
  intro E hE
  obtain ⟨X, k, hX, rfl⟩ := hst E hE
  obtain ⟨i, hi⟩ := H X hX
  exact ⟨i, (N.inFactor_shift _ k i).mpr (hfac X i hi)⟩

/-- If every semistable object of `𝒟` is a shift of a semistable object of the heart, and
`𝒜_i ⊂ 𝒟_i`, then "every semistable object of `𝒜` lies in one factor" gives
`Sectoriality.SplitSectorial`. -/
theorem splitSectorial_of_heart (N : Sectoriality.Model ι) (emb : M.Obj → N.Obj)
    (hss : ∀ E, N.semistable E → ∃ X k, SemistableA M X ∧ E = N.shift (emb X) k)
    (hfac : ∀ X i, M.mem X i → N.inFactor (emb X) i)
    (H : ∀ X, SemistableA M X → ∃ i, M.mem X i) : Sectoriality.SplitSectorial N := by
  intro E hE
  obtain ⟨X, k, hX, hEq⟩ := hss E hE
  obtain ⟨i, hi⟩ := H X hX
  refine ⟨[E], by simp [N.sum_zero], fun F hF ↦ ?_⟩
  rw [List.mem_singleton.mp hF]
  exact ⟨hE, rfl, i, hEq ▸ (N.inFactor_shift _ k i).mpr (hfac X i hi)⟩

/-- **Lemma `lem:sectoriality` in the language of Def. `def:sectorial`:** under the dictionary,
`σ` is sectorial and split sectorial.

v3: lem:sectoriality, l. 1229 -/
theorem sectoriality_lemma [Fintype ι] [Nonempty ι] (D : SectData M P) (hsep : Separated M)
    (N : Sectoriality.Model ι) (emb : M.Obj → N.Obj)
    (hst : ∀ E, N.stable E → ∃ X k, M.StableA X ∧ E = N.shift (emb X) k)
    (hss : ∀ E, N.semistable E → ∃ X k, SemistableA M X ∧ E = N.shift (emb X) k)
    (hfac : ∀ X i, M.mem X i → N.inFactor (emb X) i) :
    Sectoriality.Sectorial N ∧ Sectoriality.SplitSectorial N :=
  ⟨sectorial_of_heart N emb hst hfac fun _ hX ↦ semistable_mem_factor D hsep
     (semistableA_of_stableA hX),
   splitSectorial_of_heart N emb hss hfac fun _ hX ↦ semistable_mem_factor D hsep hX⟩

/-! ### A toy instance: two factors, semisimple, phases `p₀`, `p₁`

Objects are multiplicity vectors `Fin 2 → ℕ` (`X = X₀ S₀ ⊕ X₁ S₁`), every extension splits, and
the phase is the slope `(X₀ p₀ + X₁ p₁)/(X₀ + X₁)` (a central charge with `Re Z = X₀ + X₁`,
`Im Z = X₀ p₀ + X₁ p₁`, which satisfies the see-saw). -/

/-- The phase of the toy model. -/
noncomputable def med (p : Fin 2 → ℝ) (X : Fin 2 → ℕ) : ℝ :=
  ((X 0 : ℝ) * p 0 + (X 1 : ℝ) * p 1) / ((X 0 : ℝ) + X 1)

theorem rank_pos {X : Fin 2 → ℕ} (hX : X ≠ 0) : (0 : ℝ) < (X 0 : ℝ) + X 1 := by
  have : X 0 ≠ 0 ∨ X 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hX (funext fun l ↦ by fin_cases l <;> simp [h.1, h.2])
  rcases this with h | h
  · have : (0 : ℝ) < X 0 := by exact_mod_cast Nat.pos_of_ne_zero h
    positivity
  · have : (0 : ℝ) < X 1 := by exact_mod_cast Nat.pos_of_ne_zero h
    positivity

theorem med_seesaw (p : Fin 2 → ℝ) {X Y : Fin 2 → ℕ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (h : med p Y ≤ med p (X + Y)) : med p (X + Y) ≤ med p X := by
  have rX := rank_pos hX
  have rY := rank_pos hY
  have rE : (0 : ℝ) < ((X + Y) 0 : ℝ) + (X + Y) 1 := by simp; linarith
  unfold med at h ⊢
  rw [div_le_div_iff₀ rY rE] at h
  rw [div_le_div_iff₀ rE rX]
  simp only [Pi.add_apply, Nat.cast_add] at h ⊢
  linear_combination h

theorem med_add_le_max (p : Fin 2 → ℝ) {X Y : Fin 2 → ℕ} (hX : X ≠ 0) (hY : Y ≠ 0) :
    med p (X + Y) ≤ max (med p X) (med p Y) := by
  by_cases h : med p Y ≤ med p (X + Y)
  · exact (med_seesaw p hX hY h).trans (le_max_left _ _)
  · exact (le_of_lt (not_le.mp h)).trans (le_max_right _ _)

theorem med_single (p : Fin 2 → ℝ) {X : Fin 2 → ℕ} {i : Fin 2} (hX : ∀ j, j ≠ i → X j = 0)
    (h0 : X ≠ 0) : med p X = p i := by
  have r := rank_pos h0
  unfold med at r ⊢
  fin_cases i
  · have h1 : X 1 = 0 := hX 1 (by decide)
    simp only [h1, Nat.cast_zero, add_zero, zero_mul] at r ⊢
    field_simp
    rfl
  · have h1 : X 0 = 0 := hX 0 (by decide)
    simp only [h1, Nat.cast_zero, zero_add, zero_mul] at r ⊢
    field_simp
    rfl

theorem med_bounds (p : Fin 2 → ℝ) {X : Fin 2 → ℕ} (h0 : X ≠ 0) :
    min (p 0) (p 1) ≤ med p X ∧ med p X ≤ max (p 0) (p 1) := by
  have r := rank_pos h0
  have a0 : (0 : ℝ) ≤ X 0 := by positivity
  have a1 : (0 : ℝ) ≤ X 1 := by positivity
  unfold med
  constructor
  · rw [le_div_iff₀ r]
    nlinarith [min_le_left (p 0) (p 1), min_le_right (p 0) (p 1)]
  · rw [div_le_iff₀ r]
    nlinarith [le_max_left (p 0) (p 1), le_max_right (p 0) (p 1)]

/-- The `phase_dsum` field of the toy glued heart: the slope of a sum is a weighted mean. -/
theorem med_add_phase (p : Fin 2 → ℝ) {F : Fin 2 → Fin 2 → ℕ} {c : ℝ} (h0 : F 0 + F 1 ≠ 0)
    (h : ∀ i, F i ≠ 0 → med p (F i) ≤ c) :
    med p (F 0 + F 1) ≤ c ∧ (med p (F 0 + F 1) = c ↔ ∀ i, F i ≠ 0 → med p (F i) = c) := by
  by_cases h0' : F 0 = 0
  · have h1 : F 1 ≠ 0 := fun h1 ↦ h0 (by simp [h0', h1])
    rw [h0', zero_add]
    refine ⟨h 1 h1, fun hc i hi ↦ ?_, fun hc ↦ hc 1 h1⟩
    fin_cases i
    · exact absurd h0' hi
    · exact hc
  by_cases h1' : F 1 = 0
  · rw [h1', add_zero]
    refine ⟨h 0 h0', fun hc i hi ↦ ?_, fun hc ↦ hc 0 h0'⟩
    fin_cases i
    · exact hc
    · exact absurd h1' hi
  have r0 := rank_pos h0'
  have r1 := rank_pos h1'
  have rs := rank_pos h0
  have key : ∀ X : Fin 2 → ℕ, (0 : ℝ) < (X 0 : ℝ) + X 1 →
      med p X * ((X 0 : ℝ) + X 1) = (X 0 : ℝ) * p 0 + (X 1 : ℝ) * p 1 :=
    fun X hX ↦ div_mul_cancel₀ _ hX.ne'
  have ks := key _ rs
  have k0 := key _ r0
  have k1 := key _ r1
  simp only [Pi.add_apply, Nat.cast_add] at ks rs
  have le0 := mul_le_mul_of_nonneg_right (h 0 h0') r0.le
  have le1 := mul_le_mul_of_nonneg_right (h 1 h1') r1.le
  have hle : med p (F 0 + F 1) ≤ c := by
    refine le_of_mul_le_mul_right ?_ rs
    linear_combination le0 + le1 + ks - k0 - k1
  refine ⟨hle, fun hc i hi ↦ ?_, fun hc ↦ ?_⟩
  · rw [hc] at ks
    have e0 : med p (F 0) * (((F 0) 0 : ℝ) + (F 0) 1) = c * (((F 0) 0 : ℝ) + (F 0) 1) :=
      le_antisymm le0 (by linear_combination le1 + ks - k0 - k1)
    have e1 : med p (F 1) * (((F 1) 0 : ℝ) + (F 1) 1) = c * (((F 1) 0 : ℝ) + (F 1) 1) :=
      le_antisymm le1 (by linear_combination le0 + ks - k0 - k1)
    fin_cases i
    · exact mul_right_cancel₀ r0.ne' e0
    · exact mul_right_cancel₀ r1.ne' e1
  · rw [hc 0 h0'] at k0
    rw [hc 1 h1'] at k1
    refine mul_right_cancel₀ rs.ne' ?_
    linear_combination ks - k0 - k1

/-- The toy glued heart with phases `p`.

v3: beyond (cf. lem:sectoriality, l. 1229) -/
noncomputable abbrev toySect (p : Fin 2 → ℝ) : GluedHeart.{0} (Fin 2) where
  Obj := Fin 2 → ℕ
  zero := 0
  dsum F := F 0 + F 1
  mem X i := ∀ j, j ≠ i → X j = 0
  IsExt E X Y := E = X + Y
  Ext1Zero _ _ := True
  Sub S E := S ≤ E
  HomZero X Y := ∀ l, X l = 0 ∨ Y l = 0
  phase := med p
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
  decomp_destab {F i j} hij hi hj := by
    have h01 : F 0 ≠ 0 ∧ F 1 ≠ 0 := by
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨h0, h1⟩ := h01
    have hne0 : F 0 ≠ F 0 + F 1 := fun h ↦ h1 (by
      funext l; have := congrFun h l; simp at this; simpa using this)
    have hne1 : F 1 ≠ F 0 + F 1 := fun h ↦ h0 (by
      funext l; have := congrFun h l; simp at this; simpa using this)
    have hmax := med_add_le_max p h0 h1
    by_cases hc : med p (F 0) ≤ med p (F 1)
    · exact ⟨1, h1, hne1, le_add_self, by rwa [max_eq_right hc] at hmax⟩
    · exact ⟨0, h0, hne0, le_self_add, by rwa [max_eq_left (le_of_lt (not_le.mp hc))] at hmax⟩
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
  phase_dsum {F c} _ h0 h := med_add_phase p h0 h
  isExt_dsum {G k X} _ _ hk := by
    fin_cases k
    · have : G 0 = 0 := hk
      simp [this]
    · have : G 1 = 0 := hk
      simp [this, add_comm]

/-- The projections of the toy heart: `gr_j X = X_j S_j`. -/
def toySectProj (p : Fin 2 → ℝ) : (toySect p).ExactProj where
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

theorem toySect_inHeart (p : Fin 2 → ℝ) (X : (toySect p).Obj) : (toySect p).InHeart X := by
  have h0 : (toySect p).mem (e2 0 ((X : Fin 2 → ℕ) 0)) 0 := fun j hj ↦ e2_ne _ hj
  have h1 : (toySect p).mem (e2 1 ((X : Fin 2 → ℕ) 1)) 1 := fun j hj ↦ e2_ne _ hj
  refine GluedHeart.InHeart.ext (GluedHeart.InHeart.base h0) h1 ?_
  change (X : Fin 2 → ℕ) = e2 1 ((X : Fin 2 → ℕ) 1) + e2 0 ((X : Fin 2 → ℕ) 0)
  funext l; fin_cases l <;> simp [e2]

theorem toySect_phase_single (p : Fin 2 → ℝ) {X : (toySect p).Obj} {i : Fin 2}
    (hX : (toySect p).mem X i) (h0 : X ≠ (toySect p).zero) : (toySect p).phase X = p i :=
  med_single p hX h0

theorem toy_gr_ne (p : Fin 2 → ℝ) {X : Fin 2 → ℕ} {i : Fin 2} (h : X i ≠ 0) :
    (toySectProj p).gr i X ≠ (toySect p).zero := by
  intro h'
  apply h
  have := congrFun h' i
  simpa [toySectProj, toySect, e2] using this

theorem toy_phase_gr (p : Fin 2 → ℝ) {X : Fin 2 → ℕ} {i : Fin 2} (h : X i ≠ 0) :
    (toySect p).phase ((toySectProj p).gr i X) = p i :=
  med_single p (fun _ hj ↦ e2_ne _ hj) (toy_gr_ne p h)

/-- All inputs of the Sectoriality Lemma hold in the toy model (phases in `(0, 1]`).

v3: beyond (cf. lem:sectoriality, l. 1229) -/
noncomputable def toySectData (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i ∧ p i ≤ 1) :
    SectData (toySect p) (toySectProj p) where
  ψ := 0
  phase_mem {X} _ h0 := by
    have hb := med_bounds p h0
    have := hp 0; have := hp 1
    refine ⟨lt_of_lt_of_le ?_ hb.1, hb.2.trans ?_⟩
    · exact lt_min (hp 0).1 (hp 1).1
    · simpa using max_le (hp 0).2 (hp 1).2
  gr_mem i _ := fun _ hj ↦ e2_ne _ hj
  filt {E} j _ hz := by
    refine ⟨fun l ↦ if l = j then 0 else (E : Fin 2 → ℕ) l, toySect_inHeart p _, ?_, ?_, ?_⟩
    · change (E : Fin 2 → ℕ) = (fun l ↦ if l = j then 0 else (E : Fin 2 → ℕ) l) +
        e2 j ((E : Fin 2 → ℕ) j)
      funext l; by_cases hl : l = j
      · subst hl; simp
      · simp [hl, e2_ne _ hl]
    · intro i hij
      change e2 i (if i = j then 0 else (E : Fin 2 → ℕ) i) = e2 i ((E : Fin 2 → ℕ) i)
      simp [ne_of_lt hij]
    · intro i hji
      change e2 i (if i = j then 0 else (E : Fin 2 → ℕ) i) = (0 : Fin 2 → ℕ)
      rcases eq_or_lt_of_le hji with h | h
      · subst h; funext l; simp [e2]
      · have hne : i ≠ j := ne_of_gt h
        simp only [hne, ↓reduceIte]
        exact hz i h
  ext_sub {E X Y} h := by
    change (Y : Fin 2 → ℕ) ≤ (E : Fin 2 → ℕ)
    rw [show (E : Fin 2 → ℕ) = (X : Fin 2 → ℕ) + (Y : Fin 2 → ℕ) from h]; exact le_add_self
  seesaw {E X Y} h hX hY hle := by
    have hE : (E : Fin 2 → ℕ) = (X : Fin 2 → ℕ) + (Y : Fin 2 → ℕ) := h
    change med p E ≤ med p X
    rw [hE] at hle ⊢
    exact med_seesaw p hX hY hle
  phase_le_gr {X} _ h0 := by
    change (X : Fin 2 → ℕ) ≠ 0 at h0
    have hb := (med_bounds p h0).2
    by_cases a0 : (X : Fin 2 → ℕ) 0 = 0
    · have a1 : (X : Fin 2 → ℕ) 1 ≠ 0 := by
        intro a1; exact h0 (funext fun l ↦ by fin_cases l; exacts [a0, a1])
      refine ⟨1, toy_gr_ne p a1, ?_⟩
      rw [toy_phase_gr p a1]
      have : (toySect p).mem X 1 := fun j hj ↦ by fin_cases j <;> simp_all
      exact le_of_eq (med_single p this h0)
    · by_cases a1 : (X : Fin 2 → ℕ) 1 = 0
      · refine ⟨0, toy_gr_ne p a0, ?_⟩
        rw [toy_phase_gr p a0]
        have : (toySect p).mem X 0 := fun j hj ↦ by fin_cases j <;> simp_all
        exact le_of_eq (med_single p this h0)
      · by_cases hc : p 0 ≤ p 1
        · refine ⟨1, toy_gr_ne p a1, ?_⟩
          rw [toy_phase_gr p a1]; rwa [max_eq_right hc] at hb
        · refine ⟨0, toy_gr_ne p a0, ?_⟩
          rw [toy_phase_gr p a0]; rwa [max_eq_left (le_of_lt (not_le.mp hc))] at hb
  hn_bounds {X i} hX h0 := by
    have hss : SemistableI (toySect p) i X := by
      refine ⟨hX, h0, fun S hS _ hS0 ↦ ?_⟩
      rw [toySect_phase_single p hS hS0, toySect_phase_single p hX h0]
    exact ⟨X, X, hss, hss, le_rfl, le_rfl⟩

/-- For `p₀ < p₁` the windows `W₀ = {p₀}`, `W₁ = {p₁}` are separated.

v3: beyond (cf. lem:sectoriality, l. 1229) -/
theorem toySect_separated (p : Fin 2 → ℝ) (h : p 0 < p 1) : Separated (toySect p) := by
  rintro i j hij _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩
  rw [toySect_phase_single p hE.1 hE.2.1, toySect_phase_single p hF.1 hF.2.1]
  fin_cases i <;> fin_cases j <;> simp_all

/-- The Sectoriality Lemma applies to the toy model with `p₀ < p₁`.

v3: beyond (cf. lem:sectoriality, l. 1229) -/
theorem toySect_sectorial (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i ∧ p i ≤ 1) (h : p 0 < p 1)
    (E : (toySect p).Obj) (hE : SemistableA (toySect p) E) : ∃ i, (toySect p).mem E i :=
  semistable_mem_factor (toySectData p hp) (toySect_separated p h) hE

/-- **The separation hypothesis cannot be dropped:** for `p₀ = p₁` the object `S₀ ⊕ S₁` is
semistable and lies in no factor heart (the remark after Def. `def:sectorial`).

v3: beyond (cf. l. 1194–1198) -/
theorem toySect_not_sectorial (p : Fin 2 → ℝ) (h : p 0 = p 1) :
    SemistableA (toySect p) (fun _ ↦ 1) ∧ ∀ i, ¬ (toySect p).mem (fun _ ↦ 1) i := by
  have hph : ∀ X : Fin 2 → ℕ, X ≠ 0 → med p X = p 0 := by
    intro X hX
    have r := rank_pos hX
    unfold med; rw [← h, div_eq_iff r.ne']; ring
  refine ⟨⟨toySect_inHeart p _, fun h0 ↦ by simpa using congrFun h0 0, fun S _ _ hS0 ↦ ?_⟩, ?_⟩
  · change med p S ≤ med p (fun _ ↦ 1)
    rw [hph S hS0, hph _ (fun h0 ↦ by simpa using congrFun h0 0)]
  · intro i hi
    fin_cases i
    · exact absurd (hi 1 (by decide)) (by simp)
    · exact absurd (hi 0 (by decide)) (by simp)

end K3Atoms.SectorialityLemma
