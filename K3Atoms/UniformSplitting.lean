module

public import Mathlib
public import K3Atoms.Sectoriality
public import K3Atoms.ExtExceptional

/-!
# The uniform splitting lemma

Supports the uniform argument behind Lemma `lem:P1-extent` (v3: lem:P1-extent, l. 1481), Lemma
`lem:prod-extent` (v3: lem:prod-extent, l. 2002; including the hypersurface `H`) and Prop.
`prop:not-a-wall` (v3: prop:not-a-wall, l. 2249; the fine collection, `ε = 0` included) of
arXiv:2608.12191 (v3).

Statement. Let `E_0, …, E_{n−1}` be a strong exceptional collection whose stable objects (for `σ`)
are exactly the shifts `E_i[k]`, with phases `φ(E_i[k]) = φ_i + k`, and suppose every forward
nonzero Hom has gap `φ_j − φ_i > 1`. Then

## Main definitions

* `ext1`: `dim Ext¹(E_i[a], E_j[b])` in terms of the graded Homs.
* `GapNeOne`, `GapGtOne`: the gap hypotheses on the phases.
* `SplitModel`: the stability model with extensions and the stable spectrum.

## Main results

* (bookkeeping) two shifts `E_i[a]`, `E_j[b]` of equal phase have `Ext¹ = 0` in both directions:
  forward it is `Hom^{1+b−a}` with `a − b = φ_j − φ_i ≠ 1`, backward it vanishes because the
  collection is exceptional (`ext1_zero_of_equal_phase`, `ext1_zero_of_equal_phase_symm`). Only
  `φ_j − φ_i ≠ 1` is needed (`GapNeOne`); at gap exactly `1` the Ext¹ is nonzero
  (`ext1_ne_zero_of_gap_one`), so the condition is sharp;
* (splitting) hence every semistable object is the direct sum of its Jordan–Hölder factors, each a
  shift of one `E_i`: `σ` is split sectorial (`uniform_splitting`, `Sectoriality.SplitSectorial`);
* (constant spectrum) every indecomposable semistable object is stable, hence a shift of some
  `E_i` (`indecomposable_semistable`). So an object that is stable for a nearby condition `σ'` and
  semistable for `σ` (closedness of semistability, an input) is a shift of some `E_i`: no new
  stable object appears at a phase alignment, which is therefore a pseudo-wall
  (`no_new_stable`).

Instances of the bookkeeping hypothesis:

* `p1_gap`: `⟨O, O(1)⟩` on `ℙ¹` for `g > 1` (Lemma `lem:P1-extent`, including `g ∈ ℤ_{≥2}`);
* `prod_gap`: `O, O(1,0), O(0,1), O(1,1)` on `ℙ¹ × ℙ¹` (`ExtExceptional.homP1P1`) for all
  `γ₁, γ₂ > 1`, including the hypersurface `H` and the diagonal `γ₁ = γ₂` (`ε = 0`). The fine
  decomposition of Prop. `prop:not-a-wall` lists the middle pair in the other order; the middle
  pair is completely orthogonal (Lemma `lem:ext`), so the set of forward nonzero Homs, and hence
  the hypothesis, is the same.

## Implementation notes

`SplitModel` extends `Sectoriality.Model` by short exact sequences and `Ext¹`-vanishing:
an extension with vanishing class splits; `Ext¹(X, −)` vanishes on `0` and is additive; every
semistable object has a Jordan–Hölder filtration (`Filt`) whose factors are stable of its phase;
the stable spectrum is the shifts of the collection; and `Ext¹` between shifts of the `E_i` is
the graded Hom of the collection (only "the number is `0` ⇒ the group is `0`" is used).
`toySplit` is an instance (semisimple), for any phases.

Not formalized: the stable spectrum itself (that the stable objects are exactly the `E_i[k]`
off the alignments, from Lemma `lem:sectoriality` or Lemma `lem:orth`), which is the field
`spectrum`; and the closedness of semistability under deformation used in `no_new_stable`.

## References

* arXiv:2608.12191 (v3), Lemmas `lem:P1-extent`, `lem:prod-extent`, `lem:sectoriality`,
  `lem:orth`, `lem:ext`; Prop. `prop:not-a-wall`
-/

@[expose] public section

namespace K3Atoms.UniformSplitting

open ExtExceptional Sectoriality

universe u

variable {n : ℕ}

/-! ### Bookkeeping -/

/-- `dim Ext¹(E_i[a], E_j[b]) = dim Hom^{1+b−a}(E_i, E_j)` (`shiftHom` at degree `1`). -/
def ext1 (h : GHom n) (i j : Fin n) (a b : ℤ) : ℕ := h i j (1 + b - a)

theorem ext1_eq_shiftHom (h : GHom n) (c : Fin n → ℤ) (i j : Fin n) :
    shiftHom h c i j 1 = ext1 h i j (c i) (c j) := by
  simp only [shiftHom, ext1]

/-- No forward nonzero Hom has gap exactly `1`.

v3: beyond (cf. l. 1505–1508) -/
def GapNeOne (h : GHom n) (φ : Fin n → ℝ) : Prop :=
  ∀ i j, i < j → h i j 0 ≠ 0 → φ j - φ i ≠ 1

/-- Every forward nonzero Hom has gap `> 1` (the form in which the hypothesis is checked below).

v3: lem:P1-extent, l. 1481; lem:prod-extent, l. 2002 -/
def GapGtOne (h : GHom n) (φ : Fin n → ℝ) : Prop :=
  ∀ i j, i < j → h i j 0 ≠ 0 → 1 < φ j - φ i

theorem GapGtOne.gapNeOne {h : GHom n} {φ : Fin n → ℝ} (hg : GapGtOne h φ) : GapNeOne h φ :=
  fun i j hij hh ↦ (hg i j hij hh).ne'

/-- **Equal-phase shifts have `Ext¹ = 0`** (forward direction): if `φ_i + a = φ_j + b`, then
`Ext¹(E_i[a], E_j[b]) = 0`.

v3: l. 1505–1508; l. 2041–2044 -/
theorem ext1_zero_of_equal_phase {h : GHom n} (he : Exceptional h) (hs : Strong h)
    {φ : Fin n → ℝ} (hg : GapNeOne h φ) {i j : Fin n} {a b : ℤ}
    (heq : φ i + a = φ j + b) : ext1 h i j a b = 0 := by
  unfold ext1
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases hd : 1 + b - a = 0
    · rw [hd]
      by_contra hne
      have hab : (a : ℝ) - b = 1 := by
        have : a - b = 1 := by omega
        exact_mod_cast this
      exact hg i j hij hne (by linarith)
    · exact hs i j _ hd
  · have hab : a = b := by exact_mod_cast (add_left_cancel heq)
    subst hab
    rw [he.1 i]; simp
  · exact he.2 j i _ hji

/-- **Equal-phase shifts have `Ext¹ = 0`** in the backward direction as well.

v3: l. 2041–2044 -/
theorem ext1_zero_of_equal_phase_symm {h : GHom n} (he : Exceptional h) (hs : Strong h)
    {φ : Fin n → ℝ} (hg : GapNeOne h φ) {i j : Fin n} {a b : ℤ}
    (heq : φ i + a = φ j + b) : ext1 h j i b a = 0 :=
  ext1_zero_of_equal_phase he hs hg heq.symm

/-- **Sharpness**: at a forward nonzero Hom of gap exactly `1`, the equal-phase shifts `E_i[1]`,
`E_j` have `Ext¹(E_i[1], E_j) = Hom(E_i, E_j) ≠ 0`.

v3: beyond (cf. l. 1631–1635) -/
theorem ext1_ne_zero_of_gap_one {h : GHom n} {φ : Fin n → ℝ} {i j : Fin n}
    (hh : h i j 0 ≠ 0) (hgap : φ j - φ i = 1) :
    φ i + (1 : ℤ) = φ j + (0 : ℤ) ∧ ext1 h i j 1 0 ≠ 0 := by
  refine ⟨by push_cast; linarith, ?_⟩
  simpa [ext1] using hh

/-- The Homs of `O, O(1)` on `ℙ¹`: `Hom(O, O(1)) = ℂ²`, strong exceptional.

v3: l. 1500–1503 -/
def homP1 : GHom 2 := fun i j d ↦ if d = 0 ∧ i ≤ j then (if i = j then 1 else 2) else 0

theorem homP1_exceptional : Exceptional homP1 := by
  refine ⟨fun i d ↦ ?_, fun i j d hij ↦ ?_⟩
  · by_cases hd : d = 0 <;> simp [homP1, hd]
  · simp [homP1, not_le.mpr hij]

theorem homP1_strong : Strong homP1 := fun i j d hd ↦ by simp [homP1, hd]

/-- The phases `φ(O) = 0`, `φ(O(1)) = g`. -/
def p1Phases (g : ℝ) : Fin 2 → ℝ := ![0, g]

/-- **ℙ¹**: for `g > 1` the bookkeeping hypothesis holds (Lemma `lem:P1-extent`).

v3: lem:P1-extent, l. 1481 -/
theorem p1_gap {g : ℝ} (hg : 1 < g) : GapGtOne homP1 (p1Phases g) := by
  intro i j hij _
  fin_cases i <;> fin_cases j <;> simp_all [p1Phases]

/-- **ℙ¹ × ℙ¹**: for `γ₁, γ₂ > 1` the bookkeeping hypothesis holds, on `H` and at `ε = 0`
included (Lemma `lem:prod-extent`, Prop. `prop:not-a-wall`).

v3: lem:prod-extent, l. 2002; prop:not-a-wall, l. 2249 -/
theorem prod_gap {g₁ g₂ : ℝ} (h₁ : 1 < g₁) (h₂ : 1 < g₂) :
    GapGtOne homP1P1 (prodPhases g₁ g₂) := by
  intro i j hij hh
  fin_cases i <;> fin_cases j <;> simp_all [prodPhases, homP1P1]
  linarith

/-- On ℙ¹ × ℙ¹ with `γ₁, γ₂ > 1`, any two equal-phase shifts of the four objects have `Ext¹ = 0`
in both directions.

v3: l. 2038–2044 -/
theorem prod_ext1_zero {g₁ g₂ : ℝ} (h₁ : 1 < g₁) (h₂ : 1 < g₂) {i j : Fin 4} {a b : ℤ}
    (heq : prodPhases g₁ g₂ i + a = prodPhases g₁ g₂ j + b) :
    ext1 homP1P1 i j a b = 0 ∧ ext1 homP1P1 j i b a = 0 :=
  ⟨ext1_zero_of_equal_phase homP1P1_exceptional homP1P1_strong (prod_gap h₁ h₂).gapNeOne heq,
    ext1_zero_of_equal_phase_symm homP1P1_exceptional homP1P1_strong
      (prod_gap h₁ h₂).gapNeOne heq⟩

/-! ### Splitting -/

/-- `Filt zero IsExt E L`: `E` has a filtration with successive quotients `L` (top factor first):
`E` is an extension of the head of `L` by an object filtered by the tail. -/
inductive Filt {Obj : Type*} (zero : Obj) (IsExt : Obj → Obj → Obj → Prop) : Obj → List Obj → Prop
  | nil : Filt zero IsExt zero []
  | cons {E X Y : Obj} {L : List Obj} : Filt zero IsExt Y L → IsExt E X Y →
      Filt zero IsExt E (X :: L)

/-- A stability model for a decomposition indexed by `Fin n` (one factor per object of the
collection), with extensions, `Ext¹`-vanishing and the stable spectrum of the collection.

v3: beyond (cf. lem:P1-extent, l. 1481; lem:prod-extent, l. 2002) -/
structure SplitModel (n : ℕ) extends Sectoriality.Model.{u} (Fin n) where
  /-- `IsExt E X Y`: a short exact sequence `0 → Y → E → X → 0` in the heart of the phase. -/
  IsExt : Obj → Obj → Obj → Prop
  /-- `Ext1Zero X Y`: `Ext¹(X, Y) = 0`. -/
  Ext1Zero : Obj → Obj → Prop
  /-- An extension with vanishing class splits: `E ≅ X ⊕ Y`. -/
  ext_split : ∀ {E X Y}, IsExt E X Y → Ext1Zero X Y → E = sum X Y
  ext1_zero_right : ∀ X, Ext1Zero X zero
  /-- `Ext¹(X, Y ⊕ Y') = Ext¹(X, Y) ⊕ Ext¹(X, Y')`. -/
  ext1_sum : ∀ {X Y Y'}, Ext1Zero X Y → Ext1Zero X Y' → Ext1Zero X (sum Y Y')
  /-- `X ⊕ Y = 0` only if `X = Y = 0`. -/
  sum_eq_zero : ∀ {X Y}, sum X Y = zero → X = zero ∧ Y = zero
  /-- A Jordan–Hölder filtration of a semistable object, with factors `jh E`. -/
  jh_filt : ∀ {E}, semistable E → Filt zero IsExt E (jh E)
  /-- The Jordan–Hölder factors are stable of the same phase. -/
  jh_spec : ∀ {E}, semistable E → ∀ F ∈ jh E, stable F ∧ phase F = phase E
  /-- A semistable object is nonzero. -/
  jh_ne_nil : ∀ {E}, semistable E → jh E ≠ []
  /-- The collection `E_0, …, E_{n−1}`. -/
  coll : Fin n → Obj
  /-- `E_i ∈ 𝒟_i`. -/
  coll_factor : ∀ i, inFactor (coll i) i
  /-- The phases `φ_i = φ(E_i)`. -/
  φ : Fin n → ℝ
  coll_stable : ∀ i, stable (coll i)
  coll_phase : ∀ i, phase (coll i) = φ i
  /-- The stable spectrum is the shifts of the collection. -/
  spectrum : ∀ {F}, stable F → ∃ i, ∃ k : ℤ, F = shift (coll i) k
  /-- The graded Homs of the collection. -/
  hom : GHom n
  /-- `Ext¹(E_i[a], E_j[b])` is `Hom^{1+b−a}(E_i, E_j)`: if that vanishes, so does `Ext¹`. -/
  ext1_of_hom : ∀ i j (a b : ℤ), ext1 hom i j a b = 0 →
    Ext1Zero (shift (coll i) a) (shift (coll j) b)

namespace SplitModel

variable (M : SplitModel.{u} n)

/-- `Ext¹(X, ⊕ L) = 0` if `Ext¹(X, F) = 0` for every `F ∈ L`. -/
theorem ext1_bigSum {X : M.Obj} :
    ∀ (L : List M.Obj), (∀ F ∈ L, M.Ext1Zero X F) → M.Ext1Zero X (M.bigSum L)
  | [], _ => M.ext1_zero_right X
  | F :: L, h => by
    rw [Model.bigSum_cons]
    exact M.ext1_sum (h F (by simp)) (ext1_bigSum L fun G hG ↦ h G (by simp [hG]))

/-- **A filtration whose factors have pairwise vanishing `Ext¹` splits.**

v3: l. 1505–1508 -/
theorem eq_bigSum_of_filt {E : M.Obj} {L : List M.Obj} (hf : Filt M.zero M.IsExt E L)
    (hext : ∀ F ∈ L, ∀ G ∈ L, M.Ext1Zero F G) : E = M.bigSum L := by
  induction hf with
  | nil => rfl
  | @cons E X Y L hY hE ih =>
    have hY' : Y = M.bigSum L := ih fun F hF G hG ↦ hext F (by simp [hF]) G (by simp [hG])
    rw [Model.bigSum_cons, M.ext_split hE ?_, hY']
    rw [hY']
    exact M.ext1_bigSum L fun G hG ↦ hext X (by simp) G (by simp [hG])

variable {M}

/-- Under the gap hypothesis, any two stable objects of equal phase have `Ext¹ = 0`. -/
theorem ext1_zero_stable (he : Exceptional M.hom) (hs : Strong M.hom) (hg : GapNeOne M.hom M.φ)
    {F G : M.Obj} (hF : M.stable F) (hG : M.stable G) (hph : M.phase F = M.phase G) :
    M.Ext1Zero F G := by
  obtain ⟨i, a, rfl⟩ := M.spectrum hF
  obtain ⟨j, b, rfl⟩ := M.spectrum hG
  refine M.ext1_of_hom i j a b (ext1_zero_of_equal_phase he hs hg ?_)
  rw [M.phase_shift _ _ (M.stable_semistable _ (M.coll_stable i)),
    M.phase_shift _ _ (M.stable_semistable _ (M.coll_stable j)), M.coll_phase, M.coll_phase] at hph
  exact hph

/-- Every semistable object is the direct sum of its Jordan–Hölder factors.

v3: l. 1505–1508 -/
theorem eq_bigSum_jh (he : Exceptional M.hom) (hs : Strong M.hom) (hg : GapNeOne M.hom M.φ)
    {E : M.Obj} (hE : M.semistable E) : E = M.bigSum (M.jh E) := by
  exact M.eq_bigSum_of_filt (M.jh_filt hE) fun F hF G hG ↦
    ext1_zero_stable he hs hg (M.jh_spec hE F hF).1 (M.jh_spec hE G hG).1
      ((M.jh_spec hE F hF).2.trans (M.jh_spec hE G hG).2.symm)

/-- **The uniform splitting lemma** (split-sectoriality clause, given the stable spectrum): for a
strong exceptional collection whose stable spectrum is its shifts, with no forward nonzero Hom of
gap `1` (in particular all forward gaps `> 1`), `σ` is split sectorial: every
semistable object is a direct sum of shifts of the `E_i`, all of its phase, each in a single factor.

v3-note: The stable spectrum (the stable objects are the shifts of the `E_i`, the first sentence of
the tagged statements) is the input field `spectrum`; proved here is the split-sectoriality clause,
given the spectrum.

v3: lem:P1-extent, l. 1481; lem:prod-extent, l. 2002; prop:not-a-wall, l. 2249 -/
theorem uniform_splitting (he : Exceptional M.hom) (hs : Strong M.hom)
    (hg : GapNeOne M.hom M.φ) : SplitSectorial M.toModel := by
  intro E hE
  refine ⟨M.jh E, eq_bigSum_jh he hs hg hE, fun F hF ↦ ?_⟩
  obtain ⟨hst, hph⟩ := M.jh_spec hE F hF
  obtain ⟨i, k, rfl⟩ := M.spectrum hst
  exact ⟨M.stable_semistable _ hst, hph, i, (M.inFactor_shift _ k i).mpr (M.coll_factor i)⟩

theorem uniform_splitting_of_gt (he : Exceptional M.hom) (hs : Strong M.hom)
    (hg : GapGtOne M.hom M.φ) : SplitSectorial M.toModel :=
  uniform_splitting he hs hg.gapNeOne

/-- `X` is indecomposable. -/
def Indecomposable (M : SplitModel.{u} n) (X : M.Obj) : Prop :=
  ∀ F G, X = M.sum F G → F = M.zero ∨ G = M.zero

theorem bigSum_ne_zero_of_stable :
    ∀ {L : List M.Obj}, L ≠ [] → (∀ F ∈ L, M.stable F) → M.bigSum L ≠ M.zero
  | [], h, _ => absurd rfl h
  | F :: L, _, hL => by
    rw [Model.bigSum_cons]
    intro h0
    exact M.not_stable_zero ((M.sum_eq_zero h0).1 ▸ hL F (by simp))

/-- **Constant spectrum at an alignment**: an indecomposable semistable object is stable, hence a
shift of some `E_i`.

v3-note: Given the input field `spectrum` (stables = shifts of the `E_i`); at an alignment the
spectrum itself comes from Lemma `lem:orth`, not from this theorem.

v3: l. 1496–1504; l. 2037 -/
theorem indecomposable_semistable (he : Exceptional M.hom) (hs : Strong M.hom)
    (hg : GapNeOne M.hom M.φ) {E : M.Obj} (hE : M.semistable E) (hind : Indecomposable M E) :
    M.stable E ∧ ∃ i, ∃ k : ℤ, E = M.shift (M.coll i) k := by
  have hsum := eq_bigSum_jh he hs hg hE
  obtain ⟨F, L, hFL⟩ := List.exists_cons_of_ne_nil (M.jh_ne_nil hE)
  have hF := (M.jh_spec hE F (by rw [hFL]; simp)).1
  rw [hFL, Model.bigSum_cons] at hsum
  have hEF : E = F := by
    rcases hind _ _ hsum with h | h
    · exact absurd (h ▸ hF) M.not_stable_zero
    · cases L with
      | nil => rw [hsum, Model.bigSum_nil, M.sum_zero]
      | cons G L =>
        refine absurd h (bigSum_ne_zero_of_stable (List.cons_ne_nil G L) fun F' hF' ↦ ?_)
        exact (M.jh_spec hE F' (by rw [hFL]; exact List.mem_cons_of_mem _ hF')).1
  subst hEF
  exact ⟨hF, M.spectrum hF⟩

/-- **No wall at an alignment**: if `Stable'` (stability for a nearby condition `σ'`) implies
`σ`-semistability (closedness of semistability, an input) and indecomposability (stable objects
are indecomposable), every `σ'`-stable object is a shift of some `E_i`.

v3-note: The pseudo-wall step only: the stable spectrum (field `spectrum`) and closedness of
semistability (`hsemi`) are inputs.

v3: l. 1496–1504; l. 2033–2037 -/
theorem no_new_stable (he : Exceptional M.hom) (hs : Strong M.hom) (hg : GapNeOne M.hom M.φ)
    (Stable' : M.Obj → Prop) (hsemi : ∀ E, Stable' E → M.semistable E)
    (hind : ∀ E, Stable' E → Indecomposable M E) {E : M.Obj} (hE : Stable' E) :
    ∃ i, ∃ k : ℤ, E = M.shift (M.coll i) k :=
  (indecomposable_semistable he hs hg (hsemi E hE) (hind E hE)).2

end SplitModel

/-! ### Consistency: the semisimple model on the shifts of a collection -/

/-- Phase of a list of summands `(i, k) = E_i[k]`: that of the first one. -/
def toyPhase (φ : Fin n → ℝ) : List (Fin n × ℤ) → ℝ
  | [] => 0
  | x :: _ => φ x.1 + x.2

theorem toy_filt : ∀ E : List (Fin n × ℤ),
    Filt [] (fun E X Y ↦ E = X ++ Y) E (E.map fun x ↦ [x])
  | [] => Filt.nil
  | _ :: E => Filt.cons (toy_filt E) rfl

/-- The semisimple model whose stable objects are the `E_i[k]`, for arbitrary phases `φ` and
graded Homs `h` (all `Ext¹` vanish). -/
def toySplit (φ : Fin n → ℝ) (h : GHom n) : SplitModel.{0} n where
  Obj := List (Fin n × ℤ)
  zero := []
  sum := (· ++ ·)
  shift E k := E.map fun x ↦ (x.1, x.2 + k)
  phase := toyPhase φ
  stable E := ∃ x, E = [x]
  semistable E := E ≠ [] ∧ ∀ x ∈ E, φ x.1 + x.2 = toyPhase φ E
  inFactor E i := ∀ x ∈ E, x.1 = i
  jh E := E.map fun x ↦ [x]
  stable_semistable := by
    rintro E ⟨x, rfl⟩; exact ⟨by simp, by simp [toyPhase]⟩
  not_stable_zero := by rintro ⟨x, hx⟩; simp at hx
  sum_zero := List.append_nil
  zero_sum := List.nil_append
  phase_shift := by
    rintro (_ | ⟨_x, E⟩) k ⟨hne, -⟩
    · exact absurd rfl hne
    · simp only [toyPhase, List.map_cons]; push_cast; ring
  stable_shift := by rintro E k ⟨x, rfl⟩; exact ⟨_, rfl⟩
  inFactor_shift := by
    intro E k i
    constructor
    · intro h x hx
      exact h (x.1, x.2 + k) (List.mem_map_of_mem (f := fun x : Fin n × ℤ ↦ (x.1, x.2 + k)) hx)
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact h x hx
  semistable_sum := by
    rintro (_ | ⟨x, E⟩) (_ | ⟨y, F⟩) ⟨hE, hE'⟩ ⟨hF, hF'⟩
    · exact absurd rfl hE
    · exact absurd rfl hE
    · exact absurd rfl hF
    · show ((x :: E) ++ (y :: F) ≠ [] ∧
          ∀ z ∈ (x :: E) ++ (y :: F), φ z.1 + z.2 = toyPhase φ ((x :: E) ++ (y :: F)))
          ↔ toyPhase φ (x :: E) = toyPhase φ (y :: F)
      simp only [toyPhase, List.cons_append]
      constructor
      · rintro ⟨-, h⟩; exact (h y (by simp)).symm
      · intro h
        refine ⟨by simp, fun z hz ↦ ?_⟩
        simp only [List.mem_cons, List.mem_append] at hz
        rcases hz with rfl | hz | rfl | hz
        · rfl
        · exact hE' z (List.mem_cons_of_mem _ hz)
        · exact h.symm
        · exact (hF' z (List.mem_cons_of_mem _ hz)).trans h.symm
  jh_stable := by rintro E ⟨x, rfl⟩; rfl
  jh_sum := by intro E F _ _ _; simp
  IsExt E X Y := E = X ++ Y
  Ext1Zero _ _ := True
  ext_split h _ := h
  ext1_zero_right _ := trivial
  ext1_sum _ _ := trivial
  sum_eq_zero h := List.append_eq_nil_iff.mp h
  jh_filt {E} _ := toy_filt E
  jh_spec {E} hE F hF := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hF
    exact ⟨⟨x, rfl⟩, by simpa [toyPhase] using hE.2 x hx⟩
  jh_ne_nil {E} hE := by simpa using hE.1
  coll i := [(i, 0)]
  coll_factor i x hx := by simp at hx; rw [hx]
  φ := φ
  coll_stable i := ⟨_, rfl⟩
  coll_phase i := by simp [toyPhase]
  spectrum := by
    rintro F ⟨x, rfl⟩
    exact ⟨x.1, x.2, by simp⟩
  hom := h
  ext1_of_hom _ _ _ _ _ := trivial

/-- The uniform splitting lemma applies to the toy model for ℙ¹ × ℙ¹ with `γ₁, γ₂ > 1`.

v3: beyond (cf. lem:prod-extent, l. 2002) -/
theorem toy_prod_splitSectorial {g₁ g₂ : ℝ} (h₁ : 1 < g₁) (h₂ : 1 < g₂) :
    SplitSectorial (toySplit (prodPhases g₁ g₂) homP1P1).toModel :=
  SplitModel.uniform_splitting_of_gt (M := toySplit (prodPhases g₁ g₂) homP1P1)
    homP1P1_exceptional homP1P1_strong (prod_gap h₁ h₂)

end K3Atoms.UniformSplitting
