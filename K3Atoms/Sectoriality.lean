module

public import Mathlib
public import K3Atoms.PhaseAlignment

/-!
# Sectoriality and split sectoriality: the order-theoretic core

Supports Def. `def:sectorial` of arXiv:2608.12191 (v3: def:sectorial, l. 1184), which has two
conditions:

* (i) *sectorial*: every `σ`-stable object lies in a single factor `𝒟_i` up to shift;
* (ii′) *split sectorial*: every semistable object is a direct sum of semistable objects
  each lying in a single factor up to shift.

One cannot ask instead for (ii): the Jordan–Hölder factors of every semistable object lie in a
single factor. By Lemma `lem:orth` (v3: lem:orth, l. 1288) a direct sum of stables of equal phase
from two factors is semistable.

## Main definitions

* `Model`: abstract stability data relative to a decomposition.
* `Sectorial`, `SplitSectorial`: conditions (i) and (ii′).
* `OldSectorial`: conditions (i) and (ii).
* `toyModel`: a semisimple model.

## Main results

* `sectorial_of_splitSectorial`: (ii′) implies (i) once stable objects are
  indecomposable;
* `exists_shifts_semistable_sum_iff`: a mixed sum `E₁[j] ⊕ E₂[k]` of stables can be
  made semistable iff `φ(E₂) − φ(E₁) ∈ ℤ` (not `2ℤ`) (v3: l. 1194–1198);
* `not_oldSectorial_of_aligned`: condition (ii) fails as soon as two factors carry
  stables whose phases differ by an integer (ℙ¹ at integer `g ≥ 2`; ℙ¹ × ℙ¹ at `ε = 0`
  by Lemma `lem:swap`);
* `toyModel`: a semisimple model in which all axioms hold, which is split sectorial and,
  with two factors carrying stables of integral phase gap, violates (ii). So the
  definitions are consistent and the failure is not vacuous.

## Implementation notes

Mathlib has no Bridgeland stability conditions, so this module works over an abstract
`Model`: objects with a direct sum, shifts, phases, (semi)stability, a factor labelling
and Jordan–Hölder factors, subject only to the axioms used.

## References

* arXiv:2608.12191 (v3), Def. `def:sectorial`; Lemmas `lem:orth`, `lem:swap`
-/

@[expose] public section

namespace K3Atoms.Sectoriality

universe u

/-- Abstract stability data relative to a decomposition indexed by `ι`.

v3: l. 1199–1204 -/
structure Model (ι : Type*) where
  /-- Objects (of the derived category, up to isomorphism). -/
  Obj : Type u
  /-- The zero object. -/
  zero : Obj
  /-- Direct sum. -/
  sum : Obj → Obj → Obj
  /-- Shift `E ↦ E[k]`. -/
  shift : Obj → ℤ → Obj
  /-- Phase of a semistable object. -/
  phase : Obj → ℝ
  /-- `σ`-stability. -/
  stable : Obj → Prop
  /-- `σ`-semistability. -/
  semistable : Obj → Prop
  /-- `inFactor E i`: `E` lies in `𝒟_i` up to shift. -/
  inFactor : Obj → ι → Prop
  /-- Jordan–Hölder factors of a semistable object. -/
  jh : Obj → List Obj
  stable_semistable : ∀ E, stable E → semistable E
  not_stable_zero : ¬ stable zero
  sum_zero : ∀ E, sum E zero = E
  zero_sum : ∀ E, sum zero E = E
  phase_shift : ∀ E (k : ℤ), semistable E → phase (shift E k) = phase E + k
  stable_shift : ∀ E (k : ℤ), stable E → stable (shift E k)
  inFactor_shift : ∀ E (k : ℤ) i, inFactor (shift E k) i ↔ inFactor E i
  /-- A sum of two semistables is semistable iff their phases agree. -/
  semistable_sum : ∀ E F, semistable E → semistable F →
    (semistable (sum E F) ↔ phase E = phase F)
  jh_stable : ∀ E, stable E → jh E = [E]
  jh_sum : ∀ E F, semistable E → semistable F → phase E = phase F →
    jh (sum E F) = jh E ++ jh F

variable {ι : Type*} (M : Model.{u} ι)

/-- Iterated direct sum. -/
def Model.bigSum (Fs : List M.Obj) : M.Obj := Fs.foldr M.sum M.zero

@[simp] theorem Model.bigSum_nil : M.bigSum [] = M.zero := rfl
@[simp] theorem Model.bigSum_cons (F : M.Obj) (Fs : List M.Obj) :
    M.bigSum (F :: Fs) = M.sum F (M.bigSum Fs) := rfl

/-- (i) *Sectorial*: every stable object lies in a single factor up to shift.

v3: def:sectorial, l. 1184 -/
def Sectorial : Prop := ∀ E, M.stable E → ∃ i, M.inFactor E i

/-- The stronger variant of Def. `def:sectorial`: (i), and (ii) all JH factors of a semistable
object lie in one factor.

v3: l. 1200–1204 -/
def OldSectorial : Prop :=
  Sectorial M ∧ ∀ E, M.semistable E → ∃ i, ∀ F ∈ M.jh E, M.inFactor F i

/-- (ii′) *Split sectorial*: every semistable object is a direct sum of semistable objects of
the same phase, each in a single factor up to shift.

v3: def:sectorial, l. 1184 -/
def SplitSectorial : Prop :=
  ∀ E, M.semistable E → ∃ Fs : List M.Obj, E = M.bigSum Fs ∧
    ∀ F ∈ Fs, M.semistable F ∧ M.phase F = M.phase E ∧ ∃ i, M.inFactor F i

/-- Stable objects are indecomposable (their endomorphism rings are division rings). -/
def StableIndecomposable : Prop :=
  ∀ E, M.stable E → ∀ F G, E = M.sum F G → F = M.zero ∨ G = M.zero

theorem oldSectorial_sectorial (h : OldSectorial M) : Sectorial M := h.1

/-- A stable object written as an iterated sum is one of the summands. -/
theorem mem_of_stable_eq_bigSum (hind : StableIndecomposable M) :
    ∀ (Fs : List M.Obj) (E : M.Obj), M.stable E → E = M.bigSum Fs → E ∈ Fs
  | [], E, hE, h => by
    rw [h, Model.bigSum_nil] at hE
    exact absurd hE M.not_stable_zero
  | F :: Fs, E, hE, h => by
    rw [Model.bigSum_cons] at h
    rcases hind E hE F (M.bigSum Fs) h with hF | hG
    · have : E = M.bigSum Fs := by rw [h, hF, M.zero_sum]
      exact List.mem_cons_of_mem _ (mem_of_stable_eq_bigSum hind Fs E hE this)
    · have : E = F := by rw [h, hG, M.sum_zero]
      exact this ▸ List.mem_cons_self

/-- **Split sectoriality implies sectoriality** (for indecomposable stables).

v3: def:sectorial, l. 1184; l. 1199–1200 -/
theorem sectorial_of_splitSectorial (hind : StableIndecomposable M) (h : SplitSectorial M) :
    Sectorial M := by
  intro E hE
  obtain ⟨Fs, hEq, hFs⟩ := h E (M.stable_semistable E hE)
  have hmem := mem_of_stable_eq_bigSum M hind Fs E hE hEq
  exact (hFs E hmem).2.2

/-- Semistability is preserved by shifts (stable case). -/
theorem semistable_shift_of_stable {E : M.Obj} (hE : M.stable E) (k : ℤ) :
    M.semistable (M.shift E k) :=
  M.stable_semistable _ (M.stable_shift E k hE)

/-- **Mixed sums.** For stables `E₁`, `E₂`, some `E₁[j] ⊕ E₂[k]` is semistable iff
`φ(E₂) − φ(E₁) ∈ ℤ` (from the model axiom `semistable_sum` and `aligned_iff_int`).

v3-note: Repackages the model axiom `semistable_sum` (a sum of semistables is semistable iff the
phases agree). The Lean statement shifts the two summands separately (`E₁[j] ⊕ E₂[k]`); a common
shift of `E₁ ⊕ E₂` would not suffice.

v3: l. 1194–1198 -/
theorem exists_shifts_semistable_sum_iff {E₁ E₂ : M.Obj} (h₁ : M.stable E₁) (h₂ : M.stable E₂) :
    (∃ j k : ℤ, M.semistable (M.sum (M.shift E₁ j) (M.shift E₂ k)))
      ↔ ∃ n : ℤ, M.phase E₂ - M.phase E₁ = n := by
  rw [← PhaseAlignment.aligned_iff_int]
  refine exists_congr fun j ↦ exists_congr fun k ↦ ?_
  rw [M.semistable_sum _ _ (semistable_shift_of_stable M h₁ j)
    (semistable_shift_of_stable M h₂ k), M.phase_shift _ _ (M.stable_semistable _ h₁),
    M.phase_shift _ _ (M.stable_semistable _ h₂)]

/-- **Condition (ii) fails** as soon as two different factors carry stables, each in
only its own factor, whose phases differ by an integer.

v3: l. 1200–1204 -/
theorem not_oldSectorial_of_aligned {E₁ E₂ : M.Obj} {i j : ι} (hij : i ≠ j)
    (h₁ : M.stable E₁) (h₂ : M.stable E₂)
    (hE₁ : ∀ l, M.inFactor E₁ l → l = i) (hE₂ : ∀ l, M.inFactor E₂ l → l = j)
    {n : ℤ} (hn : M.phase E₂ - M.phase E₁ = n) : ¬ OldSectorial M := by
  rintro ⟨-, hii⟩
  have hs₁ := M.stable_shift E₁ n h₁
  have hph : M.phase (M.shift E₁ n) = M.phase E₂ := by
    rw [M.phase_shift _ _ (M.stable_semistable _ h₁)]; linarith
  have hsemi : M.semistable (M.sum (M.shift E₁ n) E₂) :=
    (M.semistable_sum _ _ (M.stable_semistable _ hs₁) (M.stable_semistable _ h₂)).mpr hph
  obtain ⟨l, hl⟩ := hii _ hsemi
  rw [M.jh_sum _ _ (M.stable_semistable _ hs₁) (M.stable_semistable _ h₂) hph,
    M.jh_stable _ hs₁, M.jh_stable _ h₂] at hl
  have hl₁ := (M.inFactor_shift E₁ n l).mp (hl _ (by simp))
  have hl₂ := hl E₂ (by simp)
  exact hij ((hE₁ l hl₁).symm.trans (hE₂ l hl₂))

/-! ### A semisimple toy model

Objects are finite lists of stable summands `(factor, phase)`; a sum is concatenation; an
object is stable iff it has one summand, semistable iff it is nonempty with all phases
equal. -/

/-- Phase of a list of summands: that of the first one. -/
def toyPhase {ι : Type*} : List (ι × ℝ) → ℝ
  | [] => 0
  | x :: _ => x.2

/-- The toy model over the factor set `ι`.

v3: beyond (cf. l. 1199–1204) -/
abbrev toyModel (ι : Type) : Model.{0} ι where
  Obj := List (ι × ℝ)
  zero := []
  sum := (· ++ ·)
  shift E k := E.map fun x ↦ (x.1, x.2 + k)
  phase := toyPhase
  stable E := ∃ x, E = [x]
  semistable E := E ≠ [] ∧ ∀ x ∈ E, x.2 = toyPhase E
  inFactor E i := ∀ x ∈ E, x.1 = i
  jh E := E.map fun x ↦ [x]
  stable_semistable := by
    rintro E ⟨x, rfl⟩; exact ⟨by simp, by simp [toyPhase]⟩
  not_stable_zero := by rintro ⟨x, hx⟩; simp at hx
  sum_zero := List.append_nil
  zero_sum := List.nil_append
  phase_shift := by
    rintro (_ | ⟨x, E⟩) k ⟨hne, -⟩
    · exact absurd rfl hne
    · rfl
  stable_shift := by rintro E k ⟨x, rfl⟩; exact ⟨_, rfl⟩
  inFactor_shift := by
    intro E k i
    constructor
    · intro h x hx
      exact h (x.1, x.2 + k) (List.mem_map_of_mem (f := fun x : ι × ℝ ↦ (x.1, x.2 + (k : ℝ))) hx)
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact h x hx
  semistable_sum := by
    rintro (_ | ⟨x, E⟩) (_ | ⟨y, F⟩) ⟨hE, hE'⟩ ⟨hF, hF'⟩
    · exact absurd rfl hE
    · exact absurd rfl hE
    · exact absurd rfl hF
    · show ((x :: E) ++ (y :: F) ≠ [] ∧
          ∀ z ∈ (x :: E) ++ (y :: F), z.2 = toyPhase ((x :: E) ++ (y :: F)))
          ↔ toyPhase (x :: E) = toyPhase (y :: F)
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

theorem toy_bigSum {ι : Type} (E : List (ι × ℝ)) :
    (toyModel ι).bigSum (E.map fun x ↦ [x]) = E := by
  induction E with
  | nil => rfl
  | cons x E ih =>
    rw [List.map_cons, Model.bigSum_cons, ih]
    rfl

/-- In the toy model every semistable object splits into stable summands: it is split
sectorial.

v3: beyond (cf. def:sectorial, l. 1184) -/
theorem toyModel_splitSectorial (ι : Type) : SplitSectorial (toyModel ι) := by
  rintro E ⟨-, hph⟩
  refine ⟨E.map fun x ↦ [x], (toy_bigSum E).symm, ?_⟩
  intro F hF
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hF
  refine ⟨⟨by simp, by simp [toyPhase]⟩, (hph x hx), x.1, ?_⟩
  change ∀ y ∈ ([x] : List (ι × ℝ)), y.1 = x.1
  intro y hy
  rw [List.mem_singleton.mp hy]

theorem toyModel_stableIndecomposable (ι : Type) : StableIndecomposable (toyModel ι) := by
  rintro E ⟨x, rfl⟩ F G h
  change ([x] : List (ι × ℝ)) = (F : List (ι × ℝ)) ++ (G : List (ι × ℝ)) at h
  rcases F with _ | ⟨y, F⟩
  · exact Or.inl rfl
  · right
    simp only [List.cons_append, List.cons.injEq] at h
    exact List.append_eq_nil_iff.mp h.2.symm |>.2

/-- The toy model is sectorial (as split sectoriality predicts).

v3: beyond (cf. def:sectorial, l. 1184) -/
theorem toyModel_sectorial (ι : Type) : Sectorial (toyModel ι) :=
  sectorial_of_splitSectorial _ (toyModel_stableIndecomposable ι) (toyModel_splitSectorial ι)

/-- Two factors, stables `(𝒟₀, φ = 0)` and `(𝒟₁, φ = 1)` (as `𝒪` and `𝒪(1)[−2]`-type
objects on ℙ¹ at `g = 2`): condition (ii) fails although the model is split
sectorial.

v3: beyond (cf. l. 1200–1204) -/
theorem toyModel_not_oldSectorial : ¬ OldSectorial (toyModel Bool) := by
  refine not_oldSectorial_of_aligned (toyModel Bool) (E₁ := [(false, 0)]) (E₂ := [(true, 1)])
    (i := false) (j := true) (n := 1) Bool.false_ne_true ⟨_, rfl⟩ ⟨_, rfl⟩ ?_ ?_ ?_
  · intro l hl; exact (hl (false, 0) (List.mem_singleton_self _)).symm
  · intro l hl; exact (hl (true, 1) (List.mem_singleton_self _)).symm
  · change toyPhase [(true, (1 : ℝ))] - toyPhase [(false, (0 : ℝ))] = ((1 : ℤ) : ℝ)
    simp [toyPhase]

end K3Atoms.Sectoriality
