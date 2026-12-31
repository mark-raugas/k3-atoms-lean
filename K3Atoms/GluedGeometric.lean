module

public import Mathlib

/-!
# Lemma `lem:glued-geometric`: stability of an object of a two-block glued heart

Supports Lemma `lem:glued-geometric` of arXiv:2608.12191 (v3: lem:glued-geometric, l. 3905),
used in Thm `thm:G3`, Step 4 (v3: l. 4031–4032), in
Remark `rem:G3` (v3: l. 4051) and in Question `ques:G4` (v3: l. 6220).

Setting (v3: l. 3895–3903): `𝒟 = ⟨𝒯, 𝒩⟩` with triangles `ρE → E → λE`, `ρE ∈ 𝒩`, `λE ∈ 𝒯`;
`σ = (Z, 𝒜)` glued from `σ_𝒯 = (V, 𝒜_𝒯)` and `σ_𝒩 = (W, ℬ)`:
`Hom^{≤0}(𝒜_𝒯, ℬ) = 0`, `𝒜 = {E : λE ∈ 𝒜_𝒯, ρE ∈ ℬ}`, `Z = V ∘ λ + W ∘ ρ`.

## Main definitions

* `UHP`: the semi-closed upper half-plane `ℍ`.
* `TwoBlock`: the abstract model of a stability condition glued along `𝒟 = ⟨𝒯, 𝒩⟩`.
* `TwoBlock.Z`, `TwoBlock.Stable`: the glued central charge and `σ`-stability.
* `TwoBlock.Hyp`: the hypotheses (i)–(iii) of the lemma.
* `toyTwoBlock`: a model used for the consistency check.

## Main results

* `arg_lt_arg_iff`: for `z, w ∈ ℍ`, `arg z < arg w ↔ 0 < Im(z̄ w)`. So "phase larger than `φ(F)`"
  is a linear condition on `Z`, and the cone argument of the proof is linear algebra;
* `TwoBlock.phase_between`: `φ_N < φ(F) < φ_T` (v3: l. 3924);
* `TwoBlock.glued_geometric`: **Lemma `lem:glued-geometric`**: under (i)–(iii), `F ≠ 0` and every
  nonzero proper quotient `Q` of `F` has `φ(Q) > φ(F)`, and every nonzero proper subobject `G`
  has `φ(G) < φ(F)`; i.e. `F` is `σ`-stable. The subobject form is the see-saw, from `Z`
  additive on `𝒜`;
* consistency: `toyTwoBlock` (one simple object in each factor heart and the nonsplit extension
  `0 → N → F → T → 0`) satisfies every field and every hypothesis (`toy_glued_geometric`).

## Implementation notes

Mathlib has no stability conditions, so the lemma is proved in the abstract model `TwoBlock`,
whose fields are the facts the paper's proof uses:

* short exact sequences `0 → G → F → Q → 0` of the glued heart `𝒜` (`Ses`); `𝒜_𝒯`, `ℬ ⊂ 𝒜`;
* `λ`, `ρ` map `𝒜` to `𝒜_𝒯`, `ℬ` and are t-exact (they send short exact sequences to short exact
  sequences: [CP, Lemma 2.1]);
* an object of `𝒜` with `ρ = 0` lies in `𝒜_𝒯`, one with `λ = 0` lies in `ℬ`, and one with both
  zero is zero (the triangle `ρE → E → λE`);
* a nonzero subobject (quotient) has a nonzero morphism to (from) the object;
* `V`, `W` are additive on short exact sequences and map nonzero objects of their hearts into
  the semi-closed upper half-plane `ℍ = {Im > 0} ∪ ℝ_{<0}` (phases in `(0, 1]`).

Phases are `φ = arg Z / π`; the statements use `Complex.arg` directly.

The gluing condition `Hom^{≤0}(𝒜_𝒯, ℬ) = 0` is a field (`glue_hom`) but the proof does not use
it beyond the existence of the glued heart. The proof follows the paper's. One step is made
explicit: `ρQ` is a *proper* quotient of `ρF` because `ρG ≠ 0`.

## References

* arXiv:2608.12191 (v3), Lemma `lem:glued-geometric`; Thm `thm:G3`; Remark `rem:G3`;
  Question `ques:G4`
* [CP, Lemma 2.1]
-/

@[expose] public section

namespace K3Atoms.GluedGeometric

open Complex ComplexConjugate

universe u

/-! ### Arguments in the semi-closed upper half-plane -/

/-- The semi-closed upper half-plane `ℍ = {Im z > 0} ∪ ℝ_{<0}`: the values of a central charge on
nonzero objects of a heart (phases in `(0, 1]`). -/
def UHP (z : ℂ) : Prop := 0 < z.im ∨ (z.im = 0 ∧ z.re < 0)

theorem UHP.ne_zero {z : ℂ} (h : UHP z) : z ≠ 0 := by
  rintro rfl; simp [UHP] at h

theorem UHP.arg_pos {z : ℂ} (h : UHP z) : 0 < z.arg := by
  rcases h with h | ⟨h0, hr⟩
  · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) fun h0 ↦ ?_
    have := (Complex.arg_eq_zero_iff.mp h0.symm).2
    linarith
  · rw [Complex.arg_eq_pi_iff.mpr ⟨hr, h0⟩]; exact Real.pi_pos

/-- `ℍ` is closed under addition. -/
theorem UHP.add {z w : ℂ} (hz : UHP z) (hw : UHP w) : UHP (z + w) := by
  rcases hz with hz | ⟨hz0, hzr⟩ <;> rcases hw with hw | ⟨hw0, hwr⟩
  · left; simp only [add_im]; linarith
  · left; simp only [add_im, hw0]; linarith
  · left; simp only [add_im, hz0]; linarith
  · right; simp only [add_im, add_re, hz0, hw0]; constructor <;> linarith

/-- `Im(z̄ w) = |z||w| sin(arg w − arg z)`. -/
theorem im_conj_mul (z w : ℂ) :
    (conj z * w).im = ‖z‖ * ‖w‖ * Real.sin (w.arg - z.arg) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I w]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have : (‖z‖ : ℂ) * exp (z.arg * -I) * ((‖w‖ : ℂ) * exp (w.arg * I))
      = ((‖z‖ * ‖w‖ : ℝ) : ℂ) * exp (((w.arg - z.arg : ℝ) : ℂ) * I) := by
    push_cast
    rw [show ((w.arg : ℂ) - z.arg) * I = z.arg * -I + w.arg * I by ring, Complex.exp_add]
    ring
  rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- **Comparison of arguments in `ℍ`**: `arg z < arg w ↔ 0 < Im(z̄ w)`. -/
theorem arg_lt_arg_iff {z w : ℂ} (hz : UHP z) (hw : UHP w) :
    z.arg < w.arg ↔ 0 < (conj z * w).im := by
  have hz0 := norm_pos_iff.mpr hz.ne_zero
  have hw0 := norm_pos_iff.mpr hw.ne_zero
  have hzp := hz.arg_pos
  have hwp := hw.arg_pos
  have hzπ := Complex.arg_le_pi z
  have hwπ := Complex.arg_le_pi w
  rw [im_conj_mul, mul_pos_iff_of_pos_left (mul_pos hz0 hw0)]
  constructor
  · intro h
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · intro h
    by_contra hle
    rw [not_lt] at hle
    rcases hle.lt_or_eq with hlt | heq
    · have := Real.sin_neg_of_neg_of_neg_pi_lt (x := w.arg - z.arg) (by linarith) (by linarith)
      linarith
    · rw [heq, sub_self, Real.sin_zero] at h; exact lt_irrefl _ h

theorem arg_le_arg_iff {z w : ℂ} (hz : UHP z) (hw : UHP w) :
    z.arg ≤ w.arg ↔ 0 ≤ (conj z * w).im := by
  rw [← not_lt, arg_lt_arg_iff hw hz, not_lt]
  have : (conj w * z).im = -(conj z * w).im := by
    simp only [mul_im, conj_re, conj_im]; ring
  rw [this]; constructor <;> intro h <;> linarith

/-! ### The two-block glued heart -/

/-- A stability condition glued from `σ_𝒯 = (V, 𝒜_𝒯)` and `σ_𝒩 = (W, ℬ)` along `𝒟 = ⟨𝒯, 𝒩⟩`.

v3: l. 3895–3903 -/
structure TwoBlock where
  /-- Objects of `𝒟` (up to isomorphism). -/
  Obj : Type u
  /-- The zero object. -/
  zero : Obj
  /-- The glued heart `𝒜`. -/
  InA : Obj → Prop
  /-- The heart `𝒜_𝒯` of `σ_𝒯`. -/
  InT : Obj → Prop
  /-- The heart `ℬ` of `σ_𝒩`. -/
  InB : Obj → Prop
  /-- `Ses G F Q`: a short exact sequence `0 → G → F → Q → 0` in `𝒜`. -/
  Ses : Obj → Obj → Obj → Prop
  /-- `HomZero X Y`: `Hom(X, Y) = 0`. -/
  HomZero : Obj → Obj → Prop
  /-- `λ : 𝒟 → 𝒯` (`λE` in the triangle `ρE → E → λE`). -/
  lam : Obj → Obj
  /-- `ρ : 𝒟 → 𝒩`. -/
  rho : Obj → Obj
  /-- The central charge `V` of `σ_𝒯`. -/
  V : Obj → ℂ
  /-- The central charge `W` of `σ_𝒩`. -/
  W : Obj → ℂ
  zero_T : InT zero
  zero_B : InB zero
  T_sub_A : ∀ {X}, InT X → InA X
  B_sub_A : ∀ {X}, InB X → InA X
  ses_mem : ∀ {G F Q}, Ses G F Q → InA G ∧ InA F ∧ InA Q
  /-- `λ` maps `𝒜` to `𝒜_𝒯`. -/
  lam_mem : ∀ {X}, InA X → InT (lam X)
  /-- `ρ` maps `𝒜` to `ℬ`. -/
  rho_mem : ∀ {X}, InA X → InB (rho X)
  /-- `λ` is t-exact [CP, Lemma 2.1]. -/
  lam_ses : ∀ {G F Q}, Ses G F Q → Ses (lam G) (lam F) (lam Q)
  /-- `ρ` is t-exact [CP, Lemma 2.1]. -/
  rho_ses : ∀ {G F Q}, Ses G F Q → Ses (rho G) (rho F) (rho Q)
  /-- An object of `𝒜` with `ρE = 0` is `λE`, so lies in `𝒜_𝒯`. -/
  mem_T_of_rho : ∀ {X}, InA X → rho X = zero → InT X
  /-- An object of `𝒜` with `λE = 0` is `ρE`, so lies in `ℬ`. -/
  mem_B_of_lam : ∀ {X}, InA X → lam X = zero → InB X
  /-- An object with `λE = ρE = 0` is zero. -/
  eq_zero_of_proj : ∀ {X}, lam X = zero → rho X = zero → X = zero
  /-- A nonzero subobject maps nontrivially to the object. -/
  sub_hom : ∀ {G F Q}, Ses G F Q → G ≠ zero → ¬ HomZero G F
  /-- A nonzero quotient receives a nonzero morphism from the object. -/
  quot_hom : ∀ {G F Q}, Ses G F Q → Q ≠ zero → ¬ HomZero F Q
  /-- The gluing condition `Hom(𝒜_𝒯, ℬ) = 0` (degree `0` part of `Hom^{≤0}`). -/
  glue_hom : ∀ {X Y}, InT X → InB Y → HomZero X Y
  lam_zero : lam zero = zero
  rho_zero : rho zero = zero
  V_zero : V zero = 0
  W_zero : W zero = 0
  /-- `V` is additive on short exact sequences in `𝒜_𝒯`. -/
  V_add : ∀ {G F Q}, Ses G F Q → InT G → InT F → InT Q → V F = V G + V Q
  /-- `W` is additive on short exact sequences in `ℬ`. -/
  W_add : ∀ {G F Q}, Ses G F Q → InB G → InB F → InB Q → W F = W G + W Q
  /-- `V(𝒜_𝒯 ∖ 0) ⊂ ℍ`. -/
  V_uhp : ∀ {X}, InT X → X ≠ zero → UHP (V X)
  /-- `W(ℬ ∖ 0) ⊂ ℍ`. -/
  W_uhp : ∀ {X}, InB X → X ≠ zero → UHP (W X)

namespace TwoBlock

variable (M : TwoBlock.{u})

/-- The glued central charge `Z = V ∘ λ + W ∘ ρ`.

v3: l. 3903 -/
def Z (E : M.Obj) : ℂ := M.V (M.lam E) + M.W (M.rho E)

variable {M}

/-- `Z(𝒜 ∖ 0) ⊂ ℍ`. -/
theorem Z_uhp {X : M.Obj} (hX : M.InA X) (h0 : X ≠ M.zero) : UHP (M.Z X) := by
  unfold Z
  by_cases hl : M.lam X = M.zero
  · have hr : M.rho X ≠ M.zero := fun hr ↦ h0 (M.eq_zero_of_proj hl hr)
    rw [hl, M.V_zero, zero_add]; exact M.W_uhp (M.rho_mem hX) hr
  · by_cases hr : M.rho X = M.zero
    · rw [hr, M.W_zero, add_zero]; exact M.V_uhp (M.lam_mem hX) hl
    · exact (M.V_uhp (M.lam_mem hX) hl).add (M.W_uhp (M.rho_mem hX) hr)

/-- `Z` is additive on short exact sequences of `𝒜`. -/
theorem Z_add {G F Q : M.Obj} (h : M.Ses G F Q) : M.Z F = M.Z G + M.Z Q := by
  obtain ⟨hG, hF, hQ⟩ := M.ses_mem h
  unfold Z
  rw [M.V_add (M.lam_ses h) (M.lam_mem hG) (M.lam_mem hF) (M.lam_mem hQ),
    M.W_add (M.rho_ses h) (M.rho_mem hG) (M.rho_mem hF) (M.rho_mem hQ)]
  ring

/-- `σ`-stability of `F ∈ 𝒜`, in the quotient and subobject forms. -/
def Stable (F : M.Obj) : Prop :=
  M.InA F ∧ F ≠ M.zero ∧
    (∀ G Q, M.Ses G F Q → G ≠ M.zero → Q ≠ M.zero → (M.Z F).arg < (M.Z Q).arg) ∧
    (∀ G Q, M.Ses G F Q → G ≠ M.zero → Q ≠ M.zero → (M.Z G).arg < (M.Z F).arg)

/-- The hypotheses (i)–(iii) of Lemma `lem:glued-geometric` for `F ∈ 𝒜`, with phases
`φ_T`, `φ_N` (as arguments `π φ_T`, `π φ_N`).

v3: lem:glued-geometric, l. 3905 -/
structure Hyp (F : M.Obj) (φT φN : ℝ) : Prop where
  memA : M.InA F
  /-- (i) `λF ≠ 0`. -/
  lam_ne : M.lam F ≠ M.zero
  /-- (i) `λF` has phase `φ_T`. -/
  lam_phase : (M.V (M.lam F)).arg = Real.pi * φT
  /-- (i) `λF` is `σ_𝒯`-semistable: every nonzero quotient in `𝒜_𝒯` has phase `≥ φ_T`. -/
  lam_semistable : ∀ G Q, M.Ses G (M.lam F) Q → M.InT G → M.InT Q → Q ≠ M.zero →
    Real.pi * φT ≤ (M.V Q).arg
  /-- (i) `ρF ≠ 0`. -/
  rho_ne : M.rho F ≠ M.zero
  /-- (i) `W(ρF) ∈ ℝ_{>0} e^{iπφ_N}`. -/
  rho_phase : (M.W (M.rho F)).arg = Real.pi * φN
  /-- (i) `φ_N < φ_T`. -/
  lt : φN < φT
  /-- (ii) `Hom(𝒜_𝒯, F) = 0`. -/
  homT : ∀ X, M.InT X → M.HomZero X F
  /-- (ii) `Hom(F, ℬ) = 0`. -/
  homB : ∀ X, M.InB X → M.HomZero F X
  /-- (iii) every nonzero proper quotient of `ρF` in `ℬ` has `W`-phase larger than `φ_σ(F)`. -/
  rho_quot : ∀ G Q, M.Ses G (M.rho F) Q → M.InB G → M.InB Q → G ≠ M.zero → Q ≠ M.zero →
    (M.Z F).arg < (M.W Q).arg

/-- **`φ_N < φ(F) < φ_T`**: `Z(F) = W(ρF) + V(λF)` lies strictly between.

v3: l. 3924 -/
theorem phase_between {F : M.Obj} {φT φN : ℝ} (H : Hyp F φT φN) :
    Real.pi * φN < (M.Z F).arg ∧ (M.Z F).arg < Real.pi * φT := by
  have hv := M.V_uhp (M.lam_mem H.memA) H.lam_ne
  have hw := M.W_uhp (M.rho_mem H.memA) H.rho_ne
  have hz := Z_uhp H.memA (fun h ↦ H.lam_ne (by rw [h]; exact M.lam_zero))
  have hwv : (M.W (M.rho F)).arg < (M.V (M.lam F)).arg := by
    rw [H.lam_phase, H.rho_phase]; exact mul_lt_mul_of_pos_left H.lt Real.pi_pos
  have key := (arg_lt_arg_iff hw hv).mp hwv
  rw [← H.rho_phase, ← H.lam_phase]
  constructor
  · rw [arg_lt_arg_iff hw hz]
    unfold Z; rw [mul_add]; simp only [add_im]
    have : (conj (M.W (M.rho F)) * M.W (M.rho F)).im = 0 := by
      rw [Complex.conj_mul']; norm_cast
    linarith
  · rw [arg_lt_arg_iff hz hv]
    unfold Z; rw [map_add, add_mul]; simp only [add_im]
    have : (conj (M.V (M.lam F)) * M.V (M.lam F)).im = 0 := by
      rw [Complex.conj_mul']; norm_cast
    linarith

theorem im_conj_swap (z w : ℂ) : (conj w * z).im = -(conj z * w).im := by
  simp only [mul_im, conj_re, conj_im]; ring

/-- **Lemma `lem:glued-geometric`**: under (i)–(iii), `F` is `σ`-stable.

v3: lem:glued-geometric, l. 3905 -/
theorem glued_geometric {F : M.Obj} {φT φN : ℝ} (H : Hyp F φT φN) : M.Stable F := by
  have hF0 : F ≠ M.zero := fun h ↦ H.lam_ne (by rw [h]; exact M.lam_zero)
  have hz := Z_uhp H.memA hF0
  have hbetween := phase_between H
  -- the quotient form
  have hquot : ∀ G Q, M.Ses G F Q → G ≠ M.zero → Q ≠ M.zero → (M.Z F).arg < (M.Z Q).arg := by
    intro G Q hs hG hQ
    obtain ⟨hGA, -, hQA⟩ := M.ses_mem hs
    -- `ρG ≠ 0`: otherwise `G ∈ 𝒜_𝒯` maps nontrivially to `F`, against (ii)
    have hrG : M.rho G ≠ M.zero := fun h ↦
      M.sub_hom hs hG (H.homT G (M.mem_T_of_rho hGA h))
    -- `λQ ≠ 0`: otherwise `Q ∈ ℬ` is a nonzero quotient of `F`, against (ii)
    have hlQ : M.lam Q ≠ M.zero := fun h ↦
      M.quot_hom hs hQ (H.homB Q (M.mem_B_of_lam hQA h))
    have hsl := M.lam_ses hs
    have hsr := M.rho_ses hs
    -- `λQ` is a nonzero quotient of the semistable `λF`: phase `≥ φ_T > φ(F)`
    have hV : 0 < (conj (M.Z F) * M.V (M.lam Q)).im := by
      have hvq := M.V_uhp (M.lam_mem hQA) hlQ
      refine (arg_lt_arg_iff hz hvq).mp ?_
      exact hbetween.2.trans_le
        (H.lam_semistable _ _ hsl (M.lam_mem hGA) (M.lam_mem hQA) hlQ)
    -- `ρQ` is zero or a proper nonzero quotient of `ρF`: phase `> φ(F)` by (iii)
    have hW : 0 ≤ (conj (M.Z F) * M.W (M.rho Q)).im := by
      by_cases hrQ : M.rho Q = M.zero
      · rw [hrQ, M.W_zero, mul_zero, zero_im]
      · have hwq := M.W_uhp (M.rho_mem hQA) hrQ
        exact ((arg_lt_arg_iff hz hwq).mp
          (H.rho_quot _ _ hsr (M.rho_mem hGA) (M.rho_mem hQA) hrG hrQ)).le
    rw [arg_lt_arg_iff hz (Z_uhp hQA hQ),
      show M.Z Q = M.V (M.lam Q) + M.W (M.rho Q) from rfl, mul_add, add_im]
    linarith
  refine ⟨H.memA, hF0, hquot, fun G Q hs hG hQ ↦ ?_⟩
  -- the subobject form, by the see-saw
  obtain ⟨hGA, -, hQA⟩ := M.ses_mem hs
  have hq := (arg_lt_arg_iff hz (Z_uhp hQA hQ)).mp (hquot G Q hs hG hQ)
  rw [arg_lt_arg_iff (Z_uhp hGA hG) hz, im_conj_swap]
  have hadd := Z_add hs
  have hself : (conj (M.Z F) * M.Z F).im = 0 := by rw [Complex.conj_mul']; norm_cast
  have : (conj (M.Z F) * M.Z G).im = -(conj (M.Z F) * M.Z Q).im := by
    have := congrArg (fun z ↦ (conj (M.Z F) * z).im) hadd
    simp only [mul_add, add_im] at this
    linarith
  linarith

end TwoBlock

/-! ### Consistency: a nonsplit extension `0 → N → F → T → 0` -/

/-- The objects of the toy model: `0`, the simple `T ∈ 𝒜_𝒯`, the simple `N ∈ ℬ`, and the
nonsplit extension `0 → N → F → T → 0` in `𝒜`. -/
inductive ToyObj | z | t | n | f
  deriving DecidableEq

open ToyObj

/-- Short exact sequences of the toy heart. -/
def ToySes : ToyObj → ToyObj → ToyObj → Prop
  | z, X, Y => X = Y
  | n, f, t => True
  | X, Y, z => X = Y
  | _, _, _ => False

/-- Nonzero morphisms: identities, `N ↪ F`, `F ↠ T`. -/
def ToyHomZero (X Y : ToyObj) : Prop :=
  ¬ ((X = Y ∧ X ≠ z) ∨ (X = n ∧ Y = f) ∨ (X = f ∧ Y = t))

/-- The projection `λ` of the toy model: `T, F ↦ T`, all else `0`. -/
def toyLam : ToyObj → ToyObj
  | t => t
  | f => t
  | _ => z

/-- The projection `ρ` of the toy model: `N, F ↦ N`, all else `0`. -/
def toyRho : ToyObj → ToyObj
  | n => n
  | f => n
  | _ => z

/-- `V(T) = −1` (phase `1`), `W(N) = i` (phase `1/2`). -/
def toyV : ToyObj → ℂ
  | t => -1
  | _ => 0

/-- The central charge `W` of the toy model on `ℬ`: `W(N) = i`, and `0` on the other objects. -/
def toyW : ToyObj → ℂ
  | n => I
  | _ => 0

theorem toySes_cases {G F Q : ToyObj} (h : ToySes G F Q) :
    (G = z ∧ F = Q) ∨ (Q = z ∧ G = F) ∨ (G = n ∧ F = f ∧ Q = t) := by
  cases G <;> cases F <;> cases Q <;> simp_all [ToySes]

theorem uhp_neg_one : UHP (-1) := Or.inr ⟨by simp, by simp⟩
theorem uhp_I : UHP I := Or.inl (by simp)

/-- The toy two-block glued heart: every field holds.

v3: beyond (cf. lem:glued-geometric, l. 3905) -/
def toyTwoBlock : TwoBlock.{0} where
  Obj := ToyObj
  zero := z
  InA _ := True
  InT X := X = z ∨ X = t
  InB X := X = z ∨ X = n
  Ses := ToySes
  HomZero := ToyHomZero
  lam := toyLam
  rho := toyRho
  V := toyV
  W := toyW
  zero_T := Or.inl rfl
  zero_B := Or.inl rfl
  T_sub_A _ := trivial
  B_sub_A _ := trivial
  ses_mem _ := ⟨trivial, trivial, trivial⟩
  lam_mem {X} _ := by cases X <;> simp [toyLam]
  rho_mem {X} _ := by cases X <;> simp [toyRho]
  lam_ses {G F Q} h := by
    rcases toySes_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first | (cases F <;> simp [ToySes, toyLam]) | (cases G <;> simp [ToySes, toyLam]) |
        simp [ToySes, toyLam]
  rho_ses {G F Q} h := by
    rcases toySes_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first | (cases F <;> simp [ToySes, toyRho]) | (cases G <;> simp [ToySes, toyRho]) |
        simp [ToySes, toyRho]
  mem_T_of_rho {X} _ h := by cases X <;> simp_all [toyRho]
  mem_B_of_lam {X} _ h := by cases X <;> simp_all [toyLam]
  eq_zero_of_proj {X} h₁ h₂ := by cases X <;> simp_all [toyLam, toyRho]
  sub_hom {G F Q} h hG := by
    rcases toySes_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd rfl hG
    · simp [ToyHomZero, hG]
    · simp [ToyHomZero]
  quot_hom {G F Q} h hQ := by
    rcases toySes_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp [ToyHomZero, hQ]
    · exact absurd rfl hQ
    · simp [ToyHomZero]
  glue_hom {X Y} hX hY := by
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp [ToyHomZero]
  lam_zero := rfl
  rho_zero := rfl
  V_zero := rfl
  W_zero := rfl
  V_add {G F Q} h hG hF hQ := by
    rcases toySes_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp_all [toyV]
  W_add {G F Q} h hG hF hQ := by
    rcases toySes_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp_all [toyW]
  V_uhp {X} hX h0 := by
    rcases hX with rfl | rfl
    · exact absurd rfl h0
    · exact uhp_neg_one
  W_uhp {X} hX h0 := by
    rcases hX with rfl | rfl
    · exact absurd rfl h0
    · exact uhp_I

/-- In the toy model, `F` satisfies (i)–(iii) with `φ_T = 1`, `φ_N = 1/2`.

v3: beyond (cf. lem:glued-geometric, l. 3905) -/
theorem toy_hyp : toyTwoBlock.Hyp f 1 (1 / 2) where
  memA := trivial
  lam_ne := by simp [toyTwoBlock, toyLam]
  lam_phase := by
    change (toyV (toyLam f)).arg = Real.pi * 1
    simp [toyV, toyLam]
  lam_semistable G Q h _ _ hQ := by
    change ToySes G (toyLam f) Q at h
    change Q ≠ z at hQ
    rcases toySes_cases h with ⟨rfl, h'⟩ | ⟨rfl, -⟩ | ⟨-, h', -⟩
    · subst h'; change Real.pi * 1 ≤ (toyV t).arg; simp [toyV]
    · exact absurd rfl hQ
    · simp [toyLam] at h'
  rho_ne := by simp [toyTwoBlock, toyRho]
  rho_phase := by
    change (toyW (toyRho f)).arg = Real.pi * (1 / 2)
    simp [toyW, toyRho, Complex.arg_I]; ring
  lt := by norm_num
  homT X hX := by
    rcases hX with rfl | rfl <;> simp [toyTwoBlock, ToyHomZero]
  homB X hX := by
    rcases hX with rfl | rfl <;> simp [toyTwoBlock, ToyHomZero]
  rho_quot G Q h _ _ hG hQ := by
    change ToySes G (toyRho f) Q at h
    change G ≠ z at hG
    change Q ≠ z at hQ
    rcases toySes_cases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h', -⟩
    · exact absurd rfl hG
    · exact absurd rfl hQ
    · simp [toyRho] at h'

/-- **Lemma `lem:glued-geometric` applies non-vacuously**: the nonsplit extension `F` is stable.

v3: beyond (cf. lem:glued-geometric, l. 3905) -/
theorem toy_glued_geometric : toyTwoBlock.Stable f := TwoBlock.glued_geometric toy_hyp

end K3Atoms.GluedGeometric
