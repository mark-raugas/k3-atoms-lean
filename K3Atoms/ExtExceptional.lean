module

public import Mathlib
public import K3Atoms.MirrorModels

/-!
# Ext-exceptional shifts: the "gap" bookkeeping

Supports, in arXiv:2608.12191 (v3), the shift bookkeeping of Ext-exceptional collections.

## Main definitions

* `GHom`: the graded Hom dimensions of a collection; `shiftHom`: their shift;
* `Exceptional`, `Strong`, `ExtExc`: exceptional, strong and Ext-exceptional collections;
* `GluedFromShifts`: some Ext-exceptional shift has its phases in a half-open window of length
  one.

## Main results

* §`subsec:background` (v3: l. 1048–1060): for a strong exceptional
  collection, the shifts `E_1[a_1], …, E_n[a_n]` form an Ext-exceptional collection exactly when
  `a_i − a_j ≥ 1` for every `i < j` with `Hom(E_i, E_j) ≠ 0` (`extExceptional_shift_iff`). With
  the heart shifts `k_j = 1 − ⌈φ_j⌉` this reads `⌈φ_j⌉ − ⌈φ_i⌉ ≥ 1`
  (`extExceptional_heartShift_iff`), and the shifts into the window `(ψ, ψ + 1]` are
  Ext-exceptional for **every** `ψ` iff `φ_j − φ_i ≥ 1` on every forward morphism
  (`extExceptional_all_windows_iff`): the source of the paper's "gap" inequalities.
* Prop. `prop:twisted-path`(b) (v3: l. 3063–3074): the shift bookkeeping. If the phases
  `a_t`, `b_t` of `O(1)`, `O(2)` satisfy `a_t ≥ a_{t₀}`, `b_t − ϱ a_t ≥ b_{t₀} − ϱ a_{t₀}` and
  `ϱ ≥ (1 − b)/(1 − (a + 1))` with `0 < b < a + 1 < 1` at `t₀`, then `k₁ ≤ 1` and `k₂ ≤ k₁ − 1`
  for all `t ≥ t₀` (`twisted_shifts`); from derivative bounds (`twisted_shifts_of_deriv`). With
  `k₀ = 2` the three shifts satisfy the gluing condition of the strong collection `O, O(1), O(2)`
  (`twisted_extExceptional`). The step `Hom^{≤0}(F[n], G[−k]) = 0` is `homLeZero_shift`.
* Lemma `lem:prod-path`(3) (v3: lem:prod-path, l. 1824) and its proof (v3: l. 1873–1886):
  the exact glued set.
  For `O, O(1,0), O(0,1), O(1,1)` (middle pair orthogonal, all other forward Homs nonzero) with
  phases `0, g₁, g₂, g₁ + g₂`, some Ext-exceptional shift has all its phases in one half-open
  window of length one iff `g₁, g₂ > 0` and the paper's case condition holds
  (`prodGlued_iff`); on the diagonal this is `g > 1/2` (`prodGlued_diag_iff`).

## Implementation notes

Model: a collection `E_0, …, E_{n−1}` is recorded by its graded Hom dimensions
`hom i j d = dim Hom^d(E_i, E_j) = dim Hom(E_i, E_j[d])`. Shifting by `a` gives
`Hom^d(E_i[a_i], E_j[a_j]) = Hom^{d + a_j − a_i}(E_i, E_j)` (`shiftHom`). That a stability condition
is glued from the collection exactly when some Ext-exceptional shift has its phases in a half-open
window of length one (Macrì, Lemmas 3.14, 3.16; Collins–Polishchuk, Prop. 2.2) is the paper's cited
input and is taken as the definition `GluedFromShifts`.

## References

* arXiv:2608.12191 (v3), §`subsec:background`, Prop. `prop:twisted-path`, Lemma `lem:prod-path`;
* Macrì, Lemmas 3.14, 3.16;
* Collins–Polishchuk, Prop. 2.2.
-/

@[expose] public section

namespace K3Atoms.ExtExceptional

open MirrorModels

/-- Graded Hom dimensions of a collection: `hom i j d = dim Hom^d(E_i, E_j)`. -/
abbrev GHom (n : ℕ) := Fin n → Fin n → ℤ → ℕ

variable {n : ℕ}

/-- Exceptional: `RHom(E_i, E_i) = ℂ` and `RHom(E_j, E_i) = 0` for `j > i`.

v3: l. 1048–1049 -/
def Exceptional (h : GHom n) : Prop :=
  (∀ i d, h i i d = if d = 0 then 1 else 0) ∧ ∀ i j d, i < j → h j i d = 0

/-- Strong: all morphisms are in degree `0`.

v3: l. 1055–1056 -/
def Strong (h : GHom n) : Prop := ∀ i j d, d ≠ 0 → h i j d = 0

/-- Ext-exceptional: exceptional and `Hom^{≤0}(E_i, E_j) = 0` for `i < j`.

v3: l. 1048–1051 -/
def ExtExc (h : GHom n) : Prop := Exceptional h ∧ ∀ i j, i < j → ∀ d ≤ 0, h i j d = 0

/-- The graded Homs of the shifted collection `E_i[a_i]`. -/
def shiftHom (h : GHom n) (a : Fin n → ℤ) : GHom n := fun i j d ↦ h i j (d + a j - a i)

theorem exceptional_shift {h : GHom n} (he : Exceptional h) (a : Fin n → ℤ) :
    Exceptional (shiftHom h a) :=
  ⟨fun i d ↦ by simpa [shiftHom] using he.1 i d, fun i j d hij ↦ he.2 i j _ hij⟩

/-- **The shift rule.** For a strong exceptional collection, the shifts `E_i[a_i]`
form an Ext-exceptional collection iff `a_i − a_j ≥ 1` whenever `i < j` and
`Hom(E_i, E_j) ≠ 0`.

v3: l. 1055–1060 -/
theorem extExceptional_shift_iff {h : GHom n} (he : Exceptional h) (hs : Strong h)
    (a : Fin n → ℤ) :
    ExtExc (shiftHom h a) ↔ ∀ i j, i < j → h i j 0 ≠ 0 → 1 ≤ a i - a j := by
  refine ⟨fun H i j hij h0 ↦ ?_, fun H ↦ ⟨exceptional_shift he a, fun i j hij d hd ↦ ?_⟩⟩
  · by_contra hlt
    apply h0
    have := H.2 i j hij (a i - a j) (by omega)
    simpa [shiftHom] using this
  · simp only [shiftHom]
    by_cases hz : d + a j - a i = 0
    · rw [hz]
      by_contra h0
      have := H i j hij h0
      omega
    · exact hs i j _ hz

/-- With the heart shifts `k_j = 1 − ⌈φ_j⌉` (`MirrorModels.heartShift`), the rule reads
`⌈φ_j⌉ − ⌈φ_i⌉ ≥ 1` on every forward morphism.

v3: beyond (cf. l. 1055–1060) -/
theorem extExceptional_heartShift_iff {h : GHom n} (he : Exceptional h) (hs : Strong h)
    (φ : Fin n → ℝ) :
    ExtExc (shiftHom h fun j ↦ heartShift (φ j)) ↔
      ∀ i j, i < j → h i j 0 ≠ 0 → 1 ≤ ⌈φ j⌉ - ⌈φ i⌉ := by
  rw [extExceptional_shift_iff he hs]
  simp only [heartShift]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ ?_
  constructor <;> intro h <;> omega

/-- The shift putting phase `φ` into the window `(ψ, ψ + 1]`. -/
noncomputable def winShift (ψ φ : ℝ) : ℤ := 1 - ⌈φ - ψ⌉

theorem winShift_spec (ψ φ : ℝ) : ψ < φ + winShift ψ φ ∧ φ + winShift ψ φ ≤ ψ + 1 := by
  have h1 := Int.ceil_lt_add_one (φ - ψ)
  have h2 := Int.le_ceil (φ - ψ)
  simp only [winShift, Int.cast_sub, Int.cast_one]
  constructor <;> linarith

theorem ceil_add_one_le_of_gap {x y : ℝ} (hxy : 1 ≤ y - x) : ⌈x⌉ + 1 ≤ ⌈y⌉ := by
  have : ⌈x + 1⌉ ≤ ⌈y⌉ := Int.ceil_mono (by linarith)
  rwa [Int.ceil_add_one] at this

/-- **The gap inequality.** The shifts of a strong exceptional collection into the window
`(ψ, ψ + 1]` are Ext-exceptional for every `ψ` iff `φ_j − φ_i ≥ 1` whenever `i < j` and
`Hom(E_i, E_j) ≠ 0`.

v3: beyond (cf. l. 1055–1060) -/
theorem extExceptional_all_windows_iff {h : GHom n} (he : Exceptional h) (hs : Strong h)
    (φ : Fin n → ℝ) :
    (∀ ψ : ℝ, ExtExc (shiftHom h fun j ↦ winShift ψ (φ j))) ↔
      ∀ i j, i < j → h i j 0 ≠ 0 → 1 ≤ φ j - φ i := by
  simp only [extExceptional_shift_iff he hs, winShift]
  constructor
  · intro H i j hij h0
    by_contra hlt
    push Not at hlt
    rcases le_total (φ i) (φ j) with hle | hle
    · have := H (φ j - 1) i j hij h0
      have e1 : ⌈φ j - (φ j - 1)⌉ = 1 := by rw [show φ j - (φ j - 1) = 1 by ring]; simp
      have e2 : 1 ≤ ⌈φ i - (φ j - 1)⌉ := Int.one_le_ceil_iff.mpr (by linarith)
      omega
    · have := H (φ i - 1) i j hij h0
      have e1 : ⌈φ i - (φ i - 1)⌉ = 1 := by rw [show φ i - (φ i - 1) = 1 by ring]; simp
      have e2 : ⌈φ j - (φ i - 1)⌉ ≤ 1 := Int.ceil_le.mpr (by push_cast; linarith)
      omega
  · intro H ψ i j hij h0
    have := ceil_add_one_le_of_gap (x := φ i - ψ) (y := φ j - ψ) (by linarith [H i j hij h0])
    omega

/-- `Hom^{≤0}(F[n], G[−k]) = 0` whenever `Hom^{≤0}(F, G) = 0` and `n, k ≥ 0`
(`Hom^d(F[n], G[−k]) = Hom^{d−n−k}(F, G)`; proof of Prop. `prop:twisted-path`(b)).

v3: l. 3087–3090 -/
theorem homLeZero_shift (H : ℤ → ℕ) (hH : ∀ d ≤ 0, H d = 0) {m k : ℤ} (hm : 0 ≤ m) (hk : 0 ≤ k) :
    ∀ d ≤ 0, H (d - m - k) = 0 :=
  fun d hd ↦ hH _ (by omega)

/-! ### Prop. `prop:twisted-path`(b): the shift bookkeeping -/

/-- **The combinatorial core of Prop. `prop:twisted-path`(b).** Let `a_t`, `b_t` be the phases of
`O(1)`, `O(2)` for `t ≥ t₀`, with `0 < b₀ < a₀ + 1 < 1` at `t₀` (eq. `eq:nu-phases`), `a_t ≥ a₀`
and `b_t − ϱ a_t ≥ b₀ − ϱ a₀` (from `a′ ≥ 0`, `b′ ≥ ϱ a′`), where
`ϱ ≥ (1 − b₀)/(1 − (a₀ + 1))`. Then the heart shifts `k₁ = 1 − ⌈a_t⌉`, `k₂ = 1 − ⌈b_t⌉` satisfy
`k₁ ≤ 1` and `k₂ ≤ k₁ − 1`.

The paper argues through the first time `t_*` with `b = 1`; the proof here needs no `t_*`
(and no continuity): if `a_t ≤ 0` then `⌈a_t⌉ = 0 < ⌈b_t⌉`, and if `a_t > 0` then
`b_t − a_t ≥ 1`.

v3: eq:nu-phases, l. 2970; l. 3068–3074 -/
theorem twisted_shifts {a₀ b₀ ϱ a b : ℝ} (hb₀ : 0 < b₀) (hab₀ : b₀ < a₀ + 1) (ha₀ : a₀ + 1 < 1)
    (hϱ : (1 - b₀) / (1 - (a₀ + 1)) ≤ ϱ) (ha : a₀ ≤ a) (hb : b₀ - ϱ * a₀ ≤ b - ϱ * a) :
    heartShift a ≤ 1 ∧ heartShift b ≤ heartShift a - 1 := by
  have hden : 0 < -a₀ := by linarith
  have hϱ' : 1 - b₀ ≤ ϱ * (-a₀) := by
    rw [show 1 - (a₀ + 1) = -a₀ by ring, div_le_iff₀ hden] at hϱ; linarith
  have hϱ1 : 1 ≤ ϱ := by
    by_contra h; push Not at h; nlinarith
  have hbpos : 0 < b := by nlinarith
  have hapos : -1 < a := by linarith
  have hca : 0 ≤ ⌈a⌉ := Int.ceil_nonneg_of_neg_one_lt hapos
  have hcb : 1 ≤ ⌈b⌉ := Int.one_le_ceil_iff.mpr hbpos
  simp only [heartShift]
  refine ⟨by omega, ?_⟩
  rcases le_or_gt a 0 with h0 | h0
  · have : ⌈a⌉ ≤ 0 := Int.ceil_le.mpr (by simpa using h0)
    omega
  · have hgap : 1 ≤ b - a := by nlinarith
    have := ceil_add_one_le_of_gap hgap
    omega

/-- The same from the derivative bounds of the proof: `a′ ≥ 0` and `b′ ≥ ϱ a′` on `[t₀, ∞)`.

v3: l. 3068–3074 -/
theorem twisted_shifts_of_deriv {t₀ ϱ : ℝ} {a b a' b' : ℝ → ℝ}
    (hda : ∀ t, t₀ ≤ t → HasDerivAt a (a' t) t) (hdb : ∀ t, t₀ ≤ t → HasDerivAt b (b' t) t)
    (ha' : ∀ t, t₀ ≤ t → 0 ≤ a' t) (hb' : ∀ t, t₀ ≤ t → ϱ * a' t ≤ b' t)
    (hb₀ : 0 < b t₀) (hab₀ : b t₀ < a t₀ + 1) (ha₀ : a t₀ + 1 < 1)
    (hϱ : (1 - b t₀) / (1 - (a t₀ + 1)) ≤ ϱ) :
    ∀ t, t₀ ≤ t → heartShift (a t) ≤ 1 ∧ heartShift (b t) ≤ heartShift (a t) - 1 := by
  have hcont : ∀ f f' : ℝ → ℝ, (∀ t, t₀ ≤ t → HasDerivAt f (f' t) t) →
      ContinuousOn f (Set.Ici t₀) :=
    fun f f' hf t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hmonoA : MonotoneOn a (Set.Ici t₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici t₀) (hcont a a' hda)
      (fun t ht ↦ (hda t (le_of_lt (by simpa using ht))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hda t (le_of_lt ht)).deriv]; exact ha' t (le_of_lt ht))
  have hdc : ∀ t, t₀ ≤ t → HasDerivAt (fun s ↦ b s - ϱ * a s) (b' t - ϱ * a' t) t :=
    fun t ht ↦ (hdb t ht).sub ((hda t ht).const_mul ϱ)
  have hmonoC : MonotoneOn (fun s ↦ b s - ϱ * a s) (Set.Ici t₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici t₀) (hcont _ _ hdc)
      (fun t ht ↦ (hdc t (le_of_lt (by simpa using ht))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hdc t (le_of_lt ht)).deriv]; linarith [hb' t (le_of_lt ht)])
  intro t ht
  exact twisted_shifts hb₀ hab₀ ha₀ hϱ (hmonoA (Set.mem_Ici.mpr le_rfl) ht ht)
    (hmonoC (Set.mem_Ici.mpr le_rfl) ht ht)

/-- `ϱ` as in the proof exists by eq. `eq:nu-phases`, and `ϱ > 1`.

v3: l. 3049–3050 -/
theorem twisted_rho_exists {a b R : ℝ} (_hb : 0 < b) (hab : b < a + 1) (ha : a + 1 < 1)
    (hR : 1 - b < R * (1 - (a + 1))) :
    ∃ ϱ, (1 - b) / (1 - (a + 1)) ≤ ϱ ∧ ϱ < R ∧ 1 < ϱ := by
  have hden : 0 < 1 - (a + 1) := by linarith
  refine ⟨(1 - b) / (1 - (a + 1)), le_rfl, (div_lt_iff₀ hden).mpr hR, ?_⟩
  rw [lt_div_iff₀ hden]; linarith

/-- The Homs of the strong exceptional collection `O, O(1), O(2)` on the cubic fourfold:
`Hom(O(i), O(j)) ≠ 0` for `i ≤ j`, nothing in other degrees or backwards. Only the vanishing
pattern matters, so the dimensions `h⁰(O(j − i))` are recorded as `1`.

v3: l. 3074–3075 -/
def homO3 : GHom 3 := fun i j d ↦ if d = 0 ∧ i ≤ j then 1 else 0

theorem homO3_exceptional : Exceptional homO3 := by
  refine ⟨fun i d ↦ ?_, fun i j d hij ↦ ?_⟩
  · by_cases hd : d = 0 <;> simp [homO3, hd]
  · simp [homO3, not_le.mpr hij]

theorem homO3_strong : Strong homO3 := fun i j d hd ↦ by simp [homO3, hd]

/-- **Prop. `prop:twisted-path`(b), the gluing condition for `η_t`.** With `k₀ = 2` and the shifts
of `twisted_shifts`, `O[k₀], O(1)[k₁], O(2)[k₂]` is Ext-exceptional for all `t ≥ t₀`.

v3: prop:twisted-path, l. 2927; l. 3074–3077 -/
theorem twisted_extExceptional {t₀ ϱ : ℝ} {a b a' b' : ℝ → ℝ}
    (hda : ∀ t, t₀ ≤ t → HasDerivAt a (a' t) t) (hdb : ∀ t, t₀ ≤ t → HasDerivAt b (b' t) t)
    (ha' : ∀ t, t₀ ≤ t → 0 ≤ a' t) (hb' : ∀ t, t₀ ≤ t → ϱ * a' t ≤ b' t)
    (hb₀ : 0 < b t₀) (hab₀ : b t₀ < a t₀ + 1) (ha₀ : a t₀ + 1 < 1)
    (hϱ : (1 - b t₀) / (1 - (a t₀ + 1)) ≤ ϱ) (t : ℝ) (ht : t₀ ≤ t) :
    ExtExc (shiftHom homO3 ![2, heartShift (a t), heartShift (b t)]) := by
  obtain ⟨h1, h2⟩ :=
    twisted_shifts_of_deriv hda hdb ha' hb' hb₀ hab₀ ha₀ hϱ t ht
  rw [extExceptional_shift_iff homO3_exceptional homO3_strong]
  intro i j hij _
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

/-! ### Lemma `lem:prod-path`(3): the exact glued set -/

/-- The Homs of `O, O(1,0), O(0,1), O(1,1)` on `ℙ¹ × ℙ¹` (indices `0, 1, 2, 3`): strong, the
middle pair orthogonal (Lemma `lem:ext`), every other forward Hom nonzero. Only the vanishing
pattern matters, so nonzero dimensions are recorded as `1` (the true ones are in `KunnethTables`).

v3: lem:ext, l. 1763 -/
def homP1P1 : GHom 4 := fun i j d ↦
  if d = 0 ∧ i ≤ j ∧ ¬ (i = 1 ∧ j = 2) then 1 else 0

/-- `O, O(1,0), O(0,1), O(1,1)` is exceptional.

v3: lem:ext, l. 1763 -/
theorem homP1P1_exceptional : Exceptional homP1P1 := by
  refine ⟨fun i d ↦ ?_, fun i j d hij ↦ ?_⟩
  · by_cases hd : d = 0 <;> fin_cases i <;> simp [homP1P1, hd]
  · simp [homP1P1, not_le.mpr hij]

/-- `O, O(1,0), O(0,1), O(1,1)` is strong.

v3: lem:ext, l. 1763 -/
theorem homP1P1_strong : Strong homP1P1 := fun i j d hd ↦ by simp [homP1P1, hd]

/-- A stability condition with these phases is glued from the collection: some shift is
Ext-exceptional and has all its phases in one half-open window `(ψ, ψ + 1]` (Macrì, Lemmas 3.14,
3.16; Collins–Polishchuk, Prop. 2.2; the paper's cited input).

v3: l. 1876–1880 -/
def GluedFromShifts {n : ℕ} (h : GHom n) (φ : Fin n → ℝ) : Prop :=
  ∃ a : Fin n → ℤ, ExtExc (shiftHom h a) ∧ ∃ ψ : ℝ, ∀ i, ψ < φ i + a i ∧ φ i + a i ≤ ψ + 1

/-- The phases `φ(O) = 0`, `φ(O(1,0)) = g₁`, `φ(O(0,1)) = g₂`, `φ(O(1,1)) = g₁ + g₂`.

v3: l. 1819–1822 -/
def prodPhases (g₁ g₂ : ℝ) : Fin 4 → ℝ := ![0, g₁, g₂, g₁ + g₂]

/-- The case condition of Lemma `lem:prod-path`(3).

v3: lem:prod-path, l. 1824; l. 1836–1843 -/
def ProdCase (g₁ g₂ : ℝ) : Prop :=
  0 < g₁ ∧ 0 < g₂ ∧
    (g₁ < 1 → g₂ < 1 → 1 < g₁ + g₂) ∧
    (1 ≤ g₁ → g₂ < 1 → Int.fract g₁ < g₂ ∨ 1 - g₂ < Int.fract g₁) ∧
    (1 ≤ g₂ → g₁ < 1 → Int.fract g₂ < g₁ ∨ 1 - g₁ < Int.fract g₂)

/-- Four reals with pairwise distances `< 1` lie in one window `(ψ, ψ + 1]`. -/
theorem exists_window4 (p : Fin 4 → ℝ) (hp : ∀ i j, p i - p j < 1) :
    ∃ ψ : ℝ, ∀ i, ψ < p i ∧ p i ≤ ψ + 1 := by
  refine ⟨max (max (p 0) (p 1)) (max (p 2) (p 3)) - 1, fun i ↦ ⟨?_, ?_⟩⟩
  · have := hp 0 i; have := hp 1 i; have := hp 2 i; have := hp 3 i
    simp only [sub_lt_iff_lt_add, max_lt_iff]; constructor <;> constructor <;> linarith
  · fin_cases i <;> simp

/-- The mixed case: for `g_a ≥ 1 > g_b > 0`, an integer `d ≥ 1` with
`|g_a − d| < 1`, `|g_a + g_b − 1 − d| < 1`, `|(g_a − d) − (g_b − 1)| < 1` exists iff
`{g_a} < g_b` or `{g_a} > 1 − g_b`.

v3: l. 6590–6592 -/
theorem mixed_iff {ga gb : ℝ} (hga : 1 ≤ ga) (hgb0 : 0 < gb) (hgb : gb < 1) :
    (∃ d : ℤ, 1 ≤ d ∧ |ga - d| < 1 ∧ |ga + gb - 1 - d| < 1 ∧ |ga - d - (gb - 1)| < 1) ↔
      Int.fract ga < gb ∨ 1 - gb < Int.fract ga := by
  have hf0 := Int.fract_nonneg ga
  have hf1 := Int.fract_lt_one ga
  have hfl : (⌊ga⌋ : ℝ) + Int.fract ga = ga := Int.floor_add_fract ga
  have hfl1 : 1 ≤ ⌊ga⌋ := Int.le_floor.mpr (by simpa using hga)
  constructor
  · rintro ⟨d, -, h1, h2, h3⟩
    rw [abs_lt] at h1 h2 h3
    rcases le_or_gt (d : ℝ) ga with hd | hd
    · have : d = ⌊ga⌋ := by
        rw [eq_comm, Int.floor_eq_iff]; constructor <;> linarith
      subst this
      left; linarith
    · have : d - 1 = ⌊ga⌋ := by
        rw [eq_comm, Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hd' : (d : ℝ) = ⌊ga⌋ + 1 := by rw [← this]; push_cast; ring
      right; linarith
  · rintro (h | h)
    · refine ⟨⌊ga⌋, hfl1, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith
    · have hfpos : 0 < Int.fract ga := by linarith
      refine ⟨⌊ga⌋ + 1, by omega, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> push_cast <;>
        constructor <;> linarith

/-- The shift conditions, unpacked: `d₁ = a₀ − a₁`, `d₂ = a₀ − a₂`, `d₃ = a₀ − a₃` with
`d₁, d₂ ≥ 1`, `d₃ − d₁ ≥ 1`, `d₃ − d₂ ≥ 1` (`O(1,0) → O(1,1)`, `O(0,1) → O(1,1)`; the middle pair
is orthogonal), and the shifted phases `0, g₁ − d₁, g₂ − d₂, g₁ + g₂ − d₃` in one window.

v3: l. 6580–6583 -/
theorem prodGlued_iff_shifts (g₁ g₂ : ℝ) :
    GluedFromShifts homP1P1 (prodPhases g₁ g₂) ↔
      ∃ d₁ d₂ d₃ : ℤ, 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ 1 ≤ d₃ - d₁ ∧ 1 ≤ d₃ - d₂ ∧
        ∀ i j, (![0, g₁ - d₁, g₂ - d₂, g₁ + g₂ - d₃] : Fin 4 → ℝ) i -
          (![0, g₁ - d₁, g₂ - d₂, g₁ + g₂ - d₃] : Fin 4 → ℝ) j < 1 := by
  unfold GluedFromShifts
  simp only [extExceptional_shift_iff homP1P1_exceptional homP1P1_strong]
  constructor
  · rintro ⟨a, ha, ψ, hψ⟩
    have h01 := ha 0 1 (by decide) (by decide)
    have h02 := ha 0 2 (by decide) (by decide)
    have h13 := ha 1 3 (by decide) (by decide)
    have h23 := ha 2 3 (by decide) (by decide)
    refine ⟨a 0 - a 1, a 0 - a 2, a 0 - a 3, by omega, by omega, by omega, by omega, ?_⟩
    intro i j
    have hi := hψ i; have hj := hψ j
    have key : ∀ k, (![0, g₁ - ((a 0 - a 1 : ℤ) : ℝ), g₂ - ((a 0 - a 2 : ℤ) : ℝ),
        g₁ + g₂ - ((a 0 - a 3 : ℤ) : ℝ)] : Fin 4 → ℝ) k = prodPhases g₁ g₂ k + a k - a 0 := by
      intro k; fin_cases k <;> simp [prodPhases] <;> ring
    rw [key i, key j]
    linarith [hi.1, hi.2, hj.1, hj.2]
  · rintro ⟨d₁, d₂, d₃, h1, h2, h3, h4, hp⟩
    refine ⟨![0, -d₁, -d₂, -d₃], ?_, ?_⟩
    · intro i j hij h0
      fin_cases i <;> fin_cases j <;> simp_all [homP1P1] <;> omega
    · obtain ⟨ψ, hψ⟩ := exists_window4 _ hp
      refine ⟨ψ, fun i ↦ ?_⟩
      obtain ⟨hl, hr⟩ := hψ i
      refine ⟨?_, ?_⟩ <;> fin_cases i <;> simp [prodPhases] at hl hr ⊢ <;> linarith

/-- **Lemma `lem:prod-path`(3), the exact glued set.** A stability condition with central charge
`Z_t` and the phases `0, g₁, g₂, g₁ + g₂` of `O, O(1,0), O(0,1), O(1,1)` is glued from the
collection iff `g₁, g₂ > 0` and: `g₁ + g₂ > 1` when `g₁, g₂ < 1`; nothing more when
`g₁, g₂ ≥ 1`; `{g_a} < g_b` or `{g_a} > 1 − g_b` when `g_a ≥ 1 > g_b`.

v3: lem:prod-path, l. 1824; l. 6577–6595 -/
theorem prodGlued_iff (g₁ g₂ : ℝ) :
    GluedFromShifts homP1P1 (prodPhases g₁ g₂) ↔ ProdCase g₁ g₂ := by
  rw [prodGlued_iff_shifts]
  constructor
  · rintro ⟨d₁, d₂, d₃, h1, h2, h3, h4, hp⟩
    have p := fun i j ↦ hp i j
    have p01 := p 0 1; have p10 := p 1 0; have p02 := p 0 2; have p20 := p 2 0
    have p03 := p 0 3; have p30 := p 3 0; have p12 := p 1 2; have p21 := p 2 1
    have p13 := p 1 3; have p31 := p 3 1; have p23 := p 2 3; have p32 := p 3 2
    simp at p01 p10 p02 p20 p03 p30 p12 p21 p13 p31 p23 p32
    have r1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast h1
    have r2 : (1 : ℝ) ≤ d₂ := by exact_mod_cast h2
    have r3 : (1 : ℝ) ≤ d₃ - d₁ := by exact_mod_cast h3
    have r4 : (1 : ℝ) ≤ d₃ - d₂ := by exact_mod_cast h4
    refine ⟨by linarith, by linarith, fun hg1 hg2 ↦ ?_, fun hg1 hg2 ↦ ?_, fun hg2 hg1 ↦ ?_⟩
    · -- both `< 1`: `d₁ = d₂ = 1`, `d₃ = 2`
      have e1 : d₁ < 2 := by exact_mod_cast (show (d₁ : ℝ) < 2 by linarith)
      have e2 : d₃ - d₂ < 2 := by
        exact_mod_cast (show ((d₃ - d₂ : ℤ) : ℝ) < 2 by push_cast; linarith)
      have e3 : d₂ < 2 := by exact_mod_cast (show (d₂ : ℝ) < 2 by linarith)
      have : d₃ = 2 := by omega
      have : (d₃ : ℝ) = 2 := by exact_mod_cast this
      linarith
    · -- `g₁ ≥ 1 > g₂`: `d₂ = 1`, `d₃ = d₁ + 1`
      have e3 : d₂ < 2 := by exact_mod_cast (show (d₂ : ℝ) < 2 by linarith)
      have e4 : d₃ - d₁ < 2 := by
        exact_mod_cast (show ((d₃ - d₁ : ℤ) : ℝ) < 2 by push_cast; linarith)
      have hd2 : (d₂ : ℝ) = 1 := by exact_mod_cast (show d₂ = 1 by omega)
      have hd3 : (d₃ : ℝ) = d₁ + 1 := by exact_mod_cast (show d₃ = d₁ + 1 by omega)
      refine (mixed_iff hg1 (by linarith) hg2).mp ⟨d₁, h1, ?_, ?_, ?_⟩ <;>
        rw [abs_lt] <;> constructor <;> linarith
    · -- `g₂ ≥ 1 > g₁`: symmetric
      have e3 : d₁ < 2 := by exact_mod_cast (show (d₁ : ℝ) < 2 by linarith)
      have e4 : d₃ - d₂ < 2 := by
        exact_mod_cast (show ((d₃ - d₂ : ℤ) : ℝ) < 2 by push_cast; linarith)
      have hd1 : (d₁ : ℝ) = 1 := by exact_mod_cast (show d₁ = 1 by omega)
      have hd3 : (d₃ : ℝ) = d₂ + 1 := by exact_mod_cast (show d₃ = d₂ + 1 by omega)
      refine (mixed_iff hg2 (by linarith) hg1).mp ⟨d₂, h2, ?_, ?_, ?_⟩ <;>
        rw [abs_lt] <;> constructor <;> linarith
  · rintro ⟨hg1, hg2, hlow, hmix1, hmix2⟩
    rcases lt_or_ge g₁ 1 with hg1' | hg1' <;> rcases lt_or_ge g₂ 1 with hg2' | hg2'
    · have hs := hlow hg1' hg2'
      refine ⟨1, 1, 2, le_rfl, le_rfl, by norm_num, by norm_num, ?_⟩
      intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
    · -- `g₂ ≥ 1 > g₁`
      obtain ⟨d, hd1, ha, hb, hc⟩ := (mixed_iff hg2' hg1 hg1').mpr (hmix2 hg2' hg1')
      rw [abs_lt] at ha hb hc
      refine ⟨1, d, d + 1, le_rfl, hd1, by omega, by omega, ?_⟩
      intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
    · -- `g₁ ≥ 1 > g₂`
      obtain ⟨d, hd1, ha, hb, hc⟩ := (mixed_iff hg1' hg2 hg2').mpr (hmix1 hg1' hg2')
      rw [abs_lt] at ha hb hc
      refine ⟨d, 1, d + 1, hd1, le_rfl, by omega, by omega, ?_⟩
      intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
    · -- both `≥ 1`: `d = ⌈g⌉`
      have c1 := Int.ceil_lt_add_one g₁; have c1' := Int.le_ceil g₁
      have c2 := Int.ceil_lt_add_one g₂; have c2' := Int.le_ceil g₂
      have c3 := Int.ceil_lt_add_one (g₁ + g₂); have c3' := Int.le_ceil (g₁ + g₂)
      refine ⟨⌈g₁⌉, ⌈g₂⌉, ⌈g₁ + g₂⌉, Int.one_le_ceil_iff.mpr hg1, Int.one_le_ceil_iff.mpr hg2,
        ?_, ?_, ?_⟩
      · have := ceil_add_one_le_of_gap (x := g₁) (y := g₁ + g₂) (by linarith); omega
      · have := ceil_add_one_le_of_gap (x := g₂) (y := g₁ + g₂) (by linarith); omega
      · intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **On the diagonal `q₁ = q₂`** (`g₁ = g₂ = g`) the glued set is `g > 1/2`.

v3: l. 1842–1843; l. 6594–6595 -/
theorem prodGlued_diag_iff (g : ℝ) : GluedFromShifts homP1P1 (prodPhases g g) ↔ 1 / 2 < g := by
  rw [prodGlued_iff]
  constructor
  · rintro ⟨hg, -, hlow, -, -⟩
    rcases lt_or_ge g 1 with h | h
    · linarith [hlow h h]
    · linarith
  · intro hg
    refine ⟨by linarith, by linarith, fun _ _ ↦ by linarith, fun h1 h2 ↦ absurd h1 (not_le.mpr h2),
      fun h1 h2 ↦ absurd h1 (not_le.mpr h2)⟩

end K3Atoms.ExtExceptional
