module

public import Mathlib
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.Topology
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.Action

/-!
# Quasi-convergent paths of stability conditions (HLJR §2), on Tau Ceti

The phase- and mass-level notions of Halpern-Leistner–Jiang–Robotis, *Quasi-convergence of
stability conditions* (Selecta Math. 32 (2026), arXiv:2401.00600; [HLJR] below) that the proof of
Lemma `lem:qc-perturb` of arXiv:2608.12191 uses (v3: lem:qc-perturb, l. 3144; l. 3163–3178),
for paths `t ↦ σ t` of Tau Ceti stability conditions `TauCeti.StabilityCondition v`, and the
**transfer lemma**: two paths whose extreme phases agree up to `o(1)`, and whose log masses agree
up to `o(1)` on limit semistable objects, have the same limit semistable objects, limit HN
filtrations, relations `≺ᵢ, ⪯ᵢ, ∼ᵢ, ≺, ⪯, ∼`, factors `C^E` and induced decomposition, and one is
quasi-convergent iff the other is.

## Main definitions

* `Profile C`: the asymptotic data of a path; `ofPath`, `withPhase`: the profile of a Tau Ceti
  path;
* `Tower`, `Profile.LimitSemistable`, `Profile.IsLimitHN`, `Profile.QuasiConvergent`,
  `Profile.component`, `Profile.InducesSOD`: the notions of [HLJR, §2];
* `Profile.Close`: two profiles agreeing up to `o(1)`.

## Main results

* `norm_squash_sub_le`: `squash` is `2`-Lipschitz (why Def. 2.8(ii) only sees `ℓ` up to `o(1)`);
* `Profile.Close` and the transfer lemma: `limitSemistable_iff_of_phi`,
  `Close.limitSemistable_iff`, `Close.isLimitHN_iff`, `Close.precI_iff`, `Close.simI_iff`,
  `Close.prec_iff`, `Close.sim_iff`, `Close.quasiConvergent_iff`, `Close.component_eq`,
  `Close.inducesSOD_iff`; `Close.refl`, `Close.trans`;
* on Tau Ceti paths: `close_withPhase` (above); `tendsto_phiPlus_sub_of_edist`,
  `tendsto_phiMinus_sub_of_edist`: slicing distance `→ 0` gives `φ^±` differences `→ 0`;
  `tendsto_logMass_sub_log_norm_Z`, `eventually_Z_ne_zero`: **[HLJR, Lemma 2.5], real part**: on a
  limit semistable object, `log m_t(E) - log |Z_t(E)| → 0` (from Tau Ceti's
  `cos_mul_mass_le_re_exp_mul_Z`); `close_ofPath_of_tendsto`: slicing distance `→ 0` and
  `log |Z|` differences `→ 0` on limit semistable objects make two paths `Close`.

## Implementation notes

Everything here is stated for a `Profile C`: four real functions of `(t, E)`, the extreme phases
`φ⁺_t(E)`, `φ⁻_t(E)`, a phase `φ_t(E)` and a log mass `log m_t(E)`. A Tau Ceti path `σ` gives the
profile `ofPath σ` with Tau Ceti's `Slicing.phiPlus`, `Slicing.phiMinus` and
`PreStabilityCondition.mass`. Over it, as in [HLJR] (definitions numbered as there):

* `Profile.LimitSemistable` (Def. 2.6): `E ≠ 0` and `φ⁺_t(E) - φ⁻_t(E) → 0`;
* `Tower E`: a filtration `0 = E₀ → E₁ → ⋯ → Eₙ ≅ E` by distinguished triangles with cones
  `G₀, …, Gₙ₋₁` (Tau Ceti's `HNFiltration` without phases); `Profile.IsLimitHN` (Def. 2.8(i)):
  the cones are limit semistable and `liminf (φ_t(Gᵢ) - φ_t(Gᵢ₊₁)) > 0`, written
  `∃ c > 0, eventually φ_t(Gᵢ₊₁) + c ≤ φ_t(Gᵢ)` (`Profile.Separated`);
* `Profile.ell` `ℓ_t(E) = log m_t(E) + iπ φ_t(E)` (Def. 2.4), `squash z = z / (1 + |z|)`, and
  `Profile.QuasiConvergent` (Def. 2.8): limit HN filtrations exist and
  `ℓ_t(E/F) / (1 + |ℓ_t(E/F)|)` converges for limit semistable `E, F`;
* `Profile.PrecI`, `LeI`, `SimI`, `Prec`, `Le`, `Sim`: the relations of Def. 2.17;
* `Profile.component` `C^E` (Def. 2.19(2)): objects with a limit HN filtration all of whose
  cones are `∼ᵢ E`; `Profile.InducesSOD 𝒜` (the decomposition of Prop. 2.21): representatives
  `E₁ ≺ᵢ ⋯ ≺ᵢ Eₘ` of `P/∼ᵢ` with `C^{Eⱼ} = 𝒜ⱼ`.

**The phase.** [HLJR] use the *average phase* `φ_t(E)` (Def. 2.4), a mass-weighted mean of the
phases of the HN factors, which Tau Ceti does not define. `ofPath` takes `φ⁺` instead.
`close_withPhase` shows this changes nothing: any phase function `ψ` with `φ⁻ ≤ ψ ≤ φ⁺` (the
average phase is one) gives a profile `Close` to `ofPath σ`, so by the transfer lemma every notion
above is the same for it. Likewise `ℓ` with `φ⁺` in place of the average phase.

Continuity of the paths plays no role in these asymptotic notions; [HLJR] work with continuous
paths, and `K3Atoms.QcPerturb` keeps the continuity hypotheses of the lemma as fields.

## References

* arXiv:2608.12191 (v3), Lemma `lem:qc-perturb`;
* [HLJR] D. Halpern-Leistner, J. Jiang, A. Robotis, *Quasi-convergence of stability conditions*,
  Selecta Math. 32 (2026), arXiv:2401.00600.
-/

@[expose] public section

namespace K3Atoms.QuasiConvergence

open CategoryTheory Limits Pretriangulated Filter Topology TauCeti
open scoped ENNReal

universe w

section Tower

variable (C : Type*) [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A filtration `0 = E₀ → E₁ → ⋯ → Eₙ ≅ E` by distinguished triangles
`Eᵢ → Eᵢ₊₁ → Gᵢ → Eᵢ⟦1⟧` with cones (`factor`) `G₀, …, Gₙ₋₁`: the underlying data of a limit HN
filtration [HLJR, Def. 2.8(i)], independent of any path. It is Tau Ceti's `HNFiltration` without
phases.

v3: beyond (cf. lem:qc-perturb, l. 3144) -/
structure Tower (E : C) where
  /-- The number of cones. -/
  n : ℕ
  /-- The steps `E₀, …, Eₙ`. -/
  obj : Fin (n + 1) → C
  isZero_obj_zero : IsZero (obj 0)
  /-- The last step is isomorphic to `E`. -/
  isoTop : obj (Fin.last n) ≅ E
  /-- The maps `Eᵢ → Eᵢ₊₁`. -/
  mor : ∀ i : Fin n, obj i.castSucc ⟶ obj i.succ
  /-- The cones `Gᵢ`. -/
  factor : Fin n → C
  exists_distTriang : ∀ i : Fin n, ∃ (g : obj i.succ ⟶ factor i)
    (h : factor i ⟶ (obj i.castSucc)⟦(1 : ℤ)⟧), Triangle.mk (mor i) g h ∈ distTriang C

end Tower

/-- The asymptotic data of a path that the notions of [HLJR, §2] read: extreme phases `φ⁺_t(E)`,
`φ⁻_t(E)`, a phase `φ_t(E)` and a log mass `log m_t(E)`.

v3: beyond (cf. lem:qc-perturb, l. 3144) -/
structure Profile (C : Type*) where
  /-- `φ⁺_t(E)`. -/
  phiPlus : ℝ → C → ℝ
  /-- `φ⁻_t(E)`. -/
  phiMinus : ℝ → C → ℝ
  /-- The phase `φ_t(E)` ([HLJR]: the average phase). -/
  phase : ℝ → C → ℝ
  /-- `log m_t(E)`. -/
  logMass : ℝ → C → ℝ

/-- `z ↦ z / (1 + |z|)`, the compactification of `ℂ` used in [HLJR, Def. 2.8(ii)]. -/
noncomputable def squash (z : ℂ) : ℂ := (1 + ‖z‖)⁻¹ • z

/-- `squash` is `2`-Lipschitz, so Def. 2.8(ii) is insensitive to `o(1)` changes of `ℓ`.

v3: beyond (cf. lem:qc-perturb, l. 3144) -/
theorem norm_squash_sub_le (z w : ℂ) : ‖squash z - squash w‖ ≤ 2 * ‖z - w‖ := by
  have ha : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  have hb : 1 ≤ 1 + ‖w‖ := le_add_of_nonneg_right (norm_nonneg w)
  have ha0 : 0 < 1 + ‖z‖ := by linarith
  have hb0 : 0 < 1 + ‖w‖ := by linarith
  have h1 : ‖(1 + ‖z‖)⁻¹ • (z - w)‖ ≤ ‖z - w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha0.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ha)
  have h2 : ‖((1 + ‖z‖)⁻¹ - (1 + ‖w‖)⁻¹) • w‖ ≤ ‖z - w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have he : (1 + ‖z‖)⁻¹ - (1 + ‖w‖)⁻¹ = (‖w‖ - ‖z‖) / ((1 + ‖z‖) * (1 + ‖w‖)) := by
      field_simp; ring
    have hn : |‖w‖ - ‖z‖| ≤ ‖z - w‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le z w
    rw [he, abs_div, abs_of_pos (mul_pos ha0 hb0)]
    calc |‖w‖ - ‖z‖| / ((1 + ‖z‖) * (1 + ‖w‖)) * ‖w‖
        ≤ ‖z - w‖ / ((1 + ‖z‖) * (1 + ‖w‖)) * (1 + ‖w‖) := by
          gcongr; linarith
      _ = ‖z - w‖ / (1 + ‖z‖) := by field_simp
      _ ≤ ‖z - w‖ := div_le_self (norm_nonneg _) ha
  calc ‖squash z - squash w‖
      = ‖(1 + ‖z‖)⁻¹ • (z - w) + ((1 + ‖z‖)⁻¹ - (1 + ‖w‖)⁻¹) • w‖ := by
        congr 1; simp only [squash, smul_sub, sub_smul]; abel
    _ ≤ ‖(1 + ‖z‖)⁻¹ • (z - w)‖ + ‖((1 + ‖z‖)⁻¹ - (1 + ‖w‖)⁻¹) • w‖ := norm_add_le _ _
    _ ≤ ‖z - w‖ + ‖z - w‖ := add_le_add h1 h2
    _ = 2 * ‖z - w‖ := by ring

section Notions

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Profile

variable (P : Profile C)

/-- **Limit semistable objects** [HLJR, Def. 2.6]: `E ≠ 0` and `φ⁺_t(E) - φ⁻_t(E) → 0`.

v3: lem:qc-perturb, l. 3144; l. 3166–3167 -/
def LimitSemistable (E : C) : Prop :=
  ¬ IsZero E ∧ Tendsto (fun t ↦ P.phiPlus t E - P.phiMinus t E) atTop (𝓝 0)

/-- `liminf_{t→∞} (φ_t(A) - φ_t(B)) > 0`, written with an explicit margin.

v3: beyond (cf. lem:qc-perturb, l. 3144) -/
def Separated (A B : C) : Prop :=
  ∃ c > 0, ∀ᶠ t in atTop, P.phase t B + c ≤ P.phase t A

/-- **Limit HN filtrations** [HLJR, Def. 2.8(i)]: the cones are limit semistable and consecutive
cones are separated, `liminf (φ_t(Gᵢ) - φ_t(Gᵢ₊₁)) > 0`.

v3: lem:qc-perturb, l. 3144; l. 3167–3168 -/
def IsLimitHN {E : C} (F : Tower C E) : Prop :=
  (∀ i, P.LimitSemistable (F.factor i)) ∧
    ∀ (i : Fin F.n) (h : i.val + 1 < F.n), P.Separated (F.factor i) (F.factor ⟨i.val + 1, h⟩)

/-- `ℓ_t(E) = log m_t(E) + iπ φ_t(E)` [HLJR, Def. 2.4]. -/
noncomputable def ell (t : ℝ) (E : C) : ℂ := ⟨P.logMass t E, Real.pi * P.phase t E⟩

/-- [HLJR, Def. 2.8(ii)]: for limit semistable `E, F`, `ℓ_t(E/F) / (1 + |ℓ_t(E/F)|)` converges.

v3: lem:qc-perturb, l. 3144; l. 3175–3176 -/
def MassCondition : Prop :=
  ∀ E F, P.LimitSemistable E → P.LimitSemistable F →
    ∃ z : ℂ, Tendsto (fun t ↦ squash (P.ell t E - P.ell t F)) atTop (𝓝 z)

/-- **Quasi-convergence** [HLJR, Def. 2.8]: every object has a limit HN filtration, and the
condition (ii) on `ℓ` holds.

v3: lem:qc-perturb, l. 3144; l. 1064–1071 -/
def QuasiConvergent : Prop :=
  (∀ E : C, ∃ F : Tower C E, P.IsLimitHN F) ∧ P.MassCondition

/-- `F ≺ᵢ E` [HLJR, Def. 2.17(1)]: `φ_t(E) - φ_t(F) → ∞`.

v3: lem:qc-perturb, l. 3144; l. 3168–3169 -/
def PrecI (F E : C) : Prop := Tendsto (fun t ↦ P.phase t E - P.phase t F) atTop atTop

/-- `E ⪯ᵢ F` [HLJR, Def. 2.17(1)]: not `F ≺ᵢ E`. -/
def LeI (E F : C) : Prop := ¬ P.PrecI F E

/-- `E ∼ᵢ F` [HLJR, Def. 2.17(2)]. -/
def SimI (E F : C) : Prop := P.LeI E F ∧ P.LeI F E

/-- `F ≺ E` [HLJR, Def. 2.17(3)]: `F ≺ᵢ E`, or `E ∼ᵢ F` and `log (m_t(E) / m_t(F)) → ∞`.

v3: lem:qc-perturb, l. 3144; l. 3176–3177 -/
def Prec (F E : C) : Prop :=
  P.PrecI F E ∨ (P.SimI E F ∧ Tendsto (fun t ↦ P.logMass t E - P.logMass t F) atTop atTop)

/-- `E ⪯ F` [HLJR, Def. 2.17(4)]: not `F ≺ E`. -/
def Le (E F : C) : Prop := ¬ P.Prec F E

/-- `E ∼ F` [HLJR, Def. 2.17(5)]. -/
def Sim (E F : C) : Prop := P.Le E F ∧ P.Le F E

/-- The factor `C^E = P(∼ᵢ E)` [HLJR, Def. 2.19(1)–(2)]: the objects with a limit HN filtration
all of whose cones are `∼ᵢ E` (the zero objects included, by the filtration with no cones).

v3: lem:qc-perturb, l. 3144; l. 3177–3180 -/
def component (E : C) : ObjectProperty C :=
  fun X ↦ ∃ F : Tower C X, P.IsLimitHN F ∧ ∀ i, P.SimI (F.factor i) E

/-- **The decomposition induced by the path** [HLJR, Prop. 2.21], as data: representatives
`E₀ ≺ᵢ E₁ ≺ᵢ ⋯ ≺ᵢ Eₘ₋₁` of `P/∼ᵢ` (limit semistable, every limit semistable object `∼ᵢ` one of
them) with `C^{Eⱼ} = 𝒜ⱼ`. By [HLJR, Lemma 2.20], `Hom(C^{Eⱼ}, C^{Eᵢ}[k]) = 0` for `i < j`, the
Hom-vanishing of `⟨𝒜₀, …, 𝒜ₘ₋₁⟩`; that `C = ⟨C^E⟩` is a semiorthogonal decomposition is
Prop. 2.21 itself, which `lem:qc-perturb` does not reprove and this model does not need.

v3: lem:qc-perturb, l. 3144; l. 3152–3154 -/
def InducesSOD {m : ℕ} (𝒜 : Fin m → ObjectProperty C) : Prop :=
  ∃ E : Fin m → C, (∀ i, P.LimitSemistable (E i)) ∧ (∀ i j, i < j → P.PrecI (E i) (E j)) ∧
    (∀ A, P.LimitSemistable A → ∃ i, P.SimI A (E i)) ∧ ∀ i, P.component (E i) = 𝒜 i

/-- Two profiles are **close**: their extreme phases agree up to `o(1)` at every object, and
their phases and log masses agree up to `o(1)` at the limit semistable objects of the first.

v3: lem:qc-perturb, l. 3144; l. 3165–3166 -/
structure Close (P Q : Profile C) : Prop where
  phiPlus : ∀ X, Tendsto (fun t ↦ P.phiPlus t X - Q.phiPlus t X) atTop (𝓝 0)
  phiMinus : ∀ X, Tendsto (fun t ↦ P.phiMinus t X - Q.phiMinus t X) atTop (𝓝 0)
  phase : ∀ X, P.LimitSemistable X → Tendsto (fun t ↦ P.phase t X - Q.phase t X) atTop (𝓝 0)
  logMass : ∀ X, P.LimitSemistable X →
    Tendsto (fun t ↦ P.logMass t X - Q.logMass t X) atTop (𝓝 0)

end Profile

/-! ### The transfer lemma -/

section Transfer

-- The transfer lemmas need only the profiles; the pretriangulated structure enters via `Tower`.
set_option linter.unusedSectionVars false

open Profile

variable {P Q : Profile C}

private lemma tendsto_neg_sub {f g : ℝ → ℝ} (h : Tendsto (fun t ↦ f t - g t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ g t - f t) atTop (𝓝 0) := by
  simpa using h.neg

private lemma tendsto_of_sub {f g : ℝ → ℝ} {L : ℝ} (hd : Tendsto (fun t ↦ f t - g t) atTop (𝓝 0))
    (hf : Tendsto f atTop (𝓝 L)) : Tendsto g atTop (𝓝 L) := by
  simpa using hf.sub hd

private lemma tendsto_atTop_of_sub {f g : ℝ → ℝ} (hd : Tendsto (fun t ↦ f t - g t) atTop (𝓝 0))
    (hf : Tendsto f atTop atTop) : Tendsto g atTop atTop := by
  simpa using hf.atTop_add hd.neg

/-- Limit semistability [HLJR, Def. 2.6] sees the extreme phases only up to `o(1)`.

v3: lem:qc-perturb, l. 3144; l. 3166–3167 -/
theorem limitSemistable_iff_of_phi
    (hp : ∀ X, Tendsto (fun t ↦ P.phiPlus t X - Q.phiPlus t X) atTop (𝓝 0))
    (hm : ∀ X, Tendsto (fun t ↦ P.phiMinus t X - Q.phiMinus t X) atTop (𝓝 0)) {X : C} :
    P.LimitSemistable X ↔ Q.LimitSemistable X := by
  have hd : Tendsto (fun t ↦ (P.phiPlus t X - P.phiMinus t X) - (Q.phiPlus t X - Q.phiMinus t X))
      atTop (𝓝 0) := by
    have := (hp X).sub (hm X)
    rw [sub_zero] at this
    exact this.congr fun t ↦ by ring
  exact ⟨fun hP ↦ ⟨hP.1, tendsto_of_sub hd hP.2⟩, fun hQ ↦ ⟨hQ.1, tendsto_of_sub
    (tendsto_neg_sub hd) hQ.2⟩⟩

namespace Profile.Close

/-- Closeness preserves limit semistability.

v3: lem:qc-perturb, l. 3144; l. 3166–3167 -/
theorem limitSemistable_iff (h : Close P Q) {X : C} :
    P.LimitSemistable X ↔ Q.LimitSemistable X :=
  limitSemistable_iff_of_phi h.phiPlus h.phiMinus

/-- Closeness is symmetric.

v3: beyond (cf. lem:qc-perturb, l. 3144) -/
theorem symm (h : Close P Q) : Close Q P where
  phiPlus X := tendsto_neg_sub (h.phiPlus X)
  phiMinus X := tendsto_neg_sub (h.phiMinus X)
  phase X hX := tendsto_neg_sub (h.phase X (h.limitSemistable_iff.2 hX))
  logMass X hX := tendsto_neg_sub (h.logMass X (h.limitSemistable_iff.2 hX))

lemma separated_of (h : Close P Q) {A B : C} (hA : P.LimitSemistable A)
    (hB : P.LimitSemistable B) (hs : P.Separated A B) : Q.Separated A B := by
  obtain ⟨c, hc, hev⟩ := hs
  have hc4 : 0 < c / 4 := by positivity
  have hA1 := (h.phase A hA).eventually (gt_mem_nhds hc4)
  have hB1 := (h.phase B hB).eventually (lt_mem_nhds (neg_lt_zero.2 hc4))
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hev, hA1, hB1] with t ht hAt hBt
  linarith

/-- Closeness preserves limit HN filtrations [HLJR, Def. 2.8(i)].

v3: lem:qc-perturb, l. 3144; l. 3167–3168 -/
theorem isLimitHN_iff (h : Close P Q) {E : C} (F : Tower C E) :
    P.IsLimitHN F ↔ Q.IsLimitHN F := by
  have key : ∀ {P Q : Profile C}, Close P Q → P.IsLimitHN F → Q.IsLimitHN F :=
    fun h hF ↦ ⟨fun i ↦ h.limitSemistable_iff.1 (hF.1 i),
      fun i hi ↦ h.separated_of (hF.1 i) (hF.1 _) (hF.2 i hi)⟩
  exact ⟨key h, key h.symm⟩

lemma precI_of (h : Close P Q) {E F : C} (hE : P.LimitSemistable E) (hF : P.LimitSemistable F)
    (hp : P.PrecI F E) : Q.PrecI F E := by
  refine tendsto_atTop_of_sub ?_ hp
  have := (h.phase E hE).sub (h.phase F hF)
  rw [sub_zero] at this
  exact this.congr fun t ↦ by ring

/-- Closeness preserves `≺ᵢ` [HLJR, Def. 2.17(1)].

v3: lem:qc-perturb, l. 3144; l. 3168–3169 -/
theorem precI_iff (h : Close P Q) {E F : C} (hE : P.LimitSemistable E)
    (hF : P.LimitSemistable F) : P.PrecI F E ↔ Q.PrecI F E :=
  ⟨h.precI_of hE hF, h.symm.precI_of (h.limitSemistable_iff.1 hE) (h.limitSemistable_iff.1 hF)⟩

/-- Closeness preserves `∼ᵢ` [HLJR, Def. 2.17(2)]. -/
theorem simI_iff (h : Close P Q) {E F : C} (hE : P.LimitSemistable E)
    (hF : P.LimitSemistable F) : P.SimI E F ↔ Q.SimI E F := by
  simp only [SimI, LeI, h.precI_iff hE hF, h.precI_iff hF hE]

/-- Closeness preserves `≺` [HLJR, Def. 2.17(3)].

v3: lem:qc-perturb, l. 3144; l. 3176–3177 -/
theorem prec_iff (h : Close P Q) {E F : C} (hE : P.LimitSemistable E)
    (hF : P.LimitSemistable F) : P.Prec F E ↔ Q.Prec F E := by
  have hm : ∀ {P Q : Profile C}, Close P Q → P.LimitSemistable E → P.LimitSemistable F →
      Tendsto (fun t ↦ P.logMass t E - P.logMass t F) atTop atTop →
      Tendsto (fun t ↦ Q.logMass t E - Q.logMass t F) atTop atTop := by
    intro P Q h hE hF hp
    refine tendsto_atTop_of_sub ?_ hp
    have := (h.logMass E hE).sub (h.logMass F hF)
    rw [sub_zero] at this
    exact this.congr fun t ↦ by ring
  simp only [Prec, h.precI_iff hE hF, h.simI_iff hE hF]
  exact or_congr Iff.rfl (and_congr Iff.rfl ⟨hm h hE hF,
    hm h.symm (h.limitSemistable_iff.1 hE) (h.limitSemistable_iff.1 hF)⟩)

/-- Closeness preserves `∼` [HLJR, Def. 2.17(5)]. -/
theorem sim_iff (h : Close P Q) {E F : C} (hE : P.LimitSemistable E)
    (hF : P.LimitSemistable F) : P.Sim E F ↔ Q.Sim E F := by
  simp only [Sim, Le, h.prec_iff hE hF, h.prec_iff hF hE]

lemma tendsto_norm_ell_sub (h : Close P Q) {E : C} (hE : P.LimitSemistable E) :
    Tendsto (fun t ↦ ‖P.ell t E - Q.ell t E‖) atTop (𝓝 0) := by
  have hg : Tendsto (fun t ↦ |P.logMass t E - Q.logMass t E| +
      Real.pi * |P.phase t E - Q.phase t E|) atTop (𝓝 0) := by
    simpa using (h.logMass E hE).abs.add ((h.phase E hE).abs.const_mul Real.pi)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hg
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  simp [ell, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos]

lemma massCondition_of (h : Close P Q) (hP : P.MassCondition) : Q.MassCondition := by
  intro E F hE hF
  have hE' := h.limitSemistable_iff.2 hE
  have hF' := h.limitSemistable_iff.2 hF
  obtain ⟨z, hz⟩ := hP E F hE' hF'
  refine ⟨z, ?_⟩
  have hd : Tendsto (fun t ↦ squash (P.ell t E - P.ell t F) - squash (Q.ell t E - Q.ell t F))
      atTop (𝓝 0) := by
    have hg : Tendsto (fun t ↦ 2 * (‖P.ell t E - Q.ell t E‖ + ‖P.ell t F - Q.ell t F‖)) atTop
        (𝓝 0) := by
      simpa using ((h.tendsto_norm_ell_sub hE').add (h.tendsto_norm_ell_sub hF')).const_mul 2
    refine squeeze_zero_norm (fun t ↦ ?_) hg
    refine (norm_squash_sub_le _ _).trans ?_
    gcongr
    calc ‖P.ell t E - P.ell t F - (Q.ell t E - Q.ell t F)‖
        = ‖(P.ell t E - Q.ell t E) - (P.ell t F - Q.ell t F)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  simpa using hz.sub hd

/-- **Transfer of quasi-convergence** [HLJR, Def. 2.8]: of two close profiles, one is
quasi-convergent iff the other is.

v3: lem:qc-perturb, l. 3144; l. 3165–3176 -/
theorem quasiConvergent_iff (h : Close P Q) : P.QuasiConvergent ↔ Q.QuasiConvergent := by
  have key : ∀ {P Q : Profile C}, Close P Q → P.QuasiConvergent → Q.QuasiConvergent :=
    fun h hP ↦ ⟨fun E ↦ (hP.1 E).imp fun F hF ↦ (h.isLimitHN_iff F).1 hF,
      h.massCondition_of hP.2⟩
  exact ⟨key h, key h.symm⟩

/-- Close profiles have the same factor `C^E` at every limit semistable `E` [HLJR, Def. 2.19].

v3: lem:qc-perturb, l. 3144; l. 3177–3180 -/
theorem component_eq (h : Close P Q) {E : C} (hE : P.LimitSemistable E) :
    P.component E = Q.component E := by
  funext X
  apply propext
  constructor
  · rintro ⟨F, hF, hs⟩
    exact ⟨F, (h.isLimitHN_iff F).1 hF, fun i ↦ (h.simI_iff (hF.1 i) hE).1 (hs i)⟩
  · rintro ⟨F, hF, hs⟩
    have hF' := (h.isLimitHN_iff F).2 hF
    exact ⟨F, hF', fun i ↦ (h.simI_iff (hF'.1 i) hE).2 (hs i)⟩

lemma inducesSOD_of (h : Close P Q) {m : ℕ} {𝒜 : Fin m → ObjectProperty C}
    (hP : P.InducesSOD 𝒜) : Q.InducesSOD 𝒜 := by
  obtain ⟨E, hE, hord, hcov, hcomp⟩ := hP
  refine ⟨E, fun i ↦ h.limitSemistable_iff.1 (hE i), fun i j hij ↦
    (h.precI_iff (hE j) (hE i)).1 (hord i j hij), fun A hA ↦ ?_, fun i ↦
    (h.component_eq (hE i)).symm.trans (hcomp i)⟩
  obtain ⟨i, hi⟩ := hcov A (h.limitSemistable_iff.2 hA)
  exact ⟨i, (h.simI_iff (h.limitSemistable_iff.2 hA) (hE i)).1 hi⟩

/-- **Transfer of the induced decomposition** [HLJR, Prop. 2.21]: close profiles induce the same
decompositions.

v3: lem:qc-perturb, l. 3144; l. 3177–3180 -/
theorem inducesSOD_iff (h : Close P Q) {m : ℕ} (𝒜 : Fin m → ObjectProperty C) :
    P.InducesSOD 𝒜 ↔ Q.InducesSOD 𝒜 :=
  ⟨h.inducesSOD_of, h.symm.inducesSOD_of⟩

/-- Every profile is close to itself.

v3: beyond (cf. lem:qc-perturb, l. 3144) -/
theorem refl (P : Profile C) : Close P P where
  phiPlus _ := by simp
  phiMinus _ := by simp
  phase _ _ := by simp
  logMass _ _ := by simp

/-- Closeness is transitive (the limit semistable objects of `P` and `Q` agree).

v3: beyond (cf. lem:qc-perturb, l. 3144) -/
theorem trans {R : Profile C} (h₁ : Close P Q) (h₂ : Close Q R) : Close P R where
  phiPlus X := by simpa using (h₁.phiPlus X).add (h₂.phiPlus X)
  phiMinus X := by simpa using (h₁.phiMinus X).add (h₂.phiMinus X)
  phase X hX := by
    simpa using (h₁.phase X hX).add (h₂.phase X (h₁.limitSemistable_iff.1 hX))
  logMass X hX := by
    simpa using (h₁.logMass X hX).add (h₂.logMass X (h₁.limitSemistable_iff.1 hX))

end Profile.Close

end Transfer

/-! ### Paths of Tau Ceti stability conditions -/

section Paths

variable [EssentiallySmall.{w} C] {Λ : Type*} [AddCommGroup Λ] {v : TriangulatedK0.{w} C →+ Λ}

/-- The profile of a path of Tau Ceti stability conditions: Tau Ceti's extreme phases
`Slicing.phiPlus`, `Slicing.phiMinus`, the phase `φ⁺` (see `close_withPhase`), and the log of
Tau Ceti's mass `PreStabilityCondition.mass`.

v3: lem:qc-perturb, l. 3144 -/
noncomputable def ofPath (σ : ℝ → StabilityCondition v) : Profile C where
  phiPlus t := (σ t).slicing.phiPlus
  phiMinus t := (σ t).slicing.phiMinus
  phase t := (σ t).slicing.phiPlus
  logMass t E := Real.log ((σ t).mass E)

/-- The profile of `σ` with the phase replaced by `ψ`. -/
noncomputable def withPhase (σ : ℝ → StabilityCondition v) (ψ : ℝ → C → ℝ) : Profile C :=
  { ofPath σ with phase := ψ }

/-- **The choice of phase does not matter.** For any phase function `ψ` between `φ⁻` and `φ⁺`
(such as the average phase of [HLJR, Def. 2.4]), the profile with phase `ψ` is close to
`ofPath σ`; so, by the transfer lemma, all the notions of [HLJR, §2] modelled here are the same
whether they read `φ⁺` or the average phase.

v3: beyond (cf. lem:qc-perturb, l. 3144) -/
theorem close_withPhase (σ : ℝ → StabilityCondition v) (ψ : ℝ → C → ℝ)
    (hψ : ∀ t E, ¬ IsZero E →
      (σ t).slicing.phiMinus E ≤ ψ t E ∧ ψ t E ≤ (σ t).slicing.phiPlus E) :
    (ofPath σ).Close (withPhase σ ψ) where
  phiPlus X := by simp [withPhase, ofPath]
  phiMinus X := by simp [withPhase, ofPath]
  logMass X _ := by simp [withPhase, ofPath]
  phase X hX := by
    refine squeeze_zero_norm (fun t ↦ ?_) hX.2
    have := hψ t X hX.1
    simp only [withPhase, ofPath, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma edist_sub_zero (a b : ℝ) : edist (a - b) 0 = edist a b := by
  rw [edist_dist, edist_dist, dist_zero_right, dist_eq_norm]

/-- Slicing distance `→ 0` gives `φ⁺_{σ t}(X) - φ⁺_{τ t}(X) → 0` at every object (Tau Ceti's
`Slicing.edist_phiPlus_le_edist`, Bridgeland's Lemma 6.1).

v3: lem:qc-perturb, l. 3144; l. 3165–3166 -/
theorem tendsto_phiPlus_sub_of_edist {σ τ : ℝ → StabilityCondition v}
    (h : Tendsto (fun t ↦ edist (σ t).slicing (τ t).slicing) atTop (𝓝 0)) (X : C) :
    Tendsto (fun t ↦ (σ t).slicing.phiPlus X - (τ t).slicing.phiPlus X) atTop (𝓝 0) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    (fun t ↦ ?_)
  rw [edist_sub_zero]
  exact Slicing.edist_phiPlus_le_edist _ _

/-- Slicing distance `→ 0` gives `φ⁻_{σ t}(X) - φ⁻_{τ t}(X) → 0` at every object.

v3: lem:qc-perturb, l. 3144; l. 3165–3166 -/
theorem tendsto_phiMinus_sub_of_edist {σ τ : ℝ → StabilityCondition v}
    (h : Tendsto (fun t ↦ edist (σ t).slicing (τ t).slicing) atTop (𝓝 0)) (X : C) :
    Tendsto (fun t ↦ (σ t).slicing.phiMinus X - (τ t).slicing.phiMinus X) atTop (𝓝 0) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    (fun t ↦ ?_)
  rw [edist_sub_zero]
  exact Slicing.edist_phiMinus_le_edist _ _

/-- For a nonzero `E` with `φ⁺(E) - φ⁻(E) ≤ 1`, `cos (π (φ⁺ - φ⁻)/2) · m(E) ≤ |Z(E)|`. -/
lemma cos_mul_mass_le_norm_Z (τ : StabilityCondition v) {E : C} (hE : ¬ IsZero E)
    (hw : τ.slicing.phiPlus E - τ.slicing.phiMinus E ≤ 1) :
    Real.cos (Real.pi * ((τ.slicing.phiPlus E - τ.slicing.phiMinus E) / 2)) * τ.mass E ≤
      ‖τ.Z (v (TriangulatedK0.of E))‖ := by
  set a := τ.slicing.phiPlus E
  set b := τ.slicing.phiMinus E
  have hint : τ.slicing.interval (Set.Icc ((a + b) / 2 - (a - b) / 2) ((a + b) / 2 + (a - b) / 2))
      E := by
    rw [τ.slicing.interval_Icc_iff hE]
    constructor <;> linarith
  have := τ.toPreStabilityCondition.cos_mul_mass_le_re_exp_mul_Z (t := (a + b) / 2)
    (η := (a - b) / 2) (by linarith) hint
  refine this.trans ((Complex.re_le_norm _).trans (le_of_eq ?_))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **[HLJR, Lemma 2.5], real part.** On a limit semistable object `E` of a path,
`log m_t(E) - log |Z_t(E)| → 0`: the log mass is asymptotically the log of the absolute value of
the central charge.

v3: lem:qc-perturb, l. 3144; l. 3173–3175 -/
theorem tendsto_logMass_sub_log_norm_Z (σ : ℝ → StabilityCondition v) {E : C}
    (hE : (ofPath σ).LimitSemistable E) :
    Tendsto (fun t ↦ Real.log ((σ t).mass E) - Real.log ‖(σ t).Z (v (TriangulatedK0.of E))‖)
      atTop (𝓝 0) := by
  have hF : Tendsto (fun w : ℝ ↦ -Real.log (Real.cos (Real.pi * (w / 2)))) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun w : ℝ ↦ -Real.log (Real.cos (Real.pi * (w / 2)))) 0 :=
      (ContinuousAt.log (by fun_prop) (by simp)).neg
    simpa using this.tendsto
  have hw := hE.2
  have hup := hF.comp hw
  have hsmall := hw.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  refine squeeze_zero' ?_ ?_ hup
  all_goals
    filter_upwards [hsmall] with t ht
    have hw0 : 0 ≤ (σ t).slicing.phiPlus E - (σ t).slicing.phiMinus E :=
      sub_nonneg.2 ((σ t).slicing.phiMinus_le_phiPlus E)
    simp only [ofPath] at ht hw0
    have hm : 0 < (σ t).mass E := (σ t).toPreStabilityCondition.mass_pos_iff.2 hE.1
    have hcos : 0 < Real.cos (Real.pi *
        (((σ t).slicing.phiPlus E - (σ t).slicing.phiMinus E) / 2)) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> nlinarith [Real.pi_pos]
    have hlow := cos_mul_mass_le_norm_Z (σ t) hE.1 ht.le
    have hZ : 0 < ‖(σ t).Z (v (TriangulatedK0.of E))‖ := lt_of_lt_of_le (mul_pos hcos hm) hlow
    have hup' := (σ t).toPreStabilityCondition.norm_Z_le_mass E
  · simp only [sub_nonneg]
    exact Real.log_le_log hZ hup'
  · simp only [Function.comp_apply, ofPath]
    have := Real.log_le_log (mul_pos hcos hm) hlow
    rw [Real.log_mul hcos.ne' hm.ne'] at this
    linarith

/-- On a limit semistable object, the central charge is eventually nonzero.

v3: beyond (cf. lem:qc-perturb, l. 3144) -/
theorem eventually_Z_ne_zero (σ : ℝ → StabilityCondition v) {E : C}
    (hE : (ofPath σ).LimitSemistable E) :
    ∀ᶠ t in atTop, (σ t).Z (v (TriangulatedK0.of E)) ≠ 0 := by
  filter_upwards [hE.2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
  have hw0 : 0 ≤ (σ t).slicing.phiPlus E - (σ t).slicing.phiMinus E :=
    sub_nonneg.2 ((σ t).slicing.phiMinus_le_phiPlus E)
  simp only [ofPath] at ht
  have hm : 0 < (σ t).mass E := (σ t).toPreStabilityCondition.mass_pos_iff.2 hE.1
  have hcos : 0 < Real.cos (Real.pi *
      (((σ t).slicing.phiPlus E - (σ t).slicing.phiMinus E) / 2)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  exact norm_pos_iff.1 (lt_of_lt_of_le (mul_pos hcos hm) (cos_mul_mass_le_norm_Z (σ t) hE.1 ht.le))

/-- **Closeness of Tau Ceti paths from slicing distance and central charges**: if
`d_slice(σ_t, τ_t) → 0` and, on every limit semistable object `X` of `σ`,
`log |Z_{σ_t}(X)| − log |Z_{τ_t}(X)| → 0`, then the profiles of `σ` and `τ` are close (the
phase field is the `φ⁺` field; the log masses by [HLJR, Lemma 2.5],
`tendsto_logMass_sub_log_norm_Z`, on both paths). This is the form in which the proof of
Lemma `lem:qc-perturb` produces `Close` (`K3Atoms.QcPerturb.Gluing.QcPerturbData.close`).

v3: lem:qc-perturb, l. 3144; l. 3163–3175 -/
theorem close_ofPath_of_tendsto {σ τ : ℝ → StabilityCondition v}
    (hd : Tendsto (fun t ↦ edist (σ t).slicing (τ t).slicing) atTop (𝓝 0))
    (hZ : ∀ X, (ofPath σ).LimitSemistable X →
      Tendsto (fun t ↦ Real.log ‖(σ t).Z (v (TriangulatedK0.of X))‖ -
        Real.log ‖(τ t).Z (v (TriangulatedK0.of X))‖) atTop (𝓝 0)) :
    (ofPath σ).Close (ofPath τ) where
  phiPlus := tendsto_phiPlus_sub_of_edist hd
  phiMinus := tendsto_phiMinus_sub_of_edist hd
  phase X _ := tendsto_phiPlus_sub_of_edist hd X
  logMass X hX := by
    have hXτ : (ofPath τ).LimitSemistable X :=
      (limitSemistable_iff_of_phi (tendsto_phiPlus_sub_of_edist hd)
        (tendsto_phiMinus_sub_of_edist hd)).1 hX
    have := ((tendsto_logMass_sub_log_norm_Z σ hX).sub
      (tendsto_logMass_sub_log_norm_Z τ hXτ)).add (hZ X hX)
    rw [sub_zero, zero_add] at this
    exact this.congr fun t ↦ by simp only [ofPath]; ring

end Paths

end Notions

end K3Atoms.QuasiConvergence
