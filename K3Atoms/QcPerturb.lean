module

public import Mathlib
public import K3Atoms.QuasiConvergence

/-!
# Perturbed gluing paths are quasi-convergent (Lemma `lem:qc-perturb`), on Tau Ceti

Formalizes Lemma `lem:qc-perturb` of arXiv:2608.12191 (v3: lem:qc-perturb, l. 3144;
l. 3157–3176) in a model built on Tau Ceti's Bridgeland stability library: stability conditions
`TauCeti.StabilityCondition`, their slicings, extreme phases and masses, the slicing distance
(`TauCeti.Slicing.instEMetricSpace`), the topology on stability conditions, and the `ℂ`-action
`l +ᵥ σ`. The quasi-convergence notions of Halpern-Leistner–Jiang–Robotis [HLJR] and the transfer
lemma are in `K3Atoms.QuasiConvergence`.

## Main definitions

* `Gluing`: the gluing map of [HLJR, §3] with its cited properties.
* `Gluing.path`: the glued path.
* `Gluing.HLJRPath`: the conclusions of [HLJR, Thm 3.15] for the unperturbed path.
* `Gluing.QcPerturbData`: the hypotheses of Lemma `lem:qc-perturb`.

## Main results

* `edist_slicing_vadd`: the `ℂ`-action does not change slicing distances (from Tau Ceti's
  `StabilityCondition.slicing_vadd` and `Slicing.edist_shift_cancel_right`);
* `QcPerturbData.eventually_edist_eq`, `QcPerturbData.tendsto_edist`: by Lemma 3.8,
  `d_slice(σ_t, σ̃_t) = maxᵢ d_slice(σ'ᵢ,t, σᵢ)` for `t ≫ 0`, and it tends to `0`;
* `QcPerturbData.tendsto_logMass_sub`: on limit semistable objects, `log m_{σ_t} - log m_{σ̃_t} →
  0` (central-charge ratio `→ 1`, then [HLJR, Lemma 2.5] via
  `K3Atoms.QuasiConvergence.tendsto_logMass_sub_log_norm_Z`);
* `QcPerturbData.close`: the profiles of `σ` and `σ̃` are `Close`;
* `QcPerturbData.qc_perturb`: **Lemma `lem:qc-perturb`**: `σ` is quasi-convergent and induces
  `⟨𝒞₁, …, 𝒞ₙ⟩`;
* consistency: `HLJRPath.toQcPerturbData`, the unperturbed case `σ'ᵢ,t = σᵢ`, shows the
  perturbation hypotheses are satisfiable whenever the cited setting is. A fully concrete instance
  (a pretriangulated category with stability conditions and an SOD) is not available: Tau Ceti has
  no example of a stability condition, and no semiorthogonal decompositions or gluing.

## Implementation notes

### Setting

`C` is the glued category and `D i` (`i : Fin n`) the factors `𝒞ᵢ`, each an essentially small
pretriangulated category with a class map `vᵢ : K₀(𝒞ᵢ) → Λᵢ`, with functors `ι i : D i ⥤ C` (the
inclusions of the factors). The `ℂ`-action is Tau Ceti's: `(l +ᵥ σ).Z = e^{-iπl} Z` and
`(l +ᵥ σ).P(φ) = P(φ + Re l)`. The paper's convention (v3: l. 9410–9411) is HLJR's,
`w · (Z, P) = (e^w Z, P(· - Im w/π))`; the two agree for `l = i w / π`, so the paper's `zᵢ(t)`
is `l = i zᵢ(t)/π` here (`z` below is in Tau Ceti's parametrization).

### What is assumed (cited inputs, as hypotheses; no axioms)

Tau Ceti has no semiorthogonal decompositions and no gluing of stability conditions, so these
enter as hypotheses:

* `Gluing` — the gluing map `gl` of [HLJR, §3] (after Collins–Polishchuk) on the strongly gluable
  tuples (`Gluable`, [HLJR, Def. 3.7]), with [HLJR, Lemma 3.8] (`edist_gl`: on strongly gluable
  tuples, `d_slice(gl σ⃗, gl τ⃗) = maxᵢ d_slice(σᵢ, τᵢ)`) and the central charge of a glued
  stability condition (`Z_gl`: on the `i`-th factor it is that of the `i`-th component; in [HLJR]
  `Z = ⊕ Zᵢ` under `K₀(C) = ⊕ K₀(𝒞ᵢ)`).
* `HLJRPath` — [HLJR, Thm 3.15] for the unperturbed path `σ̃_t = gl((zᵢ(t) · σᵢ)ᵢ)`: (1) the
  tuple is strongly gluable for `t ≫ 0`; (2) `σ̃` is quasi-convergent; (3) it induces
  `⟨𝒞₁, …, 𝒞ₙ⟩`, i.e. the decomposition of [HLJR, Prop. 2.21] (`InducesSOD`) has the essential
  images of the `ι i` as its factors; and, from the proof of Thm 3.15, every limit semistable
  object of `σ̃` lies in one factor (HLJR: `P = ⋃ ιᵢ(Qᵢ)`; the paper: "the limit semistable
  objects of `σ̃` are the `σᵢ`-semistable objects of the factors"; only "lies in one factor" is
  used). The hypotheses of Thm 3.15 (smooth proper dg-category, `Λ = ⊕ Λᵢ`, the asymptotics of
  `zⱼ - zᵢ`) are not modelled; its conclusions are.
* `QcPerturbData` — the hypotheses of the lemma: `σ'ᵢ,t → σᵢ` in Tau Ceti's topology on `Stab`,
  `(zᵢ(t) · σ'ᵢ,t)ᵢ` strongly gluable for `t ≫ 0`, continuity of `zᵢ`, `σ'ᵢ` and of `σ_t` for
  large `t` (kept for faithfulness; the asymptotic argument does not use continuity).

The semiorthogonal decomposition is modelled minimally: "`σ` induces `⟨𝒜₀, …, 𝒜ₙ₋₁⟩`" is
`InducesSOD`, representatives `E₀ ≺ᵢ ⋯ ≺ᵢ Eₙ₋₁` of the `∼ᵢ`-classes of limit semistable objects
with factors `C^{Eⱼ} = 𝒜ⱼ` (HLJR's construction in Prop. 2.21); that these factors form a
semiorthogonal decomposition is Prop. 2.21 itself, not needed for the lemma.

The printed proof needs no extra hypothesis: each step is one of the cited inputs above or is
proved here. The model makes explicit that the claim "the limit semistable objects of `σ̃` are the
`σᵢ`-semistable objects of the factors" is used for *all* limit semistable objects (to control
masses), which is how HLJR state it (`P = ⋃ ιᵢ(Qᵢ)`).

## References

* arXiv:2608.12191 (v3), Lemma `lem:qc-perturb`
* [HLJR] Halpern-Leistner–Jiang–Robotis
* Collins–Polishchuk (gluing)
-/

@[expose] public section

namespace K3Atoms.QcPerturb

open CategoryTheory Limits Pretriangulated Filter Topology TauCeti K3Atoms.QuasiConvergence
open scoped ENNReal TauCeti.PointwiseTopology

universe w

section General

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddCommGroup Λ] {v : TriangulatedK0.{w} C →+ Λ}

/-- **The `ℂ`-action does not change slicing distances**: `d_slice(l · σ, l · τ) = d_slice(σ, τ)`.

v3: lem:qc-perturb, l. 3144; l. 3160–3161 -/
theorem edist_slicing_vadd (l : ℂ) (σ τ : StabilityCondition v) :
    edist (l +ᵥ σ).slicing (l +ᵥ τ).slicing = edist σ.slicing τ.slicing := by
  rw [StabilityCondition.slicing_vadd, StabilityCondition.slicing_vadd,
    Slicing.edist_shift_cancel_right]

end General

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddCommGroup Λ]
  {n : ℕ} {D : Fin n → Type*} [∀ i, Category (D i)] [∀ i, Preadditive (D i)]
  [∀ i, HasZeroObject (D i)] [∀ i, HasShift (D i) ℤ]
  [∀ i (k : ℤ), (shiftFunctor (D i) k).Additive] [∀ i, Pretriangulated (D i)]
  [∀ i, EssentiallySmall.{w} (D i)]
  {Λi : Fin n → Type*} [∀ i, AddCommGroup (Λi i)]
  {v : TriangulatedK0.{w} C →+ Λ} {vi : ∀ i, TriangulatedK0.{w} (D i) →+ Λi i}
  {ι : ∀ i, D i ⥤ C}

variable (v vi ι) in
/-- **The gluing map of [HLJR, §3]** (cited input). `Gluable` is strong gluability
[HLJR, Def. 3.7]; `gl` is the gluing map, prescribed on strongly gluable tuples (its values
elsewhere are irrelevant); `edist_gl` is [HLJR, Lemma 3.8]; `Z_gl` says the glued central charge
restricts to the `i`-th one on the `i`-th factor.

v3: lem:qc-perturb, l. 3144; l. 3141–3142; l. 3160–3164 -/
structure Gluing where
  /-- Strong gluability [HLJR, Def. 3.7]. -/
  Gluable : (∀ i, StabilityCondition (vi i)) → Prop
  /-- The gluing map. -/
  gl : (∀ i, StabilityCondition (vi i)) → StabilityCondition v
  /-- [HLJR, Lemma 3.8]: gluing is a max-isometry for the slicing distance. -/
  edist_gl : ∀ a b, Gluable a → Gluable b →
    edist (gl a).slicing (gl b).slicing = ⨆ i, edist (a i).slicing (b i).slicing
  /-- On the `i`-th factor the glued central charge is that of the `i`-th component. -/
  Z_gl : ∀ a, Gluable a → ∀ i (E : D i),
    (gl a).Z (v (TriangulatedK0.of ((ι i).obj E))) = (a i).Z (vi i (TriangulatedK0.of E))

namespace Gluing

variable (G : Gluing v vi ι)

/-- The glued path `t ↦ gl((zᵢ(t) · τᵢ,t)ᵢ)`.

v3: lem:qc-perturb, l. 3144 -/
noncomputable def path (z : Fin n → ℝ → ℂ) (τ : ∀ i, ℝ → StabilityCondition (vi i)) :
    ℝ → StabilityCondition v :=
  fun t ↦ G.gl fun i ↦ z i t +ᵥ τ i t

/-- **[HLJR, Thm 3.15] for the unperturbed path** `σ̃_t = gl((zᵢ(t) · σᵢ)ᵢ)` (cited input):
(1) strongly gluable for `t ≫ 0`; continuous for large `t`; (2) quasi-convergent; (3) it induces
`⟨𝒞₁, …, 𝒞ₙ⟩`, the `𝒞ᵢ` being the essential images of the `ι i`; and, from its proof, every limit
semistable object lies in one factor.

v3: lem:qc-perturb, l. 3144; l. 3157–3160; l. 3170–3172; l. 3179–3180 -/
structure HLJRPath (σ₀ : ∀ i, StabilityCondition (vi i)) (z : Fin n → ℝ → ℂ) : Prop where
  gluable : ∀ᶠ t in atTop, G.Gluable fun i ↦ z i t +ᵥ σ₀ i
  continuousOn : ∃ t₀, ContinuousOn (G.path z fun i _ ↦ σ₀ i) (Set.Ici t₀)
  quasiConvergent : (ofPath (G.path z fun i _ ↦ σ₀ i)).QuasiConvergent
  inducesSOD : (ofPath (G.path z fun i _ ↦ σ₀ i)).InducesSOD fun i ↦ (ι i).essImage
  limitSemistable_mem : ∀ X, (ofPath (G.path z fun i _ ↦ σ₀ i)).LimitSemistable X →
    ∃ i, (ι i).essImage X

/-- **The hypotheses of Lemma `lem:qc-perturb`**: the setting of [HLJR, Thm 3.15]
(`σ₀ = (σᵢ)ᵢ`, `z`, `hljr`), continuous `zᵢ`, continuous paths `σ'ᵢ → σᵢ` in `Stab(𝒞ᵢ)`,
`(zᵢ(t) · σ'ᵢ,t)ᵢ` strongly gluable for `t ≫ 0`, and `σ_t = gl((zᵢ(t) · σ'ᵢ,t)ᵢ)` continuous
for large `t`.

v3: lem:qc-perturb, l. 3144 -/
structure QcPerturbData where
  /-- The stability conditions `σᵢ` on the factors. -/
  σ₀ : ∀ i, StabilityCondition (vi i)
  /-- The paths `zᵢ(t)`, in Tau Ceti's parametrization of the `ℂ`-action. -/
  z : Fin n → ℝ → ℂ
  /-- The perturbing paths `σ'ᵢ,t`. -/
  σ' : ∀ i, ℝ → StabilityCondition (vi i)
  hljr : G.HLJRPath σ₀ z
  continuous_z : ∀ i, Continuous (z i)
  continuous_σ' : ∀ i, Continuous (σ' i)
  tendsto_σ' : ∀ i, Tendsto (σ' i) atTop (𝓝 (σ₀ i))
  gluable : ∀ᶠ t in atTop, G.Gluable fun i ↦ z i t +ᵥ σ' i t
  continuousOn : ∃ t₀, ContinuousOn (G.path z σ') (Set.Ici t₀)

namespace QcPerturbData

variable {G} (d : G.QcPerturbData)

/-- The perturbed path `σ_t = gl((zᵢ(t) · σ'ᵢ,t)ᵢ)`. -/
noncomputable abbrev σ : ℝ → StabilityCondition v := G.path d.z d.σ'

/-- The HLJR path `σ̃_t = gl((zᵢ(t) · σᵢ)ᵢ)`. -/
noncomputable abbrev σt : ℝ → StabilityCondition v := G.path d.z fun i _ ↦ d.σ₀ i

/-- By [HLJR, Lemma 3.8] and `ℂ`-invariance, `d_slice(σ_t, σ̃_t) = maxᵢ d_slice(σ'ᵢ,t, σᵢ)` for
`t ≫ 0`.

v3: lem:qc-perturb, l. 3144; l. 3162–3164 -/
theorem eventually_edist_eq : ∀ᶠ t in atTop,
    edist (d.σ t).slicing (d.σt t).slicing = ⨆ i, edist (d.σ' i t).slicing (d.σ₀ i).slicing := by
  filter_upwards [d.gluable, d.hljr.gluable] with t h1 h2
  simp only [σ, σt, path, G.edist_gl _ _ h1 h2, edist_slicing_vadd]

/-- `d_slice(σ_t, σ̃_t) → 0`.

v3: lem:qc-perturb, l. 3144; l. 3163–3164 -/
theorem tendsto_edist :
    Tendsto (fun t ↦ edist (d.σ t).slicing (d.σt t).slicing) atTop (𝓝 0) := by
  have hi : ∀ i, Tendsto (fun t ↦ edist (d.σ' i t).slicing (d.σ₀ i).slicing) atTop (𝓝 0) :=
    fun i ↦ tendsto_iff_edist_tendsto_0.1
      ((StabilityCondition.continuous_slicing.tendsto _).comp (d.tendsto_σ' i))
  have hsum : Tendsto (fun t ↦ ∑ i, edist (d.σ' i t).slicing (d.σ₀ i).slicing) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hi i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [d.eventually_edist_eq] with t ht
  rw [ht]
  exact iSup_le fun i ↦ Finset.single_le_sum (f := fun j ↦ edist (d.σ' j t).slicing
    (d.σ₀ j).slicing) (fun _ _ ↦ zero_le) (Finset.mem_univ i)

/-- The extreme phases of `σ_t` and `σ̃_t` agree up to `o(1)` at every object. -/
lemma tendsto_phiPlus_sub (X : C) :
    Tendsto (fun t ↦ (d.σ t).slicing.phiPlus X - (d.σt t).slicing.phiPlus X) atTop (𝓝 0) :=
  tendsto_phiPlus_sub_of_edist d.tendsto_edist X

lemma tendsto_phiMinus_sub (X : C) :
    Tendsto (fun t ↦ (d.σ t).slicing.phiMinus X - (d.σt t).slicing.phiMinus X) atTop (𝓝 0) :=
  tendsto_phiMinus_sub_of_edist d.tendsto_edist X

/-- The two paths have the same limit semistable objects. -/
lemma limitSemistable_iff {X : C} :
    (ofPath d.σ).LimitSemistable X ↔ (ofPath d.σt).LimitSemistable X :=
  limitSemistable_iff_of_phi d.tendsto_phiPlus_sub d.tendsto_phiMinus_sub

/-- **The masses agree asymptotically.** For a limit semistable `X`, lying in the `i`-th factor,
`Z_{σ_t}(X) / Z_{σ̃_t}(X) = Z_{σ'ᵢ,t}(E) / Z_{σᵢ}(E) → 1`, so by [HLJR, Lemma 2.5]
`log m_{σ_t}(X) - log m_{σ̃_t}(X) → 0`.

v3: lem:qc-perturb, l. 3144; l. 3170–3175 -/
theorem tendsto_logMass_sub {X : C} (hX : (ofPath d.σ).LimitSemistable X) :
    Tendsto (fun t ↦ Real.log ((d.σ t).mass X) - Real.log ((d.σt t).mass X)) atTop (𝓝 0) := by
  have hXt := d.limitSemistable_iff.1 hX
  obtain ⟨i, E, ⟨e⟩⟩ := d.hljr.limitSemistable_mem X hXt
  have hof : TriangulatedK0.of ((ι i).obj E) = TriangulatedK0.of X := TriangulatedK0.of_congr e
  -- the central charges of `X` along the two paths
  have hZσ : ∀ᶠ t in atTop, (d.σ t).Z (v (TriangulatedK0.of X)) =
      Complex.exp (-(Real.pi : ℂ) * d.z i t * Complex.I) *
        (d.σ' i t).Z (vi i (TriangulatedK0.of E)) := by
    filter_upwards [d.gluable] with t ht
    rw [← hof]
    simp only [σ, path, G.Z_gl _ ht, StabilityCondition.Z_vadd, AddMonoidHom.smul_apply,
      smul_eq_mul]
  have hZσt : ∀ᶠ t in atTop, (d.σt t).Z (v (TriangulatedK0.of X)) =
      Complex.exp (-(Real.pi : ℂ) * d.z i t * Complex.I) *
        (d.σ₀ i).Z (vi i (TriangulatedK0.of E)) := by
    filter_upwards [d.hljr.gluable] with t ht
    rw [← hof]
    simp only [σt, path, G.Z_gl _ ht, StabilityCondition.Z_vadd, AddMonoidHom.smul_apply,
      smul_eq_mul]
  set Z₀ := (d.σ₀ i).Z (vi i (TriangulatedK0.of E))
  have hZ₀ : Z₀ ≠ 0 := by
    obtain ⟨t, ht1, ht2⟩ := ((eventually_Z_ne_zero d.σt hXt).and hZσt).exists
    rw [ht2] at ht1
    exact right_ne_zero_of_mul ht1
  have hconv : Tendsto (fun t ↦ (d.σ' i t).Z (vi i (TriangulatedK0.of E))) atTop (𝓝 Z₀) :=
    (((PointwiseTopology.continuous_eval_addMonoidHom _).comp
      StabilityCondition.continuous_Z).tendsto _).comp (d.tendsto_σ' i)
  have hlog : Tendsto (fun t ↦ Real.log ‖(d.σ' i t).Z (vi i (TriangulatedK0.of E))‖ -
      Real.log ‖Z₀‖) atTop (𝓝 0) := by
    have := ((continuous_norm.tendsto _).comp hconv).log (norm_ne_zero_iff.2 hZ₀)
    simpa using this.sub_const (Real.log ‖Z₀‖)
  have hratio : Tendsto (fun t ↦ Real.log ‖(d.σ t).Z (v (TriangulatedK0.of X))‖ -
      Real.log ‖(d.σt t).Z (v (TriangulatedK0.of X))‖) atTop (𝓝 0) := by
    refine hlog.congr' ?_
    filter_upwards [hZσ, hZσt, hconv.eventually_ne hZ₀] with t h1 h2 h3
    have he : ‖Complex.exp (-(Real.pi : ℂ) * d.z i t * Complex.I)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (Complex.exp_ne_zero _)
    rw [h1, h2, norm_mul, norm_mul, Real.log_mul he (norm_ne_zero_iff.2 h3),
      Real.log_mul he (norm_ne_zero_iff.2 hZ₀)]
    ring
  have hA := tendsto_logMass_sub_log_norm_Z d.σ hX
  have hB := tendsto_logMass_sub_log_norm_Z d.σt hXt
  have := (hA.sub hB).add hratio
  rw [sub_zero, zero_add] at this
  exact this.congr fun t ↦ by ring

/-- **The two paths are close**: phases agree up to `o(1)` (slicing distance `→ 0`), log masses
agree up to `o(1)` on limit semistable objects.

v3: lem:qc-perturb, l. 3144; l. 3165–3175 -/
theorem close : (ofPath d.σ).Close (ofPath d.σt) where
  phiPlus := d.tendsto_phiPlus_sub
  phiMinus := d.tendsto_phiMinus_sub
  phase := fun X _ ↦ d.tendsto_phiPlus_sub X
  logMass := fun _ hX ↦ d.tendsto_logMass_sub hX

/-- **Lemma `lem:qc-perturb` (perturbed gluing paths).** The perturbed path
`σ_t = gl((zᵢ(t) · σ'ᵢ,t)ᵢ)` is quasi-convergent [HLJR, Def. 2.8], and the decomposition it
induces [HLJR, Prop. 2.21] is `⟨𝒞₁, …, 𝒞ₙ⟩`.

v3-note: Model on Tau Ceti stability conditions; the gluing map with [HLJR, Lemma 3.8] and the
conclusions of [HLJR, Thm 3.15] are hypotheses (`Gluing`, `HLJRPath`); SODs are modelled as the
data of [HLJR, Prop. 2.21] (`InducesSOD`); `φ⁺` stands for HLJR's average phase
(`close_withPhase`).

v3: lem:qc-perturb, l. 3144 -/
theorem qc_perturb : (ofPath d.σ).QuasiConvergent ∧
    (ofPath d.σ).InducesSOD fun i ↦ (ι i).essImage :=
  ⟨d.close.quasiConvergent_iff.2 d.hljr.quasiConvergent,
    (d.close.inducesSOD_iff _).2 d.hljr.inducesSOD⟩

end QcPerturbData

/-- **Consistency**: the unperturbed case `σ'ᵢ,t = σᵢ` satisfies the hypotheses of the lemma
whenever the cited setting does (continuous `zᵢ` and [HLJR, Thm 3.15]).

v3: beyond (cf. lem:qc-perturb, l. 3144) -/
def HLJRPath.toQcPerturbData {σ₀ : ∀ i, StabilityCondition (vi i)} {z : Fin n → ℝ → ℂ}
    (h : G.HLJRPath σ₀ z) (hz : ∀ i, Continuous (z i)) : G.QcPerturbData where
  σ₀ := σ₀
  z := z
  σ' i _ := σ₀ i
  hljr := h
  continuous_z := hz
  continuous_σ' _ := continuous_const
  tendsto_σ' _ := tendsto_const_nhds
  gluable := h.gluable
  continuousOn := h.continuousOn

end Gluing

end K3Atoms.QcPerturb
