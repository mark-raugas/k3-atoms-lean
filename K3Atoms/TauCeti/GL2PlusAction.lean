module

public import Mathlib
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.Action
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.Topology
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GL2PlusCover

/-!
# Continuity of the action of the universal cover of `GL⁺(2, ℝ)` on stability conditions

Let `C` be an essentially small pretriangulated category and `v : K₀(C) →+ Λ` a class map. The
universal cover `TauCeti.GL2PlusCover` of `GL⁺(2, ℝ)` acts on the stability conditions with respect
to `v` by `(T, f) · (Z, P) = (T ∘ Z, P')`, `P' (f φ) = P φ` (`TauCeti.StabilityCondition`'s
`MulAction` instance). This file proves that the action is jointly continuous, and so is the
action of `ℂ` through `TauCeti.GL2PlusCover.ofComplex`. Bridgeland constructs the action
(Lemma 8.2) but does not state its continuity; it is used throughout the literature.

The central charge of `g • σ` at a class `x` is `T (Z x)`, jointly continuous in `T` and `Z x`.
For the slicing, the phase map `f` of `g = (T, f)` satisfies `f (φ + 1) = f φ + 1`, so `f - id` is
periodic. Two consequences, both from the compactness of a period interval: each `f` is uniformly
continuous (`TauCeti.GL2PlusCover.uniformContinuous_phaseMap`), and the phase maps converge
uniformly on all of `ℝ` as the element converges, since the topology of `GL2PlusCover` gives
uniform convergence on compact sets (`TauCeti.GL2PlusCover.tendstoUniformly_phaseMap`). By
Bridgeland's Lemma 6.1 (`TauCeti.Slicing.edist_eq_iSup`), the distance between `f • s` and `f' • t`
is the supremum over the objects `E` of the distances between `f (φ^±_s(E))` and `f' (φ^±_t(E))`
(`TauCeti.Slicing.edist_smul_smul_le`), which these two facts control.

## Main results

* `TauCeti.GL2PlusCover.uniformContinuous_phaseMap`: each phase map is uniformly continuous.
* `TauCeti.GL2PlusCover.tendstoUniformly_phaseMap`: the phase maps converge uniformly on `ℝ`.
* `TauCeti.Slicing.edist_smul_smul_le`: a bound on the distance between relabelled slicings.
* `TauCeti.Slicing.continuous_phaseMapHom_smul`: relabelling slicings by the phase map of an
  element of `GL2PlusCover` is jointly continuous.
* `TauCeti.StabilityCondition.instContinuousSMulGL2PlusCover`: the action of `GL2PlusCover` on
  stability conditions (Bridgeland, Lemma 8.2) is jointly continuous.
* `TauCeti.StabilityCondition.instContinuousVAddComplex`: so is the action of `ℂ`.

## Implementation notes

Written in Tau Ceti and Mathlib style, in the `TauCeti` namespace, so that it can be contributed to
Tau Ceti as it stands. Only the file header would change: Tau Ceti files are modules
(`module`, `public import`, `public section`) and import only what they use, where this repository
imports `Mathlib`. The joint continuity of `(T, z) ↦ T z` on `GL⁺(2, ℝ) × ℂ`
(`Matrix.GLPos.continuous_toComplexEnd_apply_apply`) belongs next to
`Matrix.GLPos.continuous_toComplexEnd_apply`.

Used in arXiv:2608.12191 (v3), Prop. `prop:natural-tail` (v3: beyond (cf. prop:natural-tail,
l. 3183)), for `h̃_t · τ₀ → h̃_∞ · τ₀`, through `K3Atoms.NaturalTail.natural_tail_qc`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 6.1, and Lemma 8.2 (the action, without a statement of continuity).
-/

@[expose] public section

open CategoryTheory Limits Topology Filter Set
open scoped TauCeti.PointwiseTopology ENNReal NNReal

namespace Matrix.GLPos

/-- The image `T z` of `z ∈ ℂ` under `T ∈ GL⁺(2, ℝ)` depends continuously on `T` and `z`
together. -/
@[continuity, fun_prop]
theorem continuous_toComplexEnd_apply_apply {X : Type*} [TopologicalSpace X]
    {T : X → GLPos (Fin 2) ℝ} {z : X → ℂ} (hT : Continuous T) (hz : Continuous z) :
    Continuous fun x ↦ toComplexEnd (T x) (z x) := by
  have e (x : X) : toComplexEnd (T x) (z x) =
      (z x).re • toComplexEnd (T x) 1 + (z x).im • toComplexEnd (T x) Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add, Complex.real_smul, Complex.real_smul, mul_one,
      Complex.re_add_im]
  simp_rw [e]
  exact ((Complex.continuous_re.comp hz).smul ((continuous_toComplexEnd_apply 1).comp hT)).add
    ((Complex.continuous_im.comp hz).smul ((continuous_toComplexEnd_apply Complex.I).comp hT))

end Matrix.GLPos

namespace TauCeti

namespace GL2PlusCover

/-- The phase map of `g` at `x` is determined by its values on `[0, 1)`: it is
`g.phaseMap (x - ⌊x⌋) + ⌊x⌋`. -/
lemma phaseMap_eq_sub_floor_add (g : GL2PlusCover) (x : ℝ) :
    g.phaseMap x = g.phaseMap (x - ⌊x⌋) + ⌊x⌋ := by
  rw [CircleDeg1Lift.map_sub_int, sub_add_cancel]

/-- **The phase map of an element of the cover is uniformly continuous**: it is continuous and
commutes with the translation by `1`, so it is determined by its values on a compact interval. -/
theorem uniformContinuous_phaseMap (g : GL2PlusCover) : UniformContinuous g.phaseMap := by
  have hK := Metric.uniformContinuousOn_iff.1 <|
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
      g.continuous_phaseMap.continuousOn
  refine Metric.uniformContinuous_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := hK ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun {a b} hab ↦ ?_⟩
  have hab1 := abs_sub_lt_iff.1 (Real.dist_eq a b ▸ hab.trans_le (min_le_right _ _))
  have h₁ := Int.floor_le a
  have h₂ := Int.lt_floor_add_one a
  -- translate `a` into `[0, 1)` and `b` by the same integer, into `(-1, 2)`
  have e (y : ℝ) : g.phaseMap y = g.phaseMap (y - ⌊a⌋) + ⌊a⌋ := by
    rw [CircleDeg1Lift.map_sub_int, sub_add_cancel]
  rw [e a, e b, dist_add_right]
  refine h _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ ?_
  rw [dist_sub_right]
  exact hab.trans_le (min_le_left _ _)

/-- **The phase maps converge uniformly on `ℝ`**: as `h → g` in `GL2PlusCover`, `h.phaseMap`
converges to `g.phaseMap` uniformly. The topology of `GL2PlusCover` gives uniform convergence on
`[0, 1]`, and the difference of two phase maps is `1`-periodic. -/
theorem tendstoUniformly_phaseMap (g : GL2PlusCover) :
    TendstoUniformly (fun h : GL2PlusCover ↦ ⇑h.phaseMap) g.phaseMap (𝓝 g) := by
  let Φ : C(GL2PlusCover, C(ℝ, ℝ)) :=
    ContinuousMap.curry ⟨fun p : GL2PlusCover × ℝ ↦ p.1.phaseMap p.2, continuous_phaseMap_apply⟩
  have hK := Metric.tendstoUniformlyOn_iff.1 <|
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (Φ.continuous.tendsto g)
      (Icc 0 1) isCompact_Icc
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ (hK ε hε).mono fun h hh x ↦ ?_
  rw [phaseMap_eq_sub_floor_add g x, phaseMap_eq_sub_floor_add h x, dist_add_right]
  exact hh _ ⟨sub_nonneg.2 (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩

end GL2PlusCover

namespace Slicing

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The distance between relabelled slicings.** If, at every nonzero object `E`, `F` and `G`
move the extreme phases of `E` for `s` and for `t` to within `ε` of each other, then `F • s` and
`G • t` are at distance at most `ε`. -/
theorem edist_smul_smul_le {F G : CircleDeg1Liftˣ} {s t : Slicing C} {ε : ℝ}
    (h : ∀ E : C, ¬ IsZero E → dist (F (s.phiPlus E)) (G (t.phiPlus E)) ≤ ε ∧
      dist (F (s.phiMinus E)) (G (t.phiMinus E)) ≤ ε) :
    edist (F • s) (G • t) ≤ ENNReal.ofReal ε := by
  rw [edist_eq_iSup]
  refine iSup_le fun E ↦ ?_
  by_cases hE : IsZero E
  · simp [phiPlus_eq_zero_of_isZero _ hE, phiMinus_eq_zero_of_isZero _ hE]
  have hε : 0 ≤ ε := dist_nonneg.trans (h E hE).1
  rw [phiPlus_smul _ _ hE, phiPlus_smul _ _ hE, phiMinus_smul _ _ hE, phiMinus_smul _ _ hE]
  exact max_le ((edist_le_ofReal hε).2 (h E hE).1) ((edist_le_ofReal hε).2 (h E hE).2)

/-- **Relabelling by the cover is continuous**: `(g, s) ↦ f • s`, `f` the phase map of `g`, is
jointly continuous on `GL2PlusCover × Slicing C`. Near `(g₀, s₀)`, the phase map of `g` is
uniformly close to that of `g₀`, which is uniformly continuous, and the extreme phases for `s` are
close to those for `s₀`. -/
theorem continuous_phaseMapHom_smul :
    Continuous fun p : GL2PlusCover × Slicing C ↦ GL2PlusCover.phaseMapHom p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g₀, s₀⟩ ↦ EMetric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr' : (0 : ℝ) < r / 2 := half_pos (by exact_mod_cast hr)
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.1 g₀.uniformContinuous_phaseMap _ hr'
  have hunif := Metric.tendstoUniformly_iff.1 g₀.tendstoUniformly_phaseMap _ hr'
  filter_upwards [(continuous_fst.tendsto (g₀, s₀)).eventually hunif,
    (continuous_snd.tendsto (g₀, s₀)).eventually
      (Metric.eball_mem_nhds s₀ (ENNReal.ofReal_pos.2 hδ))] with ⟨g, s⟩ hg hs
  refine lt_of_le_of_lt ?_ hrε
  rw [← ENNReal.ofReal_coe_nnreal]
  refine edist_smul_smul_le fun E _ ↦ ?_
  simp only [GL2PlusCover.coe_phaseMapHom]
  -- `dist (f a) (f₀ b) ≤ dist (f a) (f₀ a) + dist (f₀ a) (f₀ b)`
  have key {a b : ℝ} (hab : edist a b < ENNReal.ofReal δ) :
      dist (g.phaseMap a) (g₀.phaseMap b) ≤ r := by
    rw [edist_lt_ofReal] at hab
    calc dist (g.phaseMap a) (g₀.phaseMap b)
        ≤ dist (g.phaseMap a) (g₀.phaseMap a) + dist (g₀.phaseMap a) (g₀.phaseMap b) :=
          dist_triangle _ _ _
      _ ≤ r / 2 + r / 2 := by
          rw [dist_comm (g.phaseMap a)]
          exact add_le_add (hg a).le (hcont hab).le
      _ = r := add_halves _
  have hs' : edist s s₀ < ENNReal.ofReal δ := Metric.mem_eball.1 hs
  exact ⟨key ((edist_phiPlus_le_edist s s₀).trans_lt hs'),
    key ((edist_phiMinus_le_edist s s₀).trans_lt hs')⟩

end Slicing

namespace StabilityCondition

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddCommGroup Λ] {v : TriangulatedK0.{w} C →+ Λ}

/-- **Continuity of the action of Bridgeland, Lemma 8.2.** The action of the universal cover of
`GL⁺(2, ℝ)` on stability conditions is jointly continuous. (Bridgeland's lemma constructs the
action; it does not state continuity.) -/
instance instContinuousSMulGL2PlusCover : ContinuousSMul GL2PlusCover (StabilityCondition v) where
  continuous_smul := by
    refine continuous_iff.2 ⟨PointwiseTopology.continuous_iff_addMonoidHom.2 fun x ↦ ?_, ?_⟩
    · simp only [toPreStabilityCondition_smul, PreStabilityCondition.Z_smul_apply]
      exact Matrix.GLPos.continuous_toComplexEnd_apply_apply
        (GL2PlusCover.continuous_proj.comp continuous_fst)
        ((PointwiseTopology.continuous_eval_addMonoidHom x).comp (continuous_Z.comp continuous_snd))
    · simp only [toPreStabilityCondition_smul, PreStabilityCondition.slicing_smul]
      exact Slicing.continuous_phaseMapHom_smul.comp
        (continuous_fst.prodMk (continuous_slicing.comp continuous_snd))

/-- The action of `ℂ` on stability conditions, through `GL2PlusCover.ofComplex`, is jointly
continuous. -/
instance instContinuousVAddComplex : ContinuousVAdd ℂ (StabilityCondition v) where
  continuous_vadd := by
    simp only [vadd_def]
    exact (GL2PlusCover.continuous_ofComplex.comp continuous_fst).smul continuous_snd

end StabilityCondition

end TauCeti
