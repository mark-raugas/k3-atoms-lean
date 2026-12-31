module

public import Mathlib
public import K3Atoms.QcPerturb
public import K3Atoms.NaturalSOD
public import K3Atoms.Gluing
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GL2PlusCover
public import K3Atoms.TauCeti.GL2PlusAction

/-!
# The natural tail (Prop. `prop:natural-tail`), on Tau Ceti

Formalizes, in arXiv:2608.12191 (v3), how Prop. `prop:natural-tail` (v3: prop:natural-tail,
l. 3183) follows from the entry criterion (`K3Atoms.Gluing`), the perturbation
lemma `lem:qc-perturb` (`K3Atoms.QcPerturb`) and the explicit phase asymptotics of the central
charges, for the natural glued path `σ_t = η_{−1,t} * τ_t * η_{0,t} * η_{1,t}` glued from
`𝔻_θ = ⟨𝒪(−1), 𝒜_X, 𝒪, 𝒪(1)⟩` (and its threefold analogue `𝔻^Y_θ = ⟨𝒪(−1), Ku(Y), 𝒪⟩`).

## Main definitions

* `wt`: `w_t = −log t + iθ`;
* `atomPath`: the atom factor `τ_t`;
* `GapsExceed`: all gaps of the glued path exceed `M`.

## Main results

* **Phase asymptotics of the exceptional factors.** `phase_bounded_of_exp`: if `Z_t = e^{Λ(t)}`
  with `Λ` continuous, `|Im Λ(t) − π s t| ≤ K₀`, and `φ_t` is a continuous determination of
  `π⁻¹ arg Z_t`, then `φ_t = s t + O(1)` (the integer ambiguity is constant by continuity:
  `eq_of_int_valued`). `phase_linear_simple_asym`: for eq. `eq:simple-asym`,
  `log Z_t = C − u/z_t + (dim X/2) log z_t + ε(t)` along `z_t = e^{iθ}/t`, this gives
  `φ_t(𝒪(k)) = c_{u_k} t + O(1)` with `c_u = −Im(u e^{−iθ})/π` (`K3Atoms.NaturalSOD.slope`).
* **The atom factor.** `atomPath_phiPlus`, `atomPath_phiMinus`: on Tau Ceti,
  `φ^±_{τ_t}(B) = f_t(φ^±_{τ₀}(B)) + aθ/π`, `f_t` the phase map of `h̃_t`;
  `atomPath_phi_bounded`: these are bounded for large `t` when `h̃_t → h̃_∞` (Tau Ceti's
  `GL2PlusCover.continuous_phaseMap_apply`), for every object `B` (zero or not).
* **Part (1).** `gaps_tendsto`, `gaps_eventually`: with exceptional rates `c_j t + O(1)`,
  `c_j < 0` before the atom, `c_j > 0` after it, `c` increasing, all gaps diverge, hence exceed
  any bound for large `t`; `natural_tail_entry`: the inequalities (a)–(c) of
  Prop. `prop:entry-criterion` for large `t`, with the `τ_t`-phases of `i^!𝒪(k)`, `i^*𝒪(−1)`
  computed on Tau Ceti; `natural_tail_orthLe`: `Hom^{≤1}(𝒜_i, 𝒜_j) = 0`, `i < j`, for large `t`
  (via `K3Atoms.Gluing.EntryEnv.entry_criterion_le`); `natural_tail_gluable`: strong gluability
  for large `t`, from the cited window estimate. `fourfold_rates`, `threefold_rates`: the slope
  conditions hold for `𝔻_θ`, `0 < θ < π/6` (`K3Atoms.NaturalSOD.slopes`), and for `𝔻^Y_θ`,
  `0 < θ < π`.
* **Part (2).** `natural_tail_qc`: a glued path whose factor conditions are `zᵢ(t) · (h̃ᵢ,t · σᵢ)`
  with `h̃ᵢ,t → h̃ᵢ,∞` is quasi-convergent and induces `⟨𝒞₁, …, 𝒞ₙ⟩`, by `lem:qc-perturb` applied
  to the HLJR path of the `h̃ᵢ,∞ · σᵢ`, with `h̃ᵢ,t · σᵢ → h̃ᵢ,∞ · σᵢ` from the continuity of the
  action of Bridgeland, Lemma 8.2 (`K3Atoms.TauCeti.GL2PlusAction`); `fourfold_directions`,
  `threefold_directions`: the leading coefficients `−u_k e^{−iθ}` of the `z_k(t)` have increasing
  imaginary parts along `𝔻_θ` (resp. `𝔻^Y_θ`), the sign condition in the hypothesis of
  [HLJR, Thm 3.15].

## Implementation notes

### Conventions

The paper's `ℂ`-action is HLJR's, `w · (Z, P) = (e^w Z, P(· − Im w/π))`; Tau Ceti's is
`l +ᵥ (Z, P) = (e^{−iπl} Z, P(· + Re l))`, and the two agree for `l = i w/π`. So the atom factor
`τ_t = w_t · (h̃_t · τ₀)`, `w_t = a(−log t + iθ)` (`a = 1` for the fourfold, `a = 2/3` for the
threefold), is `atomPath τ₀ h̃ a θ t = (i w_t/π) +ᵥ (h̃_t • τ₀)`, with Tau Ceti's action of the
universal cover `GL2PlusCover` of `GL⁺(2, ℝ)`.

### What is assumed (cited inputs, as hypotheses; no axioms)

* eq. `eq:simple-asym` for `Z_t(𝒪(k))` (Prop. `prop:natural-sod`(1), Gamma conjecture I), as the
  hypothesis of `phase_linear_simple_asym`; BLMS's `τ₀` (resp. a Serre-invariant condition [FP])
  and the path `h̃_t → h̃_∞` (Lemma `lem:zero-sector`), as parameters;
* the homological environment at each `t` (`K3Atoms.Gluing.EntryEnv`: adjunctions for `i^*`,
  `i^!`, the strong exceptional collection, phase vanishing), with phase data those of the path;
* the window estimate "gaps `> M` give strong gluability" ([HLJR, Def. 3.7], `M = 3 + 2ε`);
* for part (2): the gluing map with [HLJR, Lemma 3.8] and the conclusions of [HLJR, Thm 3.15] for
  the limiting HLJR path (`K3Atoms.QcPerturb.Gluing`, `Gluing.HLJRPath`); continuity of
  `t ↦ h̃ᵢ,t` and `t ↦ zᵢ(t)`, and of the glued path ([CP, Thm 4.3], the "Continuity" step).

The continuity of the action `g ↦ g • σ` on `Stab` (the action of Bridgeland, Lemma 8.2, which
does not state continuity) is proved, not assumed:
`TauCeti.StabilityCondition.instContinuousSMulGL2PlusCover` in `K3Atoms.TauCeti.GL2PlusAction`.

Consistency: no concrete instance is available, since Tau Ceti has no example of a stability
condition. The phase lemmas (`phase_bounded_of_exp`, `phase_linear_simple_asym`, `gaps_*`) are
unconditional real analysis.

## References

* arXiv:2608.12191 (v3), Prop. `prop:natural-tail`, Prop. `prop:entry-criterion`,
  Lemma `lem:qc-perturb`
* [HLJR, Def. 3.7, Lemma 3.8, Thm 3.15]
* BLMS
* [FP]
* [CP, Thm 4.3]
* Bridgeland, Lemma 8.2 (the action)
-/

@[expose] public section

namespace K3Atoms.NaturalTail

open CategoryTheory Limits Pretriangulated Filter Topology TauCeti Set Complex
open K3Atoms.QuasiConvergence K3Atoms.QcPerturb
open scoped TauCeti.PointwiseTopology

universe u w

/-! ### Phase asymptotics -/

/-- A continuous integer-valued function on `[t₁, ∞)` is constant.

v3: beyond (cf. prop:natural-tail, l. 3183) -/
theorem eq_of_int_valued {g : ℝ → ℝ} {t₁ : ℝ} (hg : ContinuousOn g (Ici t₁))
    (hint : ∀ t ≥ t₁, ∃ m : ℤ, g t = m) : ∀ t ≥ t₁, g t = g t₁ := by
  intro t ht
  obtain ⟨a, ha⟩ := hint t₁ le_rfl
  obtain ⟨b, hb⟩ := hint t ht
  by_contra hne
  rw [ha, hb] at hne
  have hab : a ≠ b := fun h ↦ hne (by rw [h])
  have key : ∀ x y : ℝ, x ∈ Ici t₁ → y ∈ Ici t₁ → ∀ p q : ℤ, g x = p → g y = q → p < q → False := by
    intro x y hx hy p q hp hq hpq
    have hmem : (p : ℝ) + 1 / 2 ∈ Icc (g x) (g y) := by
      rw [hp, hq]
      have : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
      constructor <;> linarith
    obtain ⟨c, hc, hgc⟩ := isPreconnected_Ici.intermediate_value hx hy hg hmem
    obtain ⟨m, hm⟩ := hint c hc
    rw [hm] at hgc
    have h2 : ((2 * m : ℤ) : ℝ) = ((2 * p + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h2
    omega
  rcases lt_or_gt_of_ne hab with h | h
  · exact key t₁ t (mem_Ici.2 le_rfl) ht a b ha hb h
  · exact key t t₁ ht (mem_Ici.2 le_rfl) b a hb ha h

/-- `e^Λ = |e^Λ| e^{i Im Λ}`. -/
lemma exp_eq_norm_mul (Λ : ℂ) : cexp Λ = ‖cexp Λ‖ * cexp (↑Λ.im * I) := by
  rw [Complex.norm_exp, Complex.ofReal_exp, Complex.exp_mul_I]
  exact Complex.exp_eq_exp_re_mul_sin_add_cos Λ

/-- **Phases of a central charge `Z_t = e^{Λ(t)}`.** If `Λ` is continuous on `[t₁, ∞)`,
`|Im Λ(t) − π s t| ≤ K₀` there, and `φ_t` is a continuous determination of `π⁻¹ arg Z_t`
(`Z_t = |Z_t| e^{iπφ_t}`), then `φ_t = s t + O(1)`.

v3: prop:natural-tail, l. 3183; l. 3239–3244 -/
theorem phase_bounded_of_exp {Λ : ℝ → ℂ} {φ : ℝ → ℝ} {s K₀ t₁ : ℝ}
    (hΛ : ContinuousOn Λ (Ici t₁)) (hφ : ContinuousOn φ (Ici t₁))
    (hdet : ∀ t ≥ t₁, cexp (Λ t) = ‖cexp (Λ t)‖ * cexp (↑(Real.pi * φ t) * I))
    (hIm : ∀ t ≥ t₁, |(Λ t).im - Real.pi * s * t| ≤ K₀) :
    ∃ K, ∀ t ≥ t₁, |φ t - s * t| ≤ K := by
  have hπ := Real.pi_pos
  set g : ℝ → ℝ := fun t ↦ (Real.pi * φ t - (Λ t).im) / (2 * Real.pi) with hg_def
  have hint : ∀ t ≥ t₁, ∃ m : ℤ, g t = m := by
    intro t ht
    have h1 : (‖cexp (Λ t)‖ : ℂ) * cexp (↑(Λ t).im * I) =
        ‖cexp (Λ t)‖ * cexp (↑(Real.pi * φ t) * I) := (exp_eq_norm_mul _).symm.trans (hdet t ht)
    have hne : (‖cexp (Λ t)‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))
    have h2 := mul_left_cancel₀ hne h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2.symm
    have h3 := congrArg Complex.im hm
    simp at h3
    refine ⟨m, ?_⟩
    simp only [hg_def]
    field_simp
    linarith
  have hgc : ContinuousOn g (Ici t₁) :=
    ((hφ.const_smul Real.pi).sub (Complex.continuous_im.comp_continuousOn hΛ)).div_const _
  have hconst := eq_of_int_valued hgc hint
  refine ⟨(K₀ + 2 * Real.pi * |g t₁|) / Real.pi, fun t ht ↦ ?_⟩
  have hgt : (Real.pi * φ t - (Λ t).im) / (2 * Real.pi) = g t₁ := hconst t ht
  rw [div_eq_iff (by positivity)] at hgt
  have hφt : φ t = ((Λ t).im + 2 * Real.pi * g t₁) / Real.pi := by
    rw [eq_div_iff hπ.ne']; linarith
  rw [hφt, le_div_iff₀ hπ]
  have e : (((Λ t).im + 2 * Real.pi * g t₁) / Real.pi - s * t) * Real.pi
      = ((Λ t).im - Real.pi * s * t) + 2 * Real.pi * g t₁ := by field_simp; ring
  calc |((Λ t).im + 2 * Real.pi * g t₁) / Real.pi - s * t| * Real.pi
      = |(((Λ t).im + 2 * Real.pi * g t₁) / Real.pi - s * t) * Real.pi| := by
        rw [abs_mul, abs_of_pos hπ]
    _ = |((Λ t).im - Real.pi * s * t) + 2 * Real.pi * g t₁| := by rw [e]
    _ ≤ |(Λ t).im - Real.pi * s * t| + |2 * Real.pi * g t₁| := abs_add_le _ _
    _ ≤ K₀ + 2 * Real.pi * |g t₁| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        linarith [hIm t ht]

/-- `w_t = −log t + iθ`, so that `z_t = e^{w_t} = e^{iθ}/t` and `log z_t = w_t` for
`|θ| < π`. -/
noncomputable def wt (θ t : ℝ) : ℂ := ↑(-Real.log t) + ↑θ * I

/-- **Phase asymptotics from eq. `eq:simple-asym`.** Along `z_t = e^{iθ}/t` (`|θ| < π`), let
`log Z_t = C − u/z_t + (d/2) log z_t + ε(t)` with `ε` continuous and bounded by `1` on
`[t₁, ∞)` (`ε(z) = O(z)`), and `φ_t` a continuous determination of `π⁻¹ arg Z_t`. Then
`φ_t = c_u t + O(1)`, `c_u = −Im(u e^{−iθ})/π`.

v3: prop:natural-tail, l. 3183; l. 3239–3244 -/
theorem phase_linear_simple_asym {θ d : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) {c u : ℂ}
    {ε : ℝ → ℂ} {φ : ℝ → ℝ} {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hε : ContinuousOn ε (Ici t₁)) (hεb : ∀ t ≥ t₁, ‖ε t‖ ≤ 1) (hφ : ContinuousOn φ (Ici t₁))
    (hdet : ∀ t ≥ t₁,
      cexp (c - u / cexp (wt θ t) + (d / 2 : ℝ) * log (cexp (wt θ t)) + ε t) =
        ‖cexp (c - u / cexp (wt θ t) + (d / 2 : ℝ) * log (cexp (wt θ t)) + ε t)‖ *
          cexp (↑(Real.pi * φ t) * I)) :
    ∃ K, ∀ t ≥ t₁, |φ t - NaturalSOD.slope θ u * t| ≤ K := by
  have hπ := Real.pi_pos
  -- the explicit form of the exponent
  have hform : ∀ t > 0, c - u / cexp (wt θ t) + (d / 2 : ℝ) * log (cexp (wt θ t)) + ε t =
      c - u * (↑t * cexp (↑(-θ) * I)) + (d / 2 : ℝ) * wt θ t + ε t := by
    intro t ht
    have hlog : log (cexp (wt θ t)) = wt θ t :=
      Complex.log_exp (by simp [wt, hθ.1]) (by simp [wt, hθ.2.le])
    have hinv : (cexp (wt θ t))⁻¹ = ↑t * cexp (↑(-θ) * I) := by
      rw [← Complex.exp_neg, wt, neg_add, ← Complex.ofReal_neg, neg_neg, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log ht, Complex.ofReal_neg, neg_mul]
    rw [hlog, div_eq_mul_inv, hinv]
  set Λ : ℝ → ℂ := fun t ↦ c - u * (↑t * cexp (↑(-θ) * I)) + (d / 2 : ℝ) * wt θ t + ε t
    with hΛ_def
  have hΛc : ContinuousOn Λ (Ici t₁) := by
    have hlog : ContinuousOn (fun t : ℝ ↦ Real.log t) (Ici t₁) :=
      Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le ht₁ ht)
    have hw : ContinuousOn (fun t ↦ wt θ t) (Ici t₁) := by
      simp only [wt]
      exact (Complex.continuous_ofReal.comp_continuousOn hlog.neg).add continuousOn_const
    refine ((continuousOn_const.sub ?_).add (continuousOn_const.mul hw)).add hε
    exact continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
      continuousOn_id).mul continuousOn_const)
  have hIm : ∀ t ≥ t₁, |(Λ t).im - Real.pi * NaturalSOD.slope θ u * t| ≤
      |c.im| + |d / 2 * θ| + 1 := by
    intro t ht
    have him : (Λ t).im - Real.pi * NaturalSOD.slope θ u * t = c.im + d / 2 * θ + (ε t).im := by
      simp only [hΛ_def, NaturalSOD.slope, wt]
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re]
      field_simp
      ring
    rw [him]
    have h1 : |(ε t).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (hεb t ht)
    calc |c.im + d / 2 * θ + (ε t).im| ≤ |c.im + d / 2 * θ| + |(ε t).im| := abs_add_le _ _
      _ ≤ |c.im| + |d / 2 * θ| + 1 := by linarith [abs_add_le c.im (d / 2 * θ)]
  refine phase_bounded_of_exp hΛc hφ (fun t ht ↦ ?_) hIm
  have := hdet t ht
  rwa [hform t (lt_of_lt_of_le ht₁ ht)] at this

/-! ### The atom factor on Tau Ceti -/

section Atom

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [EssentiallySmall.{w} D]
  {ΛA : Type*} [AddCommGroup ΛA] {vA : TriangulatedK0.{w} D →+ ΛA}

/-- The slicing of `g • σ` (Tau Ceti's action of `GL2PlusCover`). -/
lemma slicing_smul (g : GL2PlusCover) (σ : StabilityCondition vA) :
    (g • σ).slicing = GL2PlusCover.phaseMapHom g • σ.slicing :=
  PreStabilityCondition.slicing_smul g σ.toPreStabilityCondition

/-- **The atom factor** `τ_t = w_t · (h̃_t · τ₀)`, `w_t = a(−log t + iθ)`, in Tau Ceti's
parametrization `l = i w_t/π` of the `ℂ`-action.

v3: prop:natural-tail, l. 3183 -/
noncomputable def atomPath (τ₀ : StabilityCondition vA) (h : ℝ → GL2PlusCover) (a θ : ℝ)
    (t : ℝ) : StabilityCondition vA :=
  (I * (↑a * wt θ t) / ↑Real.pi) +ᵥ (h t • τ₀)

lemma re_atom_param (a θ t : ℝ) : (I * (↑a * wt θ t) / ↑Real.pi).re = -(a * θ / Real.pi) := by
  simp only [wt, Complex.div_ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im]
  ring

/-- **`φ⁺_{τ_t}(B) = f_t(φ⁺_{τ₀}(B)) + aθ/π`**, `f_t` the phase map of `h̃_t`.

v3: prop:natural-tail, l. 3183; l. 3230–3233 -/
theorem atomPath_phiPlus (τ₀ : StabilityCondition vA) (h : ℝ → GL2PlusCover) (a θ t : ℝ)
    {B : D} (hB : ¬ IsZero B) :
    (atomPath τ₀ h a θ t).slicing.phiPlus B =
      (h t).phaseMap (τ₀.slicing.phiPlus B) + a * θ / Real.pi := by
  rw [atomPath, StabilityCondition.slicing_vadd, Slicing.shift_phiPlus _ _ hB, slicing_smul,
    Slicing.phiPlus_smul _ _ hB, GL2PlusCover.coe_phaseMapHom, re_atom_param]
  ring

/-- **`φ⁻_{τ_t}(B) = f_t(φ⁻_{τ₀}(B)) + aθ/π`**.

v3: prop:natural-tail, l. 3183; l. 3230–3233 -/
theorem atomPath_phiMinus (τ₀ : StabilityCondition vA) (h : ℝ → GL2PlusCover) (a θ t : ℝ)
    {B : D} (hB : ¬ IsZero B) :
    (atomPath τ₀ h a θ t).slicing.phiMinus B =
      (h t).phaseMap (τ₀.slicing.phiMinus B) + a * θ / Real.pi := by
  rw [atomPath, StabilityCondition.slicing_vadd, Slicing.shift_phiMinus _ _ hB, slicing_smul,
    Slicing.phiMinus_smul _ _ hB, GL2PlusCover.coe_phaseMapHom, re_atom_param]
  ring

lemma eventually_abs_le_of_tendsto {f : ℝ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    ∀ᶠ t in atTop, |f t| ≤ |L| + 1 := by
  filter_upwards [Metric.tendsto_nhds.1 hf 1 one_pos] with t ht
  rw [Real.dist_eq] at ht
  linarith [abs_sub_abs_le_abs_sub (f t) L]

/-- **The `τ_t`-phases are bounded for large `t`** when `h̃_t → h̃_∞`, at every object `B` (for a
zero object Tau Ceti's extreme phases are `0`).

v3: prop:natural-tail, l. 3183; l. 3233–3235 -/
theorem atomPath_phi_bounded (τ₀ : StabilityCondition vA) {h : ℝ → GL2PlusCover}
    {hInf : GL2PlusCover} (hh : Tendsto h atTop (𝓝 hInf)) (a θ : ℝ) (B : D) :
    ∃ L, ∀ᶠ t in atTop, |(atomPath τ₀ h a θ t).slicing.phiPlus B| ≤ L ∧
      |(atomPath τ₀ h a θ t).slicing.phiMinus B| ≤ L := by
  by_cases hB : IsZero B
  · exact ⟨0, Eventually.of_forall fun t ↦ by
      simp [Slicing.phiPlus_eq_zero_of_isZero _ hB, Slicing.phiMinus_eq_zero_of_isZero _ hB]⟩
  have hlim : ∀ x : ℝ, Tendsto (fun t ↦ (h t).phaseMap x + a * θ / Real.pi) atTop
      (𝓝 (hInf.phaseMap x + a * θ / Real.pi)) := fun x ↦
    ((GL2PlusCover.continuous_phaseMap_apply.tendsto (hInf, x)).comp
      (hh.prodMk_nhds tendsto_const_nhds)).add_const _
  obtain hp := eventually_abs_le_of_tendsto (hlim (τ₀.slicing.phiPlus B))
  obtain hm := eventually_abs_le_of_tendsto (hlim (τ₀.slicing.phiMinus B))
  refine ⟨max (|hInf.phaseMap (τ₀.slicing.phiPlus B) + a * θ / Real.pi| + 1)
    (|hInf.phaseMap (τ₀.slicing.phiMinus B) + a * θ / Real.pi| + 1), ?_⟩
  filter_upwards [hp, hm] with t h1 h2
  rw [atomPath_phiPlus _ _ _ _ _ hB, atomPath_phiMinus _ _ _ _ _ hB]
  exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩

end Atom

/-! ### Part (1): the gaps -/

lemma tendsto_of_eventually_linear_lower {f : ℝ → ℝ} {r C : ℝ} (hr : 0 < r)
    (h : ∀ᶠ t in atTop, r * t - C ≤ f t) : Tendsto f atTop atTop := by
  refine tendsto_atTop_mono' atTop h ?_
  simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-C)
    (tendsto_id.const_mul_atTop hr)

/-- The gaps of Prop. `prop:natural-tail` exceed `M`: with `E_0, …, E_{p−1}` before the atom
factor and `E_p, …, E_{n−1}` after it, `g_{a,j} = φ(E_j) − φ⁺_τ(i^!E_j)` (`j ≥ p`),
`g_{b,j} = φ⁻_τ(i^*E_j) − φ(E_j)` (`j < p`), `g_{c,ij} = φ(E_j) − φ(E_i)` (`i < j`).

v3: prop:natural-tail, l. 3183; l. 3249–3259 -/
def GapsExceed {n : ℕ} (p : ℕ) (φE Bp Bm : Fin n → ℝ) (M : ℝ) : Prop :=
  (∀ j : Fin n, p ≤ j.val → φE j - Bp j > M) ∧ (∀ j : Fin n, j.val < p → Bm j - φE j > M) ∧
    (∀ i j : Fin n, i < j → φE j - φE i > M)

/-- **The gaps diverge.** If `φ_t(E_j) = c_j t + O(1)`, the `τ_t`-phases of `i^!E_j`, `i^*E_j`
are bounded for large `t`, `c_j > 0` after the atom, `c_j < 0` before it, and `c` is increasing,
then every gap tends to `+∞` (each is at least `κ t − K`, `κ` the least slope difference).

v3: prop:natural-tail, l. 3183; l. 3249–3259 -/
theorem gaps_tendsto {n p : ℕ} (φE Bp Bm : ℝ → Fin n → ℝ) (c : Fin n → ℝ) {K t₁ : ℝ}
    (hφ : ∀ t ≥ t₁, ∀ j, |φE t j - c j * t| ≤ K)
    (hB : ∀ j, ∃ L, ∀ᶠ t in atTop, |Bp t j| ≤ L ∧ |Bm t j| ≤ L)
    (h_after : ∀ j : Fin n, p ≤ j.val → 0 < c j) (h_before : ∀ j : Fin n, j.val < p → c j < 0)
    (h_gap : ∀ i j : Fin n, i < j → c i < c j) :
    (∀ j : Fin n, p ≤ j.val → Tendsto (fun t ↦ φE t j - Bp t j) atTop atTop) ∧
    (∀ j : Fin n, j.val < p → Tendsto (fun t ↦ Bm t j - φE t j) atTop atTop) ∧
    (∀ i j : Fin n, i < j → Tendsto (fun t ↦ φE t j - φE t i) atTop atTop) := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨L, hL⟩ := hB j
    refine tendsto_of_eventually_linear_lower (h_after j hj) (C := K + L) ?_
    filter_upwards [hL, eventually_ge_atTop t₁] with t h1 ht
    have := (abs_le.1 (hφ t ht j)).1
    have := (abs_le.1 h1.1).2
    linarith
  · obtain ⟨L, hL⟩ := hB j
    refine tendsto_of_eventually_linear_lower (neg_pos.2 (h_before j hj)) (C := K + L) ?_
    filter_upwards [hL, eventually_ge_atTop t₁] with t h1 ht
    have := (abs_le.1 (hφ t ht j)).2
    have := (abs_le.1 h1.2).1
    linarith
  · refine tendsto_of_eventually_linear_lower (sub_pos.2 (h_gap i j hij)) (C := 2 * K) ?_
    filter_upwards [eventually_ge_atTop t₁] with t ht
    have := (abs_le.1 (hφ t ht j)).1
    have := (abs_le.1 (hφ t ht i)).2
    linarith

/-- **All gaps exceed any `M` for large `t`** ("choose `t₀` such that all gaps are at least
`3 + 2ε`").

v3: prop:natural-tail, l. 3183; l. 3257–3259 -/
theorem gaps_eventually {n p : ℕ} (φE Bp Bm : ℝ → Fin n → ℝ) (c : Fin n → ℝ) {K t₁ : ℝ}
    (hφ : ∀ t ≥ t₁, ∀ j, |φE t j - c j * t| ≤ K)
    (hB : ∀ j, ∃ L, ∀ᶠ t in atTop, |Bp t j| ≤ L ∧ |Bm t j| ≤ L)
    (h_after : ∀ j : Fin n, p ≤ j.val → 0 < c j) (h_before : ∀ j : Fin n, j.val < p → c j < 0)
    (h_gap : ∀ i j : Fin n, i < j → c i < c j) (M : ℝ) :
    ∀ᶠ t in atTop, GapsExceed p (φE t) (Bp t) (Bm t) M := by
  obtain ⟨ha, hb, hc⟩ := gaps_tendsto φE Bp Bm c hφ hB h_after h_before h_gap
  refine (eventually_all.2 fun j ↦ ?_).and ((eventually_all.2 fun j ↦ ?_).and
    (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_))
  · by_cases hj : p ≤ j.val
    · filter_upwards [(ha j hj).eventually_gt_atTop M] with t ht _ using ht
    · exact Eventually.of_forall fun t h ↦ absurd h hj
  · by_cases hj : j.val < p
    · filter_upwards [(hb j hj).eventually_gt_atTop M] with t ht _ using ht
    · exact Eventually.of_forall fun t h ↦ absurd h hj
  · by_cases hij : i < j
    · filter_upwards [(hc i j hij).eventually_gt_atTop M] with t ht _ using ht
    · exact Eventually.of_forall fun t h ↦ absurd h hij

/-- **The slope conditions for `𝔻_θ = ⟨𝒪(−1), 𝒜_X, 𝒪, 𝒪(1)⟩`**, `0 < θ < π/6`: the exceptional
objects `E_0 = 𝒪(−1)` (before the atom, `p = 1`), `E_1 = 𝒪`, `E_2 = 𝒪(1)` have slopes
`c = (c_{9ζ₃}, c_9, c_{9ζ₃²})` with `c_{9ζ₃} < 0 < c_9 < c_{9ζ₃²}`.

v3: prop:natural-tail, l. 3183; l. 3249–3257 -/
theorem fourfold_rates {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 6) :
    let c : Fin 3 → ℝ := ![NaturalSOD.slope θ (9 * NaturalSOD.zeta3), NaturalSOD.slope θ 9,
      NaturalSOD.slope θ (9 * NaturalSOD.zeta3 ^ 2)]
    (∀ j : Fin 3, 1 ≤ j.val → 0 < c j) ∧ (∀ j : Fin 3, j.val < 1 → c j < 0) ∧
      (∀ i j : Fin 3, i < j → c i < c j) := by
  intro c
  obtain ⟨s1, s2, s3⟩ := NaturalSOD.slopes h0 h1
  rw [NaturalSOD.slope_zero] at s1 s2
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases j <;> simp_all [c]
    linarith
  · fin_cases j <;> simp_all [c]
  · fin_cases i <;> fin_cases j <;> simp_all [c, Fin.lt_def] <;> linarith

/-- **The slope conditions for `𝔻^Y_θ = ⟨𝒪(−1), Ku(Y), 𝒪⟩`**, `T > 0`, `0 < θ < π`: the slopes of
`E_0 = 𝒪(−1)` (`u = −T`, before `Ku(Y)`) and `E_1 = 𝒪` (`u = T`) are `∓T sin θ/π`.

v3: prop:natural-tail, l. 3183; l. 3314–3323 -/
theorem threefold_rates {θ T : ℝ} (hT : 0 < T) (h0 : 0 < θ) (h1 : θ < Real.pi) :
    let c : Fin 2 → ℝ := ![NaturalSOD.slope θ ((-T : ℝ) : ℂ), NaturalSOD.slope θ (T : ℂ)]
    (∀ j : Fin 2, 1 ≤ j.val → 0 < c j) ∧ (∀ j : Fin 2, j.val < 1 → c j < 0) ∧
      (∀ i j : Fin 2, i < j → c i < c j) := by
  intro c
  have hs : ∀ x : ℝ, NaturalSOD.slope θ x = x * Real.sin θ / Real.pi := by
    intro x
    rw [NaturalSOD.slope, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hπ := Real.pi_pos
  have hp : 0 < T * Real.sin θ / Real.pi := by positivity
  have hc0 : c 0 = -(T * Real.sin θ / Real.pi) := by
    simp only [c, Matrix.cons_val_zero]; rw [hs]; ring
  have hc1 : c 1 = T * Real.sin θ / Real.pi := by
    simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hs]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases j
    · simp at hj
    · change 0 < c 1; rw [hc1]; exact hp
  · fin_cases j
    · change c 0 < 0; rw [hc0]; linarith
    · simp at hj
  · fin_cases i <;> fin_cases j <;> simp at hij
    change c 0 < c 1; rw [hc0, hc1]; linarith

section Entry

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [EssentiallySmall.{w} D]
  {ΛA : Type*} [AddCommGroup ΛA] {vA : TriangulatedK0.{w} D →+ ΛA}

/-- **Prop. `prop:natural-tail`(1), the gaps and the entry inequalities.** For the atom factor
`τ_t = atomPath τ₀ h̃ a θ t` (`h̃_t → h̃_∞`), objects `i^!E_j` (`shriek j`) and `i^*E_j`
(`star j`) of the atom category, and exceptional phases `φ_t(E_j) = c_j t + O(1)` satisfying the
slope conditions: for every `M` all gaps exceed `M` for large `t`, and the inequalities (a)–(c)
of Prop. `prop:entry-criterion` hold for large `t`.

v3-note: Model on Tau Ceti stability conditions; the exceptional phase rates are the
hypothesis `hφ` (from `phase_linear_simple_asym` and eq. `eq:simple-asym`), and `τ₀`, `h̃` are
parameters (BLMS, Lemma `lem:zero-sector`).

v3: prop:natural-tail, l. 3183 -/
theorem natural_tail_entry {n p : ℕ} (τ₀ : StabilityCondition vA) {h : ℝ → GL2PlusCover}
    {hInf : GL2PlusCover} (hh : Tendsto h atTop (𝓝 hInf)) (a θ : ℝ) (shriek star : Fin n → D)
    (φE : ℝ → Fin n → ℝ) (c : Fin n → ℝ) {K t₁ : ℝ}
    (hφ : ∀ t ≥ t₁, ∀ j, |φE t j - c j * t| ≤ K)
    (h_after : ∀ j : Fin n, p ≤ j.val → 0 < c j) (h_before : ∀ j : Fin n, j.val < p → c j < 0)
    (h_gap : ∀ i j : Fin n, i < j → c i < c j) (dmin : Fin n → Fin n → ℤ) :
    (∀ M, ∀ᶠ t in atTop, GapsExceed p (φE t)
      (fun j ↦ (atomPath τ₀ h a θ t).slicing.phiPlus (shriek j))
      (fun j ↦ (atomPath τ₀ h a θ t).slicing.phiMinus (star j)) M) ∧
    ∀ᶠ t in atTop,
      (∀ j : Fin n, p ≤ j.val → φE t j > (atomPath τ₀ h a θ t).slicing.phiPlus (shriek j) + 2) ∧
      (∀ j : Fin n, j.val < p → φE t j < (atomPath τ₀ h a θ t).slicing.phiMinus (star j) - 2) ∧
      (∀ i j : Fin n, i < j → φE t j - φE t i > 2 - dmin i j) := by
  have hB : ∀ j, ∃ L, ∀ᶠ t in atTop,
      |(atomPath τ₀ h a θ t).slicing.phiPlus (shriek j)| ≤ L ∧
      |(atomPath τ₀ h a θ t).slicing.phiMinus (star j)| ≤ L := by
    intro j
    obtain ⟨L₁, h₁⟩ := atomPath_phi_bounded τ₀ hh a θ (shriek j)
    obtain ⟨L₂, h₂⟩ := atomPath_phi_bounded τ₀ hh a θ (star j)
    exact ⟨max L₁ L₂, by filter_upwards [h₁, h₂] with t ht₁ ht₂ using
      ⟨ht₁.1.trans (le_max_left _ _), ht₂.2.trans (le_max_right _ _)⟩⟩
  obtain ⟨ha, hb, hc⟩ := gaps_tendsto φE _ _ c hφ hB h_after h_before h_gap
  exact ⟨gaps_eventually φE _ _ c hφ hB h_after h_before h_gap,
    K3Atoms.Gluing.entry_eventually φE _ _ dmin ha hb hc⟩

/-- **Prop. `prop:natural-tail`(1), `Hom^{≤1}`-vanishing.** If at each `t` the homological
environment of the four factors is an `EntryEnv` (`V t`, cited: adjunctions, the strong
exceptional collection, phase vanishing) whose phase data are those of the path, then
`Hom^{≤1}(𝒜_i, 𝒜_j) = 0` for `i < j` and all large `t`.

v3: prop:natural-tail, l. 3183; l. 3261–3275 -/
theorem natural_tail_orthLe {n p : ℕ} (τ₀ : StabilityCondition vA) {h : ℝ → GL2PlusCover}
    {hInf : GL2PlusCover} (hh : Tendsto h atTop (𝓝 hInf)) (a θ : ℝ) (shriek star : Fin n → D)
    (φE : ℝ → Fin n → ℝ) (c : Fin n → ℝ) {K t₁ : ℝ}
    (hφ : ∀ t ≥ t₁, ∀ j, |φE t j - c j * t| ≤ K)
    (h_after : ∀ j : Fin n, p ≤ j.val → 0 < c j) (h_before : ∀ j : Fin n, j.val < p → c j < 0)
    (h_gap : ∀ i j : Fin n, i < j → c i < c j) (dmin : Fin n → Fin n → ℤ)
    (V : ℝ → K3Atoms.Gluing.EntryEnv.{u} n) (hp : ∀ t, (V t).p = p) (hd : ∀ t, (V t).dmin = dmin)
    (hphi : ∀ t, (V t).phi = φE t)
    (hshriek : ∀ t j, (V t).phiPlus ((V t).shriek j) =
      (atomPath τ₀ h a θ t).slicing.phiPlus (shriek j))
    (hstar : ∀ t j, (V t).phiMinus ((V t).star j) =
      (atomPath τ₀ h a θ t).slicing.phiMinus (star j)) :
    ∀ᶠ t in atTop, (V t).OrthHypLe := by
  have hB : ∀ j, ∃ L, ∀ᶠ t in atTop,
      |(atomPath τ₀ h a θ t).slicing.phiPlus (shriek j)| ≤ L ∧
      |(atomPath τ₀ h a θ t).slicing.phiMinus (star j)| ≤ L := by
    intro j
    obtain ⟨L₁, h₁⟩ := atomPath_phi_bounded τ₀ hh a θ (shriek j)
    obtain ⟨L₂, h₂⟩ := atomPath_phi_bounded τ₀ hh a θ (star j)
    exact ⟨max L₁ L₂, by filter_upwards [h₁, h₂] with t ht₁ ht₂ using
      ⟨ht₁.1.trans (le_max_left _ _), ht₂.2.trans (le_max_right _ _)⟩⟩
  obtain ⟨ha, hb, hc⟩ := gaps_tendsto φE _ _ c hφ hB h_after h_before h_gap
  refine K3Atoms.Gluing.entry_orthLe_eventually V p hp dmin hd (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    (fun i j hij ↦ ?_)
  · simpa only [hphi, hshriek] using ha j hj
  · simpa only [hphi, hstar] using hb j hj
  · simpa only [hphi] using hc i j hij

/-- **Prop. `prop:natural-tail`(1), strong gluability.** If gaps exceeding `M` give strong
gluability of the four factor conditions at `t` (the window estimate of [HLJR, Def. 3.7], cited,
with `M = 3 + 2ε`), the factor conditions are strongly gluable for all large `t`.

v3: prop:natural-tail, l. 3183; l. 3283–3285 -/
theorem natural_tail_gluable {n p : ℕ} (τ₀ : StabilityCondition vA) {h : ℝ → GL2PlusCover}
    {hInf : GL2PlusCover} (hh : Tendsto h atTop (𝓝 hInf)) (a θ : ℝ) (shriek star : Fin n → D)
    (φE : ℝ → Fin n → ℝ) (c : Fin n → ℝ) {K t₁ : ℝ}
    (hφ : ∀ t ≥ t₁, ∀ j, |φE t j - c j * t| ≤ K)
    (h_after : ∀ j : Fin n, p ≤ j.val → 0 < c j) (h_before : ∀ j : Fin n, j.val < p → c j < 0)
    (h_gap : ∀ i j : Fin n, i < j → c i < c j) (Gl : ℝ → Prop) (M : ℝ)
    (hwin : ∀ t, GapsExceed p (φE t) (fun j ↦ (atomPath τ₀ h a θ t).slicing.phiPlus (shriek j))
      (fun j ↦ (atomPath τ₀ h a θ t).slicing.phiMinus (star j)) M → Gl t) :
    ∀ᶠ t in atTop, Gl t :=
  ((natural_tail_entry τ₀ hh a θ shriek star φE c hφ h_after h_before h_gap
    (fun _ _ ↦ 0)).1 M).mono hwin

end Entry

/-! ### Part (2): quasi-convergence -/

section QC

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

/-- **Prop. `prop:natural-tail`(2).** A glued path whose factor conditions are
`zᵢ(t) · (h̃ᵢ,t · σᵢ)`, with continuous `h̃ᵢ,t → h̃ᵢ,∞` in `GL2PlusCover`, is quasi-convergent
and induces `⟨𝒞₁, …, 𝒞ₙ⟩`, given [HLJR, Thm 3.15] for the HLJR path of the `h̃ᵢ,∞ · σᵢ` with the
same `zᵢ`. The factor paths `h̃ᵢ,t · σᵢ` are continuous and converge to `h̃ᵢ,∞ · σᵢ` by the
continuity of the action of Bridgeland, Lemma 8.2 (`instContinuousSMulGL2PlusCover`). For the
natural tail: `σ_{𝒜_X} = τ₀`, `h̃_{𝒜_X,t} = h̃_t`, `z_{𝒜_X} = w_t`, and `h̃ = 1`,
`zₖ(t) = log Z_t(𝒪(k))` on the exceptional factors.

v3-note: Model on Tau Ceti stability conditions; the gluing map, [HLJR, Lemma 3.8] and the
conclusions of [HLJR, Thm 3.15] are hypotheses (`K3Atoms.QcPerturb.Gluing`, `HLJRPath`), as is
the continuity of the glued path ([CP, Thm 4.3]); the continuity of `g ↦ g • σᵢ` (the
action of Bridgeland, Lemma 8.2) is proved (`K3Atoms.TauCeti.GL2PlusAction`). `zᵢ` is in Tau
Ceti's parametrization `l = i z/π`.

v3: prop:natural-tail, l. 3183; l. 3298–3312 -/
theorem natural_tail_qc (G : Gluing v vi ι) (σ₀ : ∀ i, StabilityCondition (vi i))
    (h : Fin n → ℝ → GL2PlusCover) (hInf : Fin n → GL2PlusCover)
    (hh : ∀ i, Tendsto (h i) atTop (𝓝 (hInf i))) (hcont_h : ∀ i, Continuous (h i))
    (z : Fin n → ℝ → ℂ) (hz : ∀ i, Continuous (z i))
    (hljr : G.HLJRPath (fun i ↦ hInf i • σ₀ i) z)
    (hgl : ∀ᶠ t in atTop, G.Gluable fun i ↦ z i t +ᵥ (h i t • σ₀ i))
    (hcont : ∃ t₀, ContinuousOn (G.path z fun i t ↦ h i t • σ₀ i) (Ici t₀)) :
    (ofPath (G.path z fun i t ↦ h i t • σ₀ i)).QuasiConvergent ∧
      (ofPath (G.path z fun i t ↦ h i t • σ₀ i)).InducesSOD fun i ↦ (ι i).essImage :=
  let d : G.QcPerturbData :=
    { σ₀ := fun i ↦ hInf i • σ₀ i
      z := z
      σ' := fun i t ↦ h i t • σ₀ i
      hljr := hljr
      continuous_z := hz
      continuous_σ' := fun i ↦ (hcont_h i).smul continuous_const
      tendsto_σ' := fun i ↦ (hh i).smul tendsto_const_nhds
      gluable := hgl
      continuousOn := hcont }
  d.qc_perturb

end QC

/-- `Im(−u e^{−iθ}) = π c_u`. -/
lemma im_neg_mul_exp (θ : ℝ) (u : ℂ) :
    (-u * cexp (↑(-θ) * I)).im = Real.pi * NaturalSOD.slope θ u := by
  have hπ := Real.pi_pos
  rw [NaturalSOD.slope, neg_mul, Complex.neg_im]
  field_simp

/-- **The sign condition of [HLJR, Thm 3.15] for `𝔻_θ`**, `0 < θ < π/6`: the leading
coefficients `ℓ = −u e^{−iθ}` of `z_{−1}, z_{𝒜_X}, z_0, z_1` (`u = 9ζ₃, 0, 9, 9ζ₃²`) satisfy
`Im(ℓ_k − ℓ_j) = π(c_{u_k} − c_{u_j}) > 0` for `j < k`, so the directions of the pairwise
differences `z_k − z_j = (ℓ_k − ℓ_j) t + O(log t)` converge to points of the open upper
half-plane.

v3: prop:natural-tail, l. 3183; l. 3305–3311 -/
theorem fourfold_directions {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 6) :
    let u : Fin 4 → ℂ := ![9 * NaturalSOD.zeta3, 0, 9, 9 * NaturalSOD.zeta3 ^ 2]
    ∀ j k : Fin 4, j < k → 0 < (-u k * cexp (↑(-θ) * I) - -u j * cexp (↑(-θ) * I)).im := by
  intro u j k hjk
  have hπ := Real.pi_pos
  rw [Complex.sub_im, im_neg_mul_exp, im_neg_mul_exp, ← mul_sub]
  apply mul_pos hπ
  obtain ⟨s1, s2, s3⟩ := NaturalSOD.slopes h0 h1
  fin_cases j <;> fin_cases k <;> simp_all [u, Fin.lt_def] <;> linarith

/-- **The sign condition of [HLJR, Thm 3.15] for `𝔻^Y_θ`**, `T > 0`, `0 < θ < π`
(`u = −T, 0, T` for `𝒪(−1), Ku(Y), 𝒪`).

v3: prop:natural-tail, l. 3183; l. 3314–3323 -/
theorem threefold_directions {θ T : ℝ} (hT : 0 < T) (h0 : 0 < θ) (h1 : θ < Real.pi) :
    let u : Fin 3 → ℂ := ![(-T : ℝ), 0, (T : ℝ)]
    ∀ j k : Fin 3, j < k → 0 < (-u k * cexp (↑(-θ) * I) - -u j * cexp (↑(-θ) * I)).im := by
  intro u j k hjk
  have hπ := Real.pi_pos
  rw [Complex.sub_im, im_neg_mul_exp, im_neg_mul_exp, ← mul_sub]
  apply mul_pos hπ
  have hs : ∀ x : ℝ, NaturalSOD.slope θ x = x * Real.sin θ / Real.pi := by
    intro x
    rw [NaturalSOD.slope, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have e0 : NaturalSOD.slope θ 0 = 0 := NaturalSOD.slope_zero θ
  have hs' : NaturalSOD.slope θ (-(T : ℂ)) = -(T * Real.sin θ / Real.pi) := by
    have := hs (-T); push_cast at this; rw [this]; ring
  have hp : 0 < T * Real.sin θ / Real.pi := by positivity
  have hc : ∀ j, NaturalSOD.slope θ (u j) =
      ![-(T * Real.sin θ / Real.pi), 0, T * Real.sin θ / Real.pi] j := by
    intro j; fin_cases j <;> simp [u, hs, hs', e0]
  rw [hc, hc]
  fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;> linarith

end K3Atoms.NaturalTail
