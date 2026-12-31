module

public import Mathlib
public import K3Atoms.DetTSystem

/-!
# The winding number `n` of Cor. `cor:det-golden` and the special values at `a = 0`

Supports, in arXiv:2608.12191 (v3), the second proof of `n = 0` in
Cor. `cor:det-golden` (criterion (W)) and the special values `D(0)`, `ζ_D(1)` of
§`subsec:det-zeta`.

## Criterion (W)

Let `L` be a continuous logarithm of `D` on `[0, a₁]` and `ϑ` a continuous argument with
`ϑ(0) = π/10`. The integer `n` of Cor. `cor:det-golden` is defined by
`Im L(0) = π/10 + 2πn`. Then `Im L = ϑ + 2πn` on all of `[0, a₁]` (`ArgLog.exists_int`,
`ArgLog.im_L_eq`), and if `|Im L(a₁) − Y − π/10| ≤ ε` (the Liouville–Green bound, `Y` the
imaginary part of the leading period) and `|ϑ(a₁) − Y − π/10| < π − ε` (criterion (W)), then
`n = 0` (`ArgLog.n_eq_zero`).

The certified instance (`ArgLog.n_eq_zero_certified`) takes `a₁ = 20`, the enclosure
`|ϑ(20) − Y − π/10| ≤ 0.01`, `V ≤ V̄ = 4.23408` and `ε = 5V·20^{−5/4}`; the two elementary
inequalities `20^{5/4} > 5V̄` and `π − 5V̄·20^{−5/4} > 2.64` are proved here
(`five_Vbar_lt`, `pi_sub_gt`). The existence of `L` on `[0, 20]` is the zero-freeness of `D`
on `[0, ∞)`: on `(0, ∞)` it follows from the zero data
(`K3Atoms.ZetaReflection.ZeroData.ne_zero_pos`), or for `a ≥ 2.372` from
Lemma `lem:det-lg-eff`; the continuous logarithm and argument are the input structure `ArgLog`.

The existing Lean proof of Cor. `cor:det-golden` (`det_log2_golden_of_lg_no_sec`) obtains
`ζ_D'(0) = −log φ` from the zero data directly; the present module formalizes the independent
criterion (W).

## Special values

* `SibuyaCauchy.D_zero_eq_D00`: Sibuya's value equals `4cos(π/5)e^{iπ/10}` (eq. `eq:det-D0`),
  hence `Im D(0) = 1`, `|D(0)| = 1 + √5`, `arg D(0) = π/10`;
* `SibuyaCauchy.logDeriv_zero_mem_line`: `D′(0)/D(0) ∈ e^{iπ/5} ℝ` from the reflection of the
  Cauchy model;
* `zeta_one_mem_line`: `ζ_D(1) ∈ e^{iπ/5} ℝ` from the reflection of the zeta function
  (eq. `eq:det-zeta-real`).
-/

@[expose] public section

open Complex Set ComplexConjugate K3Atoms.SpecialValues K3Atoms.ZetaReflection
open scoped Real

namespace K3Atoms.DetTSystem

/-! ### Special values at `a = 0` -/

/-- **eq. `eq:det-D0` for the Cauchy model**: `D(0) = 4cos(π/5)e^{iπ/10}`.

v3: beyond (cf. eq:det-D0, l. 5658) -/
theorem SibuyaCauchy.D_zero_eq_D00 (S : SibuyaCauchy) : S.D 0 = D00 := by
  rw [S.D_zero, one_add_omega_mul_wronskian]

/-- `Im D(0) = 1` for the Cauchy model.

v3: beyond (cf. eq:det-D0, l. 5658) -/
theorem SibuyaCauchy.im_D_zero (S : SibuyaCauchy) : (S.D 0).im = 1 := by
  rw [S.D_zero_eq_D00, im_D00]

/-- `|D(0)| = 1 + √5` for the Cauchy model.

v3: beyond (cf. eq:det-D0, l. 5658) -/
theorem SibuyaCauchy.norm_D_zero (S : SibuyaCauchy) : ‖S.D 0‖ = 1 + √5 := by
  rw [S.D_zero_eq_D00, norm_D00]

/-- `arg D(0) = π/10` for the Cauchy model.

v3: beyond (cf. eq:det-D0, l. 5658) -/
theorem SibuyaCauchy.arg_D_zero (S : SibuyaCauchy) : arg (S.D 0) = π / 10 := by
  rw [S.D_zero_eq_D00, arg_D00]

theorem SibuyaCauchy.D_zero_ne_zero (S : SibuyaCauchy) : S.D 0 ≠ 0 := by
  intro h
  have h1 := S.norm_D_zero
  rw [h, norm_zero] at h1
  have : (0 : ℝ) < 1 + √5 := by positivity
  linarith

/-- **`D′(0)/D(0) ∈ e^{iπ/5} ℝ`** for the Cauchy model, from its reflection
(Lemma `lem:det-reflection`); this is the value `ζ_D(1)` of §`subsec:det-zeta`.

v3: beyond (cf. lem:det-reflection, l. 5432; eq:det-zeta-real, l. 5708) -/
theorem SibuyaCauchy.logDeriv_zero_mem_line (S : SibuyaCauchy) {d : ℂ}
    (hd : HasDerivAt S.D d 0) : ∃ r : ℝ, d / S.D 0 = r * e10 ^ 2 :=
  (reflection_logDeriv_at_zero S.D hd S.reflection S.D_zero_ne_zero).2

/-- **`ζ_D(1) ∈ e^{iπ/5} ℝ`** (eq. `eq:det-zeta-real`) from the reflection
`ζ_D(s) = ω^s conj ζ_D(s̄)` of the continued zeta function at `s = 1`.

v3: beyond (cf. eq:det-zeta-real, l. 5708) -/
theorem zeta_one_mem_line {ι : Type*} {Z : ZeroData ι} {ζc : ℂ → ℂ}
    (C : ZetaContinuation Z ζc) : ∃ r : ℝ, ζc 1 = r * e10 ^ 2 := by
  refine (eq_sq_mul_conj_iff (norm_e10_pow 2)).mp ?_
  rw [← pow_mul, show 2 * 2 = 4 by rfl, ← omega_eq, ← omegaPow_one]
  exact C.zeta_refl_one

/-! ### Criterion (W) -/

/-- If `|2πn| < π` for an integer `n`, then `n = 0`. -/
theorem int_eq_zero_of_abs_lt {n : ℤ} (h : |2 * π * n| < π) : n = 0 := by
  by_contra hne
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h
  nlinarith [Real.pi_pos]

/-- No integer equals another integer plus `1/2`. -/
theorem int_ne_add_half (a b : ℤ) : (a : ℝ) ≠ b + 1 / 2 := by
  intro h
  have h1 : ((a - b : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
  have h2 : (0 : ℤ) < a - b := by
    have : (0 : ℝ) < ((a - b : ℤ) : ℝ) := by rw [h1]; norm_num
    exact_mod_cast this
  have h3 : a - b < (1 : ℤ) := by
    have : ((a - b : ℤ) : ℝ) < 1 := by rw [h1]; norm_num
    exact_mod_cast this
  omega

/-- An integer-valued continuous function on `[0, a₁]` is constant. -/
theorem eq_of_continuousOn_int {a₁ : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 a₁))
    (hk : ∀ t ∈ Icc 0 a₁, ∃ m : ℤ, g t = m) {t : ℝ} (ht : t ∈ Icc 0 a₁) : g t = g 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 a₁ := ⟨le_rfl, ht.1.trans ht.2⟩
  obtain ⟨m0, hm0⟩ := hk 0 h0
  obtain ⟨mt, hmt⟩ := hk t ht
  rcases lt_trichotomy m0 mt with hlt | heq | hgt
  · have hv : (m0 : ℝ) + 1 / 2 ∈ Icc (g 0) (g t) := by
      rw [hm0, hmt]
      have : (m0 : ℝ) + 1 ≤ mt := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨s, hs, hgs⟩ := isPreconnected_Icc.intermediate_value h0 ht hg hv
    obtain ⟨ms, hms⟩ := hk s hs
    exact absurd (hms ▸ hgs) (int_ne_add_half ms m0)
  · rw [hm0, hmt, heq]
  · have hv : (mt : ℝ) + 1 / 2 ∈ Icc (g t) (g 0) := by
      rw [hm0, hmt]
      have : (mt : ℝ) + 1 ≤ m0 := by exact_mod_cast hgt
      constructor <;> linarith
    obtain ⟨s, hs, hgs⟩ := isPreconnected_Icc.intermediate_value ht h0 hg hv
    obtain ⟨ms, hms⟩ := hk s hs
    exact absurd (hms ▸ hgs) (int_ne_add_half ms mt)

/-- If `e^L = |e^L| e^{iθ}`, then `Im L = θ + 2πm` for an integer `m`. -/
theorem exists_int_of_exp_eq {L : ℂ} {θ : ℝ} (h : exp L = ‖exp L‖ * exp (θ * I)) :
    ∃ m : ℤ, L.im = θ + 2 * π * m := by
  have h2 : exp L = exp (L.re + θ * I) := by
    rw [exp_add, ← ofReal_exp, ← Complex.norm_exp]
    exact h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

/-- **A continuous logarithm `L` and a continuous argument `ϑ` of `D` on `[0, a₁]`**
(Cor. `cor:det-golden`, criterion (W)). Both exist when `D` has no zero on `[0, a₁]`: on
`(0, ∞)` this follows from the zero data, for `a ≥ 2.372` also from Lemma `lem:det-lg-eff`,
and `D(0) ≠ 0` is eq. `eq:det-D0`. Here the pair is the input.

v3: beyond (cf. cor:det-golden, l. 5824) -/
structure ArgLog (D : ℂ → ℂ) (a₁ : ℝ) where
  /-- The continuous logarithm of `D` on `[0, a₁]`. -/
  L : ℝ → ℂ
  /-- The continuous argument of `D` on `[0, a₁]`. -/
  θ : ℝ → ℝ
  contL : ContinuousOn L (Icc 0 a₁)
  contθ : ContinuousOn θ (Icc 0 a₁)
  exp_L : ∀ t ∈ Icc 0 a₁, exp (L t) = D t
  arg_θ : ∀ t ∈ Icc 0 a₁, D t = ‖D t‖ * exp (θ t * I)

namespace ArgLog

variable {D : ℂ → ℂ} {a₁ : ℝ} (A : ArgLog D a₁)

/-- **`Im L = ϑ + 2πn` on `[0, a₁]`** for one integer `n`.

v3: beyond (cf. cor:det-golden, l. 5824) -/
theorem exists_int : ∃ n : ℤ, ∀ t ∈ Icc 0 a₁, (A.L t).im = A.θ t + 2 * π * n := by
  have hm : ∀ t ∈ Icc 0 a₁, ∃ m : ℤ, (A.L t).im = A.θ t + 2 * π * m := fun t ht ↦
    exists_int_of_exp_eq (by rw [A.exp_L t ht]; exact A.arg_θ t ht)
  set g : ℝ → ℝ := fun t ↦ ((A.L t).im - A.θ t) / (2 * π) with hg
  have hpi : (2 * π) ≠ 0 := by positivity
  have hgc : ContinuousOn g (Icc 0 a₁) :=
    ((continuous_im.comp_continuousOn A.contL).sub A.contθ).div_const _
  have hgk : ∀ t ∈ Icc 0 a₁, ∃ m : ℤ, g t = m := fun t ht ↦ by
    obtain ⟨m, hm⟩ := hm t ht
    exact ⟨m, by rw [hg]; simp only; rw [hm]; field_simp; ring⟩
  by_cases ha : 0 ≤ a₁
  · obtain ⟨n, hn⟩ := hgk 0 ⟨le_rfl, ha⟩
    refine ⟨n, fun t ht ↦ ?_⟩
    have h1 := eq_of_continuousOn_int hgc hgk ht
    rw [hn, hg] at h1
    simp only at h1
    field_simp at h1
    linarith
  · refine ⟨0, fun t ht ↦ absurd (ht.1.trans ht.2) ha⟩

/-- **The winding integer is the integer `n` of Cor. `cor:det-golden`**: if
`Im L(0) = π/10 + 2πn` and `ϑ(0) = π/10`, then `Im L = ϑ + 2πn` on `[0, a₁]`.

v3: beyond (cf. cor:det-golden, l. 5824) -/
theorem im_L_eq (ha : 0 ≤ a₁) {n : ℤ} (hL0 : (A.L 0).im = π / 10 + 2 * π * n)
    (hθ0 : A.θ 0 = π / 10) : ∀ t ∈ Icc 0 a₁, (A.L t).im = A.θ t + 2 * π * n := by
  obtain ⟨n', hn'⟩ := A.exists_int
  have h0 := hn' 0 ⟨le_rfl, ha⟩
  rw [hL0, hθ0] at h0
  have hnn : n' = n := by
    have h1 : |2 * π * ((n' - n : ℤ) : ℝ)| < π := by
      push_cast; rw [show 2 * π * ((n' : ℝ) - n) = 0 by linarith, abs_zero]; positivity
    linarith [int_eq_zero_of_abs_lt h1]
  rw [← hnn]; exact hn'

/-- **Criterion (W) implies `n = 0`** (Cor. `cor:det-golden`): with `Im L(0) = π/10 + 2πn`,
`ϑ(0) = π/10`, the Liouville–Green bound `|Im L(a₁) − Y − π/10| ≤ ε` and (W)
`|ϑ(a₁) − Y − π/10| < π − ε`, one has `n = 0`, hence `Im L(0) = π/10`.

v3: beyond (cf. cor:det-golden, l. 5824) -/
theorem n_eq_zero (ha : 0 ≤ a₁) {n : ℤ} (hL0 : (A.L 0).im = π / 10 + 2 * π * n)
    (hθ0 : A.θ 0 = π / 10) {Y ε : ℝ} (hlg : |(A.L a₁).im - Y - π / 10| ≤ ε)
    (hW : |A.θ a₁ - Y - π / 10| < π - ε) : n = 0 := by
  have h := A.im_L_eq ha hL0 hθ0 a₁ ⟨ha, le_rfl⟩
  refine int_eq_zero_of_abs_lt ?_
  have : 2 * π * n = ((A.L a₁).im - Y - π / 10) - (A.θ a₁ - Y - π / 10) := by linarith
  rw [this]
  calc _ ≤ |(A.L a₁).im - Y - π / 10| + |A.θ a₁ - Y - π / 10| := abs_sub _ _
    _ < ε + (π - ε) := by linarith
    _ = π := by ring

end ArgLog

/-! ### The certified constants of criterion (W) -/

/-- `20^{1/4} > 2.114`. -/
theorem quarter_rpow_twenty_gt : (2.114 : ℝ) < (20 : ℝ) ^ (1 / 4 : ℝ) := by
  calc (2.114 : ℝ) = ((2.114 : ℝ) ^ 4) ^ (((4 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
    _ < (20 : ℝ) ^ (((4 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_lt_rpow (by positivity) (by norm_num) (by positivity)
    _ = (20 : ℝ) ^ (1 / 4 : ℝ) := by norm_num

/-- `20^{5/4} > 42.28`.

v3: beyond (cf. cor:det-golden, l. 5824) -/
theorem rpow_twenty_gt : (42.28 : ℝ) < (20 : ℝ) ^ (5 / 4 : ℝ) := by
  rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  linarith [quarter_rpow_twenty_gt]

/-- **`20^{5/4} > 5V̄`** with `V̄ = 4.23408` (Lemma `lem:det-lg-eff`): the hypothesis
`a₁^{5/4} > 5V` of criterion (W) at `a₁ = 20`.

v3: beyond (cf. cor:det-golden, l. 5824; lem:det-lg-eff, l. 9169) -/
theorem five_Vbar_lt : 5 * (4.23408 : ℝ) < (20 : ℝ) ^ (5 / 4 : ℝ) := by
  linarith [rpow_twenty_gt]

/-- **`π − 5V̄·20^{−5/4} > 2.64`**, the margin of criterion (W) at `a₁ = 20`.

v3: beyond (cf. cor:det-golden, l. 5824) -/
theorem pi_sub_gt : (2.64 : ℝ) < π - 5 * 4.23408 * (20 : ℝ) ^ (-(5 / 4) : ℝ) := by
  rw [Real.rpow_neg (by norm_num)]
  have hx := rpow_twenty_gt
  have hpos : (0 : ℝ) < (20 : ℝ) ^ (5 / 4 : ℝ) := by linarith
  have h : 5 * 4.23408 * ((20 : ℝ) ^ (5 / 4 : ℝ))⁻¹ < 0.5008 := by
    rw [mul_inv_lt_iff₀ hpos]; nlinarith
  linarith [Real.pi_gt_d4]

namespace ArgLog

variable {D : ℂ → ℂ} (A : ArgLog D 20)

/-- **`n = 0` from the certified inputs** (Cor. `cor:det-golden`, second proof): the
Liouville–Green bound `|Im L(20) − Y − π/10| ≤ 5V·20^{−5/4}` (eq. `eq:lg-log`) with
`V ≤ V̄ = 4.23408` (Lemma `lem:det-lg-eff`), and the certified enclosure
`|ϑ(20) − Y − π/10| ≤ 0.01`, give `n = 0`.

v3: beyond (cf. cor:det-golden, l. 5824; lem:det-lg-eff, l. 9169) -/
theorem n_eq_zero_certified {n : ℤ} (hL0 : (A.L 0).im = π / 10 + 2 * π * n)
    (hθ0 : A.θ 0 = π / 10) {Y V : ℝ} (hV : V ≤ 4.23408)
    (hlg : |(A.L 20).im - Y - π / 10| ≤ 5 * V * (20 : ℝ) ^ (-(5 / 4) : ℝ))
    (hW : |A.θ 20 - Y - π / 10| ≤ 0.01) : n = 0 := by
  refine A.n_eq_zero (by norm_num) hL0 hθ0 hlg (lt_of_le_of_lt hW ?_)
  have hp : (0 : ℝ) ≤ (20 : ℝ) ^ (-(5 / 4) : ℝ) := by positivity
  have : 5 * V * (20 : ℝ) ^ (-(5 / 4) : ℝ) ≤ 5 * 4.23408 * (20 : ℝ) ^ (-(5 / 4) : ℝ) := by
    gcongr
  linarith [pi_sub_gt]

end ArgLog


/-- **A continuous logarithm of a nonvanishing continuous function on `[0, a₁]`** with a
prescribed value at `0`, by path lifting through the covering `exp : ℂ → ℂ∖{0}`
(`Complex.isCoveringMap_exp`, `IsCoveringMap.exists_path_lifts`).

v3: beyond (cf. cor:det-golden, l. 5824) -/
theorem exists_continuous_log {f : ℝ → ℂ} {a₁ : ℝ} (ha : 0 < a₁) (hf : ContinuousOn f (Icc 0 a₁))
    (hne : ∀ t ∈ Icc 0 a₁, f t ≠ 0) {e₀ : ℂ} (he : exp e₀ = f 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ L 0 = e₀ ∧ ∀ t ∈ Icc 0 a₁, exp (L t) = f t := by
  have hmap : ∀ s : unitInterval, a₁ * (s : ℝ) ∈ Icc 0 a₁ := fun s ↦
    ⟨mul_nonneg ha.le s.2.1, by nlinarith [s.2.2, s.2.1]⟩
  let γ : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun s ↦ ⟨f (a₁ * s), hne _ (hmap s)⟩,
      (hf.comp_continuous (by fun_prop) hmap).subtype_mk _⟩
  obtain ⟨Γ, hΓ, hΓ0⟩ := Complex.isCoveringMap_exp.exists_path_lifts γ e₀
    (by apply Subtype.ext; simp [γ, he])
  refine ⟨fun t ↦ Γ (Set.projIcc 0 1 zero_le_one (t / a₁)), ?_, ?_, ?_⟩
  · exact Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const _))
  · simp only [zero_div, Set.projIcc_left]; exact hΓ0
  · intro t ht
    have h1 := congrArg Subtype.val (congrFun hΓ (Set.projIcc 0 1 zero_le_one (t / a₁)))
    have hmem : t / a₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 ha.le, (div_le_one ha).2 ht.2⟩
    simp only [Function.comp_apply, γ, ContinuousMap.coe_mk] at h1
    rw [h1, Set.projIcc_of_mem _ hmem]
    simp only
    congr 1; field_simp

/-- **`ArgLog` from zero-freeness**: if `t ↦ D(t)` is continuous and nonvanishing on `[0, a₁]`
(`a₁ > 0`) and `e^{e₀} = D(0)`, there is an `ArgLog` with `L(0) = e₀` and `ϑ = Im L`.

v3: beyond (cf. cor:det-golden, l. 5824) -/
theorem ArgLog.exists_of_ne_zero {D : ℂ → ℂ} {a₁ : ℝ} (ha : 0 < a₁)
    (hD : ContinuousOn (fun t : ℝ ↦ D t) (Icc 0 a₁)) (hne : ∀ t ∈ Icc 0 a₁, D t ≠ 0)
    {e₀ : ℂ} (he : exp e₀ = D 0) :
    ∃ A : ArgLog D a₁, A.L 0 = e₀ ∧ A.θ 0 = e₀.im := by
  obtain ⟨L, hL, hL0, hexp⟩ := exists_continuous_log (f := fun t : ℝ ↦ D t) ha hD hne
    (by simpa using he)
  refine ⟨⟨L, fun t ↦ (L t).im, hL.continuousOn, (continuous_im.comp hL).continuousOn, hexp,
    fun t ht ↦ ?_⟩, hL0, by simp [hL0]⟩
  rw [← hexp t ht, Complex.norm_exp]
  conv_lhs => rw [← re_add_im (L t)]
  rw [exp_add, ofReal_exp]

/-- **`n = 0` from zero-freeness on `[0, 20]` and the certified inputs**: the continuous
logarithm starting at `L(0) = log(2φ) + iπ/10 + 2πin` (any `e₀` with `e^{e₀} = D(0)`,
`Im e₀ = π/10 + 2πn`) exists by `ArgLog.exists_of_ne_zero`; if along it the Liouville–Green
bound and the enclosure of criterion (W) hold, then `n = 0`.

v3: beyond (cf. cor:det-golden, l. 5824; lem:det-lg-eff, l. 9169) -/
theorem n_eq_zero_of_ne_zero {D : ℂ → ℂ} (hD : ContinuousOn (fun t : ℝ ↦ D t) (Icc 0 20))
    (hne : ∀ t ∈ Icc (0 : ℝ) 20, D t ≠ 0) {e₀ : ℂ} (he : exp e₀ = D 0) {n : ℤ}
    (hn : e₀.im = π / 10 + 2 * π * n) {Y V : ℝ} (hV : V ≤ 4.23408)
    (hcert : ∀ A : ArgLog D 20, A.L 0 = e₀ →
      |(A.L 20).im - Y - π / 10| ≤ 5 * V * (20 : ℝ) ^ (-(5 / 4) : ℝ) ∧
      ∀ θ' : ℝ, θ' = A.θ 20 - 2 * π * n → |θ' - Y - π / 10| ≤ 0.01) :
    n = 0 := by
  obtain ⟨A, hA0, hθ0⟩ := ArgLog.exists_of_ne_zero (by norm_num) hD hne he
  obtain ⟨hlg, hW⟩ := hcert A hA0
  -- shift the argument so that `ϑ(0) = π/10`
  let A' : ArgLog D 20 := { A with θ := fun t ↦ A.θ t - 2 * π * n
                                   contθ := A.contθ.sub continuousOn_const
                                   arg_θ := fun t ht ↦ by
                                     rw [A.arg_θ t ht]
                                     congr 1
                                     · rw [← A.arg_θ t ht]
                                     · rw [show ((A.θ t - 2 * π * n : ℝ) : ℂ) * I =
                                         (A.θ t : ℂ) * I - (n : ℂ) * (2 * π * I) by push_cast; ring,
                                         Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one] }
  refine A'.n_eq_zero_certified (n := n) (by rw [show A'.L = A.L from rfl, hA0, hn])
    (by simp only [A']; rw [hθ0, hn]; ring) hV hlg (hW _ rfl)

end K3Atoms.DetTSystem
