module

public import Mathlib
public import K3Atoms.VorosDictionary

/-!
# The continuation of `ζ_D` as an output of the large-`a` expansion (Theorem C)

The sentence of arXiv:2608.12191 (v3) before eq. `eq:det-zeta0`: by the Mellin-transform
dictionary, the expansion of `log D` along the positive axis makes `ζ_D` continue meromorphically,
with poles only at `s = 5/4 − 5k/2`, regular at `s = 1` and `s = 0`. Here the first step of that
statement is proved: if `f` has the canonical expansion
`f(a) = b a^{5/4} + c₁ a + c_log log a + c₀ + O(a^{−η})` (`η > 0`, no `a log a` term) and
`∫₀^∞ f(a) a^{−s−1} da = ζ(s) π / (s sin πs)` on a real interval, then
`ζ(s) := F̃(s) · s sin(πs) / π` (`F̃ = K3Atoms.VorosMellin.canonCont`), glued with `ζ` on
`Re s > σ₀`, is a `ZetaContinuation` whose domain contains `{Re s > −η} \ {5/4}`. The double zero
of `s sin πs` at `0` and its simple zero at `1` cancel the poles of `F̃` there (removable
singularities, written with `dslope`), and `5/4` is the only pole with `Re s > −η`. For the
logarithm of Voros's canonical product over a zero family this turns the continuation from an
input of the dictionary (`K3Atoms.VorosDictionary.voros_dictionary`) into an output.

## Main definitions

* `stripDiff α β p = {α < Re s < β} \ {p}` (`p` real), open and preconnected.
* `contFormula f b c₁ cl c₀`: the holomorphic formula for `F̃(s) · s sin(πs)/π` on
  `stripDiff (−η) 2 (5/4)` (`contFormula_eq`).
* `voroZeta Z f b c₁ cl c₀`: `ζ` of the zero family `Z` on `Re s > σ₀`, `contFormula` elsewhere.
* `contDomain σ₀ η = {Re s > σ₀} ∪ stripDiff (−η) 2 (5/4)`.

## Main results

* `zeta_eqOn_contFormula`: the two formulas agree where both are defined (identity theorem).
* `zetaContinuationOfExpansion` (Theorem C, abstract): the `ZetaContinuation Z (voroZeta …)` with
  domain `contDomain σ₀ η`; `mem_contDomain`: it contains `{Re s > −η} \ {5/4}`;
  `voroZeta_eq_canonCont`: on the strip, off `0`, `1`, `5/4`, `voroZeta = F̃ · s sin(πs)/π`.
* `zetaContinuationOfLogCanonProd`, `exists_zetaContinuation_of_logCanonProd` (Theorem C): for a
  zero family with `σ₀ < 2` in a closed sector whose `logCanonProd` has such an expansion.
* Non-vacuity: `exists_zetaContinuation_empty` (the empty family) and
  `exists_zetaContinuation_twoPoint` (the two-point model, remainder `O(1/a)`).

## What is assumed

Nothing beyond the hypotheses (the expansion with a power remainder and no `a log a` term). Only
the first pole `5/4` is reached: the poles at `5/4 − 5k/2`, `k ≥ 1`, would come from the
expansion to higher order, which is not used. The application to `(H_WKB)` is in
`K3Atoms.HWKBVorosNoCont`.

## References

* arXiv:2608.12191 (v3), the Mellin dictionary before eq. `eq:det-zeta0`
* P. Flajolet, X. Gourdon, P. Dumas, *Mellin transforms and asymptotics: harmonic sums*,
  Theoret. Comput. Sci. **144** (1995), §2
* A. Voros, *Spectral functions, special functions and the Selberg zeta function*,
  Comm. Math. Phys. **110** (1987)
-/

@[expose] public section

namespace K3Atoms.VorosContinuation

open Real Set MeasureTheory Filter Topology Asymptotics ComplexConjugate
open Complex (arg slitPlane)
open K3Atoms.HWKB K3Atoms.VorosKernel K3Atoms.VorosMellin K3Atoms.VorosSum
  K3Atoms.VorosDictionary K3Atoms.ZetaReflection

/-! ### Strips with a real point removed -/

/-- The vertical strip `{α < Re s < β}` with the real point `p` removed. -/
def stripDiff (α β p : ℝ) : Set ℂ := {s : ℂ | α < s.re ∧ s.re < β} \ {(p : ℂ)}

theorem mem_stripDiff {α β p : ℝ} {s : ℂ} :
    s ∈ stripDiff α β p ↔ α < s.re ∧ s.re < β ∧ s ≠ p := by
  simp [stripDiff, and_assoc]

/-- `stripDiff α β p` is open. -/
theorem isOpen_stripDiff (α β p : ℝ) : IsOpen (stripDiff α β p) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).sdiff isClosed_singleton

/-- **`stripDiff α β p` is preconnected**: for `α < p < β` it is the union of its parts above and
below the real axis and of the strips `α < Re s < p`, `p < Re s < β` (all convex); otherwise it
is the convex strip itself. -/
theorem isPreconnected_stripDiff (α β p : ℝ) : IsPreconnected (stripDiff α β p) := by
  by_cases hp : α < p ∧ p < β
  · obtain ⟨hαp, hpβ⟩ := hp
    set Up : Set ℂ := {s | α < s.re} ∩ {s | s.re < β} ∩ {s | 0 < s.im}
    set Lo : Set ℂ := {s | α < s.re} ∩ {s | s.re < β} ∩ {s | s.im < 0}
    set L : Set ℂ := {s | α < s.re} ∩ {s | s.re < p}
    set R : Set ℂ := {s | p < s.re} ∩ {s | s.re < β}
    have cUp : IsPreconnected Up := ((convex_halfSpace_re_gt α).inter
      (convex_halfSpace_re_lt β) |>.inter (convex_halfSpace_im_gt 0)).isPreconnected
    have cLo : IsPreconnected Lo := ((convex_halfSpace_re_gt α).inter
      (convex_halfSpace_re_lt β) |>.inter (convex_halfSpace_im_lt 0)).isPreconnected
    have cL : IsPreconnected L :=
      ((convex_halfSpace_re_gt α).inter (convex_halfSpace_re_lt p)).isPreconnected
    have cR : IsPreconnected R :=
      ((convex_halfSpace_re_gt p).inter (convex_halfSpace_re_lt β)).isPreconnected
    have h1 := IsPreconnected.union (⟨(α + p) / 2, 1⟩ : ℂ)
      (by simp only [Up, mem_inter_iff, mem_ofPred_eq]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num <;>
        linarith)
      (by simp only [L, mem_inter_iff, mem_ofPred_eq]; constructor <;> linarith) cUp cL
    have h2 := IsPreconnected.union (⟨(p + β) / 2, 1⟩ : ℂ)
      (Or.inl (by simp only [Up, mem_inter_iff, mem_ofPred_eq]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
        norm_num <;> linarith))
      (by simp only [R, mem_inter_iff, mem_ofPred_eq]; constructor <;> linarith) h1 cR
    have h3 := IsPreconnected.union (⟨(α + p) / 2, -1⟩ : ℂ)
      (Or.inl (Or.inr (by simp only [L, mem_inter_iff, mem_ofPred_eq]; constructor <;> linarith)))
      (by simp only [Lo, mem_inter_iff, mem_ofPred_eq]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num <;>
        linarith) h2 cLo
    convert h3 using 1
    ext s
    simp only [mem_stripDiff, mem_union, mem_inter_iff, mem_ofPred_eq, Up, Lo, L, R]
    constructor
    · rintro ⟨hα, hβ, hs⟩
      rcases lt_trichotomy s.im 0 with him | him | him
      · exact Or.inr ⟨⟨hα, hβ⟩, him⟩
      · have hre : s.re ≠ p := fun h ↦ hs (Complex.ext (by simp [h]) (by simp [him]))
        rcases lt_or_gt_of_ne hre with h | h
        · exact Or.inl (Or.inl (Or.inr ⟨hα, h⟩))
        · exact Or.inl (Or.inr ⟨h, hβ⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hα, hβ⟩, him⟩))
    · rintro (((⟨⟨hα, hβ⟩, him⟩ | ⟨hα, h⟩) | ⟨h, hβ⟩) | ⟨⟨hα, hβ⟩, him⟩)
      · exact ⟨hα, hβ, fun hs ↦ by rw [hs] at him; simp at him⟩
      · exact ⟨hα, by linarith, fun hs ↦ by rw [hs] at h; simp at h⟩
      · exact ⟨by linarith, hβ, fun hs ↦ by rw [hs] at h; simp at h⟩
      · exact ⟨hα, hβ, fun hs ↦ by rw [hs] at him; simp at him⟩
  · have h : stripDiff α β p = {s : ℂ | α < s.re} ∩ {s | s.re < β} := by
      ext s
      simp only [mem_stripDiff, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun hs ↦ hp ?_⟩⟩
      rw [hs] at h
      simpa using h
    rw [h]
    exact ((convex_halfSpace_re_gt α).inter (convex_halfSpace_re_lt β)).isPreconnected

/-- A real point of `(α, β)` other than `p` lies in `stripDiff α β p`. -/
theorem ofReal_mem_stripDiff {α β p t : ℝ} (hα : α < t) (hβ : t < β) (hp : t ≠ p) :
    (t : ℂ) ∈ stripDiff α β p :=
  mem_stripDiff.2 ⟨by simpa using hα, by simpa using hβ, by exact_mod_cast hp⟩

theorem five_div_four_eq : ((5 / 4 : ℝ) : ℂ) = 5 / 4 := by push_cast; ring

/-! ### The holomorphic formula for `F̃(s) · s sin(πs) / π` -/

section Formula

variable (f : ℝ → ℂ) (b c₁ cl c₀ : ℂ)

/-- **The continuation formula**: `F̃(s) · s sin(πs)/π` with `F̃ = canonCont f b 0 c₁ cl c₀`,
written so that it is visibly holomorphic away from `5/4`: the two Mellin transforms times
`s sin(πs)/π`, `b s sin(πs)/(π(s − 5/4))`, and the removable parts
`c₁ s sin(πs)/(π(s − 1))`, `(cl + c₀ s) sin(πs)/(π s)` written with `dslope`. -/
noncomputable def contFormula (s : ℂ) : ℂ :=
  (mellin ((Ioc 0 1).indicator f) (-s) +
      mellin ((Ioi 1).indicator fun a ↦ f a - canonTerms b 0 c₁ cl c₀ a) (-s)) *
      (s * Complex.sin (π * s)) / π +
    b * (s * Complex.sin (π * s) / (s - 5 / 4)) / π +
    c₁ * (s * dslope (fun z ↦ Complex.sin (π * z)) 1 s) / π +
    (cl + c₀ * s) * dslope (fun z ↦ Complex.sin (π * z)) 0 s / π

/-- Off `0`, `1`, `5/4` the formula is `F̃(s) · s sin(πs)/π`. -/
theorem contFormula_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h54 : s ≠ 5 / 4) :
    contFormula f b c₁ cl c₀ s =
      canonCont f b 0 c₁ cl c₀ s * (s * Complex.sin (π * s)) / π := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hs54 : s - 5 / 4 ≠ 0 := sub_ne_zero.2 h54
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [contFormula, dslope_of_ne _ h1, dslope_of_ne _ h0, slope_def_field, slope_def_field,
    canonCont, canonPoles]
  simp only [mul_one, mul_zero, Complex.sin_zero, Complex.sin_pi, sub_zero]
  field_simp
  ring

variable {f b c₁ cl c₀}

/-- The Mellin transform of a remainder `O(a^{−η})` on `(1, ∞)` is holomorphic on `Re z < η`. -/
theorem differentiableAt_mellin_Ioi_of_isBigO {d : ℂ} (hf : CanonExpansion f b d c₁ cl c₀)
    {η : ℝ} (hr : (fun a ↦ f a - canonTerms b d c₁ cl c₀ a) =O[atTop] fun a : ℝ ↦ a ^ (-η))
    {z : ℂ} (hz : z.re < η) :
    DifferentiableAt ℂ (mellin ((Ioi 1).indicator fun a ↦ f a - canonTerms b d c₁ cl c₀ a)) z := by
  refine mellin_differentiableAt_of_isBigO_rpow (locallyIntegrableOn_indicator measurableSet_Ioi
    hf.continuousOn_sub) ?_ hz (CanonExpansion.isBigO_indicator_Ioi_zero (z.re - 1))
    (sub_one_lt _)
  refine hr.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 1] with a ha
  exact (indicator_of_mem (show a ∈ Ioi (1 : ℝ) from ha)
    (fun a ↦ f a - canonTerms b d c₁ cl c₀ a)).symm

/-- `s ↦ sin(π s)` has entire `dslope`s. -/
theorem differentiable_dslope_sin (c : ℂ) :
    Differentiable ℂ (dslope (fun z : ℂ ↦ Complex.sin (π * z)) c) := by
  have h : DifferentiableOn ℂ (dslope (fun z : ℂ ↦ Complex.sin (π * z)) c) univ :=
    (Complex.differentiableOn_dslope univ_mem).2 (by fun_prop : Differentiable ℂ
      (fun z : ℂ ↦ Complex.sin (π * z))).differentiableOn
  exact differentiableOn_univ.1 h

/-- **Holomorphy of the formula** on `{−η < Re s < 2} \ {5/4}`, for a remainder `O(a^{−η})`. -/
theorem differentiableOn_contFormula (hf : CanonExpansion f b 0 c₁ cl c₀) {η : ℝ}
    (hr : (fun a ↦ f a - canonTerms b 0 c₁ cl c₀ a) =O[atTop] fun a : ℝ ↦ a ^ (-η)) :
    DifferentiableOn ℂ (contFormula f b c₁ cl c₀) (stripDiff (-η) 2 (5 / 4)) := by
  intro s hs
  obtain ⟨hη, h2, h54⟩ := mem_stripDiff.1 hs
  rw [five_div_four_eq] at h54
  refine DifferentiableAt.differentiableWithinAt ?_
  have hM1 : DifferentiableAt ℂ (fun s ↦ mellin ((Ioc 0 1).indicator f) (-s)) s :=
    (hf.differentiableAt_mellin_Ioc (by simp; linarith)).comp s differentiableAt_id.neg
  have hM2 : DifferentiableAt ℂ
      (fun s ↦ mellin ((Ioi 1).indicator fun a ↦ f a - canonTerms b 0 c₁ cl c₀ a) (-s)) s :=
    (differentiableAt_mellin_Ioi_of_isBigO hf hr (by simp; linarith)).comp s
      differentiableAt_id.neg
  have hs54 : s - 5 / 4 ≠ 0 := sub_ne_zero.2 h54
  have hsin : Differentiable ℂ (fun z : ℂ ↦ z * Complex.sin (π * z)) := by fun_prop
  have hpi : DifferentiableAt ℂ (fun _ : ℂ ↦ (π : ℂ)) s := differentiableAt_const _
  have hA := ((hM1.add hM2).mul (hsin s)).div_const (π : ℂ)
  have hB := (((hsin s).div (differentiableAt_id.sub_const (5 / 4 : ℂ)) hs54).const_mul
    b).div_const (π : ℂ)
  have hC := ((differentiableAt_id.mul ((differentiable_dslope_sin 1) s)).const_mul
    c₁).div_const (π : ℂ)
  have hD := (((differentiableAt_const cl).add (differentiableAt_id.const_mul c₀)).mul
    ((differentiable_dslope_sin 0) s)).div_const (π : ℂ)
  exact ((hA.add hB).add hC).add hD

end Formula

/-! ### The glued function and its domain -/

section Glue

variable {ι : Type*} (Z : ZeroData ι) (f : ℝ → ℂ) (b c₁ cl c₀ : ℂ)

/-- **The continuation of `ζ`**: the zeta function `Z.zeta` of the zero family on `Re s > σ₀`,
and the continuation formula `contFormula` (that is, `F̃(s) · s sin(πs)/π`) elsewhere. -/
noncomputable def voroZeta (s : ℂ) : ℂ :=
  if Z.σ₀ < s.re then Z.zeta s else contFormula f b c₁ cl c₀ s

/-- **The domain of the continuation**: the half-plane `Re s > σ₀` together with
`{−η < Re s < 2} \ {5/4}`. -/
noncomputable def contDomain (σ₀ η : ℝ) : Set ℂ := {s : ℂ | σ₀ < s.re} ∪ stripDiff (-η) 2 (5 / 4)

variable {Z f b c₁ cl c₀}

/-- `{Re s > −η} \ {5/4}` lies in `contDomain σ₀ η` when `σ₀ < 2`. -/
theorem mem_contDomain {σ₀ η : ℝ} (hσ : σ₀ < 2) {s : ℂ} (hs : -η < s.re) (h54 : s ≠ 5 / 4) :
    s ∈ contDomain σ₀ η := by
  by_cases h2 : s.re < 2
  · exact Or.inr (mem_stripDiff.2 ⟨hs, h2, by rwa [five_div_four_eq]⟩)
  · exact Or.inl (show σ₀ < s.re by linarith)

/-- **The two formulas agree** on `{max σ₀ (−η) < Re s < 2} \ {5/4}`, where both are defined:
identity theorem from the real interval `(max σ₀ (5/4), 2)`, where both equal
`(∫₀^∞ f(a) a^{−s−1} da) · s sin(πs)/π`. -/
theorem zeta_eqOn_contFormula (hσ : Z.σ₀ < 2) (hf : CanonExpansion f b 0 c₁ cl c₀) {η : ℝ}
    (hη : 0 < η) (hr : (fun a ↦ f a - canonTerms b 0 c₁ cl c₀ a) =O[atTop] fun a : ℝ ↦ a ^ (-η))
    (hmel : ∀ s : ℝ, Z.σ₀ < s → 5 / 4 < s → s < 2 →
      ∫ a in Ioi (0 : ℝ), f a * (a : ℂ) ^ (-(s : ℂ) - 1) =
        Z.zeta s * ((π / (s * Real.sin (π * s)) : ℝ) : ℂ)) :
    EqOn Z.zeta (contFormula f b c₁ cl c₀) (stripDiff (max Z.σ₀ (-η)) 2 (5 / 4)) := by
  set V := stripDiff (max Z.σ₀ (-η)) 2 (5 / 4) with hV
  have hVo : IsOpen V := isOpen_stripDiff _ _ _
  have hVh : V ⊆ {s | Z.σ₀ < s.re} := fun s hs ↦
    lt_of_le_of_lt (le_max_left _ _) (mem_stripDiff.1 hs).1
  have hVs : V ⊆ stripDiff (-η) 2 (5 / 4) := fun s hs ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_stripDiff.1 hs
    exact mem_stripDiff.2 ⟨lt_of_le_of_lt (le_max_right _ _) h1, h2, h3⟩
  have hG : AnalyticOnNhd ℂ Z.zeta V :=
    (Z.differentiableOn_zeta.mono hVh).analyticOnNhd hVo
  have hH : AnalyticOnNhd ℂ (contFormula f b c₁ cl c₀) V :=
    ((differentiableOn_contFormula hf hr).mono hVs).analyticOnNhd hVo
  set m := max Z.σ₀ (5 / 4) with hm
  have hm2 : m < 2 := max_lt hσ (by norm_num)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, m < t₀ ∧ t₀ < 2 := ⟨(m + 2) / 2, by linarith, by linarith⟩
  have hm54 : 5 / 4 ≤ m := le_max_right _ _
  have hmσ : Z.σ₀ ≤ m := le_max_left _ _
  have hmem : (t₀ : ℂ) ∈ V := ofReal_mem_stripDiff
    (max_lt (by linarith) (by linarith [ht₀.1])) ht₀.2 (by linarith)
  refine hG.eqOn_of_preconnected_of_frequently_eq hH (isPreconnected_stripDiff _ _ _) hmem ?_
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] t₀, Z.zeta (t : ℂ) = contFormula f b c₁ cl c₀ t := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht₀.1 ht₀.2)] with t ht
    have h54 : 5 / 4 < t := lt_of_le_of_lt hm54 ht.1
    have hσt : Z.σ₀ < t := lt_of_le_of_lt hmσ ht.1
    have hsin : Real.sin (π * t) ≠ 0 := (sin_pi_mul_neg (by linarith) ht.2).ne
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have ht1 : (t : ℂ) ≠ 1 := by exact_mod_cast (show t ≠ 1 by linarith)
    have ht54 : (t : ℂ) ≠ 5 / 4 := by
      rw [← five_div_four_eq]; exact_mod_cast (show t ≠ 5 / 4 by linarith)
    have hsinC : Complex.sin (π * t) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]; exact_mod_cast hsin
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [contFormula_eq f b c₁ cl c₀ ht0 ht1 ht54, (hf.canonCont_eq_integral h54 ht.2).2,
      hmel t hσt h54 ht.2]
    push_cast
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin] at hsinC ⊢
    field_simp
  have hT : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto t₀).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht ↦ by
        simpa [Complex.ofReal_inj] using ht⟩
  exact hT.frequently hev.frequently

/-- On the strip `{−η < Re s < 2} \ {5/4}`, `voroZeta` is the continuation formula. -/
theorem voroZeta_eqOn_strip (hσ : Z.σ₀ < 2) (hf : CanonExpansion f b 0 c₁ cl c₀) {η : ℝ}
    (hη : 0 < η) (hr : (fun a ↦ f a - canonTerms b 0 c₁ cl c₀ a) =O[atTop] fun a : ℝ ↦ a ^ (-η))
    (hmel : ∀ s : ℝ, Z.σ₀ < s → 5 / 4 < s → s < 2 →
      ∫ a in Ioi (0 : ℝ), f a * (a : ℂ) ^ (-(s : ℂ) - 1) =
        Z.zeta s * ((π / (s * Real.sin (π * s)) : ℝ) : ℂ)) :
    EqOn (voroZeta Z f b c₁ cl c₀) (contFormula f b c₁ cl c₀) (stripDiff (-η) 2 (5 / 4)) := by
  intro s hs
  obtain ⟨h1, h2, h3⟩ := mem_stripDiff.1 hs
  by_cases hσs : Z.σ₀ < s.re
  · rw [voroZeta, ite_eq_left hσs]
    exact zeta_eqOn_contFormula hσ hf hη hr hmel (mem_stripDiff.2 ⟨max_lt hσs h1, h2, h3⟩)
  · rw [voroZeta, ite_eq_right hσs]

/-- **Theorem C (abstract form)**: let `f` have the canonical expansion
`f(a) = b a^{5/4} + c₁ a + cl log a + c₀ + O(a^{−η})` (`η > 0`, no `a log a` term; with
continuity on `(0, ∞)` and `f = O(a²)` at `0⁺`, `CanonExpansion f b 0 c₁ cl c₀`), and let
`∫₀^∞ f(a) a^{−s−1} da = ζ(s) π/(s sin πs)` for real `s ∈ (max σ₀ (5/4), 2)`, where `ζ` is the
zeta function of the zero family `Z` and `σ₀ < 2`. Then `voroZeta Z f b c₁ cl c₀` (`ζ` on
`Re s > σ₀`, `F̃(s) · s sin(πs)/π` elsewhere) is a continuation of `ζ` with domain
`contDomain σ₀ η ⊇ {Re s > −η} \ {5/4}`; in particular it is regular at `0` and `1`.

v3: beyond (cf. l. 4988–4994) -/
noncomputable def zetaContinuationOfExpansion (hσ : Z.σ₀ < 2)
    (hf : CanonExpansion f b 0 c₁ cl c₀) {η : ℝ} (hη : 0 < η)
    (hr : (fun a ↦ f a - canonTerms b 0 c₁ cl c₀ a) =O[atTop] fun a : ℝ ↦ a ^ (-η))
    (hmel : ∀ s : ℝ, Z.σ₀ < s → 5 / 4 < s → s < 2 →
      ∫ a in Ioi (0 : ℝ), f a * (a : ℂ) ^ (-(s : ℂ) - 1) =
        Z.zeta s * ((π / (s * Real.sin (π * s)) : ℝ) : ℂ)) :
    ZetaContinuation Z (voroZeta Z f b c₁ cl c₀) where
  U := contDomain Z.σ₀ η
  isOpen := (isOpen_lt continuous_const Complex.continuous_re).union (isOpen_stripDiff _ _ _)
  isPreconnected := by
    set t : ℝ := (max Z.σ₀ (5 / 4) + 2) / 2
    have h1 : Z.σ₀ < t := by
      have := le_max_left Z.σ₀ (5 / 4); have := max_lt hσ (show (5 / 4 : ℝ) < 2 by norm_num)
      simp only [t]; linarith
    have h2 : 5 / 4 < t := by
      have := le_max_right Z.σ₀ (5 / 4); have := max_lt hσ (show (5 / 4 : ℝ) < 2 by norm_num)
      simp only [t]; linarith
    have h3 : t < 2 := by
      have := max_lt hσ (show (5 / 4 : ℝ) < 2 by norm_num); simp only [t]; linarith
    exact IsPreconnected.union (t : ℂ) (show Z.σ₀ < (t : ℂ).re by simpa using h1)
      (ofReal_mem_stripDiff (by linarith) h3 h2.ne')
      (convex_halfSpace_re_gt Z.σ₀).isPreconnected (isPreconnected_stripDiff _ _ _)
  halfPlane_subset := subset_union_left
  conj_mem s hs := by
    rcases hs with hs | hs
    · exact Or.inl (show Z.σ₀ < (conj s).re by simpa using hs)
    · obtain ⟨h1, h2, h3⟩ := mem_stripDiff.1 hs
      refine Or.inr (mem_stripDiff.2 ⟨by simpa using h1, by simpa using h2, fun h ↦ h3 ?_⟩)
      rw [← Complex.conj_conj s, h, Complex.conj_ofReal]
  zero_mem := mem_contDomain hσ (by simpa using hη) (by norm_num)
  one_mem := mem_contDomain hσ (by simp; linarith) (by norm_num)
  differentiableOn := by
    intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases hs with hs | hs
    · have hopen : IsOpen {s : ℂ | Z.σ₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
      refine (Z.differentiableOn_zeta.differentiableAt (hopen.mem_nhds hs)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hs] with z hz
      rw [voroZeta, ite_eq_left hz]
    · have hopen := isOpen_stripDiff (-η) 2 (5 / 4)
      refine ((differentiableOn_contFormula hf hr).differentiableAt
        (hopen.mem_nhds hs)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hs] with z hz
      exact voroZeta_eqOn_strip hσ hf hη hr hmel hz
  eqOn s hs := by
    rw [voroZeta, ite_eq_left (show Z.σ₀ < s.re from hs)]

/-- **The continuation is `F̃(s) · s sin(πs)/π`** on `{−η < Re s < 2}` off `0`, `1`, `5/4`
(`F̃ = canonCont f b 0 c₁ cl c₀`, the canonical Mellin continuation of
`∫₀^∞ f(a) a^{−s−1} da`). -/
theorem voroZeta_eq_canonCont (hσ : Z.σ₀ < 2) (hf : CanonExpansion f b 0 c₁ cl c₀) {η : ℝ}
    (hη' : 0 < η) (hr : (fun a ↦ f a - canonTerms b 0 c₁ cl c₀ a) =O[atTop] fun a : ℝ ↦ a ^ (-η))
    (hmel : ∀ s : ℝ, Z.σ₀ < s → 5 / 4 < s → s < 2 →
      ∫ a in Ioi (0 : ℝ), f a * (a : ℂ) ^ (-(s : ℂ) - 1) =
        Z.zeta s * ((π / (s * Real.sin (π * s)) : ℝ) : ℂ))
    {s : ℂ} (hη : -η < s.re) (h2 : s.re < 2) (h0 : s ≠ 0) (h1 : s ≠ 1) (h54 : s ≠ 5 / 4) :
    voroZeta Z f b c₁ cl c₀ s = canonCont f b 0 c₁ cl c₀ s * (s * Complex.sin (π * s)) / π := by
  rw [voroZeta_eqOn_strip hσ hf hη' hr hmel
    (mem_stripDiff.2 ⟨hη, h2, by rwa [five_div_four_eq]⟩), contFormula_eq f b c₁ cl c₀ h0 h1 h54]

end Glue

/-! ### Theorem C for the canonical product over a zero family -/

section Zeros

variable {ι : Type*}

/-- A canonical expansion with a power remainder `O(a^{−η})`, `η > 0`, of a function continuous on
`(0, ∞)` and `O(a²)` at `0⁺` is a `CanonExpansion`. -/
theorem canonExpansion_of_isBigO {f : ℝ → ℂ} {b d c₁ cl c₀ : ℂ} (hc : ContinuousOn f (Ioi 0))
    (h0 : f =O[𝓝[>] 0] fun a ↦ a ^ (2 : ℝ)) {η : ℝ} (hη : 0 < η)
    (hr : (fun a ↦ f a - canonTerms b d c₁ cl c₀ a) =O[atTop] fun a : ℝ ↦ a ^ (-η)) :
    CanonExpansion f b d c₁ cl c₀ :=
  ⟨hc, h0, hr.trans_tendsto (tendsto_rpow_neg_atTop hη)⟩

/-- **Theorem C (the continuation of `ζ_D` from the expansion)**: for a zero family `Z` with
`σ₀ < 2` in a closed sector `|arg λ_i| ≤ π − δ`, if `logCanonProd λ a` has the canonical
expansion `b a^{5/4} + c₁ a + cl log a + c₀ + O(a^{−η})` (`η > 0`, no `a log a` term), then
`voroZeta Z (logCanonProd λ) b c₁ cl c₀` is a continuation of `ζ` with domain containing
`{Re s > −η} \ {5/4}` (`mem_contDomain`): regular at `0` and `1`, and the only possible pole
with `Re s > −η` is `5/4`.

v3-note: only the expansion to first order (a power remainder) is used, so only the first pole
`5/4` of the paper's `5/4 − 5k/2` is reached; the sector hypothesis on the zeros is added.

v3: l. 4988–4994 -/
noncomputable def zetaContinuationOfLogCanonProd (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ}
    (hδ : 0 < δ) (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) {b c₁ cl c₀ : ℂ} {η : ℝ} (hη : 0 < η)
    (hr : (fun a ↦ logCanonProd Z.lam a - canonTerms b 0 c₁ cl c₀ a) =O[atTop]
      fun a : ℝ ↦ a ^ (-η)) :
    ZetaContinuation Z (voroZeta Z (logCanonProd Z.lam) b c₁ cl c₀) :=
  zetaContinuationOfExpansion hσ
    (canonExpansion_of_isBigO ((continuousOn_logCanonProd Z hσ hδ hsec).mono Ioi_subset_Ici_self)
      (logCanonProd_isBigO_sq Z hσ hδ hsec) hη hr) hη hr
    (fun _ hsσ h54 hs2 ↦ integral_logCanonProd_mul_cpow Z hδ hsec hsσ (by linarith) hs2)

/-- **Theorem C, existence form**: under the hypotheses of `zetaContinuationOfLogCanonProd` there
is a continuation `C` of `ζ` whose domain contains `{Re s > −η} \ {5/4}`.

v3-note: only the first pole `5/4` is reached (first-order expansion); the sector hypothesis on
the zeros is added.

v3: l. 4988–4994 -/
theorem exists_zetaContinuation_of_logCanonProd (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ}
    (hδ : 0 < δ) (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) {b c₁ cl c₀ : ℂ} {η : ℝ} (hη : 0 < η)
    (hr : (fun a ↦ logCanonProd Z.lam a - canonTerms b 0 c₁ cl c₀ a) =O[atTop]
      fun a : ℝ ↦ a ^ (-η)) :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation Z ζc), ∀ s : ℂ, -η < s.re → s ≠ 5 / 4 → s ∈ C.U :=
  ⟨_, zetaContinuationOfLogCanonProd Z hσ hδ hsec hη hr, fun _ hs h54 ↦ mem_contDomain hσ hs h54⟩

/-! ### Non-vacuity -/

/-- **The expansion of a finite family with a power remainder**: for finitely many `λ_i` in the
slit plane, `logCanonProd λ a − canonTerms 0 0 (−∑ λ_i⁻¹) (#ι) (−∑ Log λ_i) a = ∑ Log (1 + λ_i/a)`
is `O(1/a)`. -/
theorem isBigO_logCanonProd_sub_canonTerms [Fintype ι] {lam : ι → ℂ}
    (hlam : ∀ i, lam i ∈ slitPlane) :
    (fun a ↦ logCanonProd lam a - canonTerms 0 0 (-∑ i, (lam i)⁻¹) (Fintype.card ι)
      (-∑ i, Complex.log (lam i)) a) =O[atTop] fun a : ℝ ↦ a ^ (-(1 : ℝ)) := by
  have hO : ∀ i ∈ (Finset.univ : Finset ι), (fun a : ℝ ↦ Complex.log (1 + lam i / a)) =O[atTop]
      fun a : ℝ ↦ a ^ (-(1 : ℝ)) := fun i _ ↦ by
    refine IsBigO.of_bound (3 / 2 * ‖lam i‖) ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * ‖lam i‖)] with a ha ha2
    have hnorm : ‖lam i / (a : ℂ)‖ = ‖lam i‖ * a⁻¹ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, div_eq_mul_inv]
    have hle : ‖lam i / (a : ℂ)‖ ≤ 1 / 2 := by
      rw [hnorm, ← div_eq_mul_inv, div_le_iff₀ ha]; linarith
    have h := Complex.norm_log_one_add_half_le_self hle
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
    rw [hnorm] at h
    linarith
  refine (IsBigO.sum hO).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with a ha
  have hrw : ∀ i, Complex.log (1 + a / lam i) =
      Real.log a - Complex.log (lam i) + Complex.log (1 + lam i / a) := fun i ↦
    log_one_add_div_eq (hlam i) ha
  simp only [Finset.sum_apply, logCanonProd, tsum_fintype, voroKernel, canonTerms, hrw]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, div_eq_mul_inv, ← Finset.mul_sum]
  ring

/-- **Non-vacuity of Theorem C**: for a finite zero family in a closed sector (with `σ₀ < 2`) the
hypotheses of `zetaContinuationOfLogCanonProd` hold with `η = 1`
(`isBigO_logCanonProd_sub_canonTerms`), so `ζ` continues to `{Re s > −1} \ {5/4}` through the
canonical formula. (Here `ζ` is entire anyway; the point is that the hypotheses are satisfiable,
with `ζ(0) = #ι ≠ 0` for a nonempty family.) -/
theorem exists_zetaContinuation_fintype [Fintype ι] (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ}
    (hδ : 0 < δ) (hsec : ∀ i, |arg (Z.lam i)| ≤ π - δ) :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation Z ζc), ∀ s : ℂ, -1 < s.re → s ≠ 5 / 4 → s ∈ C.U := by
  have h := exists_zetaContinuation_of_logCanonProd Z hσ hδ hsec one_pos
    (isBigO_logCanonProd_sub_canonTerms fun i ↦
      mem_slitPlane_of_abs_arg_le hδ (Z.lam_ne_zero i) (hsec i))
  simpa using h

/-- Non-vacuity of Theorem C for the two-point model `{1, ω⁻¹}` (closed sector `δ = 3π/5`). -/
theorem exists_zetaContinuation_twoPoint :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation ZeroData.twoPoint ζc),
      ∀ s : ℂ, -1 < s.re → s ≠ 5 / 4 → s ∈ C.U :=
  exists_zetaContinuation_fintype _ (by norm_num [ZeroData.twoPoint, ZeroData.symmetrize])
    (by positivity) abs_arg_twoPoint_le

end Zeros

end K3Atoms.VorosContinuation
