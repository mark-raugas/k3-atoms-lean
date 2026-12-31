module

public import Mathlib
public import K3Atoms.RealPeriods

/-!
# The explicit cycles and the periods `A`, `B`, `Z₀` of arXiv:2608.12191

Supports, in arXiv:2608.12191 (v3), §`subsec:det-qp`: the basis
`A(γ) = ∮_γ dx/y`, `B(γ) = ∮_γ x dx/y`, eq. `eq:det-Z2red` in the paper's form
`Z₂ = (a²/4Δ) A − (9b/8Δ) B`, and the identities `A = 2∂_b Z₀`, `B = 2∂_a Z₀` used there, in
Remark `rem:det-poisson` (eq. `eq:det-Z2`) and before eq. `eq:app-symp`
(`∂_b Z(γ) = ½ ∮_γ dx/√Q₀`, `dZ_i = ½(B_i da + A_i db)`).

## Main definitions

* `perA`, `perB`, `perZ2`: the periods `A`, `B`, `Z₂` over a closed path;
* `Z0`: the classical period `Z₀(a′, b′) = ∮_γ y_{a′,b′} dz`.

## Main results

* `integral_eq_of_homotopy`: homotopy invariance of `∫ f(z) dz` for closed paths with a fixed
  base point under a `C²` homotopy in a closed set where `f` is holomorphic (a wrapper around
  Mathlib's `ContinuousMap.Homotopy.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt`).
* `integral_cos_subst`: `∫₀^{2π} k(c + r cos θ) dθ = 2∫_{c−r}^{c+r} k(x) dx/√(r² − (x − c)²)` for
  `k` continuous on the segment, with the integrability of the right side (endpoint
  singularities `(x − c ∓ r)^{−1/2}`), from Mathlib's one-dimensional change of variables.
* `CycleData.circle_collapse` (**the circle-to-segment collapse**): for `h` holomorphic on the
  disc `|z − c| < d`, `∮_circle h dz/y = (2i/κ) ∫_{c−r}^{c+r} (h/√ℓ)(x) dx/√(r² − (x − c)²)`.
  Route: the branch `y` of `RealPeriods` extends to the cut disc (`branchCut`); the circle is
  homotopic there to the confocal ellipse `J(|w| = s)`, `J(w) = c + (r/2)(w + w⁻¹)`
  (`circle_eq_ellipse`); on the ellipse `dz/y = i dw/(κ w √ℓ(J w))` (`ellipse_eq_circleIntegral`);
  Cauchy for the annulus in the `w`-plane moves `|w| = s` to `|w| = 1` (`circleIntegral_sE_eq_one`),
  where `J(e^{iθ}) = c + r cos θ` (`circleIntegral_one`). No limit is taken.
* `cycleA_collapse`, `cycleB_collapse`, `periods_AB_real`: with `Q(x) = (x − e₁)(x − e₂)(x − e₃)`,
  `A(γ_A) = 2∫_{e₁}^{e₂} dx/√Q`, `B(γ_A) = 2∫_{e₁}^{e₂} x dx/√Q`,
  `A(γ_B) = 2i∫_{e₂}^{e₃} dx/√(−Q)`, `B(γ_B) = 2i∫_{e₂}^{e₃} x dx/√(−Q)`, with integrability.
* `s2_eq` (`N₂/y⁵` is the paper's `s₂`); `disc_ne_zero_of_roots`;
  `Z2red_paper`, `Z2red_paper_AB`: **eq. `eq:det-Z2red` in the paper's form** on the explicit
  cycles of the real three-root locus.
* `hasDerivAt_Z0_b`, `hasDerivAt_Z0_a`, `two_deriv_Z0`: for any branch and closed path,
  `Z₀(a′, b′) = ∮_γ y_{a′,b′} dz` with `y_{a′,b′} = y √(1 + ((a′ − a)z + (b′ − b))/y²)`
  (`deformed_sq`: a branch of `√(z³ + a′z + b′)`), and `2∂_b Z₀ = A`, `2∂_a Z₀ = B` at `(a, b)`
  (complex derivatives; differentiation under the integral sign on the path, where the integrand
  is smooth, via `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`).
* `hasFDerivAt_period_deform₂`, `hasFDerivAt_Z0`: `Z₀` is jointly complex-differentiable in
  `(a′, b′) ∈ ℂ²` at `(a, b)`, with total differential `dZ₀ = ½ B da + ½ A db` (differentiation
  under the integral sign with a vector parameter,
  `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`).

## Implementation notes

Orientation: the circles are positively oriented; with that orientation the signs are as above.
The paper does not fix orientations, so `A`, `B` of a cycle are determined up to the common sign
of the cycle.

## References

* arXiv:2608.12191 (v3), §`subsec:det-qp`, eq. `eq:det-Z2red`, Remark `rem:det-poisson`,
  eq. `eq:det-Z2`, eq. `eq:app-symp`.
-/

@[expose] public section

namespace K3Atoms.PeriodLink

open Complex Set Polynomial MeasureTheory
open scoped Real unitInterval

/-! ### Homotopy invariance for closed paths (from Mathlib's `C²` Poincaré lemma) -/

/-- **Homotopy invariance of `∮ f(z) dz` for closed paths with a fixed base point.** If `f` is
holomorphic at every point of a closed set `T`, and `F : ℝ × ℝ → ℂ` is `C²`, maps `[0,1]²`
into `T` and sends `(λ, 0)` and `(λ, 1)` to the same point `p` for all `λ`, then the integrals of
`f(z) dz` along `t ↦ F(0, t)` and `t ↦ F(1, t)` agree. A wrapper around Mathlib's
`ContinuousMap.Homotopy.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt`. -/
theorem integral_eq_of_homotopy {f f' : ℂ → ℂ} {T : Set ℂ} (hT : IsClosed T)
    (hf : ∀ z ∈ T, HasDerivAt f (f' z) z) (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ 2 F)
    (hFT : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, F (x, y) ∈ T) (p : ℂ)
    (h0 : ∀ x, F (x, 0) = p) (h1 : ∀ x, F (x, 1) = p) (G₀ G₁ : ℝ → ℂ)
    (hG₀ : ∀ t, HasDerivAt (fun t ↦ F (0, t)) (G₀ t) t)
    (hG₁ : ∀ t, HasDerivAt (fun t ↦ F (1, t)) (G₁ t) t) :
    ∫ t in (0 : ℝ)..1, f (F (0, t)) * G₀ t = ∫ t in (0 : ℝ)..1, f (F (1, t)) * G₁ t := by
  have hFc : Continuous F := hF.continuous
  let γ₀ : Path p p :=
    { toFun := fun t ↦ F (0, t)
      continuous_toFun := hFc.comp (by fun_prop)
      source' := h0 0
      target' := h1 0 }
  let γ₁ : Path p p :=
    { toFun := fun t ↦ F (1, t)
      continuous_toFun := hFc.comp (by fun_prop)
      source' := h0 1
      target' := h1 1 }
  let φ : γ₀.toContinuousMap.Homotopy γ₁.toContinuousMap :=
    { toFun := fun q ↦ F (q.1, q.2)
      continuous_toFun := hFc.comp (by fun_prop)
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  let ω : ℂ → ℂ →L[ℂ] ℂ := fun z ↦ f z • ContinuousLinearMap.id ℂ ℂ
  let dω : ℂ → ℂ →L[ℝ] ℂ →L[ℂ] ℂ := fun z ↦
    ((ContinuousLinearMap.toSpanSingleton ℂ (f' z)).restrictScalars ℝ).smulRight
      (ContinuousLinearMap.id ℂ ℂ)
  have hω : ∀ z ∈ T, HasFDerivWithinAt ω (dω z) T z := fun z hz ↦
    (((hf z hz).hasFDerivAt.restrictScalars ℝ).smul_const _).hasFDerivWithinAt
  have hωc : ContinuousOn ω (closure T) := by
    rw [hT.closure_eq]
    have : ContinuousOn f T := fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt
    exact this.smul continuousOn_const
  have hsymm : ∀ z ∈ T, ∀ u ∈ tangentConeAt ℝ T z, ∀ v ∈ tangentConeAt ℝ T z,
      dω z u v = dω z v u := by
    intro z _ u _ v _
    simp only [dω, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_restrictScalars',
      smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  have hcd : ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ ↦ Set.IccExtend zero_le_one (φ.extend xy.1) xy.2) (Icc 0 1) := by
    refine hF.contDiffOn.congr fun xy hxy ↦ ?_
    have h1' : xy.1 ∈ Icc (0 : ℝ) 1 := ⟨hxy.1.1, hxy.2.1⟩
    have h2' : xy.2 ∈ Icc (0 : ℝ) 1 := ⟨hxy.1.2, hxy.2.2⟩
    rw [Set.IccExtend_of_mem _ _ h2', φ.extend_apply_of_mem_I h1']
    rfl
  have hmain := φ.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt (t := T)
    (fun a _ b _ ↦ hFT a.val a.property b.val b.property) hω hωc hsymm hcd
  -- the side paths are constant
  have hside : ∀ y : I, (∀ x, F (x, y) = p) → ∫ᶜ z in φ.evalAt y, ω z = 0 := by
    intro y hy
    have hext : ⇑(φ.evalAt y).extend = fun _ ↦ p := by
      funext t
      rw [ContinuousMap.Homotopy.pathExtend_evalAt]
      change φ.extend t y = p
      rcases le_total t 0 with h | h
      · rw [φ.extend_apply_of_le_zero h]; exact hy 0
      rcases le_total 1 t with h' | h'
      · rw [φ.extend_apply_of_one_le h']; exact hy 1
      rw [φ.extend_apply_of_mem_I ⟨h, h'⟩]; exact hy t
    rw [curveIntegral_eq_intervalIntegral_deriv, hext]
    simp [ω]
  have hy0 : ∀ x, F (x, ((0 : I) : ℝ)) = p := h0
  have hy1 : ∀ x, F (x, ((1 : I) : ℝ)) = p := h1
  rw [hside 0 hy0, hside 1 hy1, add_zero, add_zero] at hmain
  -- identify the curve integrals with the interval integrals
  have hconv : ∀ (x : ℝ) (γ : Path p p) (G : ℝ → ℂ), (∀ t ∈ Icc (0 : ℝ) 1, γ.extend t = F (x, t)) →
      (∀ t, HasDerivAt (fun t ↦ F (x, t)) (G t) t) →
      ∫ᶜ z in γ, ω z = ∫ t in (0 : ℝ)..1, f (F (x, t)) * G t := by
    intro x γ G hγ hG
    rw [curveIntegral_eq_intervalIntegral_deriv]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem (by measurability)] with t ht
    have hev : γ.extend =ᶠ[nhds t] fun t ↦ F (x, t) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hγ s (Ioo_subset_Icc_self hs)
    rw [hev.deriv_eq, (hG t).deriv, hγ t (Ioo_subset_Icc_self ht)]
    simp [ω, mul_comm]
  rw [hconv 0 γ₀ G₀ (fun t ht ↦ by simp [γ₀, Path.extend, IccExtend_of_mem _ _ ht]) hG₀,
    hconv 1 γ₁ G₁ (fun t ht ↦ by simp [γ₁, Path.extend, IccExtend_of_mem _ _ ht]) hG₁] at hmain
  exact hmain

end K3Atoms.PeriodLink

namespace K3Atoms.PeriodLink

open Complex Set Polynomial MeasureTheory Periods RealPeriods
open scoped Real

/-! ### Square roots and the Joukowski map -/

/-- The principal square root of `q²` is `q` when `Re q > 0`. -/
theorem psqrt_sq_of_re_pos {q : ℂ} (hq : 0 < q.re) : psqrt (q ^ 2) = q := by
  have h := psqrt_sq (q ^ 2)
  have hne : psqrt (q ^ 2) + q ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [add_re, zero_re] at this
    linarith [psqrt_re_nonneg (q ^ 2)]
  have : (psqrt (q ^ 2) - q) * (psqrt (q ^ 2) + q) = 0 := by ring_nf; rw [h]; ring
  rcases mul_eq_zero.mp this with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 hne

theorem sq_mem_slitPlane {q : ℂ} (hq : 0 < q.re) : q ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : q.im = 0
  · left; simp [pow_two, him]; positivity
  · right
    simp only [pow_two, mul_im]
    intro h
    have h2 : q.re * q.im = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact him h3

/-- For `‖w‖ > 1`, `Re ((w − w⁻¹)/(w + w⁻¹)) > 0`. -/
theorem re_joukowski_ratio_pos {w : ℂ} (hw : 1 < ‖w‖) :
    0 < ((w - w⁻¹) / (w + w⁻¹)).re := by
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have hrat : (w - w⁻¹) / (w + w⁻¹) = (w ^ 2 - 1) / (w ^ 2 + 1) := by
    have : w ^ 2 + 1 ≠ 0 := by
      intro h
      have h2 : ‖w ^ 2‖ = ‖(-1 : ℂ)‖ := by rw [show w ^ 2 = -1 by linear_combination h]
      rw [norm_pow, norm_neg, norm_one] at h2
      nlinarith [norm_nonneg w]
    field_simp
  rw [hrat, div_re]
  set v := w ^ 2 with hv
  have hn : 1 < Complex.normSq v := by
    have h1 : 1 < ‖w‖ ^ 2 := by nlinarith
    rw [hv, Complex.normSq_eq_norm_sq, norm_pow]; nlinarith
  have hd : 0 < Complex.normSq (v + 1) := by
    rw [Complex.normSq_pos]; intro h
    have : v = -1 := by linear_combination h
    rw [this] at hn; simp at hn
  rw [Complex.normSq_apply] at hn
  simp only [sub_re, add_re, one_re, sub_im, add_im, one_im, sub_zero, add_zero]
  rw [← add_div]
  apply div_pos _ hd
  nlinarith

/-- `x + x⁻¹ ≤ s + s⁻¹` for `1 ≤ x ≤ s`. -/
theorem add_inv_le_add_inv {x s : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ s) : x + x⁻¹ ≤ s + s⁻¹ := by
  have hx : 0 < x := by linarith
  have hs : 0 < s := by linarith
  have : s + s⁻¹ - (x + x⁻¹) = (s - x) * (s * x - 1) / (s * x) := by field_simp; ring
  have h3 : 0 ≤ (s - x) * (s * x - 1) / (s * x) := by
    apply div_nonneg _ (by positivity); apply mul_nonneg <;> nlinarith
  linarith

end K3Atoms.PeriodLink

namespace K3Atoms.RealPeriods.CycleData

open Complex Set Polynomial MeasureTheory Periods K3Atoms.PeriodLink
open scoped Real

variable {Q : ℂ[X]} (D : CycleData Q)

/-! ### The branch on the cut disc -/

/-- The cut disc `{|z − c| < d} ∖ [c − r, c + r]`, written as the set where `z ≠ c` and
`u(z) = 1 − r²/(z − c)²` lies in the slit plane. -/
def cutDisc : Set ℂ := {z | (‖z - D.c‖ < D.d ∧ z ≠ D.c) ∧ D.u z ∈ slitPlane}

theorem isOpen_cutDisc : IsOpen D.cutDisc := by
  have hs : IsOpen {z : ℂ | ‖z - D.c‖ < D.d ∧ z ≠ D.c} :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter isOpen_ne
  have hu : ContinuousOn D.u {z : ℂ | ‖z - D.c‖ < D.d ∧ z ≠ D.c} := by
    intro z hz
    have h2 : (z - (D.c : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz.2)
    have : ContinuousAt (fun w : ℂ ↦ 1 - (D.r : ℂ) ^ 2 / (w - D.c) ^ 2) z := by
      fun_prop (disch := exact h2)
    exact this.continuousWithinAt
  exact hu.isOpen_inter_preimage hs isOpen_slitPlane

theorem differentiableAt_yfun' {z : ℂ} (hz : z ∈ D.cutDisc) : DifferentiableAt ℂ D.yfun z := by
  have hzc : z - (D.c : ℂ) ≠ 0 := sub_ne_zero.mpr hz.1.2
  have hu : DifferentiableAt ℂ D.u z := by
    have h2 : (z - (D.c : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hzc
    have : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (D.r : ℂ) ^ 2 / (w - D.c) ^ 2) z := by
      fun_prop (disch := exact h2)
    exact this
  have hl : DifferentiableAt ℂ D.ℓ z := by
    have : DifferentiableAt ℂ (fun w : ℂ ↦ D.α * w + D.β) z := by fun_prop
    exact this
  have hsu : DifferentiableAt ℂ (fun w ↦ psqrt (D.u w)) z := by
    unfold psqrt; exact hu.cpow (differentiableAt_const _) hz.2
  have hsl := differentiableAt_psqrt_comp hl (D.ℓ_re z hz.1.1)
  have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ D.κ * (w - D.c)) z := by fun_prop
  exact (hlin.mul hsu).mul hsl

theorem yfun_ne_zero' {z : ℂ} (hz : z ∈ D.cutDisc) : D.yfun z ≠ 0 := by
  unfold yfun
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero D.κ_ne (sub_ne_zero.mpr hz.1.2))
    (psqrt_ne_zero (slitPlane_ne_zero hz.2)))
    (psqrt_ne_zero (ne_zero_of_re_pos (D.ℓ_re z hz.1.1)))

/-- The same function `y = κ (z − c) √u √ℓ` as a branch of `√Q` on the whole cut disc. -/
noncomputable def branchCut : Branch Q D.cutDisc where
  y := D.yfun
  y' := deriv D.yfun
  isOpen := D.isOpen_cutDisc
  hasDerivAt _ hz := (D.differentiableAt_yfun' hz).hasDerivAt
  sq z hz := by
    have hzc : z - (D.c : ℂ) ≠ 0 := sub_ne_zero.mpr hz.1.2
    rw [D.factor z, yfun, mul_pow, mul_pow, mul_pow, psqrt_sq, psqrt_sq, u, ℓ]
    field_simp
  ne_zero _ hz := D.yfun_ne_zero' hz

theorem annulus_subset_cutDisc : D.annulus ⊆ D.cutDisc := fun _ hz ↦
  ⟨⟨hz.2, sub_ne_zero.mp (D.sub_ne_zero_of_mem hz)⟩, mem_slitPlane_iff.mpr (Or.inl (D.u_re_pos hz))⟩

/-- A point of the disc off the segment `[c − r, c + r]` lies in the cut disc. -/
theorem mem_cutDisc_of {z : ℂ} (hd : ‖z - D.c‖ < D.d)
    (h : (z - D.c).im ≠ 0 ∨ D.r < |(z - D.c).re|) : z ∈ D.cutDisc := by
  have hr := D.r_pos
  set w := z - (D.c : ℂ) with hw
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0] at h; simp at h; linarith
  refine ⟨⟨hd, fun h' ↦ hw0 (by rw [hw, h', sub_self])⟩, ?_⟩
  by_contra hns
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hns
  have key : w ^ 2 * (1 - D.u z) = (D.r : ℂ) ^ 2 := by
    rw [u, ← hw]; field_simp; ring
  have hre := congrArg Complex.re key
  have him := congrArg Complex.im key
  simp only [pow_two, mul_re, mul_im, sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im,
    hns.2] at hre him
  set x := w.re
  set y := w.im
  have hv : 1 ≤ 1 - (D.u z).re := by linarith [hns.1]
  rcases h with h | h
  · have hxy : x * y = 0 := by nlinarith
    have hx : x = 0 := by
      rcases mul_eq_zero.mp hxy with h' | h'
      · exact h'
      · exact absurd h' h
    rw [hx] at hre
    nlinarith [sq_nonneg y]
  · have hx : 0 < |x| := lt_trans hr h
    have hxy : x * y = 0 := by nlinarith
    have hy : y = 0 := by
      rcases mul_eq_zero.mp hxy with h' | h'
      · rw [h', abs_zero] at hx; exact absurd hx (lt_irrefl 0)
      · exact h'
    rw [hy] at hre
    have h2 : x ^ 2 ≤ D.r ^ 2 := by nlinarith
    have : |x| ≤ D.r := abs_le_of_sq_le_sq' h2 hr.le |> fun h ↦ abs_le.mpr h
    linarith

/-! ### The Joukowski map and the confocal ellipse -/

/-- The Joukowski map `J(w) = c + (r/2)(w + w⁻¹)`; it maps the unit circle onto the segment
`[c − r, c + r]` (twice) and the circle `|w| = s > 1` onto an ellipse with foci `c ± r`. -/
noncomputable def J (w : ℂ) : ℂ := D.c + D.r / 2 * (w + w⁻¹)

theorem add_inv_ne_zero {w : ℂ} (hw : 1 < ‖w‖) : w + w⁻¹ ≠ 0 := by
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  intro h
  have : w ^ 2 = -1 := by field_simp at h; linear_combination h
  have h2 := congrArg norm this
  rw [norm_pow, norm_neg, norm_one] at h2
  nlinarith [norm_nonneg w]

theorem u_J {w : ℂ} (hw : 1 < ‖w‖) : D.u (D.J w) = ((w - w⁻¹) / (w + w⁻¹)) ^ 2 := by
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have hp := add_inv_ne_zero hw
  have hr : (D.r : ℂ) ≠ 0 := ofReal_ne_zero.mpr D.r_pos.ne'
  have h21 : w ^ 2 + 1 ≠ 0 := by
    intro h; apply hp; field_simp; linear_combination h
  have e1 : w + w⁻¹ = (w ^ 2 + 1) / w := by field_simp
  have e2 : w - w⁻¹ = (w ^ 2 - 1) / w := by field_simp
  unfold u J
  simp only [add_sub_cancel_left]
  rw [e1, e2]
  field_simp
  ring

/-- On `J(w)`, `|w| > 1`: `(z − c) √u = (r/2)(w − w⁻¹)`. -/
theorem sub_mul_psqrt_u_J {w : ℂ} (hw : 1 < ‖w‖) :
    (D.J w - D.c) * psqrt (D.u (D.J w)) = D.r / 2 * (w - w⁻¹) := by
  rw [D.u_J hw, psqrt_sq_of_re_pos (re_joukowski_ratio_pos hw)]
  have hp := add_inv_ne_zero hw
  unfold J
  rw [add_sub_cancel_left, mul_assoc, mul_div_cancel₀ _ hp]

theorem norm_J_sub_le (w : ℂ) : ‖D.J w - D.c‖ ≤ D.r / 2 * (‖w‖ + ‖w‖⁻¹) := by
  unfold J
  rw [add_sub_cancel_left, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos D.r_pos, Complex.norm_two]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [D.r_pos])
  exact (norm_add_le _ _).trans (by rw [norm_inv])

theorem J_mem_ball {w : ℂ} {s : ℝ} (h1 : 1 ≤ ‖w‖) (h2 : ‖w‖ ≤ s)
    (hsd : D.r / 2 * (s + s⁻¹) < D.d) : ‖D.J w - D.c‖ < D.d := by
  refine lt_of_le_of_lt (D.norm_J_sub_le w) (lt_of_le_of_lt ?_ hsd)
  exact mul_le_mul_of_nonneg_left (add_inv_le_add_inv h1 h2) (by linarith [D.r_pos])

theorem J_mem_cutDisc {w : ℂ} {s : ℝ} (h1 : 1 < ‖w‖) (h2 : ‖w‖ ≤ s)
    (hsd : D.r / 2 * (s + s⁻¹) < D.d) : D.J w ∈ D.cutDisc := by
  refine ⟨⟨D.J_mem_ball h1.le h2 hsd, ?_⟩, ?_⟩
  · intro h
    have : D.J w - D.c = 0 := by rw [h, sub_self]
    unfold J at this
    rw [add_sub_cancel_left] at this
    rcases mul_eq_zero.mp this with h' | h'
    · have hr : (D.r : ℂ) / 2 ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr D.r_pos.ne') two_ne_zero
      exact hr h'
    · exact add_inv_ne_zero h1 h'
  · rw [D.u_J h1]; exact sq_mem_slitPlane (re_joukowski_ratio_pos h1)

end K3Atoms.RealPeriods.CycleData

namespace K3Atoms.PeriodLink

open Complex Set MeasureTheory
open scoped Real

/-! ### The trigonometric substitution `x = c + r cos θ` -/

theorem mem_Icc_cos (c r θ : ℝ) (hr : 0 < r) : c + r * Real.cos θ ∈ Icc (c - r) (c + r) := by
  have h1 := Real.neg_one_le_cos θ
  have h2 := Real.cos_le_one θ
  constructor <;> nlinarith

theorem image_cos_Icc (c r : ℝ) (hr : 0 < r) :
    (fun θ ↦ c + r * Real.cos θ) '' Icc 0 π = Icc (c - r) (c + r) := by
  ext x
  constructor
  · rintro ⟨θ, -, rfl⟩; exact mem_Icc_cos c r θ hr
  · intro hx
    have h1 : -1 ≤ (x - c) / r := by rw [le_div_iff₀ hr]; linarith [hx.1]
    have h2 : (x - c) / r ≤ 1 := by rw [div_le_iff₀ hr]; linarith [hx.2]
    refine ⟨Real.arccos ((x - c) / r), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    simp only [Real.cos_arccos h1 h2]
    field_simp
    ring

/-- `√(r² − (r cos θ)²) = r sin θ` on `[0, π]`. -/
theorem sqrt_sub_cos_sq {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc 0 π) :
    √(r ^ 2 - (r * Real.cos θ) ^ 2) = r * Real.sin θ := by
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  rw [show r ^ 2 - (r * Real.cos θ) ^ 2 = (r * Real.sin θ) ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq θ]]
  exact Real.sqrt_sq (by positivity)

/-- **The trigonometric substitution, with the endpoint singularity.** For `k` continuous on
`[c − r, c + r]`, the function `k(x)/√(r² − (x − c)²)` is integrable on `[c − r, c + r]` and
`∫₀^{2π} k(c + r cos θ) dθ = 2 ∫_{c−r}^{c+r} k(x) dx / √(r² − (x − c)²)`. -/
theorem integral_cos_subst (k : ℝ → ℂ) {c r : ℝ} (hr : 0 < r)
    (hk : ContinuousOn k (Icc (c - r) (c + r))) :
    IntervalIntegrable (fun x ↦ k x / (√(r ^ 2 - (x - c) ^ 2) : ℂ)) volume (c - r) (c + r) ∧
    ∫ θ in (0 : ℝ)..2 * π, k (c + r * Real.cos θ)
      = 2 * ∫ x in (c - r)..(c + r), k x / (√(r ^ 2 - (x - c) ^ 2) : ℂ) := by
  set g : ℝ → ℂ := fun θ ↦ k (c + r * Real.cos θ) with hg
  have hgc : Continuous g :=
    hk.comp_continuous (by fun_prop) (fun θ ↦ mem_Icc_cos c r θ hr)
  set K : ℝ → ℂ := fun x ↦ k x / (√(r ^ 2 - (x - c) ^ 2) : ℂ) with hK
  set f : ℝ → ℝ := fun θ ↦ c + r * Real.cos θ with hf
  have hf' : ∀ θ ∈ Icc 0 π, HasDerivWithinAt f (-(r * Real.sin θ)) (Icc 0 π) θ := by
    intro θ _
    have := ((Real.hasDerivAt_cos θ).const_mul r).const_add c
    simpa [hf, mul_neg] using this.hasDerivWithinAt
  have hinj : InjOn f (Icc 0 π) := by
    intro a ha b hb hab
    apply Real.injOn_cos ha hb
    have : r * Real.cos a = r * Real.cos b := by simpa [hf] using hab
    exact mul_left_cancel₀ hr.ne' this
  have himg : f '' Icc 0 π = Icc (c - r) (c + r) := image_cos_Icc c r hr
  have heq : EqOn (fun θ ↦ |-(r * Real.sin θ)| • K (f θ)) g (Ioo 0 π) := by
    intro θ hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsq := sqrt_sub_cos_sq hr (Ioo_subset_Icc_self hθ)
    simp only [hK, hf, hg, add_sub_cancel_left, hsq, abs_neg, abs_of_pos (mul_pos hr hs)]
    rw [Complex.real_smul]
    have : ((r * Real.sin θ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mul_pos hr hs).ne'
    field_simp
  -- integrability
  have hint : IntegrableOn K (Icc (c - r) (c + r)) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hf' hinj,
      integrableOn_Icc_iff_integrableOn_Ioo]
    exact ((hgc.integrableOn_Icc (μ := volume) (a := 0) (b := π)).mono_set
      Ioo_subset_Icc_self).congr_fun heq.symm measurableSet_Ioo
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hint, ?_⟩
  -- the half-period integral
  have hhalf : ∫ θ in (0 : ℝ)..π, g θ = ∫ x in (c - r)..(c + r), K x := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hf' hinj,
      integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    exact (setIntegral_congr_fun measurableSet_Ioo heq).symm
  have hsym : ∫ θ in π..2 * π, g θ = ∫ θ in (0 : ℝ)..π, g θ := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) g (2 * π)
    rw [show 2 * π - π = π by ring, sub_zero] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro θ _
    simp [hg, Real.cos_two_pi_sub]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hgc.intervalIntegrable (μ := volume) 0 π) (hgc.intervalIntegrable (μ := volume) π (2 * π))
  rw [← hsplit, hsym, hhalf]
  ring

end K3Atoms.PeriodLink

namespace K3Atoms.RealPeriods.CycleData

open Complex Set Polynomial MeasureTheory Periods K3Atoms.PeriodLink
open scoped Real

variable {Q : ℂ[X]} (D : CycleData Q)

/-! ### The confocal ellipse with semi-major axis `R` -/

/-- The semi-minor axis `b' = √(R² − r²)` of the ellipse with foci `c ± r` through `c ± R`. -/
noncomputable def bE : ℝ := √(D.R ^ 2 - D.r ^ 2)

/-- The radius `s > 1` with `J(|w| = s)` the confocal ellipse: `s = (R + b')/r`. -/
noncomputable def sE : ℝ := (D.R + D.bE) / D.r

theorem bE_sq : D.bE ^ 2 = D.R ^ 2 - D.r ^ 2 := by
  unfold bE
  rw [Real.sq_sqrt]
  nlinarith [D.r_lt_R, D.r_pos]

theorem bE_pos : 0 < D.bE := by
  unfold bE; apply Real.sqrt_pos.mpr; nlinarith [D.r_lt_R, D.r_pos]

theorem bE_le_R : D.bE ≤ D.R := by
  nlinarith [D.bE_sq, D.bE_pos, D.R_pos, D.r_pos]

theorem one_lt_sE : 1 < D.sE := by
  unfold sE; rw [one_lt_div D.r_pos]; linarith [D.bE_pos, D.r_lt_R]

theorem sE_pos : 0 < D.sE := lt_trans one_pos D.one_lt_sE

theorem sE_inv : D.sE⁻¹ = (D.R - D.bE) / D.r := by
  apply inv_eq_of_mul_eq_one_right
  unfold sE
  have hr := D.r_pos.ne'
  field_simp
  nlinarith [D.bE_sq]

theorem sE_add : D.r / 2 * (D.sE + D.sE⁻¹) = D.R := by
  rw [sE_inv]; unfold sE; have hr := D.r_pos.ne'; field_simp; ring

theorem sE_sub : D.r / 2 * (D.sE - D.sE⁻¹) = D.bE := by
  rw [sE_inv]; unfold sE; have hr := D.r_pos.ne'; field_simp; ring

theorem sE_lt : D.r / 2 * (D.sE + D.sE⁻¹) < D.d := by rw [sE_add]; exact D.R_lt_d

theorem norm_circleMap_sE (θ : ℝ) : ‖circleMap 0 D.sE θ‖ = D.sE := by
  rw [norm_circleMap_zero, abs_of_pos D.sE_pos]

theorem hasDerivAt_J {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt D.J (D.r / 2 * (1 + -(w ^ 2)⁻¹)) w := by
  have := (((hasDerivAt_id w).add (hasDerivAt_inv hw)).const_mul ((D.r : ℂ) / 2)).const_add
    (D.c : ℂ)
  unfold J; exact this

/-- The ellipse `J(s e^{iθ})`, `0 ≤ θ ≤ 2π`, with foci `c ± r`, semi-axes `R` and `b'`. -/
noncomputable def ellipse : ClosedPath D.cutDisc where
  γ θ := D.J (circleMap 0 D.sE θ)
  γ' θ := D.r / 2 * (1 + -((circleMap 0 D.sE θ) ^ 2)⁻¹) * (circleMap 0 D.sE θ * I)
  t₀ := 0
  t₁ := 2 * π
  le := by positivity
  mem θ _ := D.J_mem_cutDisc (by rw [D.norm_circleMap_sE]; exact D.one_lt_sE)
    (le_of_eq (D.norm_circleMap_sE θ)) D.sE_lt
  hasDerivAt θ _ :=
    (D.hasDerivAt_J (circleMap_ne_center D.sE_pos.ne')).comp θ (hasDerivAt_circleMap 0 D.sE θ)
  cont' := by
    apply Continuous.continuousOn
    have h0 : ∀ θ, circleMap 0 D.sE θ ^ 2 ≠ 0 := fun θ ↦
      pow_ne_zero 2 (circleMap_ne_center D.sE_pos.ne')
    have hc : Continuous fun θ ↦ circleMap 0 D.sE θ := continuous_circleMap 0 D.sE
    exact (continuous_const.mul (continuous_const.add ((hc.pow 2).inv₀ h0).neg)).mul
      (hc.mul continuous_const)
  closed := by simpa using congrArg D.J (periodic_circleMap (0 : ℂ) D.sE 0).symm

/-- In real coordinates the ellipse is `c + R cos θ + i b' sin θ`. -/
theorem J_circleMap (s θ : ℝ) (hs : 0 < s) :
    D.J (circleMap 0 s θ)
      = D.c + ((D.r / 2 * (s + s⁻¹) * Real.cos θ : ℝ) : ℂ)
        + I * ((D.r / 2 * (s - s⁻¹) * Real.sin θ : ℝ) : ℂ) := by
  have hinv : (circleMap 0 s θ)⁻¹ = (s : ℂ)⁻¹ * exp (-(θ : ℂ) * I) := by
    rw [circleMap_zero, mul_inv, ← Complex.exp_neg]; ring_nf
  unfold J
  rw [hinv, circleMap_zero, Complex.exp_mul_I, neg_mul, ← neg_mul, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← ofReal_cos, ← ofReal_sin]
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  push_cast
  field_simp
  ring

/-! ### Circle = ellipse (homotopy) -/

/-- The homotopy `F(x, y) = c + R cos 2πy + i((1 − x)R + x b') sin 2πy`. -/
noncomputable def homF (q : ℝ × ℝ) : ℂ :=
  D.c + ((D.R * Real.cos (2 * π * q.2) : ℝ) : ℂ)
    + I * ((((1 - q.1) * D.R + q.1 * D.bE) * Real.sin (2 * π * q.2) : ℝ) : ℂ)

/-- The closed set swept by the homotopy: `|z − c| ≤ R` and outside the ellipse
`|z − c − r| + |z − c + r| < 2R`. -/
def homT : Set ℂ :=
  {z | ‖z - D.c‖ ≤ D.R ∧ 2 * D.R ≤ ‖z - D.c - D.r‖ + ‖z - D.c + D.r‖}

theorem isClosed_homT : IsClosed D.homT := by
  have h1 : IsClosed {z : ℂ | ‖z - D.c‖ ≤ D.R} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {z : ℂ | 2 * D.R ≤ ‖z - D.c - D.r‖ + ‖z - D.c + D.r‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem le_norm_of_sq {w : ℂ} {a : ℝ} (h : a ^ 2 ≤ w.re ^ 2 + w.im ^ 2) :
    a ≤ ‖w‖ := by
  rw [← norm_sq_eq] at h
  by_contra h'; push Not at h'; nlinarith [norm_nonneg w]

theorem homT_subset : D.homT ⊆ D.cutDisc := by
  intro z hz
  apply D.mem_cutDisc_of (lt_of_le_of_lt hz.1 D.R_lt_d)
  by_contra h
  push Not at h
  obtain ⟨him, hre⟩ := h
  have hw : z - (D.c : ℂ) = ((z - D.c).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have h2 := hz.2
  rw [hw] at h2
  have e1 : ((z - D.c).re : ℂ) - (D.r : ℂ) = (((z - D.c).re - D.r : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((z - D.c).re : ℂ) + (D.r : ℂ) = (((z - D.c).re + D.r : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  have := abs_le.mp hre
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at h2
  linarith [D.r_lt_R]

theorem homF_mem (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : D.homF (x, y) ∈ D.homT := by
  set β := (1 - x) * D.R + x * D.bE with hβ
  set θ := 2 * π * y
  have hb1 : D.bE ≤ β := by nlinarith [hx.1, hx.2, D.bE_le_R]
  have hb2 : β ≤ D.R := by nlinarith [hx.1, hx.2, D.bE_le_R]
  have hb0 : 0 ≤ β := le_trans D.bE_pos.le hb1
  have hβsq : D.R ^ 2 - D.r ^ 2 ≤ β ^ 2 := by rw [← D.bE_sq]; nlinarith [D.bE_pos]
  have hcs := Real.sin_sq_add_cos_sq θ
  have hc1 := Real.cos_le_one θ
  have hc2 := Real.neg_one_le_cos θ
  have hr := D.r_pos
  have hR := D.r_lt_R
  have hw : D.homF (x, y) - D.c =
      ((D.R * Real.cos θ : ℝ) : ℂ) + I * ((β * Real.sin θ : ℝ) : ℂ) := by
    simp only [homF, hβ]; ring
  have hre : (D.homF (x, y) - D.c).re = D.R * Real.cos θ := by
    rw [hw]; simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring
  have him : (D.homF (x, y) - D.c).im = β * Real.sin θ := by
    rw [hw]; simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
  refine ⟨?_, ?_⟩
  · have h := norm_sq_eq (D.homF (x, y) - D.c)
    rw [hre, him] at h
    by_contra h'; push Not at h'
    have : D.R ^ 2 < ‖D.homF (x, y) - D.c‖ ^ 2 := by nlinarith [D.R_pos]
    nlinarith [sq_nonneg (Real.sin θ), mul_le_mul hb2 hb2 hb0 D.R_pos.le]
  · have h1 : D.R - D.r * Real.cos θ ≤ ‖D.homF (x, y) - D.c - D.r‖ := by
      apply le_norm_of_sq
      simp only [sub_re, sub_im, ofReal_re, ofReal_im, hre, him, sub_zero]
      nlinarith [mul_le_mul_of_nonneg_right hβsq (sq_nonneg (Real.sin θ))]
    have h2 : D.R + D.r * Real.cos θ ≤ ‖D.homF (x, y) - D.c + D.r‖ := by
      apply le_norm_of_sq
      simp only [add_re, add_im, ofReal_re, ofReal_im, hre, him, add_zero]
      nlinarith [mul_le_mul_of_nonneg_right hβsq (sq_nonneg (Real.sin θ))]
    linarith

theorem contDiff_homF : ContDiff ℝ 2 D.homF := by
  unfold homF
  have h1 : ContDiff ℝ 2 fun q : ℝ × ℝ ↦ ((D.R * Real.cos (2 * π * q.2) : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)))
  have h2 : ContDiff ℝ 2 fun q : ℝ × ℝ ↦
      ((((1 - q.1) * D.R + q.1 * D.bE) * Real.sin (2 * π * q.2) : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul contDiff_const)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)))
  exact (contDiff_const.add h1).add (contDiff_const.mul h2)

theorem homF_zero (y : ℝ) : D.homF (0, y) = circleMap D.c D.R (2 * π * y) := by
  rw [circleMap, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [homF]; push_cast; ring

theorem homF_one (y : ℝ) : D.homF (1, y) = D.ellipse.γ (2 * π * y) := by
  change _ = D.J (circleMap 0 D.sE (2 * π * y))
  rw [D.J_circleMap _ _ D.sE_pos, D.sE_add, D.sE_sub]
  simp only [homF]; push_cast; ring

/-- Rescaling `[0, 1] → [0, 2π]`. -/
theorem integral_rescale (g : ℝ → ℂ) :
    ∫ y in (0 : ℝ)..1, (2 * π : ℝ) • g (2 * π * y) = ∫ θ in (0 : ℝ)..2 * π, g θ := by
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_mul_left g
    (by positivity : (2 * π : ℝ) ≠ 0), smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  simp

/-- **The circle and the ellipse have the same periods**, for any `h` holomorphic on the disc. -/
theorem circle_eq_ellipse (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h (Metric.ball (D.c : ℂ) D.d)) :
    pathIntegral D.circle (fun z ↦ h z / D.branch.y z)
      = pathIntegral D.ellipse (fun z ↦ h z / D.yfun z) := by
  set f : ℂ → ℂ := fun z ↦ h z / D.yfun z with hf
  have hfd : ∀ z ∈ D.homT, HasDerivAt f (deriv f z) z := by
    intro z hz
    have hc := D.homT_subset hz
    have hball : z ∈ Metric.ball (D.c : ℂ) D.d := by rw [Metric.mem_ball, dist_eq]; exact hc.1.1
    exact ((hh.differentiableAt (Metric.isOpen_ball.mem_nhds hball)).div
      (D.differentiableAt_yfun' hc) (D.yfun_ne_zero' hc)).hasDerivAt
  have hF0 : (fun t ↦ D.homF (0, t)) = fun t ↦ circleMap D.c D.R (2 * π * t) :=
    funext D.homF_zero
  have hF1 : (fun t ↦ D.homF (1, t)) = fun t ↦ D.ellipse.γ (2 * π * t) := funext D.homF_one
  have hG₀ : ∀ t, HasDerivAt (fun t ↦ D.homF (0, t))
      ((2 * π : ℝ) • (circleMap 0 D.R (2 * π * t) * I)) t := by
    intro t; rw [hF0]
    exact (hasDerivAt_circleMap _ _ _).scomp t ((hasDerivAt_id t).const_mul (2 * π) |>.congr_deriv
      (by simp))
  have hG₁ : ∀ t, HasDerivAt (fun t ↦ D.homF (1, t))
      ((2 * π : ℝ) • D.ellipse.γ' (2 * π * t)) t := by
    intro t; rw [hF1]
    exact ((D.hasDerivAt_J (circleMap_ne_center D.sE_pos.ne')).comp (2 * π * t)
      (hasDerivAt_circleMap 0 D.sE (2 * π * t))).scomp t
      ((hasDerivAt_id t).const_mul (2 * π) |>.congr_deriv (by simp))
  have hp0 : ∀ x, D.homF (x, 0) = D.c + D.R := by intro x; simp [homF]
  have hp1 : ∀ x, D.homF (x, 1) = D.c + D.R := by intro x; simp [homF]
  have key := integral_eq_of_homotopy D.isClosed_homT hfd D.homF D.contDiff_homF
    (fun x hx y _ ↦ D.homF_mem x y hx) _ hp0 hp1 _ _ hG₀ hG₁
  simp only [D.homF_zero, D.homF_one] at key
  rw [show pathIntegral D.circle (fun z ↦ h z / D.branch.y z)
      = ∫ θ in (0 : ℝ)..2 * π, f (circleMap D.c D.R θ) * (circleMap 0 D.R θ * I) from rfl,
    show pathIntegral D.ellipse (fun z ↦ h z / D.yfun z)
      = ∫ θ in (0 : ℝ)..2 * π, f (D.ellipse.γ θ) * D.ellipse.γ' θ from rfl,
    ← integral_rescale, ← integral_rescale]
  convert key using 3 <;> simp <;> ring

end K3Atoms.RealPeriods.CycleData

namespace K3Atoms.RealPeriods.CycleData

open Complex Set Polynomial MeasureTheory Periods K3Atoms.PeriodLink
open scoped Real

variable {Q : ℂ[X]} (D : CycleData Q)

/-! ### Ellipse → unit circle in the `w`-plane → segment -/

/-- The pulled-back integrand `G(w) = h(J w) / (√ℓ(J w) · w)`. -/
noncomputable def pullback (h : ℂ → ℂ) (w : ℂ) : ℂ := h (D.J w) / psqrt (D.ℓ (D.J w)) / w

theorem differentiableAt_pullback (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (Metric.ball (D.c : ℂ) D.d)) {w : ℂ} (h1 : 1 ≤ ‖w‖)
    (h2 : ‖w‖ ≤ D.sE) : DifferentiableAt ℂ (D.pullback h) w := by
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at h1
  have hJ := D.J_mem_ball h1 h2 D.sE_lt
  have hball : D.J w ∈ Metric.ball (D.c : ℂ) D.d := by rw [Metric.mem_ball, dist_eq]; exact hJ
  have hJd : DifferentiableAt ℂ D.J w := (D.hasDerivAt_J hw0).differentiableAt
  have hhd : DifferentiableAt ℂ (fun w ↦ h (D.J w)) w :=
    (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hball)).comp w hJd
  have hl : DifferentiableAt ℂ (fun w ↦ D.ℓ (D.J w)) w := by
    have : DifferentiableAt ℂ (fun w ↦ D.α * D.J w + D.β) w := by fun_prop
    exact this
  have hre : 0 < (D.ℓ (D.J w)).re := D.ℓ_re _ hJ
  have hs := differentiableAt_psqrt_comp hl hre
  exact (hhd.div hs (psqrt_ne_zero (ne_zero_of_re_pos hre))).div differentiableAt_id hw0

/-- `∮_ellipse h dz/y = κ⁻¹ ∮_{|w| = s} G(w) dw`. -/
theorem ellipse_eq_circleIntegral (h : ℂ → ℂ) :
    pathIntegral D.ellipse (fun z ↦ h z / D.yfun z)
      = D.κ⁻¹ * ∮ w in C(0, D.sE), D.pullback h w := by
  rw [circleIntegral, ← intervalIntegral.integral_const_mul]
  change ∫ θ in (0 : ℝ)..2 * π, _ = _
  apply intervalIntegral.integral_congr
  intro θ _
  set w := circleMap 0 D.sE θ with hwdef
  have hn : 1 < ‖w‖ := by rw [hwdef, D.norm_circleMap_sE]; exact D.one_lt_sE
  have hw0 : w ≠ 0 := by rintro h0; rw [h0, norm_zero] at hn; linarith
  have hw2 : w ^ 2 - 1 ≠ 0 := by
    intro h0
    have := congrArg norm (show w ^ 2 = 1 by linear_combination h0)
    rw [norm_pow, norm_one] at this; nlinarith [norm_nonneg w]
  have hy : D.yfun (D.J w) = D.κ * (D.r / 2 * (w - w⁻¹)) * psqrt (D.ℓ (D.J w)) := by
    rw [← D.sub_mul_psqrt_u_J hn, yfun]; ring
  have hre : 0 < (D.ℓ (D.J w)).re :=
    D.ℓ_re _ (D.J_mem_ball hn.le (le_of_eq (D.norm_circleMap_sE θ)) D.sE_lt)
  have hP := psqrt_ne_zero (ne_zero_of_re_pos hre)
  have hr : (D.r : ℂ) ≠ 0 := ofReal_ne_zero.mpr D.r_pos.ne'
  have hκ := D.κ_ne
  simp only [ellipse, pullback, deriv_circleMap, smul_eq_mul]
  rw [← hwdef, hy]
  have e : w - w⁻¹ = (w ^ 2 - 1) / w := by field_simp
  rw [e]
  field_simp
  ring

/-- The `w`-plane annulus: `∮_{|w| = s} G = ∮_{|w| = 1} G` (Cauchy for the annulus). -/
theorem circleIntegral_sE_eq_one (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (Metric.ball (D.c : ℂ) D.d)) :
    (∮ w in C(0, D.sE), D.pullback h w) = ∮ w in C(0, 1), D.pullback h w := by
  have hd : ∀ w ∈ Metric.closedBall (0 : ℂ) D.sE \ Metric.ball 0 1,
      DifferentiableAt ℂ (D.pullback h) w := by
    intro w hw
    simp only [mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hw
    exact D.differentiableAt_pullback h hh hw.2 hw.1
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable one_pos D.one_lt_sE.le
    countable_empty (fun w hw ↦ (hd w hw).continuousAt.continuousWithinAt) ?_
  intro w hw
  refine hd w ⟨Metric.ball_subset_closedBall hw.1.1, ?_⟩
  exact fun h' ↦ hw.1.2 (Metric.ball_subset_closedBall h')

theorem J_circleMap_one (θ : ℝ) :
    D.J (circleMap 0 1 θ) = ((D.c + D.r * Real.cos θ : ℝ) : ℂ) := by
  rw [D.J_circleMap 1 θ one_pos]; push_cast; ring

/-- On the unit circle, `∮_{|w| = 1} G = i ∫₀^{2π} k(c + r cos θ) dθ`, `k = h/√ℓ`. -/
theorem circleIntegral_one (h : ℂ → ℂ) :
    (∮ w in C(0, 1), D.pullback h w)
      = I * ∫ θ in (0 : ℝ)..2 * π,
          h ((D.c + D.r * Real.cos θ : ℝ) : ℂ)
              / psqrt (D.ℓ ((D.c + D.r * Real.cos θ : ℝ) : ℂ)) := by
  rw [circleIntegral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  have hw0 : circleMap (0 : ℂ) 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
  simp only [pullback, deriv_circleMap, smul_eq_mul, D.J_circleMap_one]
  field_simp

/-- **The circle-to-segment collapse.** For `h` holomorphic on the disc `|z − c| < d`, with
`k(x) = h(x)/√ℓ(x)` on the segment:
`∮_circle h dz/y = (2i/κ) ∫_{c−r}^{c+r} k(x) dx / √(r² − (x − c)²)`, the integrand being
integrable (with the endpoint singularities `(x − c ∓ r)^{−1/2}`).

v3: beyond (cf. l. 4740–4746) -/
theorem circle_collapse (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h (Metric.ball (D.c : ℂ) D.d)) :
    IntervalIntegrable (fun x : ℝ ↦ h x / psqrt (D.ℓ x) / (√(D.r ^ 2 - (x - D.c) ^ 2) : ℂ))
        volume (D.c - D.r) (D.c + D.r) ∧
    pathIntegral D.circle (fun z ↦ h z / D.branch.y z)
      = 2 * I / D.κ * ∫ x in (D.c - D.r)..(D.c + D.r),
          h x / psqrt (D.ℓ x) / (√(D.r ^ 2 - (x - D.c) ^ 2) : ℂ) := by
  have hk : ContinuousOn (fun x : ℝ ↦ h x / psqrt (D.ℓ x)) (Icc (D.c - D.r) (D.c + D.r)) := by
    intro x hx
    have hxd : ‖(x : ℂ) - D.c‖ < D.d := by
      rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have := D.r_lt_d
      have : |x - D.c| ≤ D.r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      linarith
    have hball : (x : ℂ) ∈ Metric.ball (D.c : ℂ) D.d := by rw [Metric.mem_ball, dist_eq]; exact hxd
    have hre : 0 < (D.ℓ x).re := D.ℓ_re _ hxd
    have hl : DifferentiableAt ℂ D.ℓ (x : ℂ) := by
      have : DifferentiableAt ℂ (fun w : ℂ ↦ D.α * w + D.β) (x : ℂ) := by fun_prop
      exact this
    have hc : ContinuousAt (fun z ↦ h z / psqrt (D.ℓ z)) (x : ℂ) :=
      ((hh.differentiableAt (Metric.isOpen_ball.mem_nhds hball)).div
        (differentiableAt_psqrt_comp hl hre) (psqrt_ne_zero (ne_zero_of_re_pos hre))).continuousAt
    exact (hc.comp continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨hint, hsub⟩ := integral_cos_subst (fun x : ℝ ↦ h x / psqrt (D.ℓ x)) D.r_pos hk
  refine ⟨hint, ?_⟩
  rw [D.circle_eq_ellipse h hh, D.ellipse_eq_circleIntegral, D.circleIntegral_sE_eq_one h hh,
    D.circleIntegral_one, hsub]
  have hκ := D.κ_ne
  field_simp

end K3Atoms.RealPeriods.CycleData

namespace K3Atoms.PeriodLink

open Complex Set Polynomial MeasureTheory Periods QuantumPeriods RealPeriods
open scoped Real

theorem psqrt_ofReal {t : ℝ} (ht : 0 ≤ t) : psqrt (t : ℂ) = ((√t : ℝ) : ℂ) := by
  rw [psqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow ht]; push_cast; ring_nf

/-- Transfer of a complex interval integral of a real-valued integrand. -/
theorem integral_ofReal_of_eqOn {F : ℝ → ℂ} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : IntervalIntegrable F volume a b) (heq : EqOn F (fun x ↦ (f x : ℂ)) (Icc a b)) :
    IntervalIntegrable f volume a b ∧ ∫ x in a..b, F x = ((∫ x in a..b, f x : ℝ) : ℂ) := by
  have hF' : IntegrableOn F (Icc a b) := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hF
  have hf' : IntegrableOn (fun x ↦ (f x : ℂ)) (Icc a b) := hF'.congr_fun heq measurableSet_Icc
  have hf : IntegrableOn f (Icc a b) := by simpa using hf'.re
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf, ?_⟩
  rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le hab]), intervalIntegral.integral_ofReal]

/-! ### The three-root locus -/

variable {Q : ℂ[X]} {e₁ e₂ e₃ : ℝ}

/-- The real cubic `(x − e₁)(x − e₂)(x − e₃)`. -/
def Qr (e₁ e₂ e₃ x : ℝ) : ℝ := (x - e₁) * (x - e₂) * (x - e₃)

/-- **Cycle `A` collapses onto `[e₁, e₂]`** (where `Q > 0`): for `h` entire with real values
`m(x)` on `ℝ`, `∮_A h dz/y = 2 ∫_{e₁}^{e₂} m(x) dx/√Q(x)`, the integrand being integrable.

v3: l. 4740–4746 -/
theorem cycleA_collapse (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) (h : ℂ → ℂ) (hh : Differentiable ℂ h)
    (m : ℝ → ℝ) (hm : ∀ x : ℝ, h x = m x) :
    IntervalIntegrable (fun x ↦ m x / √(Qr e₁ e₂ e₃ x)) volume e₁ e₂ ∧
    pathIntegral (cycleA h₁₂ h₂₃ hQ).circle (fun z ↦ h z / (cycleA h₁₂ h₂₃ hQ).branch.y z)
      = 2 * ((∫ x in e₁..e₂, m x / √(Qr e₁ e₂ e₃ x) : ℝ) : ℂ) := by
  set D := cycleA h₁₂ h₂₃ hQ
  obtain ⟨hint, heq⟩ := D.circle_collapse h hh.differentiableOn
  have hc : D.c - D.r = e₁ := by simp only [D, cycleA]; ring
  have hc' : D.c + D.r = e₂ := by simp only [D, cycleA]; ring
  rw [hc, hc'] at hint heq
  have hpt : EqOn (fun x : ℝ ↦ h x / psqrt (D.ℓ x) / (√(D.r ^ 2 - (x - D.c) ^ 2) : ℂ))
      (fun x ↦ ((m x / √(Qr e₁ e₂ e₃ x) : ℝ) : ℂ)) (Icc e₁ e₂) := by
    intro x hx
    have hl : D.ℓ (x : ℂ) = ((e₃ - x : ℝ) : ℂ) := by
      simp only [D, cycleA, CycleData.ℓ]; push_cast; ring
    have hr2 : D.r ^ 2 - (x - D.c) ^ 2 = (x - e₁) * (e₂ - x) := by simp only [D, cycleA]; ring
    have hq : Qr e₁ e₂ e₃ x = (e₃ - x) * ((x - e₁) * (e₂ - x)) := by unfold Qr; ring
    simp only
    rw [hl, psqrt_ofReal (by linarith [hx.2]), hr2, hm, hq,
      Real.sqrt_mul (show (0 : ℝ) ≤ e₃ - x by linarith [hx.2]) ((x - e₁) * (e₂ - x))]
    push_cast
    rw [div_div]
  obtain ⟨hint', hval⟩ := integral_ofReal_of_eqOn h₁₂.le hint hpt
  refine ⟨hint', ?_⟩
  rw [heq, hval]
  simp only [D, cycleA]
  field_simp

/-- **Cycle `B` collapses onto `[e₂, e₃]`** (where `Q < 0`): for `h` entire with real values
`m(x)` on `ℝ`, `∮_B h dz/y = 2i ∫_{e₂}^{e₃} m(x) dx/√(−Q(x))`, the integrand being integrable.

v3: l. 4740–4746 -/
theorem cycleB_collapse (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) (h : ℂ → ℂ) (hh : Differentiable ℂ h)
    (m : ℝ → ℝ) (hm : ∀ x : ℝ, h x = m x) :
    IntervalIntegrable (fun x ↦ m x / √(-Qr e₁ e₂ e₃ x)) volume e₂ e₃ ∧
    pathIntegral (cycleB h₁₂ h₂₃ hQ).circle (fun z ↦ h z / (cycleB h₁₂ h₂₃ hQ).branch.y z)
      = 2 * I * ((∫ x in e₂..e₃, m x / √(-Qr e₁ e₂ e₃ x) : ℝ) : ℂ) := by
  set D := cycleB h₁₂ h₂₃ hQ
  obtain ⟨hint, heq⟩ := D.circle_collapse h hh.differentiableOn
  have hc : D.c - D.r = e₂ := by simp only [D, cycleB]; ring
  have hc' : D.c + D.r = e₃ := by simp only [D, cycleB]; ring
  rw [hc, hc'] at hint heq
  have hpt : EqOn (fun x : ℝ ↦ h x / psqrt (D.ℓ x) / (√(D.r ^ 2 - (x - D.c) ^ 2) : ℂ))
      (fun x ↦ ((m x / √(-Qr e₁ e₂ e₃ x) : ℝ) : ℂ)) (Icc e₂ e₃) := by
    intro x hx
    have hl : D.ℓ (x : ℂ) = ((x - e₁ : ℝ) : ℂ) := by
      simp only [D, cycleB, CycleData.ℓ]; push_cast; ring
    have hr2 : D.r ^ 2 - (x - D.c) ^ 2 = (x - e₂) * (e₃ - x) := by simp only [D, cycleB]; ring
    have hq : -Qr e₁ e₂ e₃ x = (x - e₁) * ((x - e₂) * (e₃ - x)) := by unfold Qr; ring
    simp only
    rw [hl, psqrt_ofReal (by linarith [hx.1]), hr2, hm, hq,
      Real.sqrt_mul (show (0 : ℝ) ≤ x - e₁ by linarith [hx.1]) ((x - e₂) * (e₃ - x))]
    push_cast
    rw [div_div]
  obtain ⟨hint', hval⟩ := integral_ofReal_of_eqOn h₂₃.le hint hpt
  refine ⟨hint', ?_⟩
  rw [heq, hval]
  simp only [D, cycleB]
  field_simp

end K3Atoms.PeriodLink

namespace K3Atoms.PeriodLink

open Complex Set Polynomial MeasureTheory Periods QuantumPeriods RealPeriods
open scoped Real

variable {Q : ℂ[X]} {e₁ e₂ e₃ : ℝ}

/-! ### The paper's `A`, `B`, `Z₂` and eq. `eq:det-Z2red` -/

/-- `A(γ) = ∮_γ dx/y` (§`subsec:det-qp`).

v3: l. 4724–4725 -/
noncomputable def perA {U : Set ℂ} (Y : Branch Q U) (γ : ClosedPath U) : ℂ :=
  pathIntegral γ (fun z ↦ 1 / Y.y z)

/-- `B(γ) = ∮_γ x dx/y` (§`subsec:det-qp`).

v3: l. 4724–4725 -/
noncomputable def perB {U : Set ℂ} (Y : Branch Q U) (γ : ClosedPath U) : ℂ :=
  pathIntegral γ (fun z ↦ z / Y.y z)

/-- `Z₂(γ) = ∮_γ s₂ dx`, with `s₂ = N₂/y⁵` (see `s2_eq`).

v3: l. 4713–4714 -/
noncomputable def perZ2 (a b : ℂ) {U : Set ℂ} (Y : Branch Q U) (γ : ClosedPath U) : ℂ :=
  pathIntegral γ (fun z ↦ (N2 a b).eval z / Y.y z ^ 5)

/-- `s₂ = N₂/y⁵` is the paper's `s₂ = Q₀''/(8Q₀^{3/2}) − 5Q₀'²/(32Q₀^{5/2})`, with
`Q₀^{1/2} = y`, `Q₀' = 3x² + a`, `Q₀'' = 6x`.

v3: l. 4707–4710 -/
theorem s2_eq {U : Set ℂ} (Y : Branch Q U) (a b : ℂ) (hQ : Q = cubic a b) {z : ℂ} (hz : z ∈ U) :
    (N2 a b).eval z / Y.y z ^ 5
      = 6 * z / (8 * Y.y z ^ 3) - 5 * (3 * z ^ 2 + a) ^ 2 / (32 * Y.y z ^ 5) := by
  have hy := Y.ne_zero z hz
  have hsq : Y.y z ^ 2 = z ^ 3 + a * z + b := by rw [Y.sq z hz, hQ]; simp [cubic]
  have hN : (N2 a b).eval z = (24 * z * Y.y z ^ 2 - 5 * (3 * z ^ 2 + a) ^ 2) / 32 := by
    rw [hsq]; simp [N2]; ring
  rw [hN]
  field_simp
  ring

/-- On the three-root locus `Δ = −((e₁ − e₂)(e₂ − e₃)(e₁ − e₃))² ≠ 0`. -/
theorem disc_ne_zero_of_roots (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) (a b : ℂ) (hc : Q = cubic a b)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) : disc a b ≠ 0 := by
  have hev : ∀ z : ℂ, z ^ 3 + a * z + b = (z - e₁) * (z - e₂) * (z - e₃) := by
    intro z; rw [← hQ, hc]; simp [cubic]
  have E0 := hev 0
  have E1 := hev 1
  have Em := hev (-1)
  have hb : b = -(e₁ * e₂ * e₃ : ℂ) := by linear_combination E0
  have ha : a = (e₁ * e₂ + e₁ * e₃ + e₂ * e₃ : ℂ) := by linear_combination (E1 - Em) / 2
  have hs : (e₃ : ℂ) = -e₁ - e₂ := by linear_combination (E1 + Em - 2 * E0) / 2
  have hD : disc a b = -(((e₁ - e₂) * (e₂ - e₃) * (e₁ - e₃) : ℝ) : ℂ) ^ 2 := by
    rw [disc, ha, hb]; push_cast; rw [hs]; ring
  rw [hD, neg_ne_zero]
  apply pow_ne_zero
  rw [ofReal_ne_zero]
  apply mul_ne_zero (mul_ne_zero _ _) <;> intro h <;> linarith [sub_eq_zero.mp h]

/-- **eq. `eq:det-Z2red` in the paper's form**, for any branch and closed path, when `Δ ≠ 0`:
`Z₂ = (a²/4Δ) A − (9b/8Δ) B`.

v3: eq:det-Z2red, l. 4728 -/
theorem Z2red_paper {U : Set ℂ} (Y : Branch Q U) (a b : ℂ) (hQ : Q = cubic a b)
    (hΔ : disc a b ≠ 0) (γ : ClosedPath U) :
    perZ2 a b Y γ = a ^ 2 / (4 * disc a b) * perA Y γ - 9 * b / (8 * disc a b) * perB Y γ := by
  have h := Z2_period Y a b hQ γ
  simp only [alpha2, beta2] at h
  unfold perZ2 perA perB
  rw [← mul_div_cancel_left₀ (pathIntegral γ fun z ↦ (N2 a b).eval z / Y.y z ^ 5) hΔ, h]
  ring

/-- **eq. `eq:det-Z2red` on the real three-root locus**, on the explicit cycles `A`
(around `[e₁, e₂]`) and `B` (around `[e₂, e₃]`), with `Δ ≠ 0` derived from the roots.

v3: eq:det-Z2red, l. 4728; l. 4740–4746 -/
theorem Z2red_paper_AB (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) (a b : ℂ) (hc : Q = cubic a b)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) :
    (let D := cycleA h₁₂ h₂₃ hQ
     perZ2 a b D.branch D.circle = a ^ 2 / (4 * disc a b) * perA D.branch D.circle
        - 9 * b / (8 * disc a b) * perB D.branch D.circle) ∧
    (let D := cycleB h₁₂ h₂₃ hQ
     perZ2 a b D.branch D.circle = a ^ 2 / (4 * disc a b) * perA D.branch D.circle
        - 9 * b / (8 * disc a b) * perB D.branch D.circle) :=
  ⟨Z2red_paper _ a b hc (disc_ne_zero_of_roots h₁₂ h₂₃ a b hc hQ) _,
    Z2red_paper _ a b hc (disc_ne_zero_of_roots h₁₂ h₂₃ a b hc hQ) _⟩

/-- **The periods `A`, `B` of the explicit cycles as real integrals.** With
`Q(x) = (x − e₁)(x − e₂)(x − e₃)` (`Q > 0` on `(e₁, e₂)`, `Q < 0` on `(e₂, e₃)`):
`A(γ_A) = 2∫_{e₁}^{e₂} dx/√Q`, `B(γ_A) = 2∫_{e₁}^{e₂} x dx/√Q`,
`A(γ_B) = 2i∫_{e₂}^{e₃} dx/√(−Q)`, `B(γ_B) = 2i∫_{e₂}^{e₃} x dx/√(−Q)`,
all four integrands being integrable on their intervals.

v3: l. 4740–4746 -/
theorem periods_AB_real (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) :
    (let D := cycleA h₁₂ h₂₃ hQ
     perA D.branch D.circle = 2 * ((∫ x in e₁..e₂, 1 / √(Qr e₁ e₂ e₃ x) : ℝ) : ℂ) ∧
     perB D.branch D.circle = 2 * ((∫ x in e₁..e₂, x / √(Qr e₁ e₂ e₃ x) : ℝ) : ℂ)) ∧
    (let D := cycleB h₁₂ h₂₃ hQ
     perA D.branch D.circle = 2 * I * ((∫ x in e₂..e₃, 1 / √(-Qr e₁ e₂ e₃ x) : ℝ) : ℂ) ∧
     perB D.branch D.circle = 2 * I * ((∫ x in e₂..e₃, x / √(-Qr e₁ e₂ e₃ x) : ℝ) : ℂ)) ∧
    IntervalIntegrable (fun x ↦ 1 / √(Qr e₁ e₂ e₃ x)) volume e₁ e₂ ∧
    IntervalIntegrable (fun x ↦ x / √(Qr e₁ e₂ e₃ x)) volume e₁ e₂ ∧
    IntervalIntegrable (fun x ↦ 1 / √(-Qr e₁ e₂ e₃ x)) volume e₂ e₃ ∧
    IntervalIntegrable (fun x ↦ x / √(-Qr e₁ e₂ e₃ x)) volume e₂ e₃ := by
  have hA1 := cycleA_collapse h₁₂ h₂₃ hQ (fun _ ↦ 1) (differentiable_const _) (fun _ ↦ 1)
    (fun _ ↦ by simp)
  have hAx := cycleA_collapse h₁₂ h₂₃ hQ (fun z ↦ z) differentiable_id (fun x ↦ x)
    (fun _ ↦ rfl)
  have hB1 := cycleB_collapse h₁₂ h₂₃ hQ (fun _ ↦ 1) (differentiable_const _) (fun _ ↦ 1)
    (fun _ ↦ by simp)
  have hBx := cycleB_collapse h₁₂ h₂₃ hQ (fun z ↦ z) differentiable_id (fun x ↦ x)
    (fun _ ↦ rfl)
  exact ⟨⟨hA1.2, hAx.2⟩, ⟨hB1.2, hBx.2⟩, hA1.1, hAx.1, hB1.1, hBx.1⟩

end K3Atoms.PeriodLink

namespace K3Atoms.PeriodLink

open Complex Set Polynomial MeasureTheory Periods QuantumPeriods RealPeriods Filter Topology
open scoped Real Interval

variable {Q : ℂ[X]}

/-! ### `A = 2∂_b Z₀`, `B = 2∂_a Z₀` by differentiating under the integral sign -/

theorem hasDerivAt_psqrt {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt psqrt (1 / (2 * psqrt w)) w := by
  have h : HasDerivAt psqrt ((2⁻¹ : ℂ) * w ^ ((2⁻¹ : ℂ) - 1)) w :=
    (Complex.hasStrictDerivAt_cpow_const hw).hasDerivAt
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have hp : psqrt w ≠ 0 := psqrt_ne_zero hw0
  have hsq := psqrt_sq w
  convert h using 1
  rw [cpow_sub _ _ hw0, cpow_one]
  change 1 / (2 * psqrt w) = 2⁻¹ * (psqrt w / w)
  rw [show (2⁻¹ : ℂ) * (psqrt w / w) = 2⁻¹ * (psqrt w / psqrt w ^ 2) by rw [hsq] ]
  field_simp

theorem pathIntegral_congr {U : Set ℂ} (c : ClosedPath U) {f g : ℂ → ℂ}
    (h : ∀ z ∈ U, f z = g z) : pathIntegral c f = pathIntegral c g := by
  unfold pathIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le c.le] at ht
  simp only [h _ (c.mem t ht)]

/-- **Differentiation of a deformed period at `t = 0`.** For a branch `y` on `U`, a closed path
in `U` and `φ` continuous on `U`:
`d/dt|₀ ∮ y √(1 + tφ) dz = ∮ y φ/2 dz` (principal root; `1 + tφ` stays near `1` on the path). -/
theorem hasDerivAt_period_deform {U : Set ℂ} (Y : Branch Q U) (c : ClosedPath U) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ U) :
    HasDerivAt (fun t : ℂ ↦ pathIntegral c (fun z ↦ Y.y z * psqrt (1 + t * φ z)))
      (pathIntegral c (fun z ↦ Y.y z * φ z / 2)) 0 := by
  have hγ : ContinuousOn c.γ (Icc c.t₀ c.t₁) := fun t ht ↦
    (c.hasDerivAt t ht).continuousAt.continuousWithinAt
  set p : ℝ → ℂ := fun θ ↦ φ (c.γ θ) with hpdef
  set q : ℝ → ℂ := fun θ ↦ Y.y (c.γ θ) * c.γ' θ with hqdef
  have hp : ContinuousOn p (Icc c.t₀ c.t₁) := hφ.comp hγ c.mem
  have hq : ContinuousOn q (Icc c.t₀ c.t₁) := ((continuousOn_y Y).comp hγ c.mem).mul c.cont'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  set M' := |M| + 1 with hM'
  have hM'pos : 0 < M' := by positivity
  have hMM : ∀ θ ∈ Icc c.t₀ c.t₁, ‖p θ‖ ≤ M' := fun θ hθ ↦
    (hM θ hθ).trans (by linarith [le_abs_self M])
  set ε := 1 / (2 * M') with hε
  have hεpos : 0 < ε := by positivity
  -- on the ball, `1 + t p` has real part `> 1/2`
  have hre : ∀ t ∈ Metric.ball (0 : ℂ) ε, ∀ θ ∈ Icc c.t₀ c.t₁, 1 / 2 < (1 + t * p θ).re := by
    intro t ht θ hθ
    rw [Metric.mem_ball, dist_zero_right] at ht
    have h1 : ‖t * p θ‖ < 1 / 2 := by
      rw [norm_mul]
      calc ‖t‖ * ‖p θ‖ ≤ ‖t‖ * M' := mul_le_mul_of_nonneg_left (hMM θ hθ) (norm_nonneg _)
        _ < ε * M' := mul_lt_mul_of_pos_right ht hM'pos
        _ = 1 / 2 := by rw [hε]; field_simp
    have h2 := neg_le_of_abs_le (abs_re_le_norm (t * p θ))
    rw [add_re, one_re]; linarith
  have hslit : ∀ t ∈ Metric.ball (0 : ℂ) ε, ∀ θ ∈ Icc c.t₀ c.t₁, 1 + t * p θ ∈ slitPlane :=
    fun t ht θ hθ ↦ mem_slitPlane_iff.mpr (Or.inl (by linarith [hre t ht θ hθ]))
  set F : ℂ → ℝ → ℂ := fun t θ ↦ q θ * psqrt (1 + t * p θ) with hF
  set F' : ℂ → ℝ → ℂ := fun t θ ↦ q θ * (p θ / (2 * psqrt (1 + t * p θ))) with hF'
  have hFc : ∀ t ∈ Metric.ball (0 : ℂ) ε, ContinuousOn (F t) (Icc c.t₀ c.t₁) := by
    intro t ht
    have : ContinuousOn (fun θ ↦ 1 + t * p θ) (Icc c.t₀ c.t₁) :=
      continuousOn_const.add (continuousOn_const.mul hp)
    exact hq.mul (this.cpow_const (fun θ hθ ↦ hslit t ht θ hθ))
  have hball0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ε := Metric.mem_ball_self hεpos
  have hF'c : ContinuousOn (F' 0) (Icc c.t₀ c.t₁) := by
    have h1 : ContinuousOn (fun θ ↦ psqrt (1 + 0 * p θ)) (Icc c.t₀ c.t₁) :=
      (continuousOn_const.add (continuousOn_const.mul hp)).cpow_const
        (fun θ hθ ↦ hslit 0 hball0 θ hθ)
    exact hq.mul (hp.div (continuousOn_const.mul h1) fun θ hθ ↦
      mul_ne_zero two_ne_zero (psqrt_ne_zero (slitPlane_ne_zero (hslit 0 hball0 θ hθ))))
  have hsub : Ι c.t₀ c.t₁ ⊆ Icc c.t₀ c.t₁ := by
    rw [uIoc_of_le c.le]; exact Ioc_subset_Icc_self
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := 0) (bound := fun _ ↦ K * M')
    (Metric.ball_mem_nhds 0 hεpos)
    (eventually_of_mem (Metric.ball_mem_nhds 0 hεpos) fun t ht ↦
      ((hFc t ht).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    ((hFc 0 hball0).intervalIntegrable_of_Icc c.le)
    ((hF'c.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun θ hθ t ht ↦ by
      have hθ' := hsub hθ
      have hn : 1 / 2 < ‖psqrt (1 + t * p θ)‖ := by
        have h1 : ‖psqrt (1 + t * p θ)‖ ^ 2 = ‖1 + t * p θ‖ := by
          rw [← norm_pow, psqrt_sq]
        have h2 := (hre t ht θ hθ').trans_le (re_le_norm _)
        nlinarith [norm_nonneg (psqrt (1 + t * p θ))]
      simp only [hF', norm_mul, norm_div, Complex.norm_two]
      have hK' := hK θ hθ'
      have hdiv : ‖p θ‖ / (2 * ‖psqrt (1 + t * p θ)‖) ≤ M' := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hMM θ hθ', norm_nonneg (p θ)]
      exact mul_le_mul hK' hdiv (by positivity) (le_trans (norm_nonneg _) hK'))
    intervalIntegrable_const
    (Eventually.of_forall fun θ hθ t ht ↦ by
      have hθ' := hsub hθ
      have hd := (hasDerivAt_psqrt (hslit t ht θ hθ')).comp t
        (((hasDerivAt_id t).mul_const (p θ)).const_add 1)
      have := hd.const_mul (q θ)
      refine HasDerivAt.congr_deriv (f := fun x ↦ F x θ) this ?_
      simp only [hF']
      field_simp)
  have hval : ∫ θ in c.t₀..c.t₁, F' 0 θ = pathIntegral c (fun z ↦ Y.y z * φ z / 2) := by
    unfold pathIntegral
    apply intervalIntegral.integral_congr
    intro θ _
    have h1 : psqrt 1 = 1 := by simp [psqrt]
    simp only [hF', hpdef, hqdef, zero_mul, add_zero, h1]
    ring
  have hfun : (fun t : ℂ ↦ pathIntegral c (fun z ↦ Y.y z * psqrt (1 + t * φ z)))
      = fun t ↦ ∫ θ in c.t₀..c.t₁, F t θ := by
    funext t
    unfold pathIntegral
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [hF, hpdef, hqdef]
    ring
  rw [hfun, ← hval]
  exact key.2

/-- The deformed branch `y_{a′,b′} = y √(1 + ((a′ − a)z + (b′ − b))/y²)`, a branch of
`√(z³ + a′z + b′)` along the path for `(a′, b′)` near `(a, b)` (`deformed_sq`). -/
noncomputable def yDef {U : Set ℂ} (Y : Branch Q U) (a b a' b' : ℂ) (z : ℂ) : ℂ :=
  Y.y z * psqrt (1 + ((a' - a) * z + (b' - b)) / Y.y z ^ 2)

/-- `yDef` is a square root of the deformed cubic: `y_{a′,b′}² = z³ + a′z + b′` on `U`. -/
theorem deformed_sq {U : Set ℂ} (Y : Branch Q U) (a b : ℂ) (hQ : Q = cubic a b) (a' b' : ℂ)
    {z : ℂ} (hz : z ∈ U) : yDef Y a b a' b' z ^ 2 = (cubic a' b').eval z := by
  have hy := Y.ne_zero z hz
  have hsq : Y.y z ^ 2 = z ^ 3 + a * z + b := by rw [Y.sq z hz, hQ]; simp [cubic]
  simp only [cubic, eval_add, eval_pow, eval_X, eval_mul, eval_C]
  rw [yDef, mul_pow, psqrt_sq]
  field_simp
  rw [hsq]; ring

/-- **The classical period** `Z₀(γ)(a′, b′) = ∮_γ y_{a′,b′} dz`, `γ` fixed, for `(a′, b′)` near
`(a, b)`; at `(a, b)` it is `∮_γ y dz` (`Z0_base`). `yDef` uses the principal square root of
`1 + δ/y²`, so `Z0` is the analytically continued period only for `(a′, b′)` close enough to
`(a, b)` that `1 + δ/y²` stays off the cut along `γ`; only derivatives at `(a, b)` are used.

v3: l. 4712–4714 -/
noncomputable def Z0 {U : Set ℂ} (Y : Branch Q U) (γ : ClosedPath U) (a b a' b' : ℂ) : ℂ :=
  pathIntegral γ (yDef Y a b a' b')

theorem Z0_base {U : Set ℂ} (Y : Branch Q U) (γ : ClosedPath U) (a b : ℂ) :
    Z0 Y γ a b a b = pathIntegral γ Y.y := by
  unfold Z0
  apply pathIntegral_congr
  intro z _
  simp [yDef, psqrt]

/-- **`A = 2∂_b Z₀`** (§`subsec:det-qp`, after eq. `eq:det-Z2red`, and the
derivative statement before eq. `eq:app-symp`): `∂_b Z₀(γ) = ½ ∮_γ dz/y` (a partial
derivative: `a′ = a` frozen).

v3-note: Partial derivative at the base point (the total differential is `hasFDerivAt_Z0`).
`a, b` label the base point; no hypothesis `Q = x³ + ax + b`.

v3: l. 4733; l. 6816–6818 -/
theorem hasDerivAt_Z0_b {U : Set ℂ} (Y : Branch Q U) (γ : ClosedPath U) (a b : ℂ) :
    HasDerivAt (fun b' ↦ Z0 Y γ a b a b') (perA Y γ / 2) b := by
  have hφ : ContinuousOn (fun z ↦ 1 / Y.y z ^ 2) U := by
    simpa using continuousOn_poly_div Y 1 2
  have h0 : HasDerivAt (fun t : ℂ ↦ pathIntegral γ
      (fun z ↦ Y.y z * psqrt (1 + t * (1 / Y.y z ^ 2))))
      (pathIntegral γ (fun z ↦ Y.y z * (1 / Y.y z ^ 2) / 2)) (b - b) := by
    rw [sub_self]; exact hasDerivAt_period_deform Y γ hφ
  have h := h0.comp_sub_const b b
  have hf : (fun b' ↦ Z0 Y γ a b a b') =
      fun b' ↦ pathIntegral γ (fun z ↦ Y.y z * psqrt (1 + (b' - b) * (1 / Y.y z ^ 2))) := by
    funext b'; unfold Z0; apply pathIntegral_congr; intro z _; unfold yDef; congr 2; ring
  have hv : pathIntegral γ (fun z ↦ Y.y z * (1 / Y.y z ^ 2) / 2) = perA Y γ / 2 := by
    rw [perA, div_eq_mul_inv (pathIntegral γ _), mul_comm, ← pathIntegral_const_mul]
    apply pathIntegral_congr
    intro z hz
    have := Y.ne_zero z hz
    field_simp
  rw [hf, ← hv]
  exact h

/-- **`B = 2∂_a Z₀`**: `∂_a Z₀(γ) = ½ ∮_γ z dz/y` (a partial derivative: `b′ = b` frozen; the
joint derivative in `(a′, b′)` is `hasFDerivAt_Z0`).

v3-note: Partial derivative at the base point (the total differential is `hasFDerivAt_Z0`).
`a, b` label the base point; no hypothesis `Q = x³ + ax + b`.

v3: l. 4733; l. 6846–6848 -/
theorem hasDerivAt_Z0_a {U : Set ℂ} (Y : Branch Q U) (γ : ClosedPath U) (a b : ℂ) :
    HasDerivAt (fun a' ↦ Z0 Y γ a b a' b) (perB Y γ / 2) a := by
  have hφ : ContinuousOn (fun z ↦ z / Y.y z ^ 2) U := by
    simpa using continuousOn_poly_div Y X 2
  have h0 : HasDerivAt (fun t : ℂ ↦ pathIntegral γ
      (fun z ↦ Y.y z * psqrt (1 + t * (z / Y.y z ^ 2))))
      (pathIntegral γ (fun z ↦ Y.y z * (z / Y.y z ^ 2) / 2)) (a - a) := by
    rw [sub_self]; exact hasDerivAt_period_deform Y γ hφ
  have h := h0.comp_sub_const a a
  have hf : (fun a' ↦ Z0 Y γ a b a' b) =
      fun a' ↦ pathIntegral γ (fun z ↦ Y.y z * psqrt (1 + (a' - a) * (z / Y.y z ^ 2))) := by
    funext a'; unfold Z0; apply pathIntegral_congr; intro z _; unfold yDef; congr 2; ring
  have hv : pathIntegral γ (fun z ↦ Y.y z * (z / Y.y z ^ 2) / 2) = perB Y γ / 2 := by
    rw [perB, div_eq_mul_inv (pathIntegral γ _), mul_comm, ← pathIntegral_const_mul]
    apply pathIntegral_congr
    intro z hz
    have := Y.ne_zero z hz
    field_simp
  rw [hf, ← hv]
  exact h

/-- `2 ∂_b Z₀ = A` and `2 ∂_a Z₀ = B`, as stated in §`subsec:det-qp` (partial derivatives at the
base point). No hypothesis ties `Q` to `x³ + ax + b` here: `Z0 Y γ a b a′ b′` depends only on
the shifts `a′ − a`, `b′ − b`, so `a, b` only label the base point; with `Q = cubic a b`
(`deformed_sq`) `Z₀` is the paper's period of `√(x³ + a′x + b′)`.

v3-note: Partial derivatives at the base point (the total differential is `hasFDerivAt_Z0`).
`a, b` label the base point; no hypothesis `Q = x³ + ax + b`.

v3: l. 4733; l. 4746–4747 -/
theorem two_deriv_Z0 {U : Set ℂ} (Y : Branch Q U) (γ : ClosedPath U) (a b : ℂ) :
    2 * deriv (fun b' ↦ Z0 Y γ a b a b') b = perA Y γ ∧
      2 * deriv (fun a' ↦ Z0 Y γ a b a' b) a = perB Y γ := by
  rw [(hasDerivAt_Z0_b Y γ a b).deriv, (hasDerivAt_Z0_a Y γ a b).deriv]
  constructor <;> ring

/-- **Joint differentiability of a two-parameter deformed period at `0`.** For a branch `y` on `U`,
a closed path in `U` and `φ`, `ψ` continuous on `U`, the period
`(s, t) ↦ ∮ y √(1 + sφ + tψ) dz` is complex-differentiable at `(0, 0)` as a function on `ℂ²`
(differentiation under the integral sign,
`intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`;
the integrand is smooth in `(s, t)` on a ball where `1 + sφ + tψ` stays in `Re > 1/2`). -/
theorem hasFDerivAt_period_deform₂ {U : Set ℂ} (Y : Branch Q U) (c : ClosedPath U)
    {φ ψ : ℂ → ℂ} (hφ : ContinuousOn φ U) (hψ : ContinuousOn ψ U) :
    DifferentiableAt ℂ (fun x : ℂ × ℂ ↦
      pathIntegral c (fun z ↦ Y.y z * psqrt (1 + (x.1 * φ z + x.2 * ψ z)))) 0 := by
  have hγ : ContinuousOn c.γ (Icc c.t₀ c.t₁) := fun t ht ↦
    (c.hasDerivAt t ht).continuousAt.continuousWithinAt
  set p : ℝ → ℂ := fun θ ↦ φ (c.γ θ) with hpdef
  set r : ℝ → ℂ := fun θ ↦ ψ (c.γ θ) with hrdef
  set q : ℝ → ℂ := fun θ ↦ Y.y (c.γ θ) * c.γ' θ with hqdef
  have hp : ContinuousOn p (Icc c.t₀ c.t₁) := hφ.comp hγ c.mem
  have hr : ContinuousOn r (Icc c.t₀ c.t₁) := hψ.comp hγ c.mem
  have hq : ContinuousOn q (Icc c.t₀ c.t₁) := ((continuousOn_y Y).comp hγ c.mem).mul c.cont'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hr
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  set M' := |M| + |N| + 1 with hM'
  have hM'pos : 0 < M' := by positivity
  have hMM : ∀ θ ∈ Icc c.t₀ c.t₁, ‖p θ‖ ≤ M' := fun θ hθ ↦
    (hM θ hθ).trans (by linarith [le_abs_self M, abs_nonneg N])
  have hNN : ∀ θ ∈ Icc c.t₀ c.t₁, ‖r θ‖ ≤ M' := fun θ hθ ↦
    (hN θ hθ).trans (by linarith [le_abs_self N, abs_nonneg M])
  set ε := 1 / (4 * M') with hε
  have hεpos : 0 < ε := by positivity
  set L : ℂ × ℂ → ℝ → ℂ := fun x θ ↦ x.1 * p θ + x.2 * r θ with hL
  have hLsmall : ∀ x ∈ Metric.ball (0 : ℂ × ℂ) ε, ∀ θ ∈ Icc c.t₀ c.t₁, ‖L x θ‖ < 1 / 2 := by
    intro x hx θ hθ
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
    have h2 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
    calc ‖L x θ‖ ≤ ‖x.1‖ * ‖p θ‖ + ‖x.2‖ * ‖r θ‖ := by
          simp only [hL]; exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ‖x‖ * M' + ‖x‖ * M' :=
          add_le_add (mul_le_mul h1 (hMM θ hθ) (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul h2 (hNN θ hθ) (norm_nonneg _) (norm_nonneg _))
      _ < ε * M' + ε * M' := by nlinarith
      _ = 1 / 2 := by rw [hε]; field_simp; ring
  have hre : ∀ x ∈ Metric.ball (0 : ℂ × ℂ) ε, ∀ θ ∈ Icc c.t₀ c.t₁, 1 / 2 < (1 + L x θ).re := by
    intro x hx θ hθ
    have h2 := neg_le_of_abs_le (abs_re_le_norm (L x θ))
    have := hLsmall x hx θ hθ
    rw [add_re, one_re]; linarith
  have hslit : ∀ x ∈ Metric.ball (0 : ℂ × ℂ) ε, ∀ θ ∈ Icc c.t₀ c.t₁, 1 + L x θ ∈ slitPlane :=
    fun x hx θ hθ ↦ mem_slitPlane_iff.mpr (Or.inl (by linarith [hre x hx θ hθ]))
  set F : ℂ × ℂ → ℝ → ℂ := fun x θ ↦ q θ * psqrt (1 + L x θ) with hF
  set D : ℝ → ℂ × ℂ →L[ℂ] ℂ := fun θ ↦
    p θ • ContinuousLinearMap.fst ℂ ℂ ℂ + r θ • ContinuousLinearMap.snd ℂ ℂ ℂ with hD
  set F' : ℂ × ℂ → ℝ → ℂ × ℂ →L[ℂ] ℂ := fun x θ ↦
    q θ • ((1 / (2 * psqrt (1 + L x θ))) • D θ) with hF'
  have hLc : ∀ x, ContinuousOn (fun θ ↦ 1 + L x θ) (Icc c.t₀ c.t₁) := fun x ↦
    continuousOn_const.add ((continuousOn_const.mul hp).add (continuousOn_const.mul hr))
  have hFc : ∀ x ∈ Metric.ball (0 : ℂ × ℂ) ε, ContinuousOn (F x) (Icc c.t₀ c.t₁) := fun x hx ↦
    hq.mul ((hLc x).cpow_const (fun θ hθ ↦ hslit x hx θ hθ))
  have hball0 : (0 : ℂ × ℂ) ∈ Metric.ball (0 : ℂ × ℂ) ε := Metric.mem_ball_self hεpos
  have hF'c : ContinuousOn (F' 0) (Icc c.t₀ c.t₁) := by
    have h1 : ContinuousOn (fun θ ↦ psqrt (1 + L 0 θ)) (Icc c.t₀ c.t₁) :=
      (hLc 0).cpow_const (fun θ hθ ↦ hslit 0 hball0 θ hθ)
    have hDc : ContinuousOn D (Icc c.t₀ c.t₁) :=
      (hp.smul continuousOn_const).add (hr.smul continuousOn_const)
    exact hq.smul ((continuousOn_const.div (continuousOn_const.mul h1) fun θ hθ ↦
      mul_ne_zero two_ne_zero (psqrt_ne_zero (slitPlane_ne_zero (hslit 0 hball0 θ hθ)))).smul hDc)
  have hsub : Ι c.t₀ c.t₁ ⊆ Icc c.t₀ c.t₁ := by
    rw [uIoc_of_le c.le]; exact Ioc_subset_Icc_self
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (F := F) (F' := F') (x₀ := 0) (bound := fun _ ↦ K * (2 * M'))
    (Metric.ball_mem_nhds 0 hεpos)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hεpos) fun x hx ↦
      ((hFc x hx).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    ((hFc 0 hball0).intervalIntegrable_of_Icc c.le)
    ((hF'c.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun θ hθ x hx ↦ by
      have hθ' := hsub hθ
      have hn : 1 / 2 < ‖psqrt (1 + L x θ)‖ := by
        have h1 : ‖psqrt (1 + L x θ)‖ ^ 2 = ‖1 + L x θ‖ := by
          rw [← norm_pow, psqrt_sq]
        have h2 := (hre x hx θ hθ').trans_le (re_le_norm _)
        nlinarith [norm_nonneg (psqrt (1 + L x θ))]
      refine ContinuousLinearMap.opNorm_le_bound _
        (by have := (norm_nonneg _).trans (hK θ hθ'); positivity)
        fun v ↦ ?_
      have happ : F' x θ v = q θ * (1 / (2 * psqrt (1 + L x θ)) * (p θ * v.1 + r θ * v.2)) := by
        simp [hF', hD]; ring
      rw [happ, norm_mul (q θ), norm_mul (1 / _), norm_div, norm_one, norm_mul (2 : ℂ),
        Complex.norm_two]
      have hK' := hK θ hθ'
      have hv : ‖p θ * v.1 + r θ * v.2‖ ≤ 2 * M' * ‖v‖ := by
        calc ‖p θ * v.1 + r θ * v.2‖ ≤ ‖p θ‖ * ‖v.1‖ + ‖r θ‖ * ‖v.2‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ M' * ‖v‖ + M' * ‖v‖ :=
              add_le_add (mul_le_mul (hMM θ hθ') (norm_fst_le v) (norm_nonneg _) hM'pos.le)
                (mul_le_mul (hNN θ hθ') (norm_snd_le v) (norm_nonneg _) hM'pos.le)
          _ = 2 * M' * ‖v‖ := by ring
      have hc : 1 / (2 * ‖psqrt (1 + L x θ)‖) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc ‖q θ‖ * (1 / (2 * ‖psqrt (1 + L x θ)‖) * ‖p θ * v.1 + r θ * v.2‖)
          ≤ K * (1 * (2 * M' * ‖v‖)) := by
            gcongr
            · exact (norm_nonneg _).trans hK'
          _ = K * (2 * M') * ‖v‖ := by ring)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ hθ x hx ↦ by
      have hθ' := hsub hθ
      have hin : HasFDerivAt (fun x : ℂ × ℂ ↦ 1 + L x θ) (D θ) x := by
        have := ((hasFDerivAt_fst (𝕜 := ℂ) (p := x)).mul_const (p θ)).add
          ((hasFDerivAt_snd (𝕜 := ℂ) (p := x)).mul_const (r θ))
        exact (this.const_add 1)
      have hd := (hasDerivAt_psqrt (hslit x hx θ hθ')).comp_hasFDerivAt x hin
      exact hd.const_mul (q θ))
  have hfun : (fun x : ℂ × ℂ ↦ pathIntegral c (fun z ↦ Y.y z * psqrt (1 + (x.1 * φ z + x.2 * ψ z))))
      = fun x ↦ ∫ θ in c.t₀..c.t₁, F x θ := by
    funext x
    unfold pathIntegral
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [hF, hpdef, hrdef, hqdef, hL]
    ring
  rw [hfun]
  exact key.differentiableAt


/-- **The total differential of `Z₀`** (before eq. `eq:app-symp`, `dZ_i = ½(B_i da + A_i db)`):
`(a′, b′) ↦ Z₀(γ)(a′, b′)` is complex-differentiable on `ℂ²` at the base point `(a, b)`, with
Fréchet derivative `dZ₀ = ½ B da + ½ A db` (`A = perA`, `B = perB`). The partial derivatives are
`hasDerivAt_Z0_a`, `hasDerivAt_Z0_b`; joint differentiability comes from
`hasFDerivAt_period_deform₂`, and the derivative is identified with the partials by uniqueness.

v3-note: At the base point `(a, b)` (the only point where `Z0`, built from a principal root, is
claimed to be the period); `a, b` label the base point, no hypothesis `Q = x³ + ax + b`.

v3: l. 6846–6848; l. 4733 -/
theorem hasFDerivAt_Z0 {U : Set ℂ} (Y : Branch Q U) (γ : ClosedPath U) (a b : ℂ) :
    HasFDerivAt (fun p : ℂ × ℂ ↦ Z0 Y γ a b p.1 p.2)
      ((perB Y γ / 2) • ContinuousLinearMap.fst ℂ ℂ ℂ
        + (perA Y γ / 2) • ContinuousLinearMap.snd ℂ ℂ ℂ) (a, b) := by
  have hφ : ContinuousOn (fun z ↦ z / Y.y z ^ 2) U := by
    simpa using continuousOn_poly_div Y X 2
  have hψ : ContinuousOn (fun z ↦ 1 / Y.y z ^ 2) U := by
    simpa using continuousOn_poly_div Y 1 2
  have h0 := hasFDerivAt_period_deform₂ Y γ hφ hψ
  have hf : (fun p : ℂ × ℂ ↦ Z0 Y γ a b p.1 p.2) = (fun x : ℂ × ℂ ↦
      pathIntegral γ (fun z ↦ Y.y z * psqrt (1 + (x.1 * (z / Y.y z ^ 2) + x.2 * (1 / Y.y z ^ 2)))))
        ∘ (fun p : ℂ × ℂ ↦ p - (a, b)) := by
    funext p
    rw [Function.comp_apply, Z0]
    refine pathIntegral_congr γ (fun z _ ↦ ?_)
    rw [yDef, Prod.fst_sub, Prod.snd_sub]
    congr 3
    ring
  have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ Z0 Y γ a b p.1 p.2) (a, b) := by
    rw [hf]
    exact DifferentiableAt.comp (a, b) (by simpa using h0)
      ((differentiableAt_id).sub_const (a, b))
  set D := fderiv ℂ (fun p : ℂ × ℂ ↦ Z0 Y γ a b p.1 p.2) (a, b)
  have hD : HasFDerivAt (fun p : ℂ × ℂ ↦ Z0 Y γ a b p.1 p.2) D (a, b) := hd.hasFDerivAt
  have h10 : D (1, 0) = perB Y γ / 2 := by
    have hl : HasDerivAt (fun a' : ℂ ↦ (a', b)) (1, 0) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
    exact (hD.comp_hasDerivAt (f := fun a' : ℂ ↦ (a', b)) a hl).unique (hasDerivAt_Z0_a Y γ a b)
  have h01 : D (0, 1) = perA Y γ / 2 := by
    have hl : HasDerivAt (fun b' : ℂ ↦ (a, b')) (0, 1) b :=
      (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
    exact (hD.comp_hasDerivAt (f := fun b' : ℂ ↦ (a, b')) b hl).unique (hasDerivAt_Z0_b Y γ a b)
  convert hD using 1
  ext
  · simp [← h10]
  · simp [← h01]

end K3Atoms.PeriodLink
