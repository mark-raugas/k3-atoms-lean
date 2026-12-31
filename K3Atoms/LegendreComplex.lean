module

public import Mathlib
public import K3Atoms.LegendrePeriods

/-!
# The Legendre relation and eq. `eq:app-symp` for complex roots

Supports, in arXiv:2608.12191 (v3), App. `app:det`, "The symplectic constant" (v3: l. 6844–6891),
for complex `(a, b)` with `Δ ≠ 0`, extending `LegendrePeriods` (real three-root locus).

## Main definitions

* `S`, `T`, `F`, `G`: the normalised integrands and their circle integrals;
* `domain`, `Lfun`: the admissible Legendre parameters and the Legendre combination;
* `PairCycle`, `pairA`, `pairB`: cycles around a pair of roots, with a branch of `√Q`;
* `lamOf`: the Legendre parameter of an ordered triple of roots.

## Main results

Let `Q(z) = (z − e₁)(z − e₂)(z − e₃)` with distinct complex roots, labelled so that
`λ = (e₃ − e₁)/(e₂ − e₁)` lies in `domain = {Re λ > 0, |λ − ½| > ½}` (`e₃` outside the closed disc
on `[e₁, e₂]`, `e₁` outside the closed disc on `[e₂, e₃]`). Every triple of distinct points can be
so labelled (`exists_labelling`: a shortest side of the root triangle as `[e₁, e₂]`). The cycles
are circles: `γ_A` around `[e₁, e₂]` and `γ_B` around `[e₂, e₃]` (`pairA`, `pairB`, instances of
`PairCycle`), each with an explicit branch of `√Q`; the two branches are normalised by one square
root `σ` of `e₂ − e₁`. Then
* `legendre_periods_complex`: `B(γ_A)A(γ_B) − A(γ_A)B(γ_B) = −8πi`;
* `app_symp_complex`: `dZ_A ∧ dZ_B = ¼(B_A A_B − A_A B_B) da ∧ db = −2πi da ∧ db` (total
  differentials of `PeriodLink.Z0`);
* `app_symp_cubic`: for `x³ + ax + b` with `Δ = 4a³ + 27b² ≠ 0`, every `(a, b) ∈ ℂ²`: a labelling
  of the roots and the two circles exist with `dZ_A ∧ dZ_B = −2πi da ∧ db`.

## Implementation notes

**Route.**
1. *Normal form.* For a pair `[c − r, c + r]` with third root `c + r/ρ`, `|ρ| < 1`, put
   `z = c + rw`. Then `A = F(ρ)/κ`, `B = (cF(ρ) + rG(ρ))/κ` (`PairCycle.perA_eq`, `perB_eq`), where
   `F(ρ) = ∮ dw/(w√(1 − w⁻²)√(1 − ρw))`, `G(ρ) = ∮ dw/(√(1 − w⁻²)√(1 − ρw))` over `|w| = s`,
   `1 < s < 1/|ρ|` (independent of `s` by Cauchy on the annulus, `circle_indep`).
2. *Holomorphy.* `F`, `G` are holomorphic on the unit disc (`hasDerivAt_F`, `hasDerivAt_G`:
   differentiation under the integral sign, `hasDerivAt_circle_T`).
3. *Picard–Fuchs.* One exact form, `d(w√(1 − w⁻²)/√(1 − ρw))`, gives
   `(1 − ρ²)F′ = (ρF − G)/2` and `ρ(1 − ρ²)G′ = (ρF − (2 − ρ²)G)/2` (`pf_F`, `pf_G`).
4. *Constancy.* For roots `0, 1, λ` the combination is an explicit function `Lfun λ` of
   `F, G` at `ρ_A = 1/(2λ − 1)`, `ρ_B = (1 − λ)/(1 + λ)` (`combination_eq_Lfun` shows it is the
   combination for any roots with this `λ`), and `Lfun′ = 0` on `domain` (`hasDerivAt_Lfun`), so
   `Lfun` is constant on open convex subsets (`Lfun_const_on`); a chain of three such sets joins
   any `λ ∈ domain` to `λ = 2` (`Lfun_eq_two`).
5. *The constant.* At `λ = 2` (roots `0, 1, 2`) the combination is that of the real-locus circles
   of `RealPeriods`, `−8πi` by `LegendrePeriods.legendre_periods` (`Lfun_two`).

Every derivative is a `HasDerivAt`/`HasFDerivAt`, every period an integral of a continuous
function over a compact interval; nothing is assumed.

**Not formalised.** That `γ_A`, `γ_B` form a (symplectic) basis of `H₁(E_{a,b})`, and periods
over arbitrary cycles. The labelling with `λ ∈ domain` is no restriction on `(a, b)`, but it fixes
which two vanishing cycles are used; relabelling (period vectors related by `SL₂(ℤ)`) and the
continuous transport of a period basis along paths of roots, with the combination constant, are in
`LegendreMonodromy` (`relabel_SL2`, `transport`).

## References

* arXiv:2608.12191 (v3), App. `app:det`, eq. `eq:app-symp`
-/

@[expose] public section

namespace K3Atoms.LegendreComplex

open Complex Set Metric Filter Topology Polynomial
open K3Atoms.RealPeriods (psqrt psqrt_sq psqrt_ne_zero)
open scoped Real

/-! ### The normalised integrands in the `w`-plane -/

/-- `S(w) = √(1 − w⁻²)` (principal root). -/
noncomputable def S (w : ℂ) : ℂ := psqrt (1 - 1 / w ^ 2)

/-- `T_ρ(w) = √(1 − ρw)` (principal root). -/
noncomputable def T (ρ w : ℂ) : ℂ := psqrt (1 - ρ * w)

/-- The annulus `1 < |w| < 1/|ρ|` (all `|w| > 1` when `ρ = 0`). -/
def ann (ρ : ℂ) : Set ℂ := {w | 1 < ‖w‖ ∧ ‖ρ‖ * ‖w‖ < 1}

theorem isOpen_ann (ρ : ℂ) : IsOpen (ann ρ) := by
  have h1 : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have h2 : IsOpen {w : ℂ | ‖ρ‖ * ‖w‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

theorem ne_zero_of_re_pos {u : ℂ} (h : 0 < u.re) : u ≠ 0 := fun h0 ↦ by
  rw [h0, zero_re] at h; exact lt_irrefl _ h

theorem mem_slit {u : ℂ} (h : 0 < u.re) : u ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl h)

theorem re_one_sub_pos {v : ℂ} (hv : ‖v‖ < 1) : 0 < (1 - v).re := by
  rw [sub_re, one_re]; linarith [re_le_norm v]

theorem ne_zero_of_one_lt {w : ℂ} (hw : 1 < ‖w‖) : w ≠ 0 := by
  rintro rfl; simp at hw; linarith

theorem S_arg_re {w : ℂ} (hw : 1 < ‖w‖) : 0 < (1 - 1 / w ^ 2).re := by
  apply re_one_sub_pos
  rw [norm_div, norm_one, norm_pow, div_lt_one (by positivity)]
  nlinarith

theorem T_arg_re {ρ w : ℂ} (h : ‖ρ‖ * ‖w‖ < 1) : 0 < (1 - ρ * w).re :=
  re_one_sub_pos (by rwa [norm_mul])

theorem S_sq (w : ℂ) : S w ^ 2 = 1 - 1 / w ^ 2 := psqrt_sq _

theorem T_sq (ρ w : ℂ) : T ρ w ^ 2 = 1 - ρ * w := psqrt_sq _

theorem S_ne {w : ℂ} (hw : 1 < ‖w‖) : S w ≠ 0 :=
  psqrt_ne_zero (ne_zero_of_re_pos (S_arg_re hw))

theorem T_ne {ρ w : ℂ} (h : ‖ρ‖ * ‖w‖ < 1) : T ρ w ≠ 0 :=
  psqrt_ne_zero (ne_zero_of_re_pos (T_arg_re h))

/-- `S′(w) = 1/(w³ S(w))`. -/
theorem hasDerivAt_S {w : ℂ} (hw : 1 < ‖w‖) : HasDerivAt S (1 / (w ^ 3 * S w)) w := by
  have hw0 := ne_zero_of_one_lt hw
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 - 1 / w ^ 2) (2 / w ^ 3) w := by
    have h := ((hasDerivAt_pow 2 w).inv (pow_ne_zero 2 hw0)).const_sub 1
    simp only [one_div]
    refine h.congr_deriv ?_
    field_simp; ring
  have h2 := HasDerivAt.comp (h := fun w : ℂ ↦ 1 - 1 / w ^ 2) w
    (PeriodLink.hasDerivAt_psqrt (mem_slit (S_arg_re hw))) h1
  have e : (psqrt ∘ fun w : ℂ ↦ 1 - 1 / w ^ 2) = S := by
    funext x; simp only [Function.comp_apply, S]
  rw [e] at h2
  have hS := S_ne hw
  refine h2.congr_deriv ?_
  change 1 / (2 * S w) * (2 / w ^ 3) = 1 / (w ^ 3 * S w)
  field_simp

/-- `∂_w T_ρ(w) = −ρ/(2T_ρ(w))`. -/
theorem hasDerivAt_T_w {ρ w : ℂ} (h : ‖ρ‖ * ‖w‖ < 1) :
    HasDerivAt (T ρ) (-ρ / (2 * T ρ w)) w := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 - ρ * w) (-ρ) w := by
    simpa using ((hasDerivAt_id w).const_mul ρ).const_sub 1
  have h2 := HasDerivAt.comp (h := fun w : ℂ ↦ 1 - ρ * w) w
    (PeriodLink.hasDerivAt_psqrt (mem_slit (T_arg_re h))) h1
  have e : (psqrt ∘ fun w : ℂ ↦ 1 - ρ * w) = T ρ := by funext x; simp only [Function.comp_apply, T]
  rw [e] at h2
  have hT := T_ne h
  refine h2.congr_deriv ?_
  change 1 / (2 * T ρ w) * -ρ = -ρ / (2 * T ρ w)
  field_simp

/-- `∂_ρ T_ρ(w) = −w/(2T_ρ(w))`. -/
theorem hasDerivAt_T_ρ {ρ w : ℂ} (h : ‖ρ‖ * ‖w‖ < 1) :
    HasDerivAt (fun ρ ↦ T ρ w) (-w / (2 * T ρ w)) ρ := by
  have h1 : HasDerivAt (fun ρ : ℂ ↦ 1 - ρ * w) (-w) ρ := by
    simpa using ((hasDerivAt_id ρ).mul_const w).const_sub 1
  have h2 := HasDerivAt.comp (h := fun ρ : ℂ ↦ 1 - ρ * w) ρ
    (PeriodLink.hasDerivAt_psqrt (mem_slit (T_arg_re h))) h1
  have e : (psqrt ∘ fun ρ : ℂ ↦ 1 - ρ * w) = fun ρ ↦ T ρ w := by
    funext x; simp only [Function.comp_apply, T]
  rw [e] at h2
  have hT := T_ne h
  refine h2.congr_deriv ?_
  change 1 / (2 * T ρ w) * -w = -w / (2 * T ρ w)
  field_simp

theorem differentiableAt_S {w : ℂ} (hw : 1 < ‖w‖) : DifferentiableAt ℂ S w :=
  (hasDerivAt_S hw).differentiableAt

theorem differentiableAt_T {ρ w : ℂ} (h : ‖ρ‖ * ‖w‖ < 1) : DifferentiableAt ℂ (T ρ) w :=
  (hasDerivAt_T_w h).differentiableAt

/-! ### The circle integrals `F`, `G` and their radius independence -/

/-- `φ_ρ(w) = 1/(w S(w) T_ρ(w))`. -/
noncomputable def φ (ρ w : ℂ) : ℂ := 1 / (w * S w) / T ρ w

/-- `ψ_ρ(w) = 1/(S(w) T_ρ(w)) = w φ_ρ(w)`. -/
noncomputable def ψ (ρ w : ℂ) : ℂ := 1 / S w / T ρ w

/-- `∂_ρ φ_ρ`. -/
noncomputable def dφ (ρ w : ℂ) : ℂ := 1 / (w * S w) * w / (2 * T ρ w ^ 3)

/-- `∂_ρ ψ_ρ`. -/
noncomputable def dψ (ρ w : ℂ) : ℂ := 1 / S w * w / (2 * T ρ w ^ 3)

theorem mem_ann_of_sphere {ρ : ℂ} {s : ℝ} (hs : 1 < s) (h : ‖ρ‖ * s < 1) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) s) : w ∈ ann ρ := by
  rw [mem_sphere_zero_iff_norm] at hw
  exact ⟨hw ▸ hs, hw ▸ h⟩

theorem differentiableOn_φ (ρ : ℂ) : DifferentiableOn ℂ (φ ρ) (ann ρ) := fun _ hw ↦
  (((differentiableAt_const _).div (differentiableAt_id.mul (differentiableAt_S hw.1))
    (mul_ne_zero (ne_zero_of_one_lt hw.1) (S_ne hw.1))).div (differentiableAt_T hw.2)
    (T_ne hw.2)).differentiableWithinAt

theorem differentiableOn_ψ (ρ : ℂ) : DifferentiableOn ℂ (ψ ρ) (ann ρ) := fun _ hw ↦
  (((differentiableAt_const _).div (differentiableAt_S hw.1) (S_ne hw.1)).div
    (differentiableAt_T hw.2) (T_ne hw.2)).differentiableWithinAt

theorem differentiableOn_dφ (ρ : ℂ) : DifferentiableOn ℂ (dφ ρ) (ann ρ) := fun _ hw ↦
  ((((differentiableAt_const _).div (differentiableAt_id.mul (differentiableAt_S hw.1))
    (mul_ne_zero (ne_zero_of_one_lt hw.1) (S_ne hw.1))).mul differentiableAt_id).div
    (((differentiableAt_T hw.2).pow 3).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 3 (T_ne hw.2)))).differentiableWithinAt

theorem differentiableOn_dψ (ρ : ℂ) : DifferentiableOn ℂ (dψ ρ) (ann ρ) := fun _ hw ↦
  ((((differentiableAt_const _).div (differentiableAt_S hw.1) (S_ne hw.1)).mul
    differentiableAt_id).div (((differentiableAt_T hw.2).pow 3).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 3 (T_ne hw.2)))).differentiableWithinAt

/-- `F_s(ρ) = ∮_{|w|=s} φ_ρ(w) dw`. -/
noncomputable def Fs (ρ : ℂ) (s : ℝ) : ℂ := ∮ w in C(0, s), φ ρ w

/-- `G_s(ρ) = ∮_{|w|=s} ψ_ρ(w) dw`. -/
noncomputable def Gs (ρ : ℂ) (s : ℝ) : ℂ := ∮ w in C(0, s), ψ ρ w

/-- `∮_{|w|=s} ∂_ρ φ_ρ(w) dw`. -/
noncomputable def Fds (ρ : ℂ) (s : ℝ) : ℂ := ∮ w in C(0, s), dφ ρ w

/-- `∮_{|w|=s} ∂_ρ ψ_ρ(w) dw`. -/
noncomputable def Gds (ρ : ℂ) (s : ℝ) : ℂ := ∮ w in C(0, s), dψ ρ w

/-- A radius in `(1, 1/|ρ|)`, chosen continuously: `2/(1 + |ρ|)`. -/
noncomputable def rad (ρ : ℂ) : ℝ := 2 / (1 + ‖ρ‖)

theorem one_lt_rad {ρ : ℂ} (h : ‖ρ‖ < 1) : 1 < rad ρ := by
  rw [rad, lt_div_iff₀ (by positivity)]; linarith

theorem rad_lt {ρ : ℂ} (h : ‖ρ‖ < 1) : ‖ρ‖ * rad ρ < 1 := by
  rw [rad, mul_div_assoc', div_lt_one (by positivity)]; linarith

/-- `F(ρ) = ∮_{|w|=s} dw/(w √(1 − w⁻²) √(1 − ρw))` for `|ρ| < 1` (any `1 < s < 1/|ρ|`,
`F_eq_Fs`).

v3: beyond (cf. eq:app-symp, l. 6849) -/
noncomputable def F (ρ : ℂ) : ℂ := Fs ρ (rad ρ)

/-- `G(ρ) = ∮_{|w|=s} dw/(√(1 − w⁻²) √(1 − ρw))`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
noncomputable def G (ρ : ℂ) : ℂ := Gs ρ (rad ρ)

/-- `F′(ρ)` (`hasDerivAt_F`). -/
noncomputable def Fd (ρ : ℂ) : ℂ := Fds ρ (rad ρ)

/-- `G′(ρ)` (`hasDerivAt_G`). -/
noncomputable def Gd (ρ : ℂ) : ℂ := Gds ρ (rad ρ)

/-- **Radius independence** (Cauchy on the annulus): for `f` holomorphic on `1 < |w| < 1/|ρ|`,
`∮_{|w|=s} f` does not depend on `s ∈ (1, 1/|ρ|)`. -/
theorem circle_indep {f : ℂ → ℂ} {ρ : ℂ} (hf : DifferentiableOn ℂ f (ann ρ)) {s s' : ℝ}
    (hs : 1 < s) (hs' : 1 < s') (h : ‖ρ‖ * s < 1) (h' : ‖ρ‖ * s' < 1) :
    (∮ w in C(0, s), f w) = ∮ w in C(0, s'), f w := by
  have key : ∀ {r R : ℝ}, 1 < r → r ≤ R → ‖ρ‖ * R < 1 →
      (∮ w in C(0, R), f w) = ∮ w in C(0, r), f w := by
    intro r R hr hrR hR
    have hmem : ∀ w ∈ closedBall (0 : ℂ) R \ ball 0 r, w ∈ ann ρ := by
      intro w hw
      simp only [Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, not_lt] at hw
      exact ⟨by linarith, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw.1 (norm_nonneg _)) hR⟩
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable (by linarith)
      hrR countable_empty (hf.continuousOn.mono hmem) ?_
    intro w hw
    have hw' : w ∈ closedBall (0 : ℂ) R \ ball 0 r :=
      ⟨ball_subset_closedBall hw.1.1, fun hb ↦ hw.1.2 (ball_subset_closedBall hb)⟩
    exact hf.differentiableAt ((isOpen_ann ρ).mem_nhds (hmem w hw'))
  rcases le_total s s' with hle | hle
  · exact (key hs hle h').symm
  · exact key hs' hle h

theorem F_eq_Fs {ρ : ℂ} {s : ℝ} (hs : 1 < s) (h : ‖ρ‖ * s < 1) : F ρ = Fs ρ s := by
  have hρ : ‖ρ‖ < 1 := by nlinarith [norm_nonneg ρ]
  exact circle_indep (differentiableOn_φ ρ) (one_lt_rad hρ) hs (rad_lt hρ) h

theorem G_eq_Gs {ρ : ℂ} {s : ℝ} (hs : 1 < s) (h : ‖ρ‖ * s < 1) : G ρ = Gs ρ s := by
  have hρ : ‖ρ‖ < 1 := by nlinarith [norm_nonneg ρ]
  exact circle_indep (differentiableOn_ψ ρ) (one_lt_rad hρ) hs (rad_lt hρ) h

theorem Fd_eq_Fds {ρ : ℂ} {s : ℝ} (hs : 1 < s) (h : ‖ρ‖ * s < 1) : Fd ρ = Fds ρ s := by
  have hρ : ‖ρ‖ < 1 := by nlinarith [norm_nonneg ρ]
  exact circle_indep (differentiableOn_dφ ρ) (one_lt_rad hρ) hs (rad_lt hρ) h

theorem Gd_eq_Gds {ρ : ℂ} {s : ℝ} (hs : 1 < s) (h : ‖ρ‖ * s < 1) : Gd ρ = Gds ρ s := by
  have hρ : ‖ρ‖ < 1 := by nlinarith [norm_nonneg ρ]
  exact circle_indep (differentiableOn_dψ ρ) (one_lt_rad hρ) hs (rad_lt hρ) h

/-! ### Differentiation in `ρ` under the integral sign -/

/-- **Differentiation under the circle integral**: for `g` continuous on `|w| = s` and
`|ρ₀| s < 1`, `d/dρ ∮ g(w)/T_ρ(w) dw = ∮ g(w) w/(2T_ρ(w)³) dw` at `ρ₀`
(`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`). -/
theorem hasDerivAt_circle_T {g : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hg : ContinuousOn g (sphere (0 : ℂ) s)) {ρ₀ : ℂ} (h : ‖ρ₀‖ * s < 1) :
    HasDerivAt (fun ρ ↦ ∮ w in C(0, s), g w / T ρ w)
      (∮ w in C(0, s), g w * w / (2 * T ρ₀ w ^ 3)) ρ₀ := by
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : ℂ) s).exists_bound_of_continuousOn hg
  set m : ℝ := (1 - ‖ρ₀‖ * s) / 2 with hm
  have hns : 0 ≤ ‖ρ₀‖ * s := mul_nonneg (norm_nonneg _) hs.le
  have hm0 : 0 < m := by rw [hm]; linarith
  have hm1 : m ≤ 1 / 2 := by rw [hm]; linarith
  set δ : ℝ := m / s with hδdef
  have hδ : 0 < δ := div_pos hm0 hs
  have hcm : ∀ θ, ‖circleMap 0 s θ‖ = s := fun θ ↦ by
    rw [norm_circleMap_zero, abs_of_pos hs]
  have hsph : ∀ θ, circleMap 0 s θ ∈ sphere (0 : ℂ) s := fun θ ↦
    circleMap_mem_sphere _ hs.le θ
  have hball : ∀ ρ ∈ ball ρ₀ δ, ‖ρ‖ * s ≤ 1 - m := by
    intro ρ hρ
    rw [mem_ball, dist_eq_norm] at hρ
    have h1 : ‖ρ‖ ≤ ‖ρ₀‖ + δ := by linarith [norm_sub_norm_le ρ ρ₀]
    have h2 : ‖ρ‖ * s ≤ (‖ρ₀‖ + δ) * s := mul_le_mul_of_nonneg_right h1 hs.le
    have h3 : (‖ρ₀‖ + δ) * s = ‖ρ₀‖ * s + m := by rw [hδdef]; field_simp
    linarith
  have hlt : ∀ ρ ∈ ball ρ₀ δ, ∀ θ, ‖ρ‖ * ‖circleMap 0 s θ‖ < 1 := fun ρ hρ θ ↦ by
    rw [hcm]; linarith [hball ρ hρ]
  have hTlow : ∀ ρ ∈ ball ρ₀ δ, ∀ θ, m ≤ ‖T ρ (circleMap 0 s θ)‖ := by
    intro ρ hρ θ
    have h1 : ‖T ρ (circleMap 0 s θ)‖ ^ 2 = ‖1 - ρ * circleMap 0 s θ‖ := by
      rw [← norm_pow, T_sq]
    have h2 : 1 - ‖ρ‖ * s ≤ ‖1 - ρ * circleMap 0 s θ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (ρ * circleMap 0 s θ)
      rw [norm_one, norm_mul, hcm] at this
      linarith
    have h3 : m ^ 2 ≤ ‖T ρ (circleMap 0 s θ)‖ ^ 2 := by nlinarith [hball ρ hρ]
    exact le_of_sq_le_sq (by simpa using h3) (norm_nonneg _) |>.trans_eq' rfl
  have hgc : Continuous fun θ ↦ g (circleMap 0 s θ) :=
    hg.comp_continuous (continuous_circleMap 0 s) hsph
  have hTc : ∀ ρ ∈ ball ρ₀ δ, Continuous fun θ ↦ T ρ (circleMap 0 s θ) := by
    intro ρ hρ
    have : Continuous fun θ ↦ (1 - ρ * circleMap 0 s θ) ^ (2⁻¹ : ℂ) :=
      (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 s))).cpow
        continuous_const fun θ ↦ mem_slit (T_arg_re (hlt ρ hρ θ))
    exact this
  have hρ₀ : ρ₀ ∈ ball ρ₀ δ := mem_ball_self hδ
  set Fθ : ℂ → ℝ → ℂ := fun ρ θ ↦
    circleMap 0 s θ * I * (g (circleMap 0 s θ) / T ρ (circleMap 0 s θ)) with hFθ
  set F'θ : ℂ → ℝ → ℂ := fun ρ θ ↦
    circleMap 0 s θ * I * (g (circleMap 0 s θ) * circleMap 0 s θ /
      (2 * T ρ (circleMap 0 s θ) ^ 3)) with hF'θ
  have hFc : ∀ ρ ∈ ball ρ₀ δ, Continuous (Fθ ρ) := fun ρ hρ ↦
    ((continuous_circleMap 0 s).mul continuous_const).mul
      (hgc.div (hTc ρ hρ) fun θ ↦ T_ne (hlt ρ hρ θ))
  have hF'c : Continuous (F'θ ρ₀) :=
    ((continuous_circleMap 0 s).mul continuous_const).mul
      ((hgc.mul (continuous_circleMap 0 s)).div (continuous_const.mul ((hTc ρ₀ hρ₀).pow 3))
        fun θ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 3 (T_ne (hlt ρ₀ hρ₀ θ))))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * π) (F := Fθ) (F' := F'θ) (x₀ := ρ₀)
    (bound := fun _ ↦ s * (K * s / (2 * m ^ 3))) (ball_mem_nhds ρ₀ hδ)
    (eventually_of_mem (ball_mem_nhds ρ₀ hδ) fun ρ hρ ↦ (hFc ρ hρ).aestronglyMeasurable)
    ((hFc ρ₀ hρ₀).intervalIntegrable _ _) hF'c.aestronglyMeasurable
    (Eventually.of_forall fun θ _ ρ hρ ↦ by
      have h1 := hK _ (hsph θ)
      have h2 := hTlow ρ hρ θ
      simp only [hF'θ, norm_mul, norm_div, norm_I, mul_one, hcm, norm_pow, Complex.norm_two]
      have hK0 : 0 ≤ K := (norm_nonneg _).trans h1
      gcongr)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ ρ hρ ↦ by
      have hT0 := T_ne (hlt ρ hρ θ)
      have hd := ((hasDerivAt_const ρ (g (circleMap 0 s θ))).div
        (hasDerivAt_T_ρ (hlt ρ hρ θ)) hT0).const_mul (circleMap 0 s θ * I)
      refine hd.congr_deriv ?_
      simp only [hF'θ]
      field_simp
      ring)
  have e1 : (fun ρ ↦ ∮ w in C(0, s), g w / T ρ w) = fun ρ ↦ ∫ θ in (0 : ℝ)..2 * π, Fθ ρ θ := by
    funext ρ; simp only [circleIntegral, deriv_circleMap, smul_eq_mul, hFθ]
  have e2 : (∮ w in C(0, s), g w * w / (2 * T ρ₀ w ^ 3)) = ∫ θ in (0 : ℝ)..2 * π, F'θ ρ₀ θ := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul, hF'θ]
  rw [e1, e2]
  exact key.2

theorem continuousOn_inv_mul_S {s : ℝ} (hs : 1 < s) :
    ContinuousOn (fun w ↦ 1 / (w * S w)) (sphere (0 : ℂ) s) := fun w hw ↦ by
  rw [mem_sphere_zero_iff_norm] at hw
  have hw1 : 1 < ‖w‖ := hw ▸ hs
  exact ((continuousAt_const.div (continuousAt_id.mul (differentiableAt_S hw1).continuousAt)
    (mul_ne_zero (ne_zero_of_one_lt hw1) (S_ne hw1)))).continuousWithinAt

theorem continuousOn_inv_S {s : ℝ} (hs : 1 < s) :
    ContinuousOn (fun w ↦ 1 / S w) (sphere (0 : ℂ) s) := fun w hw ↦ by
  rw [mem_sphere_zero_iff_norm] at hw
  have hw1 : 1 < ‖w‖ := hw ▸ hs
  exact (continuousAt_const.div (differentiableAt_S hw1).continuousAt
    (S_ne hw1)).continuousWithinAt

/-- `F` is holomorphic on the unit disc with derivative `Fd` (`∮ ∂_ρ φ_ρ`). -/
theorem hasDerivAt_F {ρ : ℂ} (hρ : ‖ρ‖ < 1) : HasDerivAt F (Fd ρ) ρ := by
  set s₀ := rad ρ
  have hs₀ := one_lt_rad hρ
  have h := hasDerivAt_circle_T (by linarith) (continuousOn_inv_mul_S hs₀) (rad_lt hρ)
  have hU : IsOpen {ρ' : ℂ | ‖ρ'‖ * s₀ < 1} :=
    isOpen_lt (continuous_norm.mul continuous_const) continuous_const
  have hev : (fun ρ' ↦ ∮ w in C(0, s₀), 1 / (w * S w) / T ρ' w) =ᶠ[𝓝 ρ] F := by
    filter_upwards [hU.mem_nhds (rad_lt hρ)] with ρ' hρ'
    exact (F_eq_Fs hs₀ hρ').symm
  exact (h.congr_of_eventuallyEq hev.symm)

/-- `G` is holomorphic on the unit disc with derivative `Gd`. -/
theorem hasDerivAt_G {ρ : ℂ} (hρ : ‖ρ‖ < 1) : HasDerivAt G (Gd ρ) ρ := by
  set s₀ := rad ρ
  have hs₀ := one_lt_rad hρ
  have h := hasDerivAt_circle_T (by linarith) (continuousOn_inv_S hs₀) (rad_lt hρ)
  have hU : IsOpen {ρ' : ℂ | ‖ρ'‖ * s₀ < 1} :=
    isOpen_lt (continuous_norm.mul continuous_const) continuous_const
  have hev : (fun ρ' ↦ ∮ w in C(0, s₀), 1 / S w / T ρ' w) =ᶠ[𝓝 ρ] G := by
    filter_upwards [hU.mem_nhds (rad_lt hρ)] with ρ' hρ'
    exact (G_eq_Gs hs₀ hρ').symm
  exact (h.congr_of_eventuallyEq hev.symm)

/-! ### The Picard–Fuchs system for `F`, `G` -/

/-- The exact form: `d/dw (w S/T_ρ) = (2 − ρw − ρ/w)/(2 S T_ρ³)` on the annulus. -/
theorem hasDerivAt_H {ρ w : ℂ} (hw : w ∈ ann ρ) :
    HasDerivAt (fun w ↦ w * S w / T ρ w) ((2 - ρ * w - ρ / w) / (2 * S w * T ρ w ^ 3)) w := by
  have hw0 := ne_zero_of_one_lt hw.1
  have hS := S_ne hw.1
  have hT := T_ne hw.2
  have hS2 := S_sq w
  have hT2 := T_sq ρ w
  have h := ((hasDerivAt_id w).mul (hasDerivAt_S hw.1)).div (hasDerivAt_T_w hw.2) hT
  have hS2' : S w ^ 2 * w ^ 2 = w ^ 2 - 1 := by rw [hS2]; field_simp
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id]
  field_simp
  linear_combination (2 * T ρ w ^ 2 + ρ * w) * hS2' + 2 * w ^ 2 * hT2

theorem pf1_pt {ρ w : ℂ} (hw : w ∈ ann ρ) :
    (1 - ρ ^ 2) * dφ ρ w + (-ρ / 2) * φ ρ w + (1 / 2) * ψ ρ w
      = (2 - ρ * w - ρ / w) / (2 * S w * T ρ w ^ 3) := by
  have hw0 := ne_zero_of_one_lt hw.1
  have hS := S_ne hw.1
  have hT := T_ne hw.2
  have hT2 := T_sq ρ w
  simp only [dφ, φ, ψ]
  field_simp
  linear_combination (w - ρ) * hT2

theorem pf2_pt {ρ w : ℂ} (hw : w ∈ ann ρ) :
    (ρ * (1 - ρ ^ 2)) * dψ ρ w + (-ρ / 2) * φ ρ w + ((2 - ρ ^ 2) / 2) * ψ ρ w
      = (2 - ρ * w - ρ / w) / (2 * S w * T ρ w ^ 3) := by
  have hw0 := ne_zero_of_one_lt hw.1
  have hS := S_ne hw.1
  have hT := T_ne hw.2
  have hT2 := T_sq ρ w
  simp only [dψ, φ, ψ]
  field_simp
  linear_combination (-ρ + w * (2 - ρ ^ 2)) * hT2

theorem circle_lin3 {f₁ f₂ f₃ : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s) (h₁ : ContinuousOn f₁ (sphere 0 s))
    (h₂ : ContinuousOn f₂ (sphere 0 s)) (h₃ : ContinuousOn f₃ (sphere 0 s)) (a b c : ℂ) :
    (∮ w in C(0, s), (a * f₁ w + b * f₂ w + c * f₃ w))
      = a * (∮ w in C(0, s), f₁ w) + b * (∮ w in C(0, s), f₂ w) + c * ∮ w in C(0, s), f₃ w := by
  have c1 : ContinuousOn (fun w ↦ a * f₁ w) (sphere 0 s) := continuousOn_const.mul h₁
  have c2 : ContinuousOn (fun w ↦ b * f₂ w) (sphere 0 s) := continuousOn_const.mul h₂
  have c3 : ContinuousOn (fun w ↦ c * f₃ w) (sphere 0 s) := continuousOn_const.mul h₃
  have c12 : ContinuousOn (fun w ↦ a * f₁ w + b * f₂ w) (sphere 0 s) := c1.add c2
  rw [circleIntegral.integral_add (c12.circleIntegrable hs) (c3.circleIntegrable hs),
    circleIntegral.integral_add (c1.circleIntegrable hs) (c2.circleIntegrable hs),
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul]

theorem integral_exact_zero {ρ : ℂ} {s : ℝ} (hs : 1 < s) (h : ‖ρ‖ * s < 1) :
    (∮ w in C(0, s), (2 - ρ * w - ρ / w) / (2 * S w * T ρ w ^ 3)) = 0 :=
  circleIntegral.integral_eq_zero_of_hasDerivWithinAt (by linarith) fun w hw ↦
    (hasDerivAt_H (mem_ann_of_sphere hs h hw)).hasDerivWithinAt

/-- **Picard–Fuchs, first equation**: `(1 − ρ²) F′(ρ) = (ρF(ρ) − G(ρ))/2` for `|ρ| < 1`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem pf_F {ρ : ℂ} (hρ : ‖ρ‖ < 1) : (1 - ρ ^ 2) * Fd ρ = (ρ * F ρ - G ρ) / 2 := by
  have hs := one_lt_rad hρ
  have h := rad_lt hρ
  have hsph : sphere (0 : ℂ) (rad ρ) ⊆ ann ρ := fun w hw ↦ mem_ann_of_sphere hs h hw
  have e := circleIntegral.integral_congr (by linarith) fun w hw ↦
    pf1_pt (mem_ann_of_sphere hs h hw)
  rw [circle_lin3 (by linarith) ((differentiableOn_dφ ρ).continuousOn.mono hsph)
    ((differentiableOn_φ ρ).continuousOn.mono hsph) ((differentiableOn_ψ ρ).continuousOn.mono hsph),
    integral_exact_zero hs h] at e
  simp only [Fd, Fds, F, Fs, G, Gs]
  linear_combination e

/-- **Picard–Fuchs, second equation**: `ρ(1 − ρ²) G′(ρ) = (ρF(ρ) − (2 − ρ²)G(ρ))/2`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem pf_G {ρ : ℂ} (hρ : ‖ρ‖ < 1) :
    ρ * (1 - ρ ^ 2) * Gd ρ = (ρ * F ρ - (2 - ρ ^ 2) * G ρ) / 2 := by
  have hs := one_lt_rad hρ
  have h := rad_lt hρ
  have hsph : sphere (0 : ℂ) (rad ρ) ⊆ ann ρ := fun w hw ↦ mem_ann_of_sphere hs h hw
  have e := circleIntegral.integral_congr (by linarith) fun w hw ↦
    pf2_pt (mem_ann_of_sphere hs h hw)
  rw [circle_lin3 (by linarith) ((differentiableOn_dψ ρ).continuousOn.mono hsph)
    ((differentiableOn_φ ρ).continuousOn.mono hsph) ((differentiableOn_ψ ρ).continuousOn.mono hsph),
    integral_exact_zero hs h] at e
  simp only [Gd, Gds, F, Fs, G, Gs]
  linear_combination e

/-! ### The Legendre combination in the Legendre parameter `λ` -/

/-- For roots `0, 1, λ`: the parameter `ρ` of the pair `[0, 1]` (third root `λ`). -/
noncomputable def ρA (lam : ℂ) : ℂ := 1 / (2 * lam - 1)

/-- For roots `0, 1, λ`: the parameter `ρ` of the pair `[1, λ]` (third root `0`). -/
noncomputable def ρB (lam : ℂ) : ℂ := (1 - lam) / (1 + lam)

/-- The domain of `λ = (e₃ − e₁)/(e₂ − e₁)`: `Re λ > 0` and `|λ − ½| > ½`, i.e. `e₃` lies outside
the closed disc on `[e₁, e₂]` and `e₁` outside the closed disc on `[e₂, e₃]` (both angles of the
root triangle at `e₁` and `e₃` acute). Contains the real three-root locus `λ > 1`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
def domain : Set ℂ := {lam | 0 < lam.re ∧ 1 / 2 < ‖lam - 1 / 2‖}

/-- Numerator of the Legendre combination in normalised form. -/
noncomputable def numL (lam : ℂ) : ℂ :=
  -(lam / 2) * F (ρA lam) * F (ρB lam) + 1 / 2 * G (ρA lam) * F (ρB lam)
    - (lam - 1) / 2 * F (ρA lam) * G (ρB lam)

/-- The Legendre combination `B_A A_B − A_A B_B` for the roots `0, 1, λ` (`legendre_periods_complex`
identifies it with the period combination for any three roots with this `λ`). -/
noncomputable def Lfun (lam : ℂ) : ℂ :=
  numL lam / (I * psqrt (lam - 1 / 2) * psqrt ((1 + lam) / 2))

theorem sq_norm_eq (v : ℂ) : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

section Domain

variable {lam : ℂ} (h : lam ∈ domain)
include h

theorem domain_ne_zero : lam ≠ 0 := fun h0 ↦ by
  have := h.1; rw [h0, zero_re] at this; exact lt_irrefl _ this

theorem domain_ne_one : lam ≠ 1 := fun h0 ↦ by
  have := h.2
  rw [h0, show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by norm_num)] at this
  exact lt_irrefl _ this

theorem domain_two_mul_sub_one : 2 * lam - 1 ≠ 0 := fun h0 ↦ by
  have := h.2
  rw [show lam - 1 / 2 = 0 by linear_combination h0 / 2, norm_zero] at this
  linarith

theorem domain_one_add : 1 + lam ≠ 0 := fun h0 ↦ by
  have h1 := h.1
  have := congrArg Complex.re h0
  simp only [add_re, one_re, zero_re] at this
  linarith

theorem domain_norm_ρA : ‖ρA lam‖ < 1 := by
  have h2 : ‖2 * lam - 1‖ = 2 * ‖lam - 1 / 2‖ := by
    rw [show 2 * lam - 1 = 2 * (lam - 1 / 2) by ring, norm_mul, Complex.norm_two]
  rw [ρA, norm_div, norm_one, h2, div_lt_one (by linarith [h.2])]
  linarith [h.2]

theorem domain_norm_ρB : ‖ρB lam‖ < 1 := by
  rw [ρB, norm_div, div_lt_one (norm_pos_iff.mpr (domain_one_add h))]
  have hsq : ‖1 - lam‖ ^ 2 < ‖1 + lam‖ ^ 2 := by
    rw [sq_norm_eq, sq_norm_eq]
    simp only [sub_re, one_re, sub_im, one_im, add_re, add_im]
    nlinarith [h.1]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

theorem domain_slitA : lam - 1 / 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  have h2 := h.2
  have hsq : ‖lam - 1 / 2‖ ^ 2 < (1 / 2) ^ 2 := by
    rw [sq_norm_eq, hc.2]
    have : (lam - 1 / 2).re = lam.re - 1 / 2 := by simp
    rw [this]
    have := hc.1
    simp only [sub_re] at this
    norm_num at this
    nlinarith [h.1]
  nlinarith [norm_nonneg (lam - 1 / 2)]

theorem domain_slitB : (1 + lam) / 2 ∈ slitPlane := by
  apply mem_slit
  simp only [div_re, add_re, one_re]
  norm_num
  nlinarith [h.1]

end Domain

/-! ### `L` is constant: `L′ = 0` from the Picard–Fuchs system -/

theorem one_sub_sq_ne {ρ : ℂ} (h : ‖ρ‖ < 1) : 1 - ρ ^ 2 ≠ 0 := fun h0 ↦ by
  have : ‖ρ ^ 2‖ = 1 := by rw [show ρ ^ 2 = 1 by linear_combination -h0, norm_one]
  rw [norm_pow] at this
  nlinarith [norm_nonneg ρ]

theorem chainA {lam : ℂ} (h : lam ∈ domain) :
    Fd (ρA lam) * (-2 / (2 * lam - 1) ^ 2)
        = (-F (ρA lam) + 2 * G (ρA lam) * lam - G (ρA lam))
            / (4 * lam * (lam - 1) * (2 * lam - 1)) ∧
      Gd (ρA lam) * (-2 / (2 * lam - 1) ^ 2)
        = (-2 * F (ρA lam) * lam + F (ρA lam) + 8 * G (ρA lam) * lam ^ 2 - 8 * G (ρA lam) * lam
            + G (ρA lam)) / (4 * lam * (lam - 1) * (2 * lam - 1)) := by
  have h0 := domain_ne_zero h
  have h1 : lam - 1 ≠ 0 := sub_ne_zero.mpr (domain_ne_one h)
  have h2 := domain_two_mul_sub_one h
  have hn := domain_norm_ρA h
  have hs := one_sub_sq_ne hn
  have hρ0 : ρA lam ≠ 0 := by rw [ρA]; exact one_div_ne_zero h2
  have e1 : 1 - ρA lam ^ 2 = 4 * lam * (lam - 1) / (2 * lam - 1) ^ 2 := by
    rw [ρA]; field_simp; ring
  have hF := pf_F hn
  have hG := pf_G hn
  have hFd : Fd (ρA lam) = (ρA lam * F (ρA lam) - G (ρA lam)) / 2 / (1 - ρA lam ^ 2) :=
    eq_div_of_mul_eq hs (by rw [mul_comm]; exact hF)
  have hGd : Gd (ρA lam) = (ρA lam * F (ρA lam) - (2 - ρA lam ^ 2) * G (ρA lam)) / 2
      / (ρA lam * (1 - ρA lam ^ 2)) :=
    eq_div_of_mul_eq (mul_ne_zero hρ0 hs) (by rw [mul_comm]; exact hG)
  constructor
  · rw [hFd, e1]; simp only [ρA]; field_simp; ring
  · rw [hGd, e1]; simp only [ρA]; field_simp; ring

theorem chainB {lam : ℂ} (h : lam ∈ domain) :
    Fd (ρB lam) * (-2 / (1 + lam) ^ 2)
        = (F (ρB lam) * lam - F (ρB lam) + G (ρB lam) * lam + G (ρB lam)) / (4 * lam * (lam + 1)) ∧
      Gd (ρB lam) * (-2 / (1 + lam) ^ 2)
        = -(F (ρB lam) * lam ^ 2 - F (ρB lam) + G (ρB lam) * lam ^ 2 + 6 * G (ρB lam) * lam
            + G (ρB lam)) / (4 * lam * (lam - 1) * (lam + 1)) := by
  have h0 := domain_ne_zero h
  have h1 : lam - 1 ≠ 0 := sub_ne_zero.mpr (domain_ne_one h)
  have h1' : 1 - lam ≠ 0 := sub_ne_zero.mpr (domain_ne_one h).symm
  have h3 := domain_one_add h
  have h3' : lam + 1 ≠ 0 := by rw [add_comm]; exact h3
  have hn := domain_norm_ρB h
  have hs := one_sub_sq_ne hn
  have hρ0 : ρB lam ≠ 0 := by rw [ρB]; exact div_ne_zero h1' h3
  have e1 : 1 - ρB lam ^ 2 = 4 * lam / (1 + lam) ^ 2 := by
    rw [ρB]; field_simp; ring
  have hF := pf_F hn
  have hG := pf_G hn
  have hFd : Fd (ρB lam) = (ρB lam * F (ρB lam) - G (ρB lam)) / 2 / (1 - ρB lam ^ 2) :=
    eq_div_of_mul_eq hs (by rw [mul_comm]; exact hF)
  have hGd : Gd (ρB lam) = (ρB lam * F (ρB lam) - (2 - ρB lam ^ 2) * G (ρB lam)) / 2
      / (ρB lam * (1 - ρB lam ^ 2)) :=
    eq_div_of_mul_eq (mul_ne_zero hρ0 hs) (by rw [mul_comm]; exact hG)
  constructor
  · rw [hFd, e1]; simp only [ρB]; field_simp; ring
  · rw [hGd, e1]; simp only [ρB]; field_simp; ring

theorem alg_div (D N P R : ℂ) (hP : P ≠ 0) (hR : R ≠ 0)
    (key : 4 * D * P ^ 2 * R ^ 2 = N * (2 * R ^ 2 + P ^ 2)) :
    (D * (I * P * R) - N * ((0 * P + I * (1 / (2 * P) * 1)) * R + I * P * (1 / (2 * R) * (1 / 2))))
      / (I * P * R) ^ 2 = 0 := by
  rw [div_eq_zero_iff]
  left
  have e : D * (I * P * R)
      - N * ((0 * P + I * (1 / (2 * P) * 1)) * R + I * P * (1 / (2 * R) * (1 / 2)))
      = I / (4 * P * R) * (4 * D * P ^ 2 * R ^ 2 - N * (2 * R ^ 2 + P ^ 2)) := by
    field_simp; ring
  rw [e, key, sub_self, mul_zero]

/-- **`L′(λ) = 0`** on the domain (Picard–Fuchs; the Wronskian of the system is constant).

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem hasDerivAt_Lfun {lam : ℂ} (h : lam ∈ domain) : HasDerivAt Lfun 0 lam := by
  have h0 := domain_ne_zero h
  have h1 : lam - 1 ≠ 0 := sub_ne_zero.mpr (domain_ne_one h)
  have h2 := domain_two_mul_sub_one h
  have h3 := domain_one_add h
  have h3' : lam + 1 ≠ 0 := by rw [add_comm]; exact h3
  have dA : HasDerivAt ρA (-2 / (2 * lam - 1) ^ 2) lam := by
    have h' : HasDerivAt (fun y : ℂ ↦ 2 * y - 1) 2 lam := by
      simpa using ((hasDerivAt_id lam).const_mul (2 : ℂ)).sub_const 1
    have := (hasDerivAt_const lam (1 : ℂ)).div h' h2
    unfold ρA
    refine this.congr_deriv ?_
    field_simp; ring
  have dB : HasDerivAt ρB (-2 / (1 + lam) ^ 2) lam := by
    have h' : HasDerivAt (fun y : ℂ ↦ 1 - y) (-1) lam := by
      simpa using (hasDerivAt_id lam).const_sub 1
    have h'' : HasDerivAt (fun y : ℂ ↦ 1 + y) 1 lam := by
      simpa using (hasDerivAt_id lam).const_add 1
    have := h'.div h'' h3
    unfold ρB
    refine this.congr_deriv ?_
    field_simp; ring
  have FA := HasDerivAt.comp (h := ρA) lam (hasDerivAt_F (domain_norm_ρA h)) dA
  have GA := HasDerivAt.comp (h := ρA) lam (hasDerivAt_G (domain_norm_ρA h)) dA
  have FB := HasDerivAt.comp (h := ρB) lam (hasDerivAt_F (domain_norm_ρB h)) dB
  have GB := HasDerivAt.comp (h := ρB) lam (hasDerivAt_G (domain_norm_ρB h)) dB
  have pA := HasDerivAt.comp (h := fun l : ℂ ↦ l - 1 / 2) lam
    (PeriodLink.hasDerivAt_psqrt (domain_slitA h)) ((hasDerivAt_id lam).sub_const (1 / 2))
  have pB' : HasDerivAt (fun l : ℂ ↦ (1 + l) / 2) (1 / 2) lam := by
    simpa using ((hasDerivAt_id lam).const_add 1).div_const 2
  have pB := HasDerivAt.comp (h := fun l : ℂ ↦ (1 + l) / 2) lam
    (PeriodLink.hasDerivAt_psqrt (domain_slitB h)) pB'
  have t1 := ((((hasDerivAt_id lam).div_const 2).neg).mul FA).mul FB
  have t2 := (GA.const_mul (1 / 2 : ℂ)).mul FB
  have t3 := ((((hasDerivAt_id lam).sub_const 1).div_const 2).mul FA).mul GB
  have hN := (t1.add t2).sub t3
  have hK := ((hasDerivAt_const lam I).mul pA).mul pB
  have hP : psqrt (lam - 1 / 2) ≠ 0 := psqrt_ne_zero (slitPlane_ne_zero (domain_slitA h))
  have hR : psqrt ((1 + lam) / 2) ≠ 0 := psqrt_ne_zero (slitPlane_ne_zero (domain_slitB h))
  have hP2 : psqrt (lam - 1 / 2) ^ 2 = lam - 1 / 2 := psqrt_sq _
  have hR2 : psqrt ((1 + lam) / 2) ^ 2 = (1 + lam) / 2 := psqrt_sq _
  have hKne : I * psqrt (lam - 1 / 2) * psqrt ((1 + lam) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero I_ne_zero hP) hR
  have hL := hN.div hK hKne
  unfold Lfun
  refine hL.congr_deriv ?_
  obtain ⟨eFA, eGA⟩ := chainA h
  obtain ⟨eFB, eGB⟩ := chainB h
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply, id]
  rw [eFA, eGA, eFB, eGB]
  refine alg_div _ _ _ _ hP hR ?_
  rw [hP2, hR2]
  field_simp
  ring

/-- `L` is constant on any open convex subset of the domain. -/
theorem Lfun_const_on {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) (hsub : U ⊆ domain)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) : Lfun x = Lfun y :=
  hU.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun _ hz ↦ (hasDerivAt_Lfun (hsub hz)).differentiableAt.differentiableWithinAt)
    (fun _ hz ↦ (hasDerivAt_Lfun (hsub hz)).deriv) hx hy

/-- The open half-plane tangent to the disc `|λ − ½| ≤ ½` facing `v + ½`, cut by `Re λ > 0`. -/
def tangentHalf (v : ℂ) : Set ℂ :=
  {z | 0 < z.re} ∩ {z | ‖v‖ / 2 < ((z - 1 / 2) * (starRingEnd ℂ) v).re}

theorem re_tangent (z v : ℂ) :
    ((z - 1 / 2) * (starRingEnd ℂ) v).re = (z * (starRingEnd ℂ) v).re - v.re / 2 := by
  simp only [sub_mul, sub_re, mul_re, conj_re, conj_im]; norm_num; ring

theorem isOpen_tangentHalf (v : ℂ) : IsOpen (tangentHalf v) :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_const (by fun_prop))

theorem convex_tangentHalf (v : ℂ) : Convex ℝ (tangentHalf v) := by
  refine (convex_halfSpace_re_gt 0).inter ?_
  have hlin : IsLinearMap ℝ fun z : ℂ ↦ (z * (starRingEnd ℂ) v).re :=
    ⟨fun x y ↦ by simp [add_mul], fun c x ↦ by simp [mul_assoc]⟩
  have := convex_halfSpace_gt hlin (‖v‖ / 2 + v.re / 2)
  have e : {z : ℂ | ‖v‖ / 2 < ((z - 1 / 2) * (starRingEnd ℂ) v).re}
      = {w : ℂ | ‖v‖ / 2 + v.re / 2 < (w * (starRingEnd ℂ) v).re} := by
    ext z
    simp only [Set.mem_ofPred_eq, re_tangent]
    constructor <;> intro hz <;> linarith
  rw [e]; exact this

theorem tangentHalf_sub {v : ℂ} (hv : v ≠ 0) : tangentHalf v ⊆ domain := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  have h1 : ‖v‖ / 2 < ((z - 1 / 2) * (starRingEnd ℂ) v).re := hz.2
  have h2 : ((z - 1 / 2) * (starRingEnd ℂ) v).re ≤ ‖z - 1 / 2‖ * ‖v‖ := by
    have := re_le_norm ((z - 1 / 2) * (starRingEnd ℂ) v)
    rwa [norm_mul, Complex.norm_conj] at this
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  by_contra hc
  push Not at hc
  nlinarith [mul_le_mul_of_nonneg_right hc hv0.le]

theorem re_mul_conj_self (v : ℂ) : (v * (starRingEnd ℂ) v).re = ‖v‖ ^ 2 := by
  rw [sq_norm_eq]; simp [mul_re]; ring

/-- **`L` is constant on the domain**: `L(λ) = L(2)`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem Lfun_eq_two {lam : ℂ} (h : lam ∈ domain) : Lfun lam = Lfun 2 := by
  set H₁ : Set ℂ := {z | 1 < z.re}
  have oH₁ : IsOpen H₁ := isOpen_lt continuous_const continuous_re
  have cH₁ : Convex ℝ H₁ := convex_halfSpace_re_gt 1
  have sH₁ : H₁ ⊆ domain := fun z hz ↦ by
    refine ⟨by simp only [H₁, Set.mem_ofPred_eq] at hz; linarith, ?_⟩
    have := re_le_norm (z - 1 / 2)
    simp only [sub_re] at this
    simp only [H₁, Set.mem_ofPred_eq] at hz
    norm_num at this
    linarith
  have two₁ : (2 : ℂ) ∈ H₁ := by simp [H₁]
  -- the two vertical half-strips
  have strip : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∀ x ∈ ({z : ℂ | 0 < z.re} ∩ {z | 1 / 2 < σ * z.im}), Lfun x = Lfun 2 := by
    intro σ hσ x hx
    set H : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z | 1 / 2 < σ * z.im}
    have oH : IsOpen H := (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_im))
    have cH : Convex ℝ H := by
      refine (convex_halfSpace_re_gt 0).inter ?_
      have hlin : IsLinearMap ℝ fun z : ℂ ↦ σ * z.im :=
        ⟨fun x y ↦ by simp [mul_add], fun c x ↦ by simp; ring⟩
      exact convex_halfSpace_gt hlin (1 / 2)
    have sH : H ⊆ domain := fun z hz ↦ by
      refine ⟨hz.1, ?_⟩
      have h1 := Complex.abs_im_le_norm (z - 1 / 2)
      have h2 := hz.2
      simp only [sub_im] at h1
      norm_num at h1
      rcases hσ with rfl | rfl
      · rw [abs_le] at h1; simp at h2; linarith
      · rw [abs_le] at h1; simp at h2; linarith
    have hp : (2 : ℂ) + σ * I ∈ H := by
      refine ⟨by simp, ?_⟩
      rcases hσ with rfl | rfl <;> simp <;> norm_num
    have hp₁ : (2 : ℂ) + σ * I ∈ H₁ := by simp [H₁]
    rw [Lfun_const_on oH cH sH hx hp, Lfun_const_on oH₁ cH₁ sH₁ hp₁ two₁]
  rcases lt_trichotomy lam.im 0 with him | him | him
  · -- below the axis: `λ ~ λ − i` in the tangent half-plane, then the lower strip
    set v := lam - 1 / 2
    have hv : 1 / 2 < ‖v‖ := h.2
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; linarith
    have hx : lam ∈ tangentHalf v := by
      refine ⟨h.1, ?_⟩
      change ‖v‖ / 2 < (v * (starRingEnd ℂ) v).re
      rw [re_mul_conj_self]; nlinarith
    have hy : lam - I ∈ tangentHalf v := by
      refine ⟨by simpa using h.1, ?_⟩
      change ‖v‖ / 2 < ((lam - I - 1 / 2) * (starRingEnd ℂ) v).re
      have e : ((lam - I - 1 / 2) * (starRingEnd ℂ) v).re = ‖v‖ ^ 2 - v.im := by
        rw [show lam - I - 1 / 2 = v - I by ring, sub_mul, sub_re, re_mul_conj_self]
        simp [mul_re]
      rw [e]
      have : v.im = lam.im := by simp [v]
      nlinarith
    rw [Lfun_const_on (isOpen_tangentHalf v) (convex_tangentHalf v) (tangentHalf_sub hv0) hx hy]
    exact strip (-1) (Or.inr rfl) _ ⟨by simpa using h.1, by simp; linarith⟩
  · -- on the axis: `λ > 1`
    have hre : 1 < lam.re := by
      have h2 := h.2
      have hsq := sq_norm_eq (lam - 1 / 2)
      simp only [sub_re, sub_im, him] at hsq
      norm_num at hsq
      have : (1 / 2 : ℝ) ^ 2 < ‖lam - 1 / 2‖ ^ 2 := by
        have := h.2; nlinarith [norm_nonneg (lam - 1 / 2)]
      nlinarith [h.1]
    exact Lfun_const_on oH₁ cH₁ sH₁ hre two₁
  · set v := lam - 1 / 2
    have hv : 1 / 2 < ‖v‖ := h.2
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; linarith
    have hx : lam ∈ tangentHalf v := by
      refine ⟨h.1, ?_⟩
      change ‖v‖ / 2 < (v * (starRingEnd ℂ) v).re
      rw [re_mul_conj_self]; nlinarith
    have hy : lam + I ∈ tangentHalf v := by
      refine ⟨by simpa using h.1, ?_⟩
      change ‖v‖ / 2 < ((lam + I - 1 / 2) * (starRingEnd ℂ) v).re
      have e : ((lam + I - 1 / 2) * (starRingEnd ℂ) v).re = ‖v‖ ^ 2 + v.im := by
        rw [show lam + I - 1 / 2 = v + I by ring, add_mul, add_re, re_mul_conj_self]
        simp [mul_re]
      rw [e]
      have : v.im = lam.im := by simp [v]
      nlinarith
    rw [Lfun_const_on (isOpen_tangentHalf v) (convex_tangentHalf v) (tangentHalf_sub hv0) hx hy]
    exact strip 1 (Or.inl rfl) _ ⟨by simpa using h.1, by simp; linarith⟩

/-! ### Cycles around a pair of roots, for complex roots -/

open K3Atoms.Periods K3Atoms.PeriodLink in
/-- **A cycle around a pair of roots** of `Q`, for complex data: `Q` factors as
`Q(z) = κ² ((z − c)² − r²)(1 − ρ (z − c)/r)` (roots `c ± r` and `c + r/ρ`), with `|ρ| < 1`, so the
third root lies outside the disc `|z − c| ≤ |r|`. In `w = (z − c)/r` the branch is
`y = κ r w √(1 − w⁻²) √(1 − ρw)` on `1 < |w| < 1/|ρ|`, and the cycle is the circle
`z = c + r w`, `|w| = rad ρ`, once around (positively oriented in `w`).

v3: beyond (cf. l. 6844–6848) -/
structure PairCycle (Q : ℂ[X]) where
  /-- Midpoint of the pair of roots. -/
  c : ℂ
  /-- Half-difference of the pair of roots. -/
  r : ℂ
  /-- Parameter of the third root, `c + r/ρ`. -/
  ρ : ℂ
  /-- Normalisation of the branch of `√Q`. -/
  κ : ℂ
  r_ne : r ≠ 0
  κ_ne : κ ≠ 0
  ρ_lt : ‖ρ‖ < 1
  factor : ∀ z : ℂ, Q.eval z = κ ^ 2 * ((z - c) ^ 2 - r ^ 2) * (1 - ρ * ((z - c) / r))

namespace PairCycle

open K3Atoms.Periods K3Atoms.PeriodLink

variable {Q : ℂ[X]} (D : PairCycle Q)

/-- The region `1 < |(z − c)/r| < 1/|ρ|` (an annulus around the pair). -/
def U : Set ℂ := {z | (z - D.c) / D.r ∈ ann D.ρ}

theorem isOpen_U : IsOpen D.U :=
  (isOpen_ann D.ρ).preimage ((continuous_id.sub continuous_const).div_const _)

/-- The branch `y(z) = κ (z − c) S((z − c)/r) T_ρ((z − c)/r)`. -/
noncomputable def yfun (z : ℂ) : ℂ :=
  D.κ * (z - D.c) * S ((z - D.c) / D.r) * T D.ρ ((z - D.c) / D.r)

theorem sub_ne {z : ℂ} (hz : z ∈ D.U) : z - D.c ≠ 0 := fun h ↦ by
  have := ne_zero_of_one_lt hz.1
  rw [h, zero_div] at this
  exact this rfl

theorem differentiableAt_yfun {z : ℂ} (hz : z ∈ D.U) : DifferentiableAt ℂ D.yfun z := by
  have hw : DifferentiableAt ℂ (fun z : ℂ ↦ (z - D.c) / D.r) z :=
    (differentiableAt_id.sub (differentiableAt_const _)).div_const _
  have hS : DifferentiableAt ℂ (fun z ↦ S ((z - D.c) / D.r)) z :=
    DifferentiableAt.comp (g := S) (f := fun z : ℂ ↦ (z - D.c) / D.r) z (differentiableAt_S hz.1) hw
  have hT : DifferentiableAt ℂ (fun z ↦ T D.ρ ((z - D.c) / D.r)) z :=
    DifferentiableAt.comp (g := T D.ρ) (f := fun z : ℂ ↦ (z - D.c) / D.r) z
      (differentiableAt_T hz.2) hw
  exact (((differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _))).mul
    hS).mul hT

theorem yfun_ne {z : ℂ} (hz : z ∈ D.U) : D.yfun z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero D.κ_ne (D.sub_ne hz)) (S_ne hz.1)) (T_ne hz.2)

/-- The branch of `√Q` on `U`.

v3: beyond (cf. l. 6844–6848) -/
noncomputable def branch : Branch Q D.U where
  y := D.yfun
  y' := deriv D.yfun
  isOpen := D.isOpen_U
  hasDerivAt _ hz := (D.differentiableAt_yfun hz).hasDerivAt
  sq z hz := by
    have hzc := D.sub_ne hz
    have hr := D.r_ne
    rw [D.factor z, yfun, mul_pow, mul_pow, mul_pow, S_sq, T_sq]
    field_simp
  ne_zero _ hz := D.yfun_ne hz

theorem branch_y : D.branch.y = D.yfun := rfl

theorem circle_mem (θ : ℝ) : D.c + D.r * circleMap 0 (rad D.ρ) θ ∈ D.U := by
  change (D.c + D.r * circleMap 0 (rad D.ρ) θ - D.c) / D.r ∈ ann D.ρ
  rw [show (D.c + D.r * circleMap 0 (rad D.ρ) θ - D.c) / D.r = circleMap 0 (rad D.ρ) θ by
    field_simp [D.r_ne]; ring]
  exact mem_ann_of_sphere (one_lt_rad D.ρ_lt) (rad_lt D.ρ_lt)
    (circleMap_mem_sphere _ (by linarith [one_lt_rad D.ρ_lt]) θ)

/-- The circle `z = c + r w`, `|w| = rad ρ`, once around, as a closed path in `U`.

v3: beyond (cf. l. 6844–6848) -/
noncomputable def circle : ClosedPath D.U where
  γ θ := D.c + D.r * circleMap 0 (rad D.ρ) θ
  γ' θ := D.r * (circleMap 0 (rad D.ρ) θ * I)
  t₀ := 0
  t₁ := 2 * π
  le := by positivity
  mem θ _ := D.circle_mem θ
  hasDerivAt θ _ := ((hasDerivAt_circleMap 0 (rad D.ρ) θ).const_mul D.r).const_add D.c
  cont' := (continuous_const.mul ((continuous_circleMap 0 _).mul continuous_const)).continuousOn
  closed := by
    show D.c + D.r * circleMap 0 (rad D.ρ) 0 = D.c + D.r * circleMap 0 (rad D.ρ) (2 * π)
    have := periodic_circleMap (0 : ℂ) (rad D.ρ) 0
    rw [zero_add] at this
    rw [this]

theorem pathIntegral_circle (g : ℂ → ℂ) :
    pathIntegral D.circle g = ∮ w in C(0, rad D.ρ), D.r * g (D.c + D.r * w) := by
  simp only [pathIntegral, circleIntegral, deriv_circleMap, smul_eq_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [circle]
  ring

theorem yfun_circle {w : ℂ} : D.yfun (D.c + D.r * w) = D.κ * (D.r * w) * S w * T D.ρ w := by
  have e : (D.c + D.r * w - D.c) / D.r = w := by field_simp [D.r_ne]; ring
  simp only [yfun, e]
  ring

/-- **`A = F(ρ)/κ`** over the pair cycle.

v3: beyond (cf. l. 6844–6848) -/
theorem perA_eq : perA D.branch D.circle = F D.ρ / D.κ := by
  have hs := one_lt_rad D.ρ_lt
  rw [perA, pathIntegral_circle, F, Fs, div_eq_inv_mul, ← circleIntegral.integral_const_mul]
  refine circleIntegral.integral_congr (by linarith) fun w hw ↦ ?_
  have hw' := mem_ann_of_sphere hs (rad_lt D.ρ_lt) hw
  have hw0 := ne_zero_of_one_lt hw'.1
  have hS := S_ne hw'.1
  have hT := T_ne hw'.2
  have hr := D.r_ne
  have hκ := D.κ_ne
  simp only [branch_y, yfun_circle, φ]
  field_simp

/-- **`B = (c F(ρ) + r G(ρ))/κ`** over the pair cycle.

v3: beyond (cf. l. 6844–6848) -/
theorem perB_eq : perB D.branch D.circle = (D.c * F D.ρ + D.r * G D.ρ) / D.κ := by
  have hs := one_lt_rad D.ρ_lt
  have hsph : sphere (0 : ℂ) (rad D.ρ) ⊆ ann D.ρ := fun w hw ↦
    mem_ann_of_sphere hs (rad_lt D.ρ_lt) hw
  have e := circle_lin3 (by linarith) ((differentiableOn_φ D.ρ).continuousOn.mono hsph)
    ((differentiableOn_ψ D.ρ).continuousOn.mono hsph)
    ((differentiableOn_φ D.ρ).continuousOn.mono hsph)
    (D.c / D.κ) (D.r / D.κ) 0
  rw [perB, pathIntegral_circle, F, Fs, G, Gs]
  rw [show (D.c * (∮ w in C(0, rad D.ρ), φ D.ρ w) + D.r * ∮ w in C(0, rad D.ρ), ψ D.ρ w) / D.κ
      = D.c / D.κ * (∮ w in C(0, rad D.ρ), φ D.ρ w) + D.r / D.κ * (∮ w in C(0, rad D.ρ), ψ D.ρ w)
        + 0 * ∮ w in C(0, rad D.ρ), φ D.ρ w by ring, ← e]
  refine circleIntegral.integral_congr (by linarith) fun w hw ↦ ?_
  have hw' := hsph hw
  have hw0 := ne_zero_of_one_lt hw'.1
  have hS := S_ne hw'.1
  have hT := T_ne hw'.2
  have hr := D.r_ne
  have hκ := D.κ_ne
  simp only [branch_y, yfun_circle, φ, ψ]
  field_simp
  ring

end PairCycle

/-! ### Three complex roots -/

section ThreeRoots

open K3Atoms.Periods K3Atoms.PeriodLink

variable {Q : ℂ[X]} {e₁ e₂ e₃ σ : ℂ}

/-- The Legendre parameter `λ = (e₃ − e₁)/(e₂ − e₁)` of an ordered triple of roots. -/
noncomputable def lamOf (e₁ e₂ e₃ : ℂ) : ℂ := (e₃ - e₁) / (e₂ - e₁)

theorem sub_ne_of_domain (hl : lamOf e₁ e₂ e₃ ∈ domain) : e₂ - e₁ ≠ 0 := fun h0 ↦ by
  have := domain_ne_zero hl
  rw [lamOf, h0, div_zero] at this
  exact this rfl

theorem e₃_eq (h : e₂ - e₁ ≠ 0) : e₃ = e₁ + lamOf e₁ e₂ e₃ * (e₂ - e₁) := by
  rw [lamOf]; field_simp; ring

theorem σ_ne (hσ : σ ^ 2 = e₂ - e₁) (hl : lamOf e₁ e₂ e₃ ∈ domain) : σ ≠ 0 := fun h0 ↦
  sub_ne_of_domain hl (by rw [← hσ, h0]; ring)

/-- The cycle around `[e₁, e₂]` (third root `e₃`), with `κ = σ i √(λ − ½)`.

v3: beyond (cf. l. 6844–6848) -/
noncomputable def pairA (hσ : σ ^ 2 = e₂ - e₁) (hl : lamOf e₁ e₂ e₃ ∈ domain)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) : PairCycle Q where
  c := (e₁ + e₂) / 2
  r := (e₂ - e₁) / 2
  ρ := ρA (lamOf e₁ e₂ e₃)
  κ := σ * (I * psqrt (lamOf e₁ e₂ e₃ - 1 / 2))
  r_ne := div_ne_zero (sub_ne_of_domain hl) two_ne_zero
  κ_ne := mul_ne_zero (σ_ne hσ hl)
    (mul_ne_zero I_ne_zero (psqrt_ne_zero (slitPlane_ne_zero (domain_slitA hl))))
  ρ_lt := domain_norm_ρA hl
  factor z := by
    have h := sub_ne_of_domain hl
    have he₃ := e₃_eq h (e₃ := e₃)
    have h2 := domain_two_mul_sub_one hl
    have hP2 : psqrt (lamOf e₁ e₂ e₃ - 1 / 2) ^ 2 = lamOf e₁ e₂ e₃ - 1 / 2 := psqrt_sq _
    rw [hQ, mul_pow, mul_pow, I_sq, hP2, hσ, ρA]
    set l := lamOf e₁ e₂ e₃
    have h2' : l * 2 - 1 ≠ 0 := by rwa [mul_comm]
    rw [he₃]
    field_simp
    ring

/-- The cycle around `[e₂, e₃]` (third root `e₁`), with `κ = σ √((1 + λ)/2)`.

v3: beyond (cf. l. 6844–6848) -/
noncomputable def pairB (hσ : σ ^ 2 = e₂ - e₁) (hl : lamOf e₁ e₂ e₃ ∈ domain)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) : PairCycle Q where
  c := (e₂ + e₃) / 2
  r := (e₃ - e₂) / 2
  ρ := ρB (lamOf e₁ e₂ e₃)
  κ := σ * psqrt ((1 + lamOf e₁ e₂ e₃) / 2)
  r_ne := by
    have h := sub_ne_of_domain hl
    have he₃ := e₃_eq h (e₃ := e₃)
    have h1 : lamOf e₁ e₂ e₃ - 1 ≠ 0 := sub_ne_zero.mpr (domain_ne_one hl)
    refine div_ne_zero ?_ two_ne_zero
    rw [show e₃ - e₂ = (lamOf e₁ e₂ e₃ - 1) * (e₂ - e₁) by
      conv_lhs => rw [he₃]
      ring]
    exact mul_ne_zero h1 h
  κ_ne := mul_ne_zero (σ_ne hσ hl) (psqrt_ne_zero (slitPlane_ne_zero (domain_slitB hl)))
  ρ_lt := domain_norm_ρB hl
  factor z := by
    have h := sub_ne_of_domain hl
    have he₃ := e₃_eq h (e₃ := e₃)
    have h1 : lamOf e₁ e₂ e₃ - 1 ≠ 0 := sub_ne_zero.mpr (domain_ne_one hl)
    have h3 := domain_one_add hl
    have hR2 : psqrt ((1 + lamOf e₁ e₂ e₃) / 2) ^ 2 = (1 + lamOf e₁ e₂ e₃) / 2 := psqrt_sq _
    rw [hQ, mul_pow, hR2, hσ, ρB]
    set l := lamOf e₁ e₂ e₃
    rw [he₃]
    have hr : e₁ + l * (e₂ - e₁) - e₂ ≠ 0 := by
      rw [show e₁ + l * (e₂ - e₁) - e₂ = (l - 1) * (e₂ - e₁) by ring]
      exact mul_ne_zero h1 h
    have h3' : l + 1 ≠ 0 := by rwa [add_comm]
    field_simp
    ring

/-- The bilinear combination for the two pair cycles equals `L(λ)`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem combination_eq_Lfun (hσ : σ ^ 2 = e₂ - e₁) (hl : lamOf e₁ e₂ e₃ ∈ domain)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) :
    perB (pairA hσ hl hQ).branch (pairA hσ hl hQ).circle
        * perA (pairB hσ hl hQ).branch (pairB hσ hl hQ).circle
      - perA (pairA hσ hl hQ).branch (pairA hσ hl hQ).circle
        * perB (pairB hσ hl hQ).branch (pairB hσ hl hQ).circle
      = Lfun (lamOf e₁ e₂ e₃) := by
  rw [PairCycle.perA_eq, PairCycle.perB_eq, PairCycle.perA_eq, PairCycle.perB_eq]
  have h := sub_ne_of_domain hl
  have he₃ := e₃_eq h (e₃ := e₃)
  have hσ0 := σ_ne hσ hl
  have hP : psqrt (lamOf e₁ e₂ e₃ - 1 / 2) ≠ 0 :=
    psqrt_ne_zero (slitPlane_ne_zero (domain_slitA hl))
  have hR : psqrt ((1 + lamOf e₁ e₂ e₃) / 2) ≠ 0 :=
    psqrt_ne_zero (slitPlane_ne_zero (domain_slitB hl))
  simp only [pairA, pairB, Lfun, numL]
  set l := lamOf e₁ e₂ e₃
  rw [he₃]
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hσ0 (mul_ne_zero I_ne_zero hP)) (mul_ne_zero hσ0 hR))
    (mul_ne_zero (mul_ne_zero I_ne_zero hP) hR)]
  linear_combination (-(-(l / 2) * F (ρA l) * F (ρB l) + 1 / 2 * G (ρA l) * F (ρB l)
    - (l - 1) / 2 * F (ρA l) * G (ρB l)) * (I * psqrt (l - 1 / 2) * psqrt ((1 + l) / 2))) * hσ

end ThreeRoots

/-! ### The constant: `L(2) = −8πi` from the real-locus theorem -/

section Bridge

open K3Atoms.Periods K3Atoms.PeriodLink K3Atoms.RealPeriods

/-- The circle of a real `CycleData` as a circle integral in `w = (z − c)/r`. -/
theorem cycleData_pathIntegral {Q : ℂ[X]} (D : CycleData Q) (g : ℂ → ℂ) :
    pathIntegral D.circle g = ∮ w in C(0, D.R / D.r), (D.r : ℂ) * g (D.c + D.r * w) := by
  simp only [pathIntegral, CycleData.circle, circleIntegral, deriv_circleMap, smul_eq_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  have hr : (D.r : ℂ) ≠ 0 := ofReal_ne_zero.mpr D.r_pos.ne'
  have e : (D.c : ℂ) + D.r * circleMap 0 (D.R / D.r) θ = circleMap D.c D.R θ := by
    simp only [circleMap, zero_add]; push_cast; field_simp
  change g (circleMap D.c D.R θ) * (circleMap 0 D.R θ * I)
    = circleMap 0 (D.R / D.r) θ * I * (D.r * g (D.c + D.r * circleMap 0 (D.R / D.r) θ))
  rw [e]
  simp only [circleMap, zero_add]; push_cast; field_simp

theorem psqrt_ofReal_mul {a : ℝ} (ha : 0 ≤ a) (b : ℂ) : psqrt (a * b) = psqrt a * psqrt b :=
  Complex.ofReal_mul_cpow ha b _

theorem roots012 : ∀ z : ℂ, (X * (X - 1) * (X - 2) : ℂ[X]).eval z
    = (z - ((0 : ℝ) : ℂ)) * (z - ((1 : ℝ) : ℂ)) * (z - ((2 : ℝ) : ℂ)) := by
  intro z; simp

theorem lt01 : (0 : ℝ) < 1 := one_pos
theorem lt12 : (1 : ℝ) < 2 := one_lt_two

/-- At `λ = 2` (roots `0, 1, 2`), `L(2) = B(γ_A)A(γ_B) − A(γ_A)B(γ_B)` for the real-locus circles
of `RealPeriods`, which is `−8πi` by `LegendrePeriods.legendre_periods`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem Lfun_two : Lfun 2 = -8 * π * I := by
  set DA := cycleA lt01 lt12 roots012
  set DB := cycleB lt01 lt12 roots012
  have L := LegendrePeriods.legendre_periods lt01 lt12 roots012
  have hAc : DA.c = 1 / 2 := by norm_num [DA, cycleA]
  have hAr : DA.r = 1 / 2 := by norm_num [DA, cycleA]
  have hAR : DA.R / DA.r = 2 := by norm_num [DA, cycleA, CycleData.R]
  have hBc : DB.c = 3 / 2 := by norm_num [DB, cycleB]
  have hBr : DB.r = 1 / 2 := by norm_num [DB, cycleB]
  have hBR : DB.R / DB.r = 2 := by norm_num [DB, cycleB, CycleData.R]
  have h32 : psqrt (3 / 2 : ℂ) ≠ 0 := psqrt_ne_zero (by norm_num)
  have hρA : ‖(1 / 3 : ℂ)‖ * 2 < 1 := by norm_num
  have hρB : ‖(-1 / 3 : ℂ)‖ * 2 < 1 := by norm_num
  -- the branches on `|w| = 2`
  have yA : ∀ w : ℂ, ‖w‖ = 2 → DA.yfun (DA.c + DA.r * w) = I * psqrt (3 / 2) * ((1 / 2) * w)
      * S w * T (1 / 3) w := by
    intro w hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    have e1 : DA.u (DA.c + DA.r * w) = 1 - 1 / w ^ 2 := by
      simp only [CycleData.u, hAc, hAr]; push_cast
      rw [show (1 / 2 : ℂ) + 1 / 2 * w - 1 / 2 = w / 2 by ring]; field_simp
    have e2 : DA.ℓ (DA.c + DA.r * w) = ((3 / 2 : ℝ) : ℂ) * (1 - 1 / 3 * w) := by
      simp only [CycleData.ℓ, hAc, hAr]; simp [DA, cycleA]; ring
    rw [CycleData.yfun, e1, e2, psqrt_ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have hκ : DA.κ = I := rfl
    rw [hκ, hAc, hAr]
    simp only [S, T]
    push_cast
    ring
  have yB : ∀ w : ℂ, ‖w‖ = 2 → DB.yfun (DB.c + DB.r * w) = psqrt (3 / 2) * ((1 / 2) * w)
      * S w * T (-1 / 3) w := by
    intro w hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    have e1 : DB.u (DB.c + DB.r * w) = 1 - 1 / w ^ 2 := by
      simp only [CycleData.u, hBc, hBr]; push_cast
      rw [show (3 / 2 : ℂ) + 1 / 2 * w - 3 / 2 = w / 2 by ring]; field_simp
    have e2 : DB.ℓ (DB.c + DB.r * w) = ((3 / 2 : ℝ) : ℂ) * (1 - -1 / 3 * w) := by
      simp only [CycleData.ℓ, hBc, hBr]; simp [DB, cycleB]; ring
    rw [CycleData.yfun, e1, e2, psqrt_ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have hκ : DB.κ = 1 := rfl
    rw [hκ, hBc, hBr]
    simp only [S, T]
    push_cast
    ring
  have annA : ∀ w ∈ sphere (0 : ℂ) 2, w ∈ ann (1 / 3) := fun w hw ↦
    mem_ann_of_sphere (by norm_num) hρA hw
  have annB : ∀ w ∈ sphere (0 : ℂ) 2, w ∈ ann (-1 / 3) := fun w hw ↦
    mem_ann_of_sphere (by norm_num) hρB hw
  have pA1 : perA DA.branch DA.circle = F (1 / 3) / (I * psqrt (3 / 2)) := by
    rw [perA, cycleData_pathIntegral, hAR, F_eq_Fs (by norm_num : (1 : ℝ) < 2) hρA, Fs,
      div_eq_inv_mul, ← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr (by norm_num) fun w hw ↦ ?_
    have hw' := annA w hw
    have hw2 : ‖w‖ = 2 := mem_sphere_zero_iff_norm.mp hw
    have hw0 := ne_zero_of_one_lt hw'.1
    have hS := S_ne hw'.1
    have hT := T_ne hw'.2
    rw [CycleData.branch_y, yA w hw2, hAr]
    simp only [φ]
    push_cast
    field_simp
  have pB1 : perA DB.branch DB.circle = F (-1 / 3) / psqrt (3 / 2) := by
    rw [perA, cycleData_pathIntegral, hBR, F_eq_Fs (by norm_num : (1 : ℝ) < 2) hρB, Fs,
      div_eq_inv_mul, ← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr (by norm_num) fun w hw ↦ ?_
    have hw' := annB w hw
    have hw2 : ‖w‖ = 2 := mem_sphere_zero_iff_norm.mp hw
    have hw0 := ne_zero_of_one_lt hw'.1
    have hS := S_ne hw'.1
    have hT := T_ne hw'.2
    rw [CycleData.branch_y, yB w hw2, hBr]
    simp only [φ]
    push_cast
    field_simp
  have pAx : perB DA.branch DA.circle
      = (1 / 2 * F (1 / 3) + 1 / 2 * G (1 / 3)) / (I * psqrt (3 / 2)) := by
    have hsph : sphere (0 : ℂ) 2 ⊆ ann (1 / 3) := annA
    have e := circle_lin3 (by norm_num) ((differentiableOn_φ _).continuousOn.mono hsph)
      ((differentiableOn_ψ _).continuousOn.mono hsph)
      ((differentiableOn_φ _).continuousOn.mono hsph)
      (1 / 2 / (I * psqrt (3 / 2))) (1 / 2 / (I * psqrt (3 / 2))) 0
    rw [perB, cycleData_pathIntegral, hAR, F_eq_Fs (by norm_num : (1 : ℝ) < 2) hρA,
      G_eq_Gs (by norm_num : (1 : ℝ) < 2) hρA, Fs, Gs]
    rw [show (1 / 2 * (∮ w in C(0, 2), φ (1 / 3) w) + 1 / 2 * ∮ w in C(0, 2), ψ (1 / 3) w)
        / (I * psqrt (3 / 2)) = 1 / 2 / (I * psqrt (3 / 2)) * (∮ w in C(0, 2), φ (1 / 3) w)
          + 1 / 2 / (I * psqrt (3 / 2)) * (∮ w in C(0, 2), ψ (1 / 3) w)
          + 0 * ∮ w in C(0, 2), φ (1 / 3) w by ring, ← e]
    refine circleIntegral.integral_congr (by norm_num) fun w hw ↦ ?_
    have hw' := annA w hw
    have hw2 : ‖w‖ = 2 := mem_sphere_zero_iff_norm.mp hw
    have hw0 := ne_zero_of_one_lt hw'.1
    have hS := S_ne hw'.1
    have hT := T_ne hw'.2
    rw [CycleData.branch_y, yA w hw2, hAr, hAc]
    simp only [φ, ψ]
    push_cast
    field_simp
    ring
  have pBx : perB DB.branch DB.circle
      = (3 / 2 * F (-1 / 3) + 1 / 2 * G (-1 / 3)) / psqrt (3 / 2) := by
    have hsph : sphere (0 : ℂ) 2 ⊆ ann (-1 / 3) := annB
    have e := circle_lin3 (by norm_num) ((differentiableOn_φ _).continuousOn.mono hsph)
      ((differentiableOn_ψ _).continuousOn.mono hsph)
      ((differentiableOn_φ _).continuousOn.mono hsph)
      (3 / 2 / psqrt (3 / 2)) (1 / 2 / psqrt (3 / 2)) 0
    rw [perB, cycleData_pathIntegral, hBR, F_eq_Fs (by norm_num : (1 : ℝ) < 2) hρB,
      G_eq_Gs (by norm_num : (1 : ℝ) < 2) hρB, Fs, Gs]
    rw [show (3 / 2 * (∮ w in C(0, 2), φ (-1 / 3) w) + 1 / 2 * ∮ w in C(0, 2), ψ (-1 / 3) w)
        / psqrt (3 / 2) = 3 / 2 / psqrt (3 / 2) * (∮ w in C(0, 2), φ (-1 / 3) w)
          + 1 / 2 / psqrt (3 / 2) * (∮ w in C(0, 2), ψ (-1 / 3) w)
          + 0 * ∮ w in C(0, 2), φ (-1 / 3) w by ring, ← e]
    refine circleIntegral.integral_congr (by norm_num) fun w hw ↦ ?_
    have hw' := annB w hw
    have hw2 : ‖w‖ = 2 := mem_sphere_zero_iff_norm.mp hw
    have hw0 := ne_zero_of_one_lt hw'.1
    have hS := S_ne hw'.1
    have hT := T_ne hw'.2
    rw [CycleData.branch_y, yB w hw2, hBr, hBc]
    simp only [φ, ψ]
    push_cast
    field_simp
    ring
  rw [pA1, pB1, pAx, pBx] at L
  have r1 : ρA 2 = 1 / 3 := by norm_num [ρA]
  have r2 : ρB 2 = -1 / 3 := by norm_num [ρB]
  have r3 : (2 : ℂ) - 1 / 2 = 3 / 2 := by norm_num
  have r4 : (1 + 2 : ℂ) / 2 = 3 / 2 := by norm_num
  rw [Lfun, numL, r1, r2, r3, r4]
  rw [← L]
  field_simp
  ring

end Bridge

/-! ### Main results -/

section Main

open K3Atoms.Periods K3Atoms.PeriodLink QuantumPeriods

variable {Q : ℂ[X]} {e₁ e₂ e₃ σ : ℂ}

/-- **Legendre's relation for complex roots** (eq. `eq:app-symp`, the bilinear combination):
for `Q(z) = (z − e₁)(z − e₂)(z − e₃)` with complex roots such that `λ = (e₃ − e₁)/(e₂ − e₁)`
satisfies `Re λ > 0` and `|λ − ½| > ½` (`domain`), and any `σ` with `σ² = e₂ − e₁`, the cycles
`γ_A` (circle around `[e₁, e₂]`) and `γ_B` (circle around `[e₂, e₃]`) of `pairA`, `pairB`, with
their branches of `√Q`, satisfy `B(γ_A)A(γ_B) − A(γ_A)B(γ_B) = −8πi`.

v3-note: Explicit cycles (circles around `[e₁, e₂]` and `[e₂, e₃]`, branches normalised by one
square root `σ` of `e₂ − e₁`), roots labelled so that `λ ∈ domain` (always possible:
`exists_labelling`; another admissible labelling changes the period vectors by `SL₂(ℤ)`,
`LegendreMonodromy.relabel_SL2`). Flipping the sign of one branch flips the sign, as in the
paper's `±`; that the two circles form a symplectic basis of `H₁` is not formalised.

v3: eq:app-symp, l. 6849; l. 6873–6875 -/
theorem legendre_periods_complex (hσ : σ ^ 2 = e₂ - e₁) (hl : lamOf e₁ e₂ e₃ ∈ domain)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) :
    perB (pairA hσ hl hQ).branch (pairA hσ hl hQ).circle
        * perA (pairB hσ hl hQ).branch (pairB hσ hl hQ).circle
      - perA (pairA hσ hl hQ).branch (pairA hσ hl hQ).circle
        * perB (pairB hσ hl hQ).branch (pairB hσ hl hQ).circle
      = -8 * π * I := by
  rw [combination_eq_Lfun, Lfun_eq_two hl, Lfun_two]

/-- **eq. `eq:app-symp` for complex roots, with total differentials**: for the cycles of
`legendre_periods_complex` and `Z_A = Z₀(γ_A)`, `Z_B = Z₀(γ_B)` as functions of `(a′, b′) ∈ ℂ²`
(`PeriodLink.Z0`; when `Q = x³ + ax + b` this is the period of `√(x³ + a′x + b′)`,
`PeriodLink.deformed_sq`), the 2-form `dZ_A ∧ dZ_B` at the base point `(a, b)` is
`¼(B_A A_B − A_A B_B) da ∧ db = −2πi da ∧ db`.

v3-note: Explicit cycles, roots labelled with `λ ∈ domain` (see `legendre_periods_complex`); at the
base point; `a, b` label the base point (for the paper's family take `Q = x³ + ax + b`, as in
`app_symp_cubic`).

v3: eq:app-symp, l. 6849; l. 6846–6848 -/
theorem app_symp_complex (hσ : σ ^ 2 = e₂ - e₁) (hl : lamOf e₁ e₂ e₃ ∈ domain)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) (a b : ℂ) :
    let YA := (pairA hσ hl hQ).branch
    let γA := (pairA hσ hl hQ).circle
    let YB := (pairB hσ hl hQ).branch
    let γB := (pairB hσ hl hQ).circle
    let dZA := fderiv ℂ (fun p : ℂ × ℂ ↦ Z0 YA γA a b p.1 p.2) (a, b)
    let dZB := fderiv ℂ (fun p : ℂ × ℂ ↦ Z0 YB γB a b p.1 p.2) (a, b)
    ∀ v w : ℂ × ℂ,
      dZA v * dZB w - dZA w * dZB v
          = (perB YA γA * perA YB γB - perA YA γA * perB YB γB) / 4 * (v.1 * w.2 - v.2 * w.1) ∧
      dZA v * dZB w - dZA w * dZB v = -2 * π * I * (v.1 * w.2 - v.2 * w.1) := by
  intro YA γA YB γB dZA dZB v w
  have e : dZA v * dZB w - dZA w * dZB v
      = (perB YA γA * perA YB γB - perA YA γA * perB YB γB) / 4 * (v.1 * w.2 - v.2 * w.1) := by
    simp only [dZA, dZB, (hasFDerivAt_Z0 YA γA a b).fderiv, (hasFDerivAt_Z0 YB γB a b).fderiv]
    simp
    ring
  refine ⟨e, ?_⟩
  rw [e, legendre_periods_complex hσ hl hQ]
  ring

/-! #### Labelling the roots -/

theorem mem_domain_of {l : ℂ} (h1 : 1 / 2 ≤ l.re) (h2 : 1 ≤ ‖l - 1‖) : l ∈ domain := by
  refine ⟨by linarith, ?_⟩
  have hsq1 := sq_norm_eq (l - 1)
  have hsq2 := sq_norm_eq (l - 1 / 2)
  simp only [sub_re, sub_im, one_re, one_im] at hsq1 hsq2
  norm_num at hsq2
  have h3 : 1 ≤ ‖l - 1‖ ^ 2 := by nlinarith
  have h4 : (1 / 2 : ℝ) ^ 2 < ‖l - 1 / 2‖ ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h4

/-- If `[p, q]` is a shortest side of the root triangle, one of its two orientations has
`λ ∈ domain`. -/
theorem side_mem_domain {p q u : ℂ} (hpq : p ≠ q) (h1 : ‖q - p‖ ≤ ‖u - p‖)
    (h2 : ‖q - p‖ ≤ ‖u - q‖) : lamOf p q u ∈ domain ∨ lamOf q p u ∈ domain := by
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hn : 0 < ‖q - p‖ := norm_pos_iff.mpr hqp
  have e1 : lamOf p q u - 1 = (u - q) / (q - p) := by rw [lamOf]; field_simp; ring
  have e2 : lamOf q p u - 1 = (u - p) / (p - q) := by rw [lamOf]; field_simp; ring
  have e3 : lamOf p q u + lamOf q p u = 1 := by
    rw [lamOf, lamOf, show p - q = -(q - p) by ring]; field_simp; ring
  have n1 : 1 ≤ ‖lamOf p q u - 1‖ := by
    rw [e1, norm_div, le_div_iff₀ hn, one_mul]; exact h2
  have n2 : 1 ≤ ‖lamOf q p u - 1‖ := by
    rw [e2, norm_div, norm_sub_rev p q, le_div_iff₀ hn, one_mul]; exact h1
  have hre : (lamOf p q u).re + (lamOf q p u).re = 1 := by
    have := congrArg Complex.re e3; simpa using this
  rcases le_total (1 / 2) (lamOf p q u).re with h | h
  · exact Or.inl (mem_domain_of h n1)
  · exact Or.inr (mem_domain_of (by linarith) n2)

/-- **Every triple of distinct roots can be labelled with `λ ∈ domain`** (take a shortest side
of the root triangle as `[e₁, e₂]`, oriented so that `Re λ ≥ ½`).

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_labelling {x y t : ℂ} (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) :
    ∃ e₁ e₂ e₃ : ℂ, (∀ z : ℂ, (z - x) * (z - y) * (z - t) = (z - e₁) * (z - e₂) * (z - e₃)) ∧
      lamOf e₁ e₂ e₃ ∈ domain := by
  by_cases hA : ‖y - x‖ ≤ ‖t - x‖ ∧ ‖y - x‖ ≤ ‖t - y‖
  · rcases side_mem_domain hxy hA.1 hA.2 with h | h
    · exact ⟨x, y, t, fun z ↦ by ring, h⟩
    · exact ⟨y, x, t, fun z ↦ by ring, h⟩
  by_cases hB : ‖t - x‖ ≤ ‖t - y‖
  · have h1 : ‖t - x‖ ≤ ‖y - x‖ := by
      by_contra hc; push Not at hc; exact hA ⟨hc.le, hc.le.trans hB⟩
    have h2 : ‖t - x‖ ≤ ‖y - t‖ := by rw [norm_sub_rev y t]; exact hB
    rcases side_mem_domain hxt h1 h2 with h | h
    · exact ⟨x, t, y, fun z ↦ by ring, h⟩
    · exact ⟨t, x, y, fun z ↦ by ring, h⟩
  · push Not at hB
    have h1 : ‖t - y‖ ≤ ‖x - y‖ := by
      rw [norm_sub_rev x y]
      by_contra hc; push Not at hc; exact hA ⟨(hc.trans hB).le, hc.le⟩
    have h2 : ‖t - y‖ ≤ ‖x - t‖ := by rw [norm_sub_rev x t]; exact hB.le
    rcases side_mem_domain hyt h1 h2 with h | h
    · exact ⟨y, t, x, fun z ↦ by ring, h⟩
    · exact ⟨t, y, x, fun z ↦ by ring, h⟩

/-- The roots of `x³ + ax + b` and the discriminant: `Δ = 4a³ + 27b² = −∏(e_i − e_j)²`.

v3: beyond (cf. l. 6844–6848) -/
theorem cubic_roots (a b : ℂ) : ∃ e₁ e₂ e₃ : ℂ,
    (∀ z : ℂ, (cubic a b).eval z = (z - e₁) * (z - e₂) * (z - e₃)) ∧
      disc a b = -((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  have hnat : (cubic a b).natDegree = 3 := by
    unfold cubic; compute_degree!
  have hdeg : 0 < (cubic a b).degree := natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨e₁, he₁⟩ := Complex.exists_root hdeg
  have hr : e₁ ^ 3 + a * e₁ + b = 0 := by simpa [cubic, IsRoot] using he₁
  set s := psqrt (-3 * e₁ ^ 2 - 4 * a)
  have hs : s ^ 2 = -3 * e₁ ^ 2 - 4 * a := psqrt_sq _
  refine ⟨e₁, (-e₁ + s) / 2, (-e₁ - s) / 2, fun z ↦ ?_, ?_⟩
  · simp only [cubic, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination ((z - e₁) / 4) * hs + hr
  · have ha : a = (-3 * e₁ ^ 2 - s ^ 2) / 4 := by linear_combination hs / 4
    have hb : b = -e₁ ^ 3 - a * e₁ := by linear_combination hr
    rw [disc, hb, ha]
    ring

/-- **eq. `eq:app-symp` for every `(a, b) ∈ ℂ²` with `Δ ≠ 0`**: the roots of `x³ + ax + b` can be
labelled `e₁, e₂, e₃` with `λ ∈ domain`; for the circles `γ_A` around `[e₁, e₂]` and `γ_B` around
`[e₂, e₃]` (branches normalised by `σ = √(e₂ − e₁)`, principal root), the periods
`Z_A, Z_B` of `√(x³ + a′x + b′)` satisfy `dZ_A ∧ dZ_B = −2πi da ∧ db` at `(a, b)`.

v3-note: Explicit cycles (circles around two pairs of roots, a labelling with `λ ∈ domain`); that
they form a symplectic basis of `H₁(E_{a,b})` is not formalised. Total differentials at the base
point. Relabelling and transport along paths: `LegendreMonodromy.relabel_SL2`,
`LegendreMonodromy.transport_cubic`.

v3: eq:app-symp, l. 6849; l. 6844–6848 -/
theorem app_symp_cubic (a b : ℂ) (hΔ : disc a b ≠ 0) :
    ∃ (e₁ e₂ e₃ : ℂ) (hQ : ∀ z : ℂ, (cubic a b).eval z = (z - e₁) * (z - e₂) * (z - e₃))
      (hl : lamOf e₁ e₂ e₃ ∈ domain),
      let YA := (pairA (psqrt_sq (e₂ - e₁)) hl hQ).branch
      let γA := (pairA (psqrt_sq (e₂ - e₁)) hl hQ).circle
      let YB := (pairB (psqrt_sq (e₂ - e₁)) hl hQ).branch
      let γB := (pairB (psqrt_sq (e₂ - e₁)) hl hQ).circle
      ∀ v w : ℂ × ℂ,
        fderiv ℂ (fun p : ℂ × ℂ ↦ Z0 YA γA a b p.1 p.2) (a, b) v
            * fderiv ℂ (fun p : ℂ × ℂ ↦ Z0 YB γB a b p.1 p.2) (a, b) w
          - fderiv ℂ (fun p : ℂ × ℂ ↦ Z0 YA γA a b p.1 p.2) (a, b) w
            * fderiv ℂ (fun p : ℂ × ℂ ↦ Z0 YB γB a b p.1 p.2) (a, b) v
          = -2 * π * I * (v.1 * w.2 - v.2 * w.1) := by
  obtain ⟨x, y, t, hQ, hD⟩ := cubic_roots a b
  have hprod : (x - y) * (x - t) * (y - t) ≠ 0 := fun h0 ↦ hΔ (by rw [hD, h0]; ring)
  have hxy : x ≠ y := fun h0 ↦ hprod (by rw [h0]; ring)
  have hxt : x ≠ t := fun h0 ↦ hprod (by rw [h0]; ring)
  have hyt : y ≠ t := fun h0 ↦ hprod (by rw [h0]; ring)
  obtain ⟨e₁, e₂, e₃, he, hl⟩ := exists_labelling hxy hxt hyt
  have hQ' : ∀ z : ℂ, (cubic a b).eval z = (z - e₁) * (z - e₂) * (z - e₃) := fun z ↦ by
    rw [hQ, he]
  exact ⟨e₁, e₂, e₃, hQ', hl, fun v w ↦ (app_symp_complex (psqrt_sq (e₂ - e₁)) hl hQ' a b v w).2⟩

end Main

/-! ### A non-real instance -/

section Example

open K3Atoms.Periods K3Atoms.PeriodLink

/-- Roots `0, 1, 1 + 2i` (off the real locus): `λ = 1 + 2i ∈ domain`. -/
theorem lam_example : lamOf 0 1 (1 + 2 * I) ∈ domain := by
  have e : lamOf 0 1 (1 + 2 * I) = 1 + 2 * I := by simp [lamOf]
  rw [e]
  refine ⟨by simp, ?_⟩
  have hsq : (1 / 2 : ℝ) ^ 2 < ‖1 + 2 * I - 1 / 2‖ ^ 2 := by
    rw [sq_norm_eq]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

theorem roots_example : ∀ z : ℂ, (X * (X - 1) * (X - C (1 + 2 * I)) : ℂ[X]).eval z
    = (z - 0) * (z - 1) * (z - (1 + 2 * I)) := by
  intro z; simp

theorem sigma_example : (1 : ℂ) ^ 2 = 1 - 0 := by norm_num

/-- Non-vacuity of `PairCycle` off the real locus: the circle around `[0, 1]` for the roots
`0, 1, 1 + 2i`. -/
noncomputable def examplePairA : PairCycle (X * (X - 1) * (X - C (1 + 2 * I))) :=
  pairA sigma_example lam_example roots_example

/-- `legendre_periods_complex` at the roots `0, 1, 1 + 2i`. -/
theorem example_legendre :
    perB (pairA sigma_example lam_example roots_example).branch
          (pairA sigma_example lam_example roots_example).circle
        * perA (pairB sigma_example lam_example roots_example).branch
          (pairB sigma_example lam_example roots_example).circle
      - perA (pairA sigma_example lam_example roots_example).branch
          (pairA sigma_example lam_example roots_example).circle
        * perB (pairB sigma_example lam_example roots_example).branch
          (pairB sigma_example lam_example roots_example).circle
      = -8 * π * I :=
  legendre_periods_complex sigma_example lam_example roots_example

end Example

end K3Atoms.LegendreComplex
