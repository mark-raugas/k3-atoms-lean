module

public import Mathlib
public import K3Atoms.LoopPeriodsRotation
public import K3Atoms.LegendreMonodromy

/-!
# The circles around pairs of roots as lifted loops

Supports, in arXiv:2608.12191 (v3), App. `app:det`, "The symplectic constant" (v3: l. 6844–6891):
periods over arbitrary lifted loops (beyond the paper). A circle `γ_A` around a pair of roots
(`LegendreComplex.PairCycle`), with its branch of `√Q`, is a lifted loop admissible for the cuts
in a direction `μ` in which the ray from the third root misses the circle: cut at a suitable
angle into two arcs, each arc crosses the ray of one root of the pair once, transversally
(`crossesOnce_arc`). Hence its period is `±(J_i − J_j)` for the jump data in direction `μ`
(`pairCycle_period_eq`), and these circles are explicit lifted loops with genuine crossings
(`pairCycle_liftedLoopIn`).

## Main definitions

* `W c R ψ = c + R e^{iψ}`: a circle in absolute angle;
* `ψroot c R a = 2π − arccos((re a − re c)/R)`: the angle where the circle meets the downward ray
  of a point `a` inside it;
* `curvePiece`: the lifted piece of a `C¹` curve with a continuous lift over `[α, β]`;
* `GoodDir μ D t`: the downward ray of the rotated third root `t` misses the rotated circle of `D`.

## Main results

* `crossesOnce_arc`: an arc of `W` from angle `ψ₀ ≥ π/2` to `ψ₁ ≤ 5π/2` containing `ψroot` of
  one inside root and not that of the other crosses one ray once, transversally;
* `pairCycle_period_eq`: `∮_{γ_D} h dz/y = σ(J_i − J_j)`, `σ = ±1` independent of `h`;
* `pairCycle_liftedLoopIn`: the circle of `D` as a lifted loop with two crossing pieces.

## References

* arXiv:2608.12191 (v3), App. `app:det`, eq. `eq:app-symp`
-/

@[expose] public section

namespace K3Atoms.LoopPeriods

open Complex Set Metric Filter Topology intervalIntegral Polynomial
open K3Atoms.LegendreComplex K3Atoms.Periods
open scoped Real

/-! ### A circle in absolute angle and the downward rays -/

/-- The circle `W(ψ) = c + R e^{iψ}`. -/
noncomputable def W (c : ℂ) (R ψ : ℝ) : ℂ := c + R * exp (ψ * I)

theorem W_re (c : ℂ) (R ψ : ℝ) : (W c R ψ).re = c.re + R * Real.cos ψ := by
  simp [W, exp_ofReal_mul_I_re]

theorem W_im (c : ℂ) (R ψ : ℝ) : (W c R ψ).im = c.im + R * Real.sin ψ := by
  simp [W, exp_ofReal_mul_I_im]

/-- The angle in `(π, 2π)` where `W` meets the downward ray of a point `a` inside it. -/
noncomputable def ψroot (c : ℂ) (R : ℝ) (a : ℂ) : ℝ := 2 * π - Real.arccos ((a.re - c.re) / R)

section Inside

variable {c a : ℂ} {R : ℝ} (hR : 0 < R) (ha : ‖a - c‖ < R)
include hR ha

theorem inside_sq : (a.re - c.re) ^ 2 + (a.im - c.im) ^ 2 < R ^ 2 := by
  have h := Complex.sq_norm (a - c)
  rw [Complex.normSq_apply] at h
  simp only [sub_re, sub_im] at h
  nlinarith [norm_nonneg (a - c)]

theorem inside_x : |(a.re - c.re) / R| < 1 := by
  rw [abs_div, abs_of_pos hR, div_lt_one hR]
  have := inside_sq hR ha
  exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (a.im - c.im)]) hR.le

theorem inside_im : (a.im - c.im) ^ 2 < (R * √(1 - ((a.re - c.re) / R) ^ 2)) ^ 2 := by
  have hx := inside_x hR ha
  have h1 : 0 ≤ 1 - ((a.re - c.re) / R) ^ 2 := by
    nlinarith [abs_nonneg ((a.re - c.re) / R), sq_abs ((a.re - c.re) / R)]
  rw [mul_pow, Real.sq_sqrt h1, mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (by positivity)]
  linarith [inside_sq hR ha]

theorem ψroot_mem : π < ψroot c R a ∧ ψroot c R a < 2 * π := by
  have hx := abs_lt.mp (inside_x hR ha)
  have h1 := Real.arccos_pos.mpr hx.2
  have h2 := Real.arccos_lt_pi.mpr hx.1
  constructor <;> simp only [ψroot] <;> linarith

theorem W_ψroot_re : (W c R (ψroot c R a)).re = a.re := by
  have hx := abs_lt.mp (inside_x hR ha)
  rw [W_re, ψroot, Real.cos_two_pi_sub, Real.cos_arccos hx.1.le hx.2.le]
  field_simp; ring

theorem W_ψroot_im : (W c R (ψroot c R a)).im < a.im := by
  rw [W_im, ψroot, Real.sin_two_pi_sub, Real.sin_arccos]
  have h := inside_im hR ha
  have hs : 0 ≤ R * √(1 - ((a.re - c.re) / R) ^ 2) := by positivity
  have := abs_lt_of_sq_lt_sq h hs
  linarith [(abs_lt.mp this).1]

/-- On `[π/2, 5π/2]`, the circle meets the closed downward ray of `a` only at `ψroot`. -/
theorem eq_ψroot {ψ : ℝ} (h0 : π / 2 ≤ ψ) (h1 : ψ ≤ 5 * π / 2) (hre : (W c R ψ).re = a.re)
    (him : (W c R ψ).im ≤ a.im) : ψ = ψroot c R a := by
  rw [W_re] at hre
  rw [W_im] at him
  have hcos : Real.cos ψ = (a.re - c.re) / R := by field_simp; linarith
  have hsin2 : Real.sin ψ ^ 2 = 1 - ((a.re - c.re) / R) ^ 2 := by
    rw [← hcos]; linarith [Real.sin_sq_add_cos_sq ψ]
  have hneg : Real.sin ψ < 0 := by
    by_contra hc
    push Not at hc
    have h := inside_im hR ha
    have e : (R * Real.sin ψ) ^ 2 = (R * √(1 - ((a.re - c.re) / R) ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, hsin2, Real.sq_sqrt (by nlinarith [sq_nonneg (Real.sin ψ)])]
    rw [← e] at h
    have := abs_lt_of_sq_lt_sq h (by positivity)
    linarith [(abs_lt.mp this).2]
  have hπ : π < ψ := by
    by_contra hc
    push Not at hc
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hc]
  have h2π : ψ < 2 * π := by
    by_contra hc
    push Not at hc
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := ψ - 2 * π) (by linarith)
      (by linarith [Real.pi_pos])
    rw [Real.sin_sub_two_pi] at this
    linarith
  have hac : Real.arccos (Real.cos (2 * π - ψ)) = 2 * π - ψ :=
    Real.arccos_cos (by linarith) (by linarith)
  rw [Real.cos_two_pi_sub, hcos] at hac
  rw [ψroot, hac]; ring

theorem re_lt_of_lt_ψroot {ψ : ℝ} (h0 : π ≤ ψ) (h1 : ψ < ψroot c R a) : (W c R ψ).re < a.re := by
  have hm := ψroot_mem hR ha
  have h := Real.strictAntiOn_cos (a := 2 * π - ψroot c R a) (b := 2 * π - ψ)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub] at h
  rw [← W_ψroot_re hR ha, W_re, W_re]
  nlinarith

theorem lt_re_of_ψroot_lt {ψ : ℝ} (h0 : ψroot c R a < ψ) (h1 : ψ ≤ 2 * π) :
    a.re < (W c R ψ).re := by
  have hm := ψroot_mem hR ha
  have h := Real.strictAntiOn_cos (a := 2 * π - ψ) (b := 2 * π - ψroot c R a)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub] at h
  rw [← W_ψroot_re hR ha, W_re, W_re]
  nlinarith

end Inside

/-- The downward ray of a point `b` outside the circle misses it when `Im(b − c)` is below the
tangent height `√(|b − c|² − R²)`. -/
theorem not_on_ray_of_outside {c b : ℂ} {R : ℝ} (hR : 0 < R) (hb : R < ‖b - c‖)
    (hq : (b - c).im < √(‖b - c‖ ^ 2 - R ^ 2)) (ψ : ℝ) :
    ¬((W c R ψ).re = b.re ∧ (W c R ψ).im ≤ b.im) := by
  rintro ⟨h1, h2⟩
  rw [W_re] at h1
  rw [W_im] at h2
  set m := √(‖b - c‖ ^ 2 - R ^ 2) with hm
  have hm2 : m ^ 2 = ‖b - c‖ ^ 2 - R ^ 2 := Real.sq_sqrt (by nlinarith)
  have hm0 : 0 < m := Real.sqrt_pos.mpr (by nlinarith)
  have hn : ‖b - c‖ ^ 2 = (b.re - c.re) ^ 2 + (b.im - c.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  set t := b.im - c.im - R * Real.sin ψ with ht
  have ht0 : 0 ≤ t := by linarith
  have hcs := Real.sin_sq_add_cos_sq ψ
  have key : m ^ 2 - 2 * t * (b - c).im + t ^ 2 = 0 := by
    have e1 : b.re - c.re = R * Real.cos ψ := by linarith
    have e2 : b.im - c.im - t = R * Real.sin ψ := by linarith
    simp only [sub_im] at hq ⊢
    rw [hm2, hn]
    have : (R * Real.cos ψ) ^ 2 + (R * Real.sin ψ) ^ 2 = R ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, add_comm, hcs, mul_one]
    rw [← e1, ← e2] at this
    linear_combination this
  rcases ht0.lt_or_eq with htp | hte
  · nlinarith [sq_nonneg (m - t), mul_pos htp (sub_pos.mpr hq)]
  · rw [← hte] at key; nlinarith

/-! ### Arcs crossing one ray -/

/-- **An arc crossing one ray once.** Let `a, b` be inside the circle `W` and the downward ray of
the third root `k` miss it. An arc `ψ ∈ [ψ₀, ψ₁] ⊆ [π/2, 5π/2]` containing `ψroot a` in its
interior and not `ψroot b` crosses the ray of `a` once, transversally (from left to right).

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem crossesOnce_arc {e' : Fin 3 → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) {a b k : Fin 3}
    (huniv : ∀ i, i = a ∨ i = b ∨ i = k) (ha : ‖e' a - c‖ < R) (hb : ‖e' b - c‖ < R)
    (hk : ∀ ψ, ¬((W c R ψ).re = (e' k).re ∧ (W c R ψ).im ≤ (e' k).im)) {ψ₀ ψ₁ : ℝ}
    (h0 : π / 2 ≤ ψ₀) (h1 : ψ₁ ≤ 5 * π / 2) (hlt0 : ψ₀ < ψroot c R (e' a))
    (hlt1 : ψroot c R (e' a) < ψ₁) (hbout : ψroot c R (e' b) ∉ Icc ψ₀ ψ₁)
    (P : LiftedPiece e') (hγ : ∀ t, P.γ t = W c R (ψ₀ + t * (ψ₁ - ψ₀))) :
    P.CrossesOnce a := by
  set ψa := ψroot c R (e' a) with hψa
  have hL : 0 < ψ₁ - ψ₀ := by linarith
  have hm := ψroot_mem hR ha
  set s := (ψa - ψ₀) / (ψ₁ - ψ₀) with hs
  have hψs : ψ₀ + s * (ψ₁ - ψ₀) = ψa := by rw [hs]; field_simp; ring
  have hs0 : 0 < s := div_pos (by linarith) hL
  have hs1 : s < 1 := (div_lt_one hL).mpr (by linarith)
  have hψt : ∀ t ∈ Icc (0 : ℝ) 1, π / 2 ≤ ψ₀ + t * (ψ₁ - ψ₀) ∧
      ψ₀ + t * (ψ₁ - ψ₀) ≤ 5 * π / 2 := fun t ht ↦
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine ⟨s, ⟨hs0, hs1⟩, by rw [hγ, hψs]; exact W_ψroot_re hR ha,
    by rw [hγ, hψs]; exact W_ψroot_im hR ha, ?_, ?_⟩
  · intro t ht hts
    simp only [cutPlane, mem_iInter, mem_ofPred_eq]
    intro i hi
    by_contra hc
    push Not at hc
    rw [hγ] at hi hc
    rcases huniv i with rfl | rfl | rfl
    · have := eq_ψroot hR ha (hψt t ht).1 (hψt t ht).2 hi hc
      apply hts
      rw [hs, eq_div_iff hL.ne']; linarith [this, hψa]
    · have := eq_ψroot hR hb (hψt t ht).1 (hψt t ht).2 hi hc
      apply hbout
      rw [← this]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · exact hk _ ⟨hi, hc⟩
  · set η := min (ψa - π) (2 * π - ψa) / (ψ₁ - ψ₀) with hη
    have hmin : 0 < min (ψa - π) (2 * π - ψa) := lt_min (by linarith) (by linarith)
    refine ⟨η, div_pos hmin hL, Or.inl ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
    · rw [hγ]
      have h1' : (s - η) * (ψ₁ - ψ₀) < t * (ψ₁ - ψ₀) := mul_lt_mul_of_pos_right ht.1 hL
      have h2' : t * (ψ₁ - ψ₀) < s * (ψ₁ - ψ₀) := mul_lt_mul_of_pos_right ht.2 hL
      have hηL : η * (ψ₁ - ψ₀) = min (ψa - π) (2 * π - ψa) := by rw [hη]; field_simp
      have := min_le_left (ψa - π) (2 * π - ψa)
      exact re_lt_of_lt_ψroot hR ha (by nlinarith) (by nlinarith)
    · rw [hγ]
      have h1' : s * (ψ₁ - ψ₀) < t * (ψ₁ - ψ₀) := mul_lt_mul_of_pos_right ht.1 hL
      have h2' : t * (ψ₁ - ψ₀) < (s + η) * (ψ₁ - ψ₀) := mul_lt_mul_of_pos_right ht.2 hL
      have hηL : η * (ψ₁ - ψ₀) = min (ψa - π) (2 * π - ψa) := by rw [hη]; field_simp
      have := min_le_right (ψa - π) (2 * π - ψa)
      exact lt_re_of_ψroot_lt hR ha (by nlinarith) (by nlinarith)

/-! ### Pieces of a closed curve -/

section CurvePiece

variable {e : Fin 3 → ℂ} (Γ Γ' Yc : ℝ → ℂ) (α β : ℝ) (hΓ : ∀ θ, HasDerivAt Γ (Γ' θ) θ)
  (hΓ' : Continuous Γ') (hY : Continuous Yc) (hsq : ∀ θ, Yc θ ^ 2 = cubic e (Γ θ))

theorem continuous_of_hasDerivAt (hΓ : ∀ θ, HasDerivAt Γ (Γ' θ) θ) : Continuous Γ :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hΓ θ).continuousAt

/-- The **lifted piece of a curve** over `[α, β]`, reparametrised linearly by `[0, 1]`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
noncomputable def curvePiece : LiftedPiece e where
  γ t := Γ (α + t * (β - α))
  γ' t := ((β - α : ℝ) : ℂ) * Γ' (α + t * (β - α))
  Y t := Yc (α + t * (β - α))
  cont := ((continuous_of_hasDerivAt Γ Γ' hΓ).comp (by fun_prop)).continuousOn
  deriv t _ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ α + t * (β - α)) (β - α) t := by
      simpa using ((hasDerivAt_id t).mul_const (β - α)).const_add α
    have := (hΓ (α + t * (β - α))).scomp t h1
    simpa [Function.comp_def, Complex.real_smul] using this
  cont' := (continuous_const.mul (hΓ'.comp (by fun_prop))).continuousOn
  contY := (hY.comp (by fun_prop)).continuousOn
  sq t _ := hsq _

theorem curvePiece_γ (t : ℝ) : (curvePiece Γ Γ' Yc α β hΓ hΓ' hY hsq).γ t =
    Γ (α + t * (β - α)) := rfl

/-- The period of a curve piece is the integral over `[α, β]`. -/
theorem curvePiece_period (hαβ : α < β) (h : ℂ → ℂ) :
    (curvePiece Γ Γ' Yc α β hΓ hΓ' hY hsq).period h =
      ∫ θ in α..β, h (Γ θ) * Γ' θ / Yc θ := by
  set F : ℝ → ℂ := fun θ ↦ h (Γ θ) * Γ' θ / Yc θ with hF
  have hL : β - α ≠ 0 := sub_ne_zero.mpr hαβ.ne'
  have e1 : ∀ t : ℝ, h (Γ (α + t * (β - α))) * (((β - α : ℝ) : ℂ) * Γ' (α + t * (β - α))) /
      Yc (α + t * (β - α)) = ((β - α : ℝ) : ℂ) * F (α + (β - α) * t) := by
    intro t; rw [hF, mul_comm (β - α) t]; ring
  simp only [LiftedPiece.period, curvePiece]
  simp_rw [e1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul _ hL,
    Complex.real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hL]
  simp

end CurvePiece

/-! ### The circle of a pair cycle -/

namespace CircleArcs

variable {Q : ℂ[X]} (D : PairCycle Q)

/-- The circle of `D`. -/
noncomputable def Γ (θ : ℝ) : ℂ := D.c + D.r * circleMap 0 (rad D.ρ) θ

/-- Its derivative. -/
noncomputable def Γ' (θ : ℝ) : ℂ := D.r * (circleMap 0 (rad D.ρ) θ * I)

/-- The branch of `√Q` along it. -/
noncomputable def Yc (θ : ℝ) : ℂ := D.yfun (Γ D θ)

theorem hasDerivAt_Γ (θ : ℝ) : HasDerivAt (Γ D) (Γ' D θ) θ :=
  ((hasDerivAt_circleMap 0 (rad D.ρ) θ).const_mul D.r).const_add D.c

theorem continuous_Γ' : Continuous (Γ' D) :=
  continuous_const.mul ((continuous_circleMap 0 _).mul continuous_const)

theorem continuous_Yc : Continuous (Yc D) :=
  continuous_iff_continuousAt.mpr fun θ ↦
    ContinuousAt.comp (g := D.yfun) (f := Γ D)
      (D.differentiableAt_yfun (D.circle_mem θ)).continuousAt
      (continuous_of_hasDerivAt _ _ (hasDerivAt_Γ D)).continuousAt

theorem Yc_sq {e : Fin 3 → ℂ} (hQ : ∀ z, Q.eval z = cubic e z) (θ : ℝ) :
    Yc D θ ^ 2 = cubic e (Γ D θ) := by
  rw [← hQ]; exact D.branch.sq _ (D.circle_mem θ)

theorem Yc_ne (θ : ℝ) : Yc D θ ≠ 0 := D.yfun_ne (D.circle_mem θ)

theorem Γ_periodic : Function.Periodic (Γ D) (2 * π) := fun θ ↦ by
  simp only [Γ, periodic_circleMap 0 (rad D.ρ) θ]

theorem Yc_periodic : Function.Periodic (Yc D) (2 * π) := fun θ ↦ by
  simp only [Yc, Γ_periodic D θ]

theorem pathIntegral_eq (h : ℂ → ℂ) :
    pathIntegral D.circle (fun z ↦ h z / D.branch.y z) =
      ∫ θ in (0 : ℝ)..2 * π, h (Γ D θ) * Γ' D θ / Yc D θ := by
  unfold pathIntegral
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [PairCycle.circle, PairCycle.branch_y, Γ, Γ', Yc]
  ring

/-- The rotated circle in absolute angle: `μΓ(θ) = W(μc, R, θ + φ)`. -/
theorem mul_Γ (μ : ℂ) (θ : ℝ) :
    μ * Γ D θ = W (μ * D.c) ‖μ * D.r * (rad D.ρ : ℂ)‖
      (θ + arg (μ * D.r * (rad D.ρ : ℂ))) := by
  have h := norm_mul_exp_arg_mul_I (μ * D.r * (rad D.ρ : ℂ))
  set ρ' := μ * D.r * (rad D.ρ : ℂ)
  rw [W, ofReal_add, add_mul, exp_add, mul_comm (cexp (↑θ * I)), ← mul_assoc, h]
  simp only [Γ, circleMap, zero_add, ρ']
  ring

theorem norm_ρ' {μ : ℂ} (hμ : ‖μ‖ = 1) : ‖μ * D.r * (rad D.ρ : ℂ)‖ = ‖D.r‖ * rad D.ρ := by
  have hr := (one_lt_rad D.ρ_lt).le
  rw [norm_mul, norm_mul, hμ, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- The third root is outside the circle: `|t − c| > |r| rad ρ`. -/
theorem lt_norm_third {t : ℂ} (ht : Q.eval t = 0) (h1 : t ≠ D.c - D.r) (h2 : t ≠ D.c + D.r) :
    ‖D.r‖ * rad D.ρ < ‖t - D.c‖ := by
  have e := D.factor t
  rw [ht] at e
  have hq : (t - D.c) ^ 2 - D.r ^ 2 ≠ 0 := by
    rw [show (t - D.c) ^ 2 - D.r ^ 2 = (t - (D.c - D.r)) * (t - (D.c + D.r)) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)
  have hl : 1 - D.ρ * ((t - D.c) / D.r) = 0 := by
    rcases mul_eq_zero.mp e.symm with h | h
    · exact absurd h (mul_ne_zero (pow_ne_zero 2 D.κ_ne) hq)
    · exact h
  have hn : ‖D.ρ‖ * ‖(t - D.c) / D.r‖ = 1 := by
    rw [← norm_mul, show D.ρ * ((t - D.c) / D.r) = 1 by linear_combination -hl, norm_one]
  have hrad := rad_lt D.ρ_lt
  have hρ0 : 0 < ‖D.ρ‖ := by
    rcases (norm_nonneg D.ρ).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hn; exact absurd hn zero_ne_one
  have hx : rad D.ρ < ‖(t - D.c) / D.r‖ := by
    by_contra hc; push Not at hc; nlinarith
  rw [norm_div] at hx
  have hr0 := norm_pos_iff.mpr D.r_ne
  rwa [lt_div_iff₀ hr0, mul_comm] at hx

end CircleArcs

open CircleArcs

/-- A direction `μ` is **good for the pair cycle `D`** with third root `t`: the downward ray of
`μt` misses the rotated circle `μγ_D`. In the `z`-plane: the ray `t − i μ⁻¹ [0, ∞)` misses the
circle `|z − c| = |r| rad ρ`; the condition is that `Im μ(t − c)` lies below the tangent height.

v3: beyond (cf. eq:app-symp, l. 6849) -/
def GoodDir {Q : ℂ[X]} (μ : ℂ) (D : PairCycle Q) (t : ℂ) : Prop :=
  (μ * (t - D.c)).im < √(‖t - D.c‖ ^ 2 - (‖D.r‖ * rad D.ρ) ^ 2)

theorem univ_three {p q k : Fin 3} (hpq : p ≠ q) (hpk : p ≠ k) (hqk : q ≠ k) (i : Fin 3) :
    i = p ∨ i = q ∨ i = k := by
  revert i p q k; decide

section PairCircle

variable {Q : ℂ[X]} {e : Fin 3 → ℂ} (hQ : ∀ z, Q.eval z = cubic e z) (D : PairCycle Q)
  {p q k : Fin 3} (hpq : p ≠ q) (hpk : p ≠ k) (hqk : q ≠ k) (hp : e p = D.c - D.r)
  (hq : e q = D.c + D.r) {μ : ℂ} (hμ : ‖μ‖ = 1)
  (hre : Function.Injective fun i ↦ (rotRoots μ e i).re) (hgood : GoodDir μ D (e k))
include hQ hpq hpk hqk hp hq hμ hre hgood

/-- **The circle of `D` as two arcs**, each crossing the ray of one root of the pair once
(in direction `μ`); the arcs close up with their lifts and their periods add up to the period of
`D`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_two_arcs :
    ∃ (P₁ P₂ : LiftedPiece e) (a b : Fin 3), ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) ∧
      P₁.γ 1 = P₂.γ 0 ∧ P₂.γ 1 = P₁.γ 0 ∧ P₁.Y 1 = P₂.Y 0 ∧ P₂.Y 1 = P₁.Y 0 ∧
      (P₁.rot μ).CrossesOnce a ∧ (P₂.rot μ).CrossesOnce b ∧ ∀ h : ℂ → ℂ, Continuous h →
        P₁.period h + P₂.period h = pathIntegral D.circle (fun z ↦ h z / D.branch.y z) := by
  set ρ' := μ * D.r * (rad D.ρ : ℂ) with hρ'
  set R := ‖ρ'‖ with hRdef
  set φ := arg ρ' with hφ
  set c' := μ * D.c with hc'
  have hR : R = ‖D.r‖ * rad D.ρ := norm_ρ' D hμ
  have hr0 := norm_pos_iff.mpr D.r_ne
  have hrad := one_lt_rad D.ρ_lt
  have hR0 : 0 < R := by rw [hR]; positivity
  have he : Function.Injective e := fun i j hij ↦ hre (by simp only [rotRoots, hij])
  have hin : ∀ {i : Fin 3}, (e i = D.c - D.r ∨ e i = D.c + D.r) → ‖rotRoots μ e i - c'‖ < R := by
    intro i hi
    have : rotRoots μ e i - c' = μ * (e i - D.c) := by simp only [rotRoots, hc']; ring
    rw [this, norm_mul, hμ, one_mul, hR]
    rcases hi with h | h <;> rw [h] <;> simp only [sub_sub_cancel_left, norm_neg,
      add_sub_cancel_left] <;> nlinarith
  have hinp := hin (Or.inl hp)
  have hinq := hin (Or.inr hq)
  have hk : ∀ ψ, ¬((W c' R ψ).re = (rotRoots μ e k).re ∧ (W c' R ψ).im ≤ (rotRoots μ e k).im) := by
    have hroot : Q.eval (e k) = 0 := by
      rw [hQ, cubic]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
    have hfar := lt_norm_third D hroot (by rw [← hp]; exact fun h ↦ hpk (he h).symm)
      (by rw [← hq]; exact fun h ↦ hqk (he h).symm)
    have hb : rotRoots μ e k - c' = μ * (e k - D.c) := by simp only [rotRoots, hc']; ring
    have hnb : ‖rotRoots μ e k - c'‖ = ‖e k - D.c‖ := by rw [hb, norm_mul, hμ, one_mul]
    refine not_on_ray_of_outside hR0 (by rw [hnb, hR]; exact hfar) ?_
    rw [hnb, hb, hR]; exact hgood
  set ψp := ψroot c' R (rotRoots μ e p)
  set ψq := ψroot c' R (rotRoots μ e q)
  have hmp := ψroot_mem hR0 hinp
  have hmq := ψroot_mem hR0 hinq
  have hne : ψp ≠ ψq := by
    intro h
    have h1 := W_ψroot_re hR0 hinp
    have h2 := W_ψroot_re hR0 hinq
    rw [show ψroot c' R (rotRoots μ e p) = ψp from rfl, h] at h1
    exact hpq (hre (h1.symm.trans h2))
  set mid := (ψp + ψq) / 2 with hmid
  set α := π / 2 - φ with hα
  set m := mid - φ with hm
  set β := α + 2 * π with hβ
  have hαm : α < m := by rw [hα, hm, hmid]; linarith [min_lt_max.mpr hne]
  have hmβ : m < β := by rw [hβ, hα, hm, hmid]; linarith
  have hsq := Yc_sq D hQ
  set P₁ := curvePiece (Γ D) (Γ' D) (Yc D) α m (hasDerivAt_Γ D) (continuous_Γ' D)
    (continuous_Yc D) hsq with hP₁
  set P₂ := curvePiece (Γ D) (Γ' D) (Yc D) m β (hasDerivAt_Γ D) (continuous_Γ' D)
    (continuous_Yc D) hsq with hP₂
  have hγ₁ : ∀ t, (P₁.rot μ).γ t = W c' R (π / 2 + t * (mid - π / 2)) := by
    intro t
    simp only [LiftedPiece.rot, hP₁, curvePiece_γ]
    rw [mul_Γ]; congr 1; rw [hm, hα]; ring
  have hγ₂ : ∀ t, (P₂.rot μ).γ t = W c' R (mid + t * (5 * π / 2 - mid)) := by
    intro t
    simp only [LiftedPiece.rot, hP₂, curvePiece_γ]
    rw [mul_Γ]; congr 1; rw [hβ, hm, hα]; ring
  have huniv := univ_three hpq hpk hqk
  have hunivq : ∀ i, i = q ∨ i = p ∨ i = k := fun i ↦ by
    rcases huniv i with h | h | h <;> simp [h]
  have hπ := Real.pi_pos
  have hcl1 : P₁.γ 1 = P₂.γ 0 := by simp only [hP₁, hP₂, curvePiece_γ]; congr 1; ring
  have hcl2 : P₂.γ 1 = P₁.γ 0 := by
    simp only [hP₁, hP₂, curvePiece_γ]
    rw [show m + 1 * (β - m) = α + 2 * π by rw [hβ]; ring, Γ_periodic D]; congr 1; ring
  have hcY1 : P₁.Y 1 = P₂.Y 0 := by
    simp only [hP₁, hP₂, curvePiece]; congr 1; ring
  have hcY2 : P₂.Y 1 = P₁.Y 0 := by
    simp only [hP₁, hP₂, curvePiece]
    rw [show m + 1 * (β - m) = α + 2 * π by rw [hβ]; ring, Yc_periodic D]; congr 1; ring
  have hper : ∀ h : ℂ → ℂ, Continuous h →
      P₁.period h + P₂.period h = pathIntegral D.circle (fun z ↦ h z / D.branch.y z) := by
    intro h hh
    have hcont : Continuous fun θ ↦ h (Γ D θ) * Γ' D θ / Yc D θ :=
      ((hh.comp (continuous_of_hasDerivAt _ _ (hasDerivAt_Γ D))).mul (continuous_Γ' D)).div
        (continuous_Yc D) (Yc_ne D)
    have hF : Function.Periodic (fun θ ↦ h (Γ D θ) * Γ' D θ / Yc D θ) (2 * π) := fun θ ↦ by
      simp only [Γ_periodic D θ, Yc_periodic D θ, Γ', periodic_circleMap 0 (rad D.ρ) θ]
    rw [hP₁, hP₂, curvePiece_period _ _ _ _ _ _ _ _ _ hαm, curvePiece_period _ _ _ _ _ _ _ _ _ hmβ,
      integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _), pathIntegral_eq, hβ,
      hF.intervalIntegral_add_eq α 0, zero_add]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨P₁, P₂, p, q, Or.inl ⟨rfl, rfl⟩, hcl1, hcl2, hcY1, hcY2, ?_, ?_, hper⟩
    · exact crossesOnce_arc hR0 huniv hinp hinq hk le_rfl (by linarith) (by linarith)
        (by rw [hmid]; linarith) (fun h ↦ by rw [hmid] at h; linarith [h.2]) _ hγ₁
    · exact crossesOnce_arc hR0 hunivq hinq hinp hk (by linarith) le_rfl
        (by rw [hmid]; linarith) (by linarith) (fun h ↦ by rw [hmid] at h; linarith [h.1]) _ hγ₂
  · refine ⟨P₁, P₂, q, p, Or.inr ⟨rfl, rfl⟩, hcl1, hcl2, hcY1, hcY2, ?_, ?_, hper⟩
    · exact crossesOnce_arc hR0 hunivq hinq hinp hk le_rfl (by linarith) (by linarith)
        (by rw [hmid]; linarith) (fun h ↦ by rw [hmid] at h; linarith [h.2]) _ hγ₁
    · exact crossesOnce_arc hR0 huniv hinp hinq hk (by linarith) le_rfl
        (by rw [hmid]; linarith) (by linarith) (fun h ↦ by rw [hmid] at h; linarith [h.1]) _ hγ₂

/-- **The period of a pair cycle through the jump data**: for a direction `μ` good for `D`,
`∮_{γ_D} h dz/y = σ (J_p − J_q)` (jump data in direction `μ`), `σ = ±1` independent of `h`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem pairCycle_period_eq :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ h : ℂ → ℂ, Differentiable ℂ h →
      pathIntegral D.circle (fun z ↦ h z / D.branch.y z) =
        σ * (jumpIn e μ h p - jumpIn e μ h q) := by
  have hμ0 : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hμ; exact zero_ne_one hμ
  obtain ⟨P₁, P₂, a, b, hab, c1, c2, y1, y2, ha, hb, hper⟩ :=
    exists_two_arcs hQ D hpq hpk hqk hp hq hμ hre hgood
  obtain ⟨σ, hσ, hJ⟩ := period_two_crossings hμ0 hre P₁ P₂ c1 c2 y1 y2 ha hb
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨σ, hσ, fun h hh ↦ by rw [← hper h hh.continuous, hJ h hh]⟩
  · refine ⟨-σ, by rcases hσ with h | h <;> simp [h], fun h hh ↦ ?_⟩
    rw [← hper h hh.continuous, hJ h hh]; ring

/-- **The circle of a pair cycle is a lifted loop admissible in direction `μ`**, made of two
pieces each crossing one cut once (non-vacuity of `LiftedLoopIn` with genuine crossings), with
the period of `D`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem pairCycle_liftedLoopIn :
    ∃ L : LiftedLoopIn e μ 2, (∀ k, ∃ i, ((L.piece k).rot μ).CrossesOnce i) ∧
      ∀ h : ℂ → ℂ, Continuous h →
        L.period h = pathIntegral D.circle (fun z ↦ h z / D.branch.y z) := by
  obtain ⟨P₁, P₂, a, b, -, c1, c2, y1, y2, ha, hb, hper⟩ :=
    exists_two_arcs hQ D hpq hpk hqk hp hq hμ hre hgood
  have r0 : finRotate 2 0 = 1 := by decide
  have r1 : finRotate 2 1 = 0 := by decide
  have hcr : ∀ k : Fin 2, ∃ i, (((![P₁, P₂] : Fin 2 → LiftedPiece e) k).rot μ).CrossesOnce i := by
    intro k; fin_cases k
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩
  refine ⟨⟨![P₁, P₂], fun k ↦ Or.inr (hcr k), ?_, ?_⟩, hcr, fun h hh ↦ ?_⟩
  · intro k; fin_cases k
    · simpa [r0] using c1
    · simpa [r1] using c2
  · intro k; fin_cases k
    · simpa [r0] using y1
    · simpa [r1] using y2
  · simp only [LiftedLoopIn.period, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hper h hh


end PairCircle

/-- The jump vector `(J_i(dz/y), J_i(z dz/y))` in direction `μ`. -/
noncomputable def jumpVec (e : Fin 3 → ℂ) (μ : ℂ) (i : Fin 3) : ℂ × ℂ :=
  (jumpIn e μ (fun _ ↦ 1) i, jumpIn e μ id i)

theorem periods_eq_of {Q : ℂ[X]} {e : Fin 3 → ℂ} (D : PairCycle Q) {μ : ℂ} {p q : Fin 3} (σ : ℂ)
    (hJ : ∀ h : ℂ → ℂ, Differentiable ℂ h →
      pathIntegral D.circle (fun z ↦ h z / D.branch.y z) =
        σ * (jumpIn e μ h p - jumpIn e μ h q)) :
    D.periods = σ • (jumpVec e μ p - jumpVec e μ q) := by
  have h1 := hJ (fun _ ↦ 1) (differentiable_const 1)
  have h2 := hJ id differentiable_id
  simp only [PairCycle.periods, PeriodLink.perA, PeriodLink.perB, jumpVec, Prod.smul_mk,
    Prod.mk_sub_mk, smul_eq_mul]
  exact Prod.ext h1 h2

end K3Atoms.LoopPeriods
