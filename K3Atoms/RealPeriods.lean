module

public import Mathlib
public import K3Atoms.Periods

/-!
# Explicit cycles and branches on the real locus: `eq:det-Z2red` without hypotheses

Supports, in arXiv:2608.12191 (v3), §`subsec:det-qp`, eq. `eq:det-Z2red` and the `Z₄` reduction,
for real `(a, b)` in the chamber where `x³ + ax + b` has three real roots `e₁ < e₂ < e₃`.

`Periods.Z2_period` holds for any branch `y` of `√Q` on an open set `U` and any closed `C¹` path
in `U`. Here both are constructed:

## Main definitions

* `CycleData`: two real roots enclosed (centre `c`, half-gap `r`), the third outside a disc of
  radius `d > r`, written as `Q = κ²((z − c)² − r²) ℓ(z)` with `ℓ` affine and `Re ℓ > 0` on the
  disc;
* `CycleData.branch`: the branch `y = κ (z − c) √(1 − r²/(z − c)²) √(ℓ z)` (principal roots) on
  the annulus `r < |z − c| < d`;
* `CycleData.circle`: the circle `|z − c| = (r + d)/2`.
* `cycleA`, `cycleB`: the two cycles for real roots `e₁ < e₂ < e₃`, around `[e₁, e₂]` (`κ = i`)
  and around `[e₂, e₃]` (`κ = 1`).

## Main results

* `CycleData.re_period_pos`: `Re ((κ/i) ∮ dz/y) > 0`, so **`∮ dz/y ≠ 0`** (`period_ne_zero`): on
  the circle, `(κ/i) dz/y = dt / (√u √ℓ)` with both principal roots in the sector
  `|arg| < π/4`;
* `periodA_re_pos`: `Re ∮_A dz/y > 0`, `periodB_im_pos`: `Im ∮_B dz/y > 0`;
* `Z2red_A`, `Z2red_B`, `Z4red_AB`: eq. `eq:det-Z2red` and the `Z₄` reduction on these
  explicit cycles, with no hypothesis on the branch or the path.

## Implementation notes

The collapse of these circles onto the segments (`∮ = 2∫_{e_i}^{e_j} dx/√|Q|`, times `i` where
`Q < 0`) and the identities `A = 2∂_b Z₀`, `B = 2∂_a Z₀` are in `K3Atoms.PeriodLink`.
The chamber is entered through its roots: the hypothesis is the
factorisation `Q = (z − e₁)(z − e₂)(z − e₃)`.

## References

* arXiv:2608.12191 (v3), §`subsec:det-qp`; eq. `eq:det-Z2red`
-/

@[expose] public section

namespace K3Atoms.RealPeriods

open Complex Set Polynomial Periods QuantumPeriods
open scoped Real

/-- The principal square root `u^{1/2}`. -/
noncomputable def psqrt (u : ℂ) : ℂ := u ^ (2⁻¹ : ℂ)

theorem psqrt_sq (u : ℂ) : psqrt u ^ 2 = u := by simp [psqrt]

theorem psqrt_ne_zero {u : ℂ} (hu : u ≠ 0) : psqrt u ≠ 0 := by
  intro h
  have := psqrt_sq u
  rw [h] at this
  simp at this
  exact hu this.symm

theorem psqrt_re_nonneg (u : ℂ) : 0 ≤ (psqrt u).re := by
  rw [psqrt, cpow_inv_two_re]; exact Real.sqrt_nonneg _

/-- For `Re u > 0` the principal root lies in the sector `|arg| < π/4`: `|Im √u| < Re √u`. -/
theorem abs_im_lt_re_psqrt {u : ℂ} (hu : 0 < u.re) : |(psqrt u).im| < (psqrt u).re := by
  have h2 : u.re = (psqrt u).re ^ 2 - (psqrt u).im ^ 2 := by
    conv_lhs => rw [← psqrt_sq u]
    simp [pow_two]
  have hlt : (psqrt u).im ^ 2 < (psqrt u).re ^ 2 := by linarith
  exact abs_lt_of_sq_lt_sq hlt (psqrt_re_nonneg u)

/-- If `p, q` lie in the sector `|arg| < π/4`, then `Re (1/(pq)) > 0`. -/
theorem re_one_div_mul_pos {p q : ℂ} (hp : |p.im| < p.re) (hq : |q.im| < q.re) :
    0 < (1 / (p * q)).re := by
  have hpq : 0 < (p * q).re := by
    rw [mul_re]
    have h1 : p.im * q.im ≤ |p.im| * |q.im| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |p.im| * |q.im| < p.re * q.re :=
      mul_lt_mul'' hp hq (abs_nonneg _) (abs_nonneg _)
    linarith
  have hne : p * q ≠ 0 := fun h ↦ by rw [h] at hpq; simp at hpq
  rw [one_div, inv_re]
  exact div_pos hpq (normSq_pos.mpr hne)

theorem re_pos_of_norm_lt_one {v : ℂ} (hv : ‖v‖ < 1) : 0 < (1 - v).re := by
  rw [sub_re, one_re]; linarith [re_le_norm v]

/-- A cycle around two real roots of `Q`: see the module docstring.

v3: l. 4740–4746 -/
structure CycleData (Q : ℂ[X]) where
  /-- The centre of the disc enclosing the two roots. -/
  c : ℝ
  /-- The half-gap between the two enclosed roots. -/
  r : ℝ
  /-- The outer radius: the third root lies outside the disc of radius `d`. -/
  d : ℝ
  /-- The constant `κ` in `Q = κ²((z − c)² − r²) ℓ(z)`. -/
  κ : ℂ
  /-- The leading coefficient of `ℓ(z) = αz + β`. -/
  α : ℂ
  /-- The constant coefficient of `ℓ(z) = αz + β`. -/
  β : ℂ
  r_pos : 0 < r
  r_lt_d : r < d
  κ_ne : κ ≠ 0
  ℓ_re : ∀ z : ℂ, ‖z - c‖ < d → 0 < (α * z + β).re
  factor : ∀ z : ℂ, Q.eval z = κ ^ 2 * ((z - c) ^ 2 - r ^ 2) * (α * z + β)

namespace CycleData

variable {Q : ℂ[X]} (D : CycleData Q)

/-- The annulus `r < |z − c| < d`. -/
def annulus : Set ℂ := {z | D.r < ‖z - D.c‖ ∧ ‖z - D.c‖ < D.d}

/-- `u(z) = 1 − r²/(z − c)²`. -/
noncomputable def u (z : ℂ) : ℂ := 1 - (D.r : ℂ) ^ 2 / (z - D.c) ^ 2

/-- `ℓ(z) = αz + β`. -/
def ℓ (z : ℂ) : ℂ := D.α * z + D.β

/-- The branch `y = κ (z − c) √u √ℓ`. -/
noncomputable def yfun (z : ℂ) : ℂ := D.κ * (z - D.c) * psqrt (D.u z) * psqrt (D.ℓ z)

theorem sub_ne_zero_of_mem {z : ℂ} (hz : z ∈ D.annulus) : z - D.c ≠ 0 := by
  intro h; have := hz.1; rw [h, norm_zero] at this; linarith [D.r_pos]

theorem u_re_pos {z : ℂ} (hz : z ∈ D.annulus) : 0 < (D.u z).re := by
  apply re_pos_of_norm_lt_one
  have hn : 0 < ‖z - D.c‖ := D.r_pos.trans hz.1
  rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos D.r_pos,
    div_lt_one (by positivity)]
  exact pow_lt_pow_left₀ hz.1 D.r_pos.le (by norm_num)

theorem ℓ_re_pos {z : ℂ} (hz : z ∈ D.annulus) : 0 < (D.ℓ z).re := D.ℓ_re z hz.2

theorem ne_zero_of_re_pos {w : ℂ} (h : 0 < w.re) : w ≠ 0 := fun h0 ↦ by
  rw [h0, zero_re] at h; exact lt_irrefl _ h

theorem isOpen_annulus : IsOpen D.annulus :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

theorem differentiableAt_psqrt_comp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (h : 0 < (f z).re) : DifferentiableAt ℂ (fun w ↦ psqrt (f w)) z := by
  unfold psqrt
  exact hf.cpow (differentiableAt_const _) (mem_slitPlane_iff.mpr (Or.inl h))

theorem differentiableAt_yfun {z : ℂ} (hz : z ∈ D.annulus) : DifferentiableAt ℂ D.yfun z := by
  have hzc := D.sub_ne_zero_of_mem hz
  have hu : DifferentiableAt ℂ D.u z := by
    have h2 : (z - (D.c : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hzc
    have : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (D.r : ℂ) ^ 2 / (w - D.c) ^ 2) z := by
      fun_prop (disch := exact h2)
    exact this
  have hl : DifferentiableAt ℂ D.ℓ z := by
    have : DifferentiableAt ℂ (fun w : ℂ ↦ D.α * w + D.β) z := by fun_prop
    exact this
  have hsu := differentiableAt_psqrt_comp hu (D.u_re_pos hz)
  have hsl := differentiableAt_psqrt_comp hl (D.ℓ_re_pos hz)
  have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ D.κ * (w - D.c)) z := by fun_prop
  exact (hlin.mul hsu).mul hsl

theorem yfun_ne_zero {z : ℂ} (hz : z ∈ D.annulus) : D.yfun z ≠ 0 := by
  unfold yfun
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero D.κ_ne (D.sub_ne_zero_of_mem hz))
    (psqrt_ne_zero (ne_zero_of_re_pos (D.u_re_pos hz))))
    (psqrt_ne_zero (ne_zero_of_re_pos (D.ℓ_re_pos hz)))

/-- The branch of `√Q` on the annulus.

v3: l. 4740–4746 -/
noncomputable def branch : Branch Q D.annulus where
  y := D.yfun
  y' := deriv D.yfun
  isOpen := D.isOpen_annulus
  hasDerivAt _ hz := (D.differentiableAt_yfun hz).hasDerivAt
  sq z hz := by
    have hzc := D.sub_ne_zero_of_mem hz
    rw [D.factor z, yfun, mul_pow, mul_pow, mul_pow, psqrt_sq, psqrt_sq, u, ℓ]
    field_simp
  ne_zero _ hz := D.yfun_ne_zero hz

/-- The radius `R = (r + d)/2` of the circle. -/
noncomputable def R : ℝ := (D.r + D.d) / 2

theorem r_lt_R : D.r < D.R := by unfold R; linarith [D.r_lt_d]
theorem R_lt_d : D.R < D.d := by unfold R; linarith [D.r_lt_d]
theorem R_pos : 0 < D.R := D.r_pos.trans D.r_lt_R

theorem circleMap_mem (t : ℝ) : circleMap D.c D.R t ∈ D.annulus := by
  have h : ‖circleMap (D.c : ℂ) D.R t - D.c‖ = D.R := by
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos D.R_pos]
  refine ⟨?_, ?_⟩ <;> simp only [h]
  · exact D.r_lt_R
  · exact D.R_lt_d

/-- The circle `|z − c| = R`, once around, as a closed path in the annulus.

v3: l. 4740–4746 -/
noncomputable def circle : ClosedPath D.annulus where
  γ := circleMap D.c D.R
  γ' t := circleMap 0 D.R t * I
  t₀ := 0
  t₁ := 2 * π
  le := by positivity
  mem t _ := D.circleMap_mem t
  hasDerivAt t _ := hasDerivAt_circleMap _ _ t
  cont' := ((continuous_circleMap 0 D.R).mul continuous_const).continuousOn
  closed := by simpa using (periodic_circleMap (D.c : ℂ) D.R 0).symm

theorem pathIntegral_circle (f : ℂ → ℂ) :
    pathIntegral D.circle f =
      ∫ t in (0 : ℝ)..2 * π, f (circleMap D.c D.R t) * (circleMap 0 D.R t * I) :=
  rfl

theorem branch_y : D.branch.y = D.yfun := rfl

/-- On the circle, `(κ/i) (1/y) dz/dt = 1/(√u √ℓ)`. -/
theorem integrand_eq (t : ℝ) :
    D.κ / I * (1 / D.yfun (circleMap D.c D.R t) * (circleMap 0 D.R t * I))
      = 1 / (psqrt (D.u (circleMap D.c D.R t)) * psqrt (D.ℓ (circleMap D.c D.R t))) := by
  have hm := D.circleMap_mem t
  have hw : circleMap (D.c : ℂ) D.R t - D.c ≠ 0 := D.sub_ne_zero_of_mem hm
  have hsu := psqrt_ne_zero (ne_zero_of_re_pos (D.u_re_pos hm))
  have hsl := psqrt_ne_zero (ne_zero_of_re_pos (D.ℓ_re_pos hm))
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hκ := D.κ_ne
  rw [← circleMap_sub_center, yfun]
  field_simp

theorem integrand_re_pos (t : ℝ) :
    0 < (D.κ / I * (1 / D.yfun (circleMap D.c D.R t) * (circleMap 0 D.R t * I))).re := by
  rw [D.integrand_eq]
  have hm := D.circleMap_mem t
  exact re_one_div_mul_pos (abs_im_lt_re_psqrt (D.u_re_pos hm))
    (abs_im_lt_re_psqrt (D.ℓ_re_pos hm))

/-- **The period of `dz/y` over the circle is nonzero:** `Re ((κ/i) ∮ dz/y) > 0`.

v3: beyond (cf. l. 4740–4746) -/
theorem re_period_pos : 0 < (D.κ / I * pathIntegral D.circle (fun z ↦ 1 / D.branch.y z)).re := by
  let f : ℝ → ℂ := fun t ↦
    D.κ / I * (1 / D.yfun (circleMap D.c D.R t) * (circleMap 0 D.R t * I))
  have hy : ContinuousOn D.yfun D.annulus := fun z hz ↦
    (D.differentiableAt_yfun hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z ↦ (D.yfun z)⁻¹) D.annulus :=
    hy.inv₀ fun _ hz ↦ D.yfun_ne_zero hz
  have hfc : Continuous f := by
    have h0 : Continuous fun t ↦ (D.yfun (circleMap D.c D.R t))⁻¹ :=
      hcont.comp_continuous (continuous_circleMap _ _) D.circleMap_mem
    have h1 : Continuous fun t ↦ 1 / D.yfun (circleMap D.c D.R t) := by
      simpa only [one_div] using h0
    exact continuous_const.mul (h1.mul ((continuous_circleMap 0 D.R).mul continuous_const))
  have hmul : D.κ / I * pathIntegral D.circle (fun z ↦ 1 / D.branch.y z)
      = ∫ t in (0 : ℝ)..2 * π, f t := by
    rw [pathIntegral_circle, branch_y]
    exact (intervalIntegral.integral_const_mul _ _).symm
  have hint : IntervalIntegrable f MeasureTheory.volume 0 (2 * π) := hfc.intervalIntegrable _ _
  have hre : (∫ t in (0 : ℝ)..2 * π, f t).re = ∫ t in (0 : ℝ)..2 * π, (f t).re := by
    have h := ContinuousLinearMap.intervalIntegral_comp_comm reCLM hint
    simp only [reCLM_apply] at h
    exact h.symm
  rw [hmul, hre]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t _ ↦ D.integrand_re_pos t)
    (by positivity)
  exact (continuous_re.comp hfc).intervalIntegrable _ _

/-- **`∮ dz/y ≠ 0`** over the circle.

v3: beyond (cf. l. 4740–4746) -/
theorem period_ne_zero : pathIntegral D.circle (fun z ↦ 1 / D.branch.y z) ≠ 0 := by
  intro h
  have := D.re_period_pos
  rw [h, mul_zero, zero_re] at this
  exact lt_irrefl _ this

/-- eq. `eq:det-Z2red` over the explicit cycle.

v3: eq:det-Z2red, l. 4728 -/
theorem Z2red (a b : ℂ) (hQ : Q = cubic a b) :
    disc a b * pathIntegral D.circle (fun z ↦ (N2 a b).eval z / D.branch.y z ^ 5)
      = alpha2 a b * pathIntegral D.circle (fun z ↦ 1 / D.branch.y z)
        + beta2 a b * pathIntegral D.circle (fun z ↦ z / D.branch.y z) :=
  Z2_period D.branch a b hQ D.circle

/-- The `Z₄` reduction over the explicit cycle (coefficient `2457`).

v3: l. 4735–4738 -/
theorem Z4red (a b : ℂ) (hQ : Q = cubic a b) :
    disc a b ^ 3 * pathIntegral D.circle (fun z ↦ (N4 a b).eval z / D.branch.y z ^ 11)
      = alpha4 a b * pathIntegral D.circle (fun z ↦ 1 / D.branch.y z)
        + beta4 a b * pathIntegral D.circle (fun z ↦ z / D.branch.y z) :=
  Z4_period D.branch a b hQ D.circle

end CycleData

/-! ### The two cycles for three real roots -/

section ThreeRoots

variable {Q : ℂ[X]} {e₁ e₂ e₃ : ℝ}

/-- The cycle around `[e₁, e₂]`: `κ = i`, `ℓ(z) = e₃ − z`.

v3: l. 4740–4746 -/
noncomputable def cycleA (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) : CycleData Q where
  c := (e₁ + e₂) / 2
  r := (e₂ - e₁) / 2
  d := e₃ - (e₁ + e₂) / 2
  κ := I
  α := -1
  β := e₃
  r_pos := by linarith
  r_lt_d := by linarith
  κ_ne := I_ne_zero
  ℓ_re z hz := by
    have h := re_le_norm (z - ((e₁ + e₂) / 2 : ℝ))
    simp only [sub_re, ofReal_re] at h
    simp only [add_re, mul_re, neg_re, one_re, neg_im, one_im, ofReal_re]
    simp
    linarith
  factor z := by
    rw [hQ]; push_cast; ring_nf; rw [I_sq]; ring

/-- The cycle around `[e₂, e₃]`: `κ = 1`, `ℓ(z) = z − e₁`.

v3: l. 4740–4746 -/
noncomputable def cycleB (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) : CycleData Q where
  c := (e₂ + e₃) / 2
  r := (e₃ - e₂) / 2
  d := (e₂ + e₃) / 2 - e₁
  κ := 1
  α := 1
  β := -e₁
  r_pos := by linarith
  r_lt_d := by linarith
  κ_ne := one_ne_zero
  ℓ_re z hz := by
    have h := abs_re_le_norm (z - ((e₂ + e₃) / 2 : ℝ))
    simp only [sub_re, ofReal_re] at h
    have h' := neg_abs_le (z.re - (e₂ + e₃) / 2)
    simp
    linarith
  factor z := by
    rw [hQ]; push_cast; ring

/-- `Re ∮_A dz/y > 0`.

v3: beyond (cf. l. 4740–4746) -/
theorem periodA_re_pos (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) :
    0 < (pathIntegral (cycleA h₁₂ h₂₃ hQ).circle
      (fun z ↦ 1 / (cycleA h₁₂ h₂₃ hQ).branch.y z)).re := by
  have := (cycleA h₁₂ h₂₃ hQ).re_period_pos
  simpa [cycleA, div_self I_ne_zero] using this

/-- `Im ∮_B dz/y > 0`.

v3: beyond (cf. l. 4740–4746) -/
theorem periodB_im_pos (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) :
    0 < (pathIntegral (cycleB h₁₂ h₂₃ hQ).circle
      (fun z ↦ 1 / (cycleB h₁₂ h₂₃ hQ).branch.y z)).im := by
  have := (cycleB h₁₂ h₂₃ hQ).re_period_pos
  simpa [cycleB] using this

/-- **eq. `eq:det-Z2red` on the real locus, cycle `A`** (around `[e₁, e₂]`), with
`∮_A dz/y ≠ 0`.

v3: eq:det-Z2red, l. 4728; l. 4740–4746 -/
theorem Z2red_A (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) (a b : ℂ) (hc : Q = cubic a b)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) :
    let D := cycleA h₁₂ h₂₃ hQ
    disc a b * pathIntegral D.circle (fun z ↦ (N2 a b).eval z / D.branch.y z ^ 5)
      = alpha2 a b * pathIntegral D.circle (fun z ↦ 1 / D.branch.y z)
        + beta2 a b * pathIntegral D.circle (fun z ↦ z / D.branch.y z) ∧
      pathIntegral D.circle (fun z ↦ 1 / D.branch.y z) ≠ 0 :=
  ⟨(cycleA h₁₂ h₂₃ hQ).Z2red a b hc, (cycleA h₁₂ h₂₃ hQ).period_ne_zero⟩

/-- **eq. `eq:det-Z2red` on the real locus, cycle `B`** (around `[e₂, e₃]`), with
`∮_B dz/y ≠ 0`.

v3: eq:det-Z2red, l. 4728; l. 4740–4746 -/
theorem Z2red_B (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) (a b : ℂ) (hc : Q = cubic a b)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) :
    let D := cycleB h₁₂ h₂₃ hQ
    disc a b * pathIntegral D.circle (fun z ↦ (N2 a b).eval z / D.branch.y z ^ 5)
      = alpha2 a b * pathIntegral D.circle (fun z ↦ 1 / D.branch.y z)
        + beta2 a b * pathIntegral D.circle (fun z ↦ z / D.branch.y z) ∧
      pathIntegral D.circle (fun z ↦ 1 / D.branch.y z) ≠ 0 :=
  ⟨(cycleB h₁₂ h₂₃ hQ).Z2red a b hc, (cycleB h₁₂ h₂₃ hQ).period_ne_zero⟩

/-- The `Z₄` reduction on the real locus, cycles `A` and `B`.

v3: l. 4735–4738 -/
theorem Z4red_AB (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) (a b : ℂ) (hc : Q = cubic a b)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) :
    (let D := cycleA h₁₂ h₂₃ hQ
     disc a b ^ 3 * pathIntegral D.circle (fun z ↦ (N4 a b).eval z / D.branch.y z ^ 11)
      = alpha4 a b * pathIntegral D.circle (fun z ↦ 1 / D.branch.y z)
        + beta4 a b * pathIntegral D.circle (fun z ↦ z / D.branch.y z)) ∧
    (let D := cycleB h₁₂ h₂₃ hQ
     disc a b ^ 3 * pathIntegral D.circle (fun z ↦ (N4 a b).eval z / D.branch.y z ^ 11)
      = alpha4 a b * pathIntegral D.circle (fun z ↦ 1 / D.branch.y z)
        + beta4 a b * pathIntegral D.circle (fun z ↦ z / D.branch.y z)) :=
  ⟨(cycleA h₁₂ h₂₃ hQ).Z4red a b hc, (cycleB h₁₂ h₂₃ hQ).Z4red a b hc⟩

end ThreeRoots

end K3Atoms.RealPeriods
