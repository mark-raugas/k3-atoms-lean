module

public import Mathlib
public import K3Atoms.QuantumPeriodsHigher
public import K3Atoms.LemniscaticPeriods

/-!
# The slice periods on `γ₋` as Beta values, and the exact constants `K₂, …, K₁₆`

Supports, in arXiv:2608.12191 (v3), §`subsec:det-numerics`: the continued slice periods
`Z₂(γ±) = e^{±iπ/4} (B(1/4,1/2)/16) a^{−5/4}` (v3: l. 4808–4812), the coefficient
`Re Z₄(γ₋) = (1617/5120) B(3/4,1/2)/√2` (v3: l. 5272–5277), the constants of
`Z₂k}(γ₋)(a) = K₂k} a^{5/4−5k/2}` in "Higher orders" (v3: l. 5280–5285), and
`Z₀(γ₋) = −β e^{iπ/4} a^{5/4}` with `β = B(3/4, 3/2)` (v3: eq:det-singlecycle, l. 5339).

## The cycle `γ₋`

On the positive slice `b = 0`, `a > 0`, the turning points of `y² = x³ + ax` are `0, ±i√a`.
Route `β` of App. `app:det` (v3: l. 6774–6782) continues the periods by `x = ±i√a u`; `γ₋` is
the cycle over the segment `[−i√a, 0]` (`x = −i√a u`, `u ∈ [0, 1]`), its orientation and sheet
being fixed by the printed phases. Here it is constructed explicitly: with `s = √a`, the map
`z = i w` sends `Q₀(w) = w³ − s² w` (roots `−s, 0, s`) to `x³ + ax = κ² Q₀(w)`, `κ = e^{3iπ/4}`,
so the explicit cycle `γ_A` of `PeriodLink` around `[−s, 0]` (`RealPeriods.cycleA`, with its
branch) rotates to a closed path `gammaMinus` around `[−is, 0]` with the branch
`branchMinus = κ · y₀(z/i)` of `√(x³ + ax)`. On this pair,
`Z₀ = −B(3/4,3/2) e^{iπ/4} a^{5/4}` (`gammaMinus_Z0`), which is the defining phase of `γ₋` in
eq. `eq:det-singlecycle`; the opposite sheet (`−κ`) would give `−γ₋`.

## Main definitions

* `rotBranch`, `rotPath`: a branch of `√Q₀` and a closed path, rotated by `z = λ w`, when
  `Q(λ w) = κ² Q₀(w)`;
* `gammaMinus`, `branchMinus`: the cycle `γ₋` on `b = 0`, `a > 0`, as above.

## Main results

* `pathIntegral_rotPath`, `perA_rot`, `perB_rot`: `∮_{λγ} f(z) dz = λ ∮_γ f(λw) dw`, and the
  periods `A`, `B` scale by `λ/κ`, `λ²/κ`;
* `gammaMinus_periods`: `A(γ₋) = e^{−iπ/4} B(1/4,1/2) a^{−1/4}` and
  `B(γ₋) = −e^{iπ/4} B(3/4,1/2) a^{1/4}`;
* `gammaMinus_Z0`: `Z₀(γ₋) = ∮_{γ₋} y dz = −e^{iπ/4} B(3/4,3/2) a^{5/4}`;
* `K2_eq`, `K4_eq`, `K6_eq`, …, `K16_eq`: `∮_{γ₋} s₂k} dz = K₂k} a^{5/4−5k/2}` with
  `K₂k} = r_k e^{−iπ/4} B(1/4,1/2)` (odd `k`) and `K₂k} = −r_k e^{iπ/4} B(3/4,1/2)` (even `k`),
  `r_k` the rationals of `QuantumPeriodsHigher` (`r₁ = 1/16`, `r₂ = −1617/5120`). Numerically
  (30-digit evaluation of the Beta values, not machine-checked):
  | `k` | `K₂k}` |
  |---|---|
  | 1 | `0.2317593346626… (1 − i)` |
  | 2 | `0.5351342023874… (1 + i)` |
  | 3 | `−7.0347267521712… (1 − i)` |
  | 4 | `−228.02664705186… (1 + i)` |
  | 5 | `13786.684524553… (1 − i)` |
  | 6 | `1341955.4324312… (1 + i)` |
  | 7 | `−191894430.40873… (1 − i)` |
  | 8 | `−37879461554.335… (1 + i)` |
  in agreement with the printed `K₆ = −7.03472675 (1 − i)`, `K₈ = −228.026647 (1 + i)` and
  `Re K₄ = 0.535134`.

## Implementation notes

The rotation is the only new geometric input: the evaluation reuses
`LemniscaticPeriods.lemniscatic_periods` (the periods of `γ_A` at `e = (−s, 0, s)`, as Beta
values) and, for `Z₀`, `PeriodLink.cycleA_collapse` and `BetaMellin.integral_cpow_mul_one_sub_rpow`.
That `γ₋` and `γ₊` form a basis of `H₁` is classical and not formalized (as in `Periods`).

## References

* arXiv:2608.12191 (v3), §`subsec:det-qp`, §`subsec:det-numerics`, App. `app:det`
-/

@[expose] public section

namespace K3Atoms.SliceBetaPeriods

open Polynomial Complex Set MeasureTheory K3Atoms.Periods K3Atoms.QuantumPeriods
  K3Atoms.RealPeriods K3Atoms.PeriodLink K3Atoms.LemniscaticPeriods K3Atoms.QuantumPeriodsHigher

/-! ### Rotating a branch and a closed path -/

section Rotate

variable {Q₀ Q : ℂ[X]} {U₀ : Set ℂ}

/-- The image `λ U₀ = {z | λ⁻¹ z ∈ U₀}` of an open set under `w ↦ λ w`. -/
noncomputable def rotSet (l : ℂ) (U₀ : Set ℂ) : Set ℂ := (fun z ↦ l⁻¹ * z) ⁻¹' U₀

/-- The rotated branch `y(z) = κ y₀(z/λ)` of `√Q` on `λ U₀`, for a branch `y₀` of `√Q₀` on
`U₀`, when `Q(λ w) = κ² Q₀(w)`.

v3: beyond (cf. l. 6774–6782) -/
noncomputable def rotBranch (B₀ : Branch Q₀ U₀) (l κ : ℂ) (hl : l ≠ 0) (hκ : κ ≠ 0)
    (hQ : ∀ w, Q.eval (l * w) = κ ^ 2 * Q₀.eval w) : Branch Q (rotSet l U₀) where
  y z := κ * B₀.y (l⁻¹ * z)
  y' z := κ * (B₀.y' (l⁻¹ * z) * l⁻¹)
  isOpen := B₀.isOpen.preimage (continuous_const.mul continuous_id)
  hasDerivAt z hz := by
    have h1 : HasDerivAt (fun z ↦ l⁻¹ * z) l⁻¹ z := by
      simpa using (hasDerivAt_id z).const_mul l⁻¹
    exact ((B₀.hasDerivAt _ hz).comp z h1).const_mul κ
  sq z hz := by
    have := hQ (l⁻¹ * z)
    rw [mul_inv_cancel_left₀ hl] at this
    rw [mul_pow, B₀.sq _ hz, this]
  ne_zero z hz := mul_ne_zero hκ (B₀.ne_zero _ hz)

/-- The rotated closed path `t ↦ λ γ(t)` in `λ U₀`.

v3: beyond (cf. l. 6774–6782) -/
noncomputable def rotPath (c : ClosedPath U₀) (l : ℂ) (hl : l ≠ 0) :
    ClosedPath (rotSet l U₀) where
  γ t := l * c.γ t
  γ' t := l * c.γ' t
  t₀ := c.t₀
  t₁ := c.t₁
  le := c.le
  mem t ht := by
    show l⁻¹ * (l * c.γ t) ∈ U₀
    rw [inv_mul_cancel_left₀ hl]
    exact c.mem t ht
  hasDerivAt t ht := (c.hasDerivAt t ht).const_mul l
  cont' := continuousOn_const.mul c.cont'
  closed := by
    show l * c.γ c.t₀ = l * c.γ c.t₁
    rw [c.closed]

/-- `∮_{λγ} f(z) dz = λ ∮_γ f(λ w) dw`.

v3: beyond (cf. l. 6774–6782) -/
theorem pathIntegral_rotPath (c : ClosedPath U₀) {l : ℂ} (hl : l ≠ 0) (f : ℂ → ℂ) :
    pathIntegral (rotPath c l hl) f = l * pathIntegral c (fun w ↦ f (l * w)) := by
  simp only [pathIntegral, rotPath]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

variable (B₀ : Branch Q₀ U₀) (c : ClosedPath U₀) {l κ : ℂ} (hl : l ≠ 0) (hκ : κ ≠ 0)
  (hQ : ∀ w, Q.eval (l * w) = κ ^ 2 * Q₀.eval w)
include hQ

/-- `y(λ w) = κ y₀(w)`. -/
theorem rotBranch_y_mul (w : ℂ) : (rotBranch B₀ l κ hl hκ hQ).y (l * w) = κ * B₀.y w := by
  simp only [rotBranch, inv_mul_cancel_left₀ hl]

/-- Under rotation, `A(λγ) = (λ/κ) A(γ)`.

v3: beyond (cf. l. 6774–6782) -/
theorem perA_rot :
    pathIntegral (rotPath c l hl) (fun z ↦ 1 / (rotBranch B₀ l κ hl hκ hQ).y z)
      = l / κ * pathIntegral c (fun w ↦ 1 / B₀.y w) := by
  rw [pathIntegral_rotPath]
  simp_rw [rotBranch_y_mul B₀ hl hκ hQ, one_div, mul_inv]
  rw [pathIntegral_const_mul]
  ring

/-- Under rotation, `B(λγ) = (λ²/κ) B(γ)`.

v3: beyond (cf. l. 6774–6782) -/
theorem perB_rot :
    pathIntegral (rotPath c l hl) (fun z ↦ z / (rotBranch B₀ l κ hl hκ hQ).y z)
      = l ^ 2 / κ * pathIntegral c (fun w ↦ w / B₀.y w) := by
  rw [pathIntegral_rotPath]
  simp_rw [rotBranch_y_mul B₀ hl hκ hQ, div_eq_mul_inv, mul_inv]
  have : (fun w ↦ l * w * (κ⁻¹ * (B₀.y w)⁻¹)) = fun w ↦ (l * κ⁻¹) * (w * (B₀.y w)⁻¹) := by
    ext w; ring
  rw [this, pathIntegral_const_mul]
  ring

/-- Under rotation, `Z₀(λγ) = ∮_{λγ} y dz = λκ ∮_γ y₀ dw`.

v3: beyond (cf. l. 6774–6782) -/
theorem perZ0_rot :
    pathIntegral (rotPath c l hl) (fun z ↦ (rotBranch B₀ l κ hl hκ hQ).y z)
      = l * κ * pathIntegral c (fun w ↦ B₀.y w) := by
  rw [pathIntegral_rotPath]
  simp_rw [rotBranch_y_mul B₀ hl hκ hQ]
  rw [pathIntegral_const_mul]
  ring

end Rotate

/-! ### The eighth root of unity -/

/-- `ζ = e^{iπ/4}`. -/
noncomputable def ζ : ℂ := cexp (Real.pi / 4 * I)

theorem ζ_eq : cexp (Real.pi / 4 * I) = ζ := rfl

theorem ζ_ne_zero : ζ ≠ 0 := Complex.exp_ne_zero _

theorem ζ_sq : ζ ^ 2 = I := by
  rw [ζ, ← Complex.exp_natCast_mul,
    show ((2 : ℕ) : ℂ) * (Real.pi / 4 * I) = (Real.pi / 2 : ℝ) * I by push_cast; ring,
    Complex.exp_mul_I]
  rw [← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- `κ = iζ = e^{3iπ/4}`, with `κ² = −i`. -/
noncomputable def κm : ℂ := I * ζ

theorem κm_eq : κm = I * ζ := rfl

theorem κm_ne_zero : κm ≠ 0 := κm_eq ▸ mul_ne_zero I_ne_zero ζ_ne_zero

theorem κm_sq : κm ^ 2 = -I := by
  rw [κm_eq, mul_pow, ζ_sq, I_sq]; ring

/-! ### The cycle `γ₋` on the positive slice -/

/-- `Q₀ = w³ − s² w`, with roots `−s, 0, s`. -/
noncomputable def lemQ (s : ℝ) : ℂ[X] := cubic (-((s : ℂ) ^ 2)) 0

theorem lemQ_eval (s : ℝ) (z : ℂ) :
    (lemQ s).eval z = (z - ((-s : ℝ) : ℂ)) * (z - ((0 : ℝ) : ℂ)) * (z - (s : ℂ)) := by
  simp only [lemQ, cubic, eval_add, eval_pow, eval_mul, eval_X, eval_C]
  push_cast; ring

variable {a : ℝ}

theorem neg_sqrt_neg (ha : 0 < a) : -√a < 0 := neg_neg_of_pos (Real.sqrt_pos.mpr ha)

/-- The explicit cycle `γ_A` around `[−√a, 0]` for `Q₀ = w³ − a w` (`RealPeriods.cycleA`). -/
noncomputable def cycMinus (ha : 0 < a) : CycleData (lemQ √a) :=
  cycleA (neg_sqrt_neg ha) (Real.sqrt_pos.mpr ha) (lemQ_eval √a)

/-- `x³ + ax = κ² Q₀(x/i)` with `κ² = −i`, `Q₀ = w³ − a w`. -/
theorem cubic_rot (ha : 0 < a) (w : ℂ) :
    (cubic (a : ℂ) 0).eval (I * w) = κm ^ 2 * (lemQ √a).eval w := by
  have hs : ((√a : ℝ) : ℂ) ^ 2 = (a : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt ha.le]
  rw [κm_sq]
  simp only [lemQ, cubic, eval_add, eval_pow, eval_mul, eval_X, eval_C, hs]
  linear_combination (I * w ^ 3) * I_sq

/-- The open set `i · annulus` carrying `γ₋`. -/
noncomputable abbrev UMinus (ha : 0 < a) : Set ℂ := rotSet I (cycMinus ha).annulus

/-- **The branch on `γ₋`**: `y(z) = e^{3iπ/4} y₀(z/i)`, a branch of `√(x³ + ax)` on
`UMinus`.

v3: l. 6774–6782 -/
noncomputable def branchMinus (ha : 0 < a) : Branch (cubic (a : ℂ) 0) (UMinus ha) :=
  rotBranch (cycMinus ha).branch I κm I_ne_zero κm_ne_zero (cubic_rot ha)

/-- **The cycle `γ₋`** on `b = 0`, `a > 0`: the circle of `γ_A` rotated by `z = i w`, a closed
path around the segment `[−i√a, 0]`.

v3: l. 6774–6782 -/
noncomputable def gammaMinus (ha : 0 < a) : ClosedPath (UMinus ha) :=
  rotPath (cycMinus ha).circle I I_ne_zero

/-- `√(√a) = a^{1/4}`. -/
theorem ofReal_sqrt_sqrt (ha : 0 < a) : ((√(√a) : ℝ) : ℂ) = ((a ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
  congr 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]
  norm_num

/-- **The slice periods on `γ₋` as Beta values**: for `a > 0`,
`A(γ₋) = ∮_{γ₋} dz/y = e^{−iπ/4} B(1/4,1/2) a^{−1/4}` and
`B(γ₋) = ∮_{γ₋} z dz/y = −e^{iπ/4} B(3/4,1/2) a^{1/4}`.

v3: l. 4808–4812; l. 5272–5277 -/
theorem gammaMinus_periods (ha : 0 < a) :
    pathIntegral (gammaMinus ha) (fun z ↦ 1 / (branchMinus ha).y z)
        = cexp (-(Real.pi / 4 * I)) * betaIntegral (1 / 4) (1 / 2)
          * ((a ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) ∧
    pathIntegral (gammaMinus ha) (fun z ↦ z / (branchMinus ha).y z)
        = -(cexp (Real.pi / 4 * I) * betaIntegral (3 / 4) (1 / 2))
          * ((a ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
  have hs := Real.sqrt_pos.mpr ha
  obtain ⟨p1, p2, -, -⟩ := lemniscatic_periods hs (lemQ_eval √a)
  have hq : ((a ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha _).ne'
  have hneg : ((a ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) = 1 / ((a ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [Real.rpow_neg ha.le]; push_cast; ring
  rw [← ofReal_sqrt_sqrt ha] at hq hneg ⊢
  have hz := ζ_ne_zero
  have hz2 := ζ_sq
  refine ⟨?_, ?_⟩
  · refine (perA_rot (cycMinus ha).branch (cycMinus ha).circle I_ne_zero κm_ne_zero
      (cubic_rot ha)).trans ?_
    change I / κm * perA (cycMinus ha).branch (cycMinus ha).circle = _
    rw [cycMinus, p1, Complex.exp_neg, ζ_eq, hneg, κm_eq]
    field_simp
  · refine (perB_rot (cycMinus ha).branch (cycMinus ha).circle I_ne_zero κm_ne_zero
      (cubic_rot ha)).trans ?_
    change I ^ 2 / κm * perB (cycMinus ha).branch (cycMinus ha).circle = _
    rw [cycMinus, p2, ζ_eq, κm_eq]
    field_simp
    linear_combination betaIntegral (3 / 4) (1 / 2) * hz2

/-! ### `Z₀(γ₋)`: the defining phase of `γ₋` -/

/-- `∫₀¹ √(t(1 − t²)) dt = B(3/4, 3/2)/2`, so `β = B(3/4, 3/2) = 2∫₀¹ √(u(1 − u²)) du`.

v3: l. 6774–6782 -/
theorem integral_beta_sqrt :
    ((∫ t in (0 : ℝ)..1, √(t * (1 - t ^ 2)) : ℝ) : ℂ) = betaIntegral (3 / 4) (3 / 2) / 2 := by
  have h := (BetaMellin.integral_cpow_mul_one_sub_rpow (p := 2) two_pos
    (a := ((1 / 2 + 1 : ℝ) : ℂ)) (b := ((1 / 2 + 1 : ℝ) : ℂ)) (by norm_num) (by norm_num)).2
  rw [show (((1 / 2 + 1 : ℝ) : ℂ) / ((2 : ℝ) : ℂ)) = 3 / 4 by push_cast; norm_num,
    show (((1 / 2 + 1 : ℝ) : ℂ)) = 3 / 2 by push_cast; norm_num, Complex.ofReal_ofNat] at h
  rw [← h, ← intervalIntegral.integral_ofReal]
  refine integral_congr_Ioo_C zero_le_one (fun t ht ↦ ?_)
  have ht0 := ht.1
  have hy : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
  rw [Real.rpow_two, show (1 : ℂ) - ((t ^ 2 : ℝ) : ℂ) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (3 / 2 : ℂ) - 1 = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
    ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_cpow hy.le, ← Complex.ofReal_mul,
    Real.sqrt_mul ht0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- Periods over a closed path depend only on the integrand on `U`. -/
theorem pathIntegral_congr {U : Set ℂ} (c : ClosedPath U) {f g : ℂ → ℂ} (h : EqOn f g U) :
    pathIntegral c f = pathIntegral c g := by
  unfold pathIntegral
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le c.le] at ht
  simp only [h (c.mem t ht)]

/-- `Z₀(γ_A) = ∮_{γ_A} y₀ dw = 2 a √(√a) ∫₀¹ √(t(1 − t²)) dt` for `Q₀ = w³ − a w`. -/
theorem cycMinus_Z0 (ha : 0 < a) :
    pathIntegral (cycMinus ha).circle (fun w ↦ (cycMinus ha).branch.y w)
      = 2 * (a : ℂ) * ((√(√a) : ℝ) : ℂ) * ((∫ t in (0 : ℝ)..1, √(t * (1 - t ^ 2)) : ℝ) : ℂ) := by
  have hs := Real.sqrt_pos.mpr ha
  have hyQ : EqOn (fun w ↦ (cycMinus ha).branch.y w)
      (fun w ↦ (lemQ √a).eval w / (cycMinus ha).branch.y w) (cycMinus ha).annulus := by
    intro w hw
    have h0 := (cycMinus ha).branch.ne_zero w hw
    simp only
    rw [← (cycMinus ha).branch.sq w hw]; field_simp
  rw [pathIntegral_congr _ hyQ]
  have hm : ∀ x : ℝ, (lemQ √a).eval (x : ℂ) = ((Qr (-√a) 0 √a x : ℝ) : ℂ) := by
    intro x; rw [lemQ_eval]; unfold Qr; push_cast; ring
  obtain ⟨-, hc⟩ := cycleA_collapse (neg_sqrt_neg ha) hs (lemQ_eval √a)
    (fun z ↦ (lemQ √a).eval z) (Polynomial.differentiable _) _ hm
  rw [cycMinus, hc]
  have hr : ∫ x in (-√a)..0, Qr (-√a) 0 √a x / √(Qr (-√a) 0 √a x)
      = a * √(√a) * ∫ t in (0 : ℝ)..1, √(t * (1 - t ^ 2)) := by
    simp_rw [Real.div_sqrt]
    rw [integral_neg_s_zero hs, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine LegendrePeriods.integral_congr_Ioo zero_le_one (fun t ht ↦ ?_)
    have hX : 0 ≤ t * (1 - t ^ 2) := (mul_pos ht.1 (by nlinarith [ht.1, ht.2])).le
    rw [(Qr_scale hs t).2, sqrt_scale hs hX]
    have : √a * √a = a := Real.mul_self_sqrt ha.le
    linear_combination (√(√a) * √(t * (1 - t ^ 2))) * this
  rw [hr]; push_cast; ring

/-- **`Z₀(γ₋)`**: for `a > 0`, `∮_{γ₋} y dz = −e^{iπ/4} B(3/4, 3/2) a^{5/4} = −β e^{iπ/4} a^{5/4}`,
the phase by which eq. `eq:det-singlecycle` identifies `γ₋`; the opposite sheet would give
`−γ₋`.

v3: eq:det-singlecycle, l. 5339; l. 6774–6782 -/
theorem gammaMinus_Z0 (ha : 0 < a) :
    pathIntegral (gammaMinus ha) (fun z ↦ (branchMinus ha).y z)
      = -(cexp (Real.pi / 4 * I) * betaIntegral (3 / 4) (3 / 2)) * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) := by
  refine (perZ0_rot (cycMinus ha).branch (cycMinus ha).circle I_ne_zero κm_ne_zero
    (cubic_rot ha)).trans ?_
  rw [cycMinus_Z0 ha, integral_beta_sqrt, ζ_eq, κm_eq,
    show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add ha, Real.rpow_one, ofReal_mul,
    ← ofReal_sqrt_sqrt ha]
  linear_combination ((a : ℂ) * ζ * ((√(√a) : ℝ) : ℂ) * betaIntegral (3 / 4) (3 / 2)) * I_sq

/-! ### The exact constants `K₂, …, K₁₆` -/

/-- `a^x / a^n = a^{x−n}` for `a > 0`, cast to `ℂ`. -/
theorem rpow_div_pow (ha : 0 < a) (x : ℝ) (n : ℕ) :
    ((a ^ x : ℝ) : ℂ) / (a : ℂ) ^ n = ((a ^ (x - n) : ℝ) : ℂ) := by
  rw [Real.rpow_sub ha, Real.rpow_natCast]; push_cast; ring

/-- `(a : ℂ) ≠ 0` for `a > 0`. -/
theorem ofReal_ne_zero_of_pos (ha : 0 < a) : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'

/-- **`K₂`**: for `a > 0`, `Z₂(γ₋)(a) = ∮_{γ₋} s₂ dz = K₂ a^{−5/4}`
(`a^{5/4−5k/2}`, `k = 1`) with `K₂ = r₁ e^{−iπ/4} B(1/4,1/2)`, `r₁ = 1/16`;
numerically `K₂ = 0.2317593346626… (1 − i)`.

v3: l. 4808–4812; l. 5280–5285 -/
theorem K2_eq (ha : 0 < a) :
    pathIntegral (gammaMinus ha) (fun z ↦ (N2 (a : ℂ) 0).eval z / (branchMinus ha).y z ^ 5)
      = (1/16) * (cexp (-(Real.pi / 4 * I)) * betaIntegral (1 / 4) (1 / 2))
        * ((a ^ (5 / 4 - 5 * 1 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [Z2_slice_period (branchMinus ha) (ofReal_ne_zero_of_pos ha) rfl, (gammaMinus_periods ha).1,
    show (5 / 4 - 5 * 1 / 2 : ℝ) = -(1 / 4) - (1 : ℕ) by norm_num, ← rpow_div_pow ha]
  ring

/-- **`K₄`**: for `a > 0`, `Z₄(γ₋)(a) = ∮_{γ₋} s₄ dz = K₄ a^{−15/4}`
(`a^{5/4−5k/2}`, `k = 2`) with `K₄ = −r₂ e^{iπ/4} B(3/4,1/2)`, `r₂ = −1617/5120`;
numerically `K₄ = 0.5351342023874… (1 + i)`.

v3: l. 5272–5277; l. 5280–5285 -/
theorem K4_eq (ha : 0 < a) :
    pathIntegral (gammaMinus ha) (fun z ↦ (N4 (a : ℂ) 0).eval z / (branchMinus ha).y z ^ 11)
      = (1617/5120) * (cexp (Real.pi / 4 * I) * betaIntegral (3 / 4) (1 / 2))
        * ((a ^ (5 / 4 - 5 * 2 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [Z4_slice_period (branchMinus ha) (ofReal_ne_zero_of_pos ha) rfl, (gammaMinus_periods ha).2,
    show (5 / 4 - 5 * 2 / 2 : ℝ) = 1 / 4 - (4 : ℕ) by norm_num, ← rpow_div_pow ha]
  ring

/-- **`K₆`**: for `a > 0`, `Z₆(γ₋)(a) = ∮_{γ₋} s₆ dz = K₆ a^{−25/4}`
(`a^{5/4−5k/2}`, `k = 3`) with `K₆ = r₃ e^{−iπ/4} B(1/4,1/2)`, `r₃ = −435149/229376`;
numerically `K₆ = −7.0347267521712… (1 − i)`.

v3: l. 5280–5285 -/
theorem K6_eq (ha : 0 < a) :
    pathIntegral (gammaMinus ha) (fun z ↦ (NS6 (a : ℂ)).eval z / (branchMinus ha).y z ^ 17)
      = -(435149/229376) * (cexp (-(Real.pi / 4 * I)) * betaIntegral (1 / 4) (1 / 2))
        * ((a ^ (5 / 4 - 5 * 3 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [Z6_slice_period (branchMinus ha) (ofReal_ne_zero_of_pos ha) rfl, (gammaMinus_periods ha).1,
    show (5 / 4 - 5 * 3 / 2 : ℝ) = -(1 / 4) - (6 : ℕ) by norm_num, ← rpow_div_pow ha]
  ring

/-- **`K₈`**: for `a > 0`, `Z₈(γ₋)(a) = ∮_{γ₋} s₈ dz = K₈ a^{−35/4}`
(`a^{5/4−5k/2}`, `k = 4`) with `K₈ = −r₄ e^{iπ/4} B(3/4,1/2)`, `r₄ = 2822232963/20971520`;
numerically `K₈ = −228.02664705186… (1 + i)`.

v3: l. 5280–5285 -/
theorem K8_eq (ha : 0 < a) :
    pathIntegral (gammaMinus ha) (fun z ↦ (NS8 (a : ℂ)).eval z / (branchMinus ha).y z ^ 23)
      = -(2822232963/20971520) * (cexp (Real.pi / 4 * I) * betaIntegral (3 / 4) (1 / 2))
        * ((a ^ (5 / 4 - 5 * 4 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [Z8_slice_period (branchMinus ha) (ofReal_ne_zero_of_pos ha) rfl, (gammaMinus_periods ha).2,
    show (5 / 4 - 5 * 4 / 2 : ℝ) = 1 / 4 - (9 : ℕ) by norm_num, ← rpow_div_pow ha]
  ring

/-- **`K₁₀`**: for `a > 0`, `Z₁₀(γ₋)(a) = ∮_{γ₋} s₁₀ dz = K₁₀ a^{−45/4}`
(`a^{5/4−5k/2}`, `k = 5`) with `K₁₀ = r₅ e^{−iπ/4} B(1/4,1/2)`, `r₅ = 5489151127005/1476395008`;
numerically `K₁₀ = 13786.684524553… (1 − i)`.

v3: beyond (cf. l. 5280–5285) -/
theorem K10_eq (ha : 0 < a) :
    pathIntegral (gammaMinus ha) (fun z ↦ (NS10 (a : ℂ)).eval z / (branchMinus ha).y z ^ 29)
      = (5489151127005/1476395008) * (cexp (-(Real.pi / 4 * I)) * betaIntegral (1 / 4) (1 / 2))
        * ((a ^ (5 / 4 - 5 * 5 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [Z10_slice_period (branchMinus ha) (ofReal_ne_zero_of_pos ha) rfl, (gammaMinus_periods ha).1,
    show (5 / 4 - 5 * 5 / 2 : ℝ) = -(1 / 4) - (11 : ℕ) by norm_num, ← rpow_div_pow ha]
  ring

/-- **`K₁₂`**: for `a > 0`, `Z₁₂(γ₋)(a) = ∮_{γ₋} s₁₂ dz = K₁₂ a^{−55/4}`
(`a^{5/4−5k/2}`, `k = 6`) with `K₁₂ = −r₆ e^{iπ/4} B(3/4,1/2)`, `r₆ = −6803075635196649/8589934592`;
numerically `K₁₂ = 1341955.4324312… (1 + i)`.

v3: beyond (cf. l. 5280–5285) -/
theorem K12_eq (ha : 0 < a) :
    pathIntegral (gammaMinus ha) (fun z ↦ (NS12 (a : ℂ)).eval z / (branchMinus ha).y z ^ 35)
      = (6803075635196649/8589934592) * (cexp (Real.pi / 4 * I) * betaIntegral (3 / 4) (1 / 2))
        * ((a ^ (5 / 4 - 5 * 6 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [Z12_slice_period (branchMinus ha) (ofReal_ne_zero_of_pos ha) rfl, (gammaMinus_periods ha).2,
    show (5 / 4 - 5 * 6 / 2 : ℝ) = 1 / 4 - (14 : ℕ) by norm_num, ← rpow_div_pow ha]
  ring

/-- **`K₁₄`**: for `a > 0`, `Z₁₄(γ₋)(a) = ∮_{γ₋} s₁₄ dz = K₁₄ a^{−65/4}`
(`a^{5/4−5k/2}`, `k = 7`) with
`K₁₄ = r₇ e^{−iπ/4} B(1/4,1/2)`, `r₇ = −14224761286783365675/274877906944`;
numerically `K₁₄ = −191894430.40873… (1 − i)`.

v3: beyond (cf. l. 5280–5285) -/
theorem K14_eq (ha : 0 < a) :
    pathIntegral (gammaMinus ha) (fun z ↦ (NS14 (a : ℂ)).eval z / (branchMinus ha).y z ^ 41)
      = -(14224761286783365675/274877906944) *
        (cexp (-(Real.pi / 4 * I)) * betaIntegral (1 / 4) (1 / 2))
        * ((a ^ (5 / 4 - 5 * 7 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [Z14_slice_period (branchMinus ha) (ofReal_ne_zero_of_pos ha) rfl, (gammaMinus_periods ha).1,
    show (5 / 4 - 5 * 7 / 2 : ℝ) = -(1 / 4) - (16 : ℕ) by norm_num, ← rpow_div_pow ha]
  ring

/-- **`K₁₆`**: for `a > 0`, `Z₁₆(γ₋)(a) = ∮_{γ₋} s₁₆ dz = K₁₆ a^{−75/4}`
(`a^{5/4−5k/2}`, `k = 8`) with
`K₁₆ = −r₈ e^{iπ/4} B(3/4,1/2)`,
`r₈ = 511262934291594761018976387/22869841857740800`;
numerically `K₁₆ = −37879461554.335… (1 + i)`.

v3: beyond (cf. l. 5280–5285) -/
theorem K16_eq (ha : 0 < a) :
    pathIntegral (gammaMinus ha) (fun z ↦ (NS16 (a : ℂ)).eval z / (branchMinus ha).y z ^ 47)
      = -(511262934291594761018976387/22869841857740800) *
        (cexp (Real.pi / 4 * I) * betaIntegral (3 / 4) (1 / 2))
        * ((a ^ (5 / 4 - 5 * 8 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [Z16_slice_period (branchMinus ha) (ofReal_ne_zero_of_pos ha) rfl, (gammaMinus_periods ha).2,
    show (5 / 4 - 5 * 8 / 2 : ℝ) = 1 / 4 - (19 : ℕ) by norm_num, ← rpow_div_pow ha]
  ring

end K3Atoms.SliceBetaPeriods
