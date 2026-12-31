module

public import Mathlib
public import K3Atoms.StripLemma
public import K3Atoms.Mathlib.BetaMellin

/-!
# Lemma `lem:det-strip`: the contour computations

Supports, in arXiv:2608.12191 (v3), the proof of Lemma `lem:det-strip`
(v3: lem:det-strip, l. 5717): the complex line integrals of `√Q₀`, `Q₀ = x³ + ax` (`b = 0`,
`a > 0`), that produce the two expressions whose non-vanishing is `StripLemma.im_period_ne_zero`
and `StripLemma.strip_im_ne_zero`. Turning points `0`, `±i√a`.

## Main definitions

* `sqrtQ`: the branch of `√Q₀`; `segInt`: its integral along a segment;
* `Walk`, `Walk.integral`: edge walks between the turning points and their integrals;
* `upperPath`, `lowerPath`: the paths from `±i√a` to the negative axis.

## Main results

**The branch.** `sqrtQ a x = √x · √(x² + a)` (principal roots), `sqrtQ² = Q₀` (`sqrtQ_sq`). It is
holomorphic in the open second quadrant (`differentiableOn_sqrtQ_quadrant`) and continuous on the
closed quadrant below `i√a` (`continuousOn_sqrtQ_closedQuadrant`), which contains the imaginary
segment `(0, i√a)` and the negative axis: on these, `sqrtQ` is the branch continued through the
upper half-plane, equal to `i√|Q₀|` on the negative axis (`sqrtQ_of_nonpos`).

**The constant.** `β = 2∫₀¹ √(t(1 − t²)) dt = B(3/4, 3/2)` (`beta_eq`, `beta_pos`), the period
constant of `eq:beta-period` and App. `app:det`.

**(i) Relative periods between `0` and `±i√a`** (v3: l. 5736–5740). Along the edge
`[0, ±i√a]`, `A_± = ∫_0^{±i√a} √Q₀ dx = e^{±3iπ/4} β a^{5/4}/2` (`segInt_edge`, `Ap_eq_exp`,
`Am_eq_exp`); the periods are `Z(γ_±) = 2A_± = e^{±3iπ/4} β a^{5/4}` (`Zp_eq_exp`, `Zm_eq_exp`), the
integrals over the closed walks round an edge that return on the other sheet (`Zp_eq_walk`).
*Paths modelled*: edge walks (`Walk`), i.e. finite sequences of the edges `[0, i√a]`,
`[0, −i√a]`, each traversed in either direction on either sheet. On an open edge every continuous
branch of `√Q₀` is `±sqrtQ` (`edge_branch`), so these are all lifts of edge paths to the Riemann
surface of `y² = Q₀`. Every walk from `0` to `±i√a` has integral `A_± + m Z(γ₊) + n Z(γ₋)`
(`walk_o_p`, `walk_o_m`), with imaginary part `(β a^{5/4}/√2)(±½ + k)` (`im_walk_o_p`,
`im_walk_o_m`), never zero (`im_walk_o_p_ne_zero`, `im_walk_o_m_ne_zero`, and `im_walk_ne_zero`
in either direction). Between `i√a` and `−i√a` a walk can have a real integral
(`real_period_p_m`), which is why the proof needs (ii).

**(ii) From `±i√a` to the negative axis** (v3: l. 5743–5748). For `x₀ < 0`, along the path
`i√a → 0 → x₀` (down the imaginary axis, then along the negative axis) with the branch continued
through the upper half-plane (`upperPath`) and either sheet `s = ±1`,
`Im (s ∫_{i√a}^{x₀} √Q₀ dx) = −s (β a^{5/4}/(2√2) + ∫_{x₀}^0 √|Q₀| dx)` (`im_upperPath`), never
zero (`im_upperPath_ne_zero`); by conjugation, the same from `−i√a` through the lower half-plane
(`lowerPath_eq_conj`, `im_lowerPath_ne_zero`).

## Implementation notes

**Not formalized (stays in the paper).** (a) That every path on the Riemann surface between points
over the turning points is homotopic to a lift of an edge walk, and that the integral is a
homotopy invariant (Cauchy's theorem on the surface): this is what turns (i) into a statement
about *all* paths. (b) That a phase-0 trajectory from `i√a` to the negative axis gives the same
integral as `upperPath` (Cauchy in the upper half-plane, the trajectory not winding around `i√a`
on the double cover). (c) The trajectory topology: where the Stokes curves end, the existence of
the strip domain `Σ`, and the hypotheses of the cited existence theorem.

The printed constants, signs and branch of v3 agree with these computations.

## References

* arXiv:2608.12191 (v3), Lemma `lem:det-strip`, eq. `eq:beta-period`, App. `app:det`.
-/

@[expose] public section

namespace K3Atoms.StripContour

open Complex Set MeasureTheory intervalIntegral
open scoped Real

/-! ### The constant `β = B(3/4, 3/2)` -/

/-- `β = 2∫₀¹ √(t(1 − t²)) dt`, the period constant `B(3/4, 3/2)` (`beta_eq`).

v3: l. 6734–6737 -/
noncomputable def β : ℝ := 2 * ∫ t in (0 : ℝ)..1, √(t * (1 - t ^ 2))

theorem integral_congr_Ioo {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (h : EqOn f g (Ioo a b)) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- **`β = B(3/4, 3/2)`**, the constant of `eq:beta-period` (`2∫₀^s √(x(s² − x²)) dx = s^{5/2} β`
with `x = st`).

v3: eq:beta-period, l. 4305 -/
theorem beta_eq : (β : ℂ) = betaIntegral (3 / 4) (3 / 2) := by
  have h := (BetaMellin.integral_cpow_mul_one_sub_rpow (p := 2) two_pos
    (a := 3 / 2) (b := 3 / 2) (by norm_num) (by norm_num)).2
  rw [show ((3 / 2 : ℂ) / ((2 : ℝ) : ℂ)) = 3 / 4 by push_cast; norm_num] at h
  rw [show betaIntegral (3 / 4) (3 / 2) = 2 * (betaIntegral (3 / 4) (3 / 2) / ((2 : ℝ) : ℂ)) by
    push_cast; ring, ← h, β]
  push_cast
  rw [← intervalIntegral.integral_ofReal]
  have : ∫ x in (0 : ℝ)..1, (((√(x * (1 - x ^ 2)) : ℝ)) : ℂ)
      = ∫ x in (0 : ℝ)..1, (x : ℂ) ^ ((3 / 2 : ℂ) - 1) * (1 - ((x ^ (2 : ℝ) : ℝ) : ℂ)) ^
        ((3 / 2 : ℂ) - 1) := by
    refine integral_congr_Ioo zero_le_one (fun t ht ↦ ?_)
    have ht0 := ht.1
    have hy : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
    rw [Real.rpow_two, show (1 : ℂ) - ((t ^ 2 : ℝ) : ℂ) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (3 / 2 : ℂ) - 1 = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_cpow hy.le, ← Complex.ofReal_mul,
      Real.sqrt_mul ht0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [this]

/-- The period constant `β` is positive. -/
theorem beta_pos : 0 < β := by
  have hc : Continuous fun t : ℝ ↦ √(t * (1 - t ^ 2)) := by fun_prop
  have := intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable 0 1)
    (fun t ht ↦ Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])) zero_lt_one
  unfold β; linarith

/-! ### The branch and the segment integrals -/

/-- The branch `√Q₀ = √x · √(x² + a)` (principal roots) of `Q₀ = x³ + ax`. -/
noncomputable def sqrtQ (a : ℝ) (x : ℂ) : ℂ := x ^ (2⁻¹ : ℂ) * (x ^ 2 + a) ^ (2⁻¹ : ℂ)

/-- `sqrtQ` is a square root of `Q₀ = x³ + ax`. -/
theorem sqrtQ_sq (a : ℝ) (x : ℂ) : sqrtQ a x ^ 2 = x ^ 3 + a * x := by
  have h2 : ∀ u : ℂ, (u ^ (2⁻¹ : ℂ)) ^ 2 = u := fun u ↦ by
    simp
  rw [sqrtQ, mul_pow, h2, h2]
  ring

/-- `∫_z^w √Q₀ dx` along the straight segment, with the branch `sqrtQ`. -/
noncomputable def segInt (a : ℝ) (z w : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, sqrtQ a (z + t * (w - z)) * (w - z)

theorem segInt_symm (a : ℝ) (z w : ℂ) : segInt a w z = -segInt a z w := by
  unfold segInt
  have : ∀ t : ℝ, sqrtQ a (w + t * (z - w)) * (z - w)
      = -(fun s : ℝ ↦ sqrtQ a (z + s * (w - z)) * (w - z)) (1 - t) := by
    intro t
    simp only [ofReal_sub, ofReal_one]
    rw [show w + t * (z - w) = z + (1 - t) * (w - z) by ring]
    ring
  simp only [this, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left
    (fun s : ℝ ↦ sqrtQ a (z + s * (w - z)) * (w - z)), sub_zero, sub_self]

theorem cpow_half_ofReal {r : ℝ} (hr : 0 ≤ r) : (r : ℂ) ^ (2⁻¹ : ℂ) = ((√r : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow hr]; push_cast; ring_nf

theorem I_cpow_half : I ^ (2⁻¹ : ℂ) = ((√2 / 2 : ℝ) : ℂ) * (1 + I) := by
  rw [cpow_def_of_ne_zero I_ne_zero, log_I,
    show (π : ℂ) / 2 * I * 2⁻¹ = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

theorem negI_cpow_half : (-I) ^ (2⁻¹ : ℂ) = ((√2 / 2 : ℝ) : ℂ) * (1 - I) := by
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I,
    show -((π : ℂ) / 2) * I * 2⁻¹ = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast; ring

theorem sqrt_sqrt_eq {a : ℝ} (ha : 0 ≤ a) : √(√a) = a ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha]; norm_num

theorem rpow_five_quarters {a : ℝ} (ha : 0 < a) : a ^ (5 / 4 : ℝ) = a * a ^ (1 / 4 : ℝ) := by
  rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add ha, Real.rpow_one]

/-- On the segment from `0` to `u√a` (`u² = −1`): `√Q₀ dx = u u^{1/2} a^{5/4} √(t(1 − t²)) dt`. -/
theorem edge_integrand {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : u ^ 2 = -1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    sqrtQ a (0 + t * (u * √a - 0)) * (u * √a - 0)
      = u * u ^ (2⁻¹ : ℂ) * ((a ^ (5 / 4 : ℝ) * √(t * (1 - t ^ 2)) : ℝ) : ℂ) := by
  have hy : 0 ≤ 1 - t ^ 2 := by nlinarith
  have e1 : (0 + t * (u * √a - 0) : ℂ) = ((t * √a : ℝ) : ℂ) * u := by push_cast; ring
  have hs : ((√a : ℝ) : ℂ) ^ 2 = a := by rw [← ofReal_pow, Real.sq_sqrt ha.le]
  have e2 : (((t * √a : ℝ) : ℂ) * u) ^ 2 + a = ((a * (1 - t ^ 2) : ℝ) : ℂ) := by
    push_cast
    linear_combination (t : ℂ) ^ 2 * (u ^ 2) * hs + (t : ℂ) ^ 2 * a * hu
  have key : √(t * √a) * √(a * (1 - t ^ 2)) * √a = a ^ (5 / 4 : ℝ) * √(t * (1 - t ^ 2)) := by
    rw [Real.sqrt_mul ht0, Real.sqrt_mul ha.le, Real.sqrt_mul ht0, sqrt_sqrt_eq ha.le,
      rpow_five_quarters ha]
    linear_combination (√t * a ^ (1 / 4 : ℝ) * √(1 - t ^ 2)) * Real.mul_self_sqrt ha.le
  rw [sqrtQ, e1, e2, ofReal_mul_cpow (by positivity) u, cpow_half_ofReal (by positivity),
    cpow_half_ofReal (by positivity), ← key]
  push_cast
  ring

/-- **The edge integral**: `∫_0^{u√a} √Q₀ dx = u u^{1/2} a^{5/4} β/2` for `u² = −1`. -/
theorem segInt_edge {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : u ^ 2 = -1) :
    segInt a 0 (u * √a) = u * u ^ (2⁻¹ : ℂ) * ((a ^ (5 / 4 : ℝ) * (β / 2) : ℝ) : ℂ) := by
  unfold segInt
  rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦
      u * u ^ (2⁻¹ : ℂ) * ((a ^ (5 / 4 : ℝ) * √(t * (1 - t ^ 2)) : ℝ) : ℂ)) (fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      exact edge_integrand ha hu ht.1 ht.2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, β]
  push_cast; ring

/-- The constant `c = β a^{5/4}/(2√2)`, the imaginary part of the edge integral. -/
noncomputable def c (a : ℝ) : ℝ := β * a ^ (5 / 4 : ℝ) / (2 * √2)

theorem c_pos {a : ℝ} (ha : 0 < a) : 0 < c a := by
  have := beta_pos; unfold c; positivity

theorem sqrt_two_half (x : ℝ) : √2 / 2 * x = x / √2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `A₊ = ∫_0^{i√a} √Q₀ dx`. -/
noncomputable def Ap (a : ℝ) : ℂ := segInt a 0 (I * √a)

/-- `A₋ = ∫_0^{−i√a} √Q₀ dx`. -/
noncomputable def Am (a : ℝ) : ℂ := segInt a 0 (-I * √a)

theorem Ap_eq {a : ℝ} (ha : 0 < a) : Ap a = (c a : ℂ) * (-1 + I) := by
  rw [Ap, segInt_edge ha I_sq, I_cpow_half, c]
  have := sqrt_two_half (β * a ^ (5 / 4 : ℝ) / 2)
  rw [show β * a ^ (5 / 4 : ℝ) / (2 * √2) = √2 / 2 * (β * a ^ (5 / 4 : ℝ) / 2) by
    rw [this]; ring]
  push_cast
  linear_combination (↑√2 / 2 * (↑(a ^ (5 / 4 : ℝ)) * (↑β / 2))) * I_sq

theorem Am_eq {a : ℝ} (ha : 0 < a) : Am a = (c a : ℂ) * (-1 - I) := by
  rw [Am, segInt_edge ha (by rw [neg_sq, I_sq]), negI_cpow_half, c]
  have := sqrt_two_half (β * a ^ (5 / 4 : ℝ) / 2)
  rw [show β * a ^ (5 / 4 : ℝ) / (2 * √2) = √2 / 2 * (β * a ^ (5 / 4 : ℝ) / 2) by
    rw [this]; ring]
  push_cast
  linear_combination (↑√2 / 2 * (↑(a ^ (5 / 4 : ℝ)) * (↑β / 2))) * I_sq

theorem exp_three_pi_div_four :
    exp (((3 * π / 4 : ℝ) : ℂ) * I) = ((√2 / 2 : ℝ) : ℂ) * (-1 + I) := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

theorem exp_neg_three_pi_div_four :
    exp (((-(3 * π / 4) : ℝ) : ℂ) * I) = ((√2 / 2 : ℝ) : ℂ) * (-1 - I) := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast; ring

theorem c_eq (a : ℝ) : c a = √2 / 2 * (β * a ^ (5 / 4 : ℝ) / 2) := by
  rw [sqrt_two_half, c]; ring

/-- **The printed form** `A_± = e^{±3iπ/4} β a^{5/4}/2` of the relative period between `0` and
`±i√a` along the segment.

v3: l. 5736–5738 -/
theorem Ap_eq_exp {a : ℝ} (ha : 0 < a) :
    Ap a = exp (((3 * π / 4 : ℝ) : ℂ) * I) * ((β * a ^ (5 / 4 : ℝ) / 2 : ℝ) : ℂ) := by
  rw [Ap_eq ha, exp_three_pi_div_four, c_eq]; push_cast; ring

/-- See `Ap_eq_exp`.

v3: l. 5736–5738 -/
theorem Am_eq_exp {a : ℝ} (ha : 0 < a) :
    Am a = exp (((-(3 * π / 4) : ℝ) : ℂ) * I) * ((β * a ^ (5 / 4 : ℝ) / 2 : ℝ) : ℂ) := by
  rw [Am_eq ha, exp_neg_three_pi_div_four, c_eq]; push_cast; ring

/-! ### Edge walks between the turning points -/

/-- The turning points `0`, `i√a`, `−i√a` of `Q₀ = x³ + ax`. -/
inductive V
  | o
  | p
  | m
  deriving DecidableEq

/-- The position of a turning point. -/
noncomputable def V.pt (a : ℝ) : V → ℂ
  | .o => 0
  | .p => I * √a
  | .m => -I * √a

/-- The edges `[0, i√a]` and `[0, −i√a]`. -/
def V.Adj : V → V → Prop
  | .o, .p => True
  | .p, .o => True
  | .o, .m => True
  | .m, .o => True
  | _, _ => False

/-- An edge walk: a sequence of edges, each traversed on one of the two sheets (`true`: the
branch `sqrtQ`, `false`: `−sqrtQ`). -/
inductive Walk : V → V → Type
  | nil (v : V) : Walk v v
  | cons {u v w : V} (h : V.Adj u v) (s : Bool) (W : Walk v w) : Walk u w

/-- The sheet sign. -/
def sgn (s : Bool) : ℂ := if s then 1 else -1

/-- `∫ √Q₀ dx` along an edge walk. -/
noncomputable def Walk.integral (a : ℝ) : {u w : V} → Walk u w → ℂ
  | _, _, .nil _ => 0
  | u, _, @Walk.cons _ v _ _ s W => sgn s * segInt a (u.pt a) (v.pt a) + W.integral a

/-- Indicator of `i√a`. -/
def V.dp : V → ℤ
  | .p => 1
  | _ => 0

/-- Indicator of `−i√a`. -/
def V.dm : V → ℤ
  | .m => 1
  | _ => 0

theorem step_decomp (a : ℝ) {u v : V} (h : V.Adj u v) (s : Bool) :
    ∃ e f : ℤ, sgn s * segInt a (u.pt a) (v.pt a) = e * Ap a + f * Am a ∧
      (e + u.dp + v.dp) % 2 = 0 ∧ (f + u.dm + v.dm) % 2 = 0 := by
  match u, v, h with
  | .o, .p, _ =>
    exact ⟨if s then 1 else -1, 0, by cases s <;> simp [sgn, V.pt, Ap], by
      cases s <;> simp [V.dp], by simp [V.dm]⟩
  | .p, .o, _ =>
    exact ⟨if s then -1 else 1, 0, by cases s <;> simp [sgn, V.pt, Ap, segInt_symm a 0], by
      cases s <;> simp [V.dp], by simp [V.dm]⟩
  | .o, .m, _ =>
    exact ⟨0, if s then 1 else -1, by cases s <;> simp [sgn, V.pt, Am], by simp [V.dp], by
      cases s <;> simp [V.dm]⟩
  | .m, .o, _ =>
    exact ⟨0, if s then -1 else 1, by cases s <;> simp [sgn, V.pt, Am, segInt_symm a 0], by
      simp [V.dp], by cases s <;> simp [V.dm]⟩

/-- Every edge-walk integral is `P A₊ + Q A₋` with `P ≡ [u = i√a] + [w = i√a]` and
`Q ≡ [u = −i√a] + [w = −i√a]` mod 2. -/
theorem Walk.decomp (a : ℝ) : ∀ {u w : V} (W : Walk u w), ∃ P Q : ℤ,
    W.integral a = P * Ap a + Q * Am a ∧ (P + u.dp + w.dp) % 2 = 0 ∧ (Q + u.dm + w.dm) % 2 = 0
  | _, _, .nil v => ⟨0, 0, by simp [Walk.integral], by cases v <;> simp [V.dp], by
      cases v <;> simp [V.dm]⟩
  | _, _, @Walk.cons _ v _ h s W => by
    obtain ⟨P, Q, hW, hP, hQ⟩ := Walk.decomp a W
    obtain ⟨e, f, he, he2, hf2⟩ := step_decomp a h s
    refine ⟨e + P, f + Q, ?_, by omega, by omega⟩
    simp only [Walk.integral, he, hW]
    push_cast; ring

/-- The period `Z(γ₊) = 2A₊ = e^{3iπ/4} β a^{5/4}` of the cycle around `0` and `i√a`. -/
noncomputable def Zp (a : ℝ) : ℂ := 2 * Ap a

/-- The period `Z(γ₋) = 2A₋ = e^{−3iπ/4} β a^{5/4}` of the cycle around `0` and `−i√a`. -/
noncomputable def Zm (a : ℝ) : ℂ := 2 * Am a

/-- `Z(γ₊)` is the integral over the closed walk `0 → i√a → 0` that returns on the other
sheet. -/
theorem Zp_eq_walk (a : ℝ) :
    (Walk.cons (u := .o) (v := .p) trivial true
      (Walk.cons (v := .o) trivial false (Walk.nil .o))).integral a = Zp a := by
  simp [Walk.integral, sgn, V.pt, Zp, Ap, segInt_symm a 0]; ring

/-- `Z(γ₋)` is the integral over the closed walk `0 → −i√a → 0` that returns on the other
sheet. -/
theorem Zm_eq_walk (a : ℝ) :
    (Walk.cons (u := .o) (v := .m) trivial true
      (Walk.cons (v := .o) trivial false (Walk.nil .o))).integral a = Zm a := by
  simp [Walk.integral, sgn, V.pt, Zm, Am, segInt_symm a 0]; ring

/-- `Z(γ₊) = e^{3iπ/4} β a^{5/4}`, the continued period of App. `app:det`.

v3: l. 6782–6783 -/
theorem Zp_eq_exp {a : ℝ} (ha : 0 < a) :
    Zp a = exp (((3 * π / 4 : ℝ) : ℂ) * I) * ((β * a ^ (5 / 4 : ℝ) : ℝ) : ℂ) := by
  rw [Zp, Ap_eq_exp ha]; push_cast; ring

/-- `Z(γ₋) = e^{−3iπ/4} β a^{5/4}`.

v3: l. 6782–6783 -/
theorem Zm_eq_exp {a : ℝ} (ha : 0 < a) :
    Zm a = exp (((-(3 * π / 4) : ℝ) : ℂ) * I) * ((β * a ^ (5 / 4 : ℝ) : ℝ) : ℂ) := by
  rw [Zm, Am_eq_exp ha]; push_cast; ring

/-- **Relative periods from `0` to `i√a`**: along every edge walk the value of `∫ √Q₀ dx` is
`A₊ + m Z(γ₊) + n Z(γ₋)`, `A₊ = e^{3iπ/4} β a^{5/4}/2` (`Ap_eq_exp`).

v3-note: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either
sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.

v3: l. 5736–5738 -/
theorem walk_o_p (a : ℝ) (W : Walk .o .p) :
    ∃ m n : ℤ, W.integral a = Ap a + m * Zp a + n * Zm a := by
  obtain ⟨P, Q, h, hP, hQ⟩ := W.decomp a
  simp only [V.dp, V.dm] at hP hQ
  refine ⟨(P - 1) / 2, Q / 2, ?_⟩
  have e1 : (P : ℂ) = 1 + 2 * (((P - 1) / 2 : ℤ) : ℂ) := by
    have : P = 1 + 2 * ((P - 1) / 2) := by omega
    exact_mod_cast this
  have e2 : (Q : ℂ) = 2 * ((Q / 2 : ℤ) : ℂ) := by
    have : Q = 2 * (Q / 2) := by omega
    exact_mod_cast this
  rw [h, e1, e2, Zp, Zm]; ring

/-- **Relative periods from `0` to `−i√a`**: `A₋ + m Z(γ₊) + n Z(γ₋)`.

v3-note: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either
sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.

v3: l. 5736–5738 -/
theorem walk_o_m (a : ℝ) (W : Walk .o .m) :
    ∃ m n : ℤ, W.integral a = Am a + m * Zp a + n * Zm a := by
  obtain ⟨P, Q, h, hP, hQ⟩ := W.decomp a
  simp only [V.dp, V.dm] at hP hQ
  refine ⟨P / 2, (Q - 1) / 2, ?_⟩
  have e1 : (P : ℂ) = 2 * ((P / 2 : ℤ) : ℂ) := by
    have : P = 2 * (P / 2) := by omega
    exact_mod_cast this
  have e2 : (Q : ℂ) = 1 + 2 * (((Q - 1) / 2 : ℤ) : ℂ) := by
    have : Q = 1 + 2 * ((Q - 1) / 2) := by omega
    exact_mod_cast this
  rw [h, e1, e2, Zp, Zm]; ring

theorem two_c (a : ℝ) : 2 * c a = β * a ^ (5 / 4 : ℝ) / √2 := by
  rw [c]; field_simp

/-- **Imaginary parts of the relative periods from `0` to `i√a`**:
`(β a^{5/4}/√2)(½ + k)`, `k ∈ ℤ`.

v3-note: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either
sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.

v3: l. 5738–5740 -/
theorem im_walk_o_p {a : ℝ} (ha : 0 < a) (W : Walk .o .p) :
    ∃ k : ℤ, (W.integral a).im = β * a ^ ((5 : ℝ) / 4) / √2 * (1 / 2 + k) := by
  obtain ⟨m, n, h⟩ := walk_o_p a W
  refine ⟨m - n, ?_⟩
  rw [h, Zp, Zm, Ap_eq ha, Am_eq ha, ← two_c]
  simp
  ring

/-- **Imaginary parts of the relative periods from `0` to `−i√a`**:
`(β a^{5/4}/√2)(−½ + k)`, `k ∈ ℤ`.

v3-note: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either
sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.

v3: l. 5738–5740 -/
theorem im_walk_o_m {a : ℝ} (ha : 0 < a) (W : Walk .o .m) :
    ∃ k : ℤ, (W.integral a).im = β * a ^ ((5 : ℝ) / 4) / √2 * (-1 / 2 + k) := by
  obtain ⟨m, n, h⟩ := walk_o_m a W
  refine ⟨m - n, ?_⟩
  rw [h, Zp, Zm, Ap_eq ha, Am_eq ha, ← two_c]
  simp
  ring

/-- **No phase-0 saddle connection ends at `0`**: every relative period between `0` and `i√a`
along an edge walk has nonzero imaginary part (`StripLemma.im_period_ne_zero`).

v3-note: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either
sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.

v3: lem:det-strip, l. 5717; l. 5738–5740 -/
theorem im_walk_o_p_ne_zero {a : ℝ} (ha : 0 < a) (W : Walk .o .p) : (W.integral a).im ≠ 0 := by
  obtain ⟨k, hk⟩ := im_walk_o_p ha W
  rw [hk]
  exact StripLemma.im_period_ne_zero β a beta_pos ha k _ (Or.inl rfl)

/-- See `im_walk_o_p_ne_zero`.

v3-note: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either
sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.

v3: lem:det-strip, l. 5717; l. 5738–5740 -/
theorem im_walk_o_m_ne_zero {a : ℝ} (ha : 0 < a) (W : Walk .o .m) : (W.integral a).im ≠ 0 := by
  obtain ⟨k, hk⟩ := im_walk_o_m ha W
  rw [hk]
  exact StripLemma.im_period_ne_zero β a beta_pos ha k _ (Or.inr rfl)

/-- In either direction: an edge walk with exactly one endpoint at `0` has a non-real integral.

v3-note: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either
sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.

v3: lem:det-strip, l. 5717; l. 5738–5740 -/
theorem im_walk_ne_zero {a : ℝ} (ha : 0 < a) {u w : V} (W : Walk u w)
    (hend : (u = .o ∧ w ≠ .o) ∨ (u ≠ .o ∧ w = .o)) : (W.integral a).im ≠ 0 := by
  obtain ⟨P, Q, h, hP, hQ⟩ := W.decomp a
  have hodd : ∃ k : ℤ, P - Q = 2 * k + 1 := by
    refine ⟨(P - Q - 1) / 2, ?_⟩
    cases u <;> cases w <;> simp [V.dp, V.dm] at hend hP hQ <;> omega
  obtain ⟨k, hk⟩ := hodd
  have him : (W.integral a).im = β * a ^ ((5 : ℝ) / 4) / √2 * (1 / 2 + k) := by
    rw [h, Ap_eq ha, Am_eq ha]
    simp only [add_im, mul_im, intCast_re, intCast_im, ofReal_re, ofReal_im]
    simp
    rw [← two_c]
    have : (P : ℝ) - Q = 2 * k + 1 := by exact_mod_cast hk
    linear_combination (c a) * this
  rw [him]
  exact StripLemma.im_period_ne_zero β a beta_pos ha k _ (Or.inl rfl)

/-- Between `i√a` and `−i√a` a relative period can be real: the walk `i√a → 0 → −i√a`,
returning on the other sheet, has integral `2c > 0`. So `i√a ↔ −i√a` needs the second
argument (`im_upperPath_ne_zero`). -/
theorem real_period_p_m {a : ℝ} (ha : 0 < a) :
    (Walk.cons (u := .p) (v := .o) trivial true (Walk.cons (v := .m) trivial false
      (Walk.nil .m))).integral a = (2 * c a : ℝ) := by
  simp only [Walk.integral, sgn, V.pt, ite_true, Bool.false_eq_true, ite_false]
  rw [segInt_symm a 0, show segInt a 0 (I * √a) = Ap a from rfl,
    show segInt a 0 (-I * √a) = Am a from rfl, Ap_eq ha, Am_eq ha]
  push_cast; ring

/-! ### From `±i√a` to the negative axis -/

theorem I_cpow_half_exp : exp (π * I * 2⁻¹) = I := by
  rw [show (π : ℂ) * I * 2⁻¹ = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- On the negative axis (as the limit from the upper half-plane): `sqrtQ = i √|Q₀|`. -/
theorem sqrtQ_of_nonpos {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : r ≤ 0) :
    sqrtQ a r = I * ((√|r ^ 3 + a * r| : ℝ) : ℂ) := by
  have hq : 0 < r ^ 2 + a := by positivity
  have habs : |r ^ 3 + a * r| = -r * (r ^ 2 + a) := by
    rw [abs_of_nonpos (by nlinarith)]; ring
  rw [sqrtQ, ofReal_cpow_of_nonpos hr, I_cpow_half_exp,
    show (-(r : ℂ)) = ((-r : ℝ) : ℂ) by push_cast; ring, cpow_half_ofReal (by linarith),
    show (r : ℂ) ^ 2 + a = ((r ^ 2 + a : ℝ) : ℂ) by push_cast; ring, cpow_half_ofReal hq.le, habs,
    Real.sqrt_mul (by linarith)]
  push_cast; ring

/-- `∫_0^{x₀} √Q₀ dx = −i ∫_{x₀}^0 √|Q₀| dx` for `x₀ < 0`, along the negative axis. -/
theorem segInt_neg_axis {a : ℝ} (ha : 0 < a) {x₀ : ℝ} (hx₀ : x₀ < 0) :
    segInt a 0 x₀ = -I * ((∫ x in x₀..0, √|x ^ 3 + a * x| : ℝ) : ℂ) := by
  set g : ℝ → ℝ := fun x ↦ √|x ^ 3 + a * x| with hg
  unfold segInt
  rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ I * (x₀ : ℂ) * ((g (x₀ * t) : ℝ) : ℂ))
      (fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        have : (0 + t * ((x₀ : ℂ) - 0)) = ((x₀ * t : ℝ) : ℂ) := by push_cast; ring
        simp only [this, sqrtQ_of_nonpos ha (mul_nonpos_of_nonpos_of_nonneg hx₀.le ht.1), hg]
        ring),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have h := intervalIntegral.smul_integral_comp_mul_left g x₀ (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  rw [intervalIntegral.integral_symm 0 x₀, mul_assoc, ← ofReal_mul, h]
  push_cast; ring

/-- The path of the paper from `i√a` to `x₀ < 0` "continuing through the upper half-plane": down
the imaginary axis to `0`, then along the negative axis, with the branch `sqrtQ` (holomorphic in
the open second quadrant, with these boundary values: `differentiableOn_sqrtQ_quadrant`,
`continuousOn_sqrtQ_closedQuadrant`). -/
noncomputable def upperPath (a x₀ : ℝ) : ℂ := segInt a (I * √a) 0 + segInt a 0 x₀

/-- **The imaginary part from `i√a` to the negative axis**: for `x₀ < 0` and either sheet
`s = ±1`, `Im (s ∫_{i√a}^{x₀} √Q₀ dx) = −s (β a^{5/4}/(2√2) + ∫_{x₀}^0 √|Q₀| dx)`.

v3-note: Along the model path `i√a → 0 → x₀` (branch continued through the upper half-plane); that a
phase-0 trajectory gives the same integral (Cauchy) stays on paper.

v3: l. 5743–5747 -/
theorem im_upperPath {a : ℝ} (ha : 0 < a) {x₀ : ℝ} (hx₀ : x₀ < 0) (s : ℝ) :
    ((s : ℂ) * upperPath a x₀).im
      = -s * (β * a ^ ((5 : ℝ) / 4) / (2 * √2) + ∫ x in x₀..0, √|x ^ 3 + a * x|) := by
  rw [im_ofReal_mul, upperPath, segInt_symm a 0, show segInt a 0 (I * √a) = Ap a from rfl,
    Ap_eq ha, segInt_neg_axis ha hx₀]
  simp
  rw [c]; ring

/-- **No phase-0 trajectory from `i√a` meets the negative axis** (`StripLemma.strip_im_ne_zero`).

v3-note: Along the model path `i√a → 0 → x₀` (branch continued through the upper half-plane); that a
phase-0 trajectory gives the same integral (Cauchy) stays on paper.

v3: lem:det-strip, l. 5717; l. 5743–5748 -/
theorem im_upperPath_ne_zero {a : ℝ} (ha : 0 < a) {x₀ : ℝ} (hx₀ : x₀ < 0) (s : ℝ)
    (hs : s = 1 ∨ s = -1) : ((s : ℂ) * upperPath a x₀).im ≠ 0 := by
  rw [im_upperPath ha hx₀]
  have hc : 0 < β * a ^ ((5 : ℝ) / 4) / (2 * √2) := by have := beta_pos; positivity
  exact StripLemma.strip_im_ne_zero _ x₀ (fun x ↦ x ^ 3 + a * x) hc hx₀.le (-s)
    (by rcases hs with rfl | rfl <;> norm_num)

/-- The conjugate branch `x ↦ conj (sqrtQ (conj x))`, the continuation through the lower
half-plane. -/
noncomputable def sqrtQc (a : ℝ) (x : ℂ) : ℂ := (starRingEnd ℂ) (sqrtQ a ((starRingEnd ℂ) x))

/-- `∫_z^w` along the segment with the conjugate branch. -/
noncomputable def segIntc (a : ℝ) (z w : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, sqrtQc a (z + t * (w - z)) * (w - z)

theorem integral_conj01 (f : ℝ → ℂ) :
    ∫ t in (0 : ℝ)..1, (starRingEnd ℂ) (f t) = (starRingEnd ℂ) (∫ t in (0 : ℝ)..1, f t) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_conj]

theorem segIntc_conj (a : ℝ) (z w : ℂ) :
    segIntc a ((starRingEnd ℂ) z) ((starRingEnd ℂ) w) = (starRingEnd ℂ) (segInt a z w) := by
  unfold segIntc segInt
  rw [← integral_conj01]
  congr 1
  funext t
  simp [sqrtQc, map_add, map_mul, map_sub, conj_ofReal]

/-- The conjugate path from `−i√a` to `x₀ < 0` through the lower half-plane. -/
noncomputable def lowerPath (a x₀ : ℝ) : ℂ := segIntc a (-I * √a) 0 + segIntc a 0 x₀

/-- The integral along the lower path is the conjugate of that along the upper path. -/
theorem lowerPath_eq_conj (a x₀ : ℝ) : lowerPath a x₀ = (starRingEnd ℂ) (upperPath a x₀) := by
  have h1 : (-I * √a : ℂ) = (starRingEnd ℂ) (I * √a) := by simp [conj_ofReal]
  have h2 : (0 : ℂ) = (starRingEnd ℂ) 0 := by simp
  have h3 : (x₀ : ℂ) = (starRingEnd ℂ) x₀ := by simp [conj_ofReal]
  rw [lowerPath, upperPath, map_add, ← segIntc_conj, ← segIntc_conj, ← h1, ← h2, ← h3]

/-- **By conjugation, the same from `−i√a`**: `Im (s ∫_{−i√a}^{x₀} √Q₀ dx) ≠ 0` along the
conjugate path.

v3-note: Along the model path `−i√a → 0 → x₀` (conjugate branch, through the lower half-plane); that
a phase-0 trajectory gives the same integral (Cauchy) stays on paper.

v3: lem:det-strip, l. 5717; l. 5747–5748 -/
theorem im_lowerPath_ne_zero {a : ℝ} (ha : 0 < a) {x₀ : ℝ} (hx₀ : x₀ < 0) (s : ℝ)
    (hs : s = 1 ∨ s = -1) : ((s : ℂ) * lowerPath a x₀).im ≠ 0 := by
  have h := im_upperPath_ne_zero ha hx₀ s hs
  rw [lowerPath_eq_conj, im_ofReal_mul, conj_im]
  rw [im_ofReal_mul] at h
  intro h0; apply h; linarith

/-! ### The branch: sheets on an edge, continuation through the upper half-plane -/

/-- The value of `sqrtQ` on the edge from `0` to `u√a` (`u² = −1`, `0 ≤ t ≤ 1`). -/
theorem edge_value {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : u ^ 2 = -1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    sqrtQ a (0 + t * (u * √a - 0))
      = u ^ (2⁻¹ : ℂ) * ((√(t * √a) * √(a * (1 - t ^ 2)) : ℝ) : ℂ) := by
  have hy : 0 ≤ 1 - t ^ 2 := by nlinarith
  have e1 : (0 + t * (u * √a - 0) : ℂ) = ((t * √a : ℝ) : ℂ) * u := by push_cast; ring
  have hs : ((√a : ℝ) : ℂ) ^ 2 = a := by rw [← ofReal_pow, Real.sq_sqrt ha.le]
  have e2 : (((t * √a : ℝ) : ℂ) * u) ^ 2 + a = ((a * (1 - t ^ 2) : ℝ) : ℂ) := by
    push_cast
    linear_combination (t : ℂ) ^ 2 * (u ^ 2) * hs + (t : ℂ) ^ 2 * a * hu
  rw [sqrtQ, e1, e2, ofReal_mul_cpow (by positivity) u, cpow_half_ofReal (by positivity),
    cpow_half_ofReal (by positivity)]
  push_cast; ring

/-- **The two sheets over an edge**: a continuous `g` on the open edge from `0` to `u√a` with
`g² = Q₀` is `sqrtQ` or `−sqrtQ` there, so its integral along the edge is `± segInt`. This is
what the sheet labels of `Walk` record.

v3: l. 5736–5738 -/
theorem edge_branch {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : u ^ 2 = -1) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Ioo 0 1))
    (hsq : ∀ t ∈ Ioo (0 : ℝ) 1, g t ^ 2 = (t * (u * √a)) ^ 3 + a * (t * (u * √a))) :
    ∃ s : Bool, ∫ t in (0 : ℝ)..1, g t * (u * √a - 0) = sgn s * segInt a 0 (u * √a) := by
  set f : ℝ → ℂ := fun t ↦ sqrtQ a (0 + t * (u * √a - 0)) with hf
  set r : ℝ → ℝ := fun t ↦ √(t * √a) * √(a * (1 - t ^ 2)) with hr
  have hu0 : u ^ (2⁻¹ : ℂ) ≠ 0 := by
    intro h0
    have : (u ^ (2⁻¹ : ℂ)) ^ 2 = u := by simp
    rw [h0] at this
    have hu' : u = 0 := by simpa using this.symm
    rw [hu'] at hu; norm_num at hu
  have hfeq : EqOn f (fun t ↦ u ^ (2⁻¹ : ℂ) * ((r t : ℝ) : ℂ)) (Ioo 0 1) := fun t ht ↦
    edge_value ha hu ht.1.le ht.2.le
  have hfc : ContinuousOn f (Ioo 0 1) := by
    refine ContinuousOn.congr ?_ hfeq
    exact (continuous_const.mul (continuous_ofReal.comp (by fun_prop))).continuousOn
  have hfne : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → f t ≠ 0 := by
    intro t ht
    rw [hfeq ht]
    refine mul_ne_zero hu0 (ofReal_ne_zero.mpr (mul_pos ?_ ?_).ne')
    · exact Real.sqrt_pos.mpr (mul_pos ht.1 (Real.sqrt_pos.mpr ha))
    · exact Real.sqrt_pos.mpr (mul_pos ha (by nlinarith [ht.1, ht.2]))
  have hsq' : EqOn (g ^ 2) (f ^ 2) (Ioo 0 1) := by
    intro t ht
    simp only [Pi.pow_apply, hf, sqrtQ_sq, hsq t ht]
    ring
  rcases isPreconnected_Ioo.eq_or_eq_neg_of_sq_eq hg hfc hsq' hfne with h | h
  · refine ⟨true, ?_⟩
    rw [segInt]; simp only [sgn, ite_true, one_mul]
    exact integral_congr_Ioo zero_le_one (fun t ht ↦ by simp only [h ht, hf])
  · refine ⟨false, ?_⟩
    rw [segInt]
    simp only [sgn, Bool.false_eq_true, ite_false, neg_one_mul]
    rw [← intervalIntegral.integral_neg]
    exact integral_congr_Ioo zero_le_one (fun t ht ↦ by simp only [h ht, hf, Pi.neg_apply]; ring)

/-- The open second quadrant. -/
def quadrant : Set ℂ := {x | x.re < 0 ∧ 0 < x.im}

/-- `sqrtQ` is holomorphic in the open second quadrant. -/
theorem differentiableOn_sqrtQ_quadrant (a : ℝ) : DifferentiableOn ℂ (sqrtQ a) quadrant := by
  intro x hx
  have h1 : x ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hx.2.ne')
  have h2 : x ^ 2 + a ∈ slitPlane := by
    refine mem_slitPlane_iff.mpr (Or.inr ?_)
    simp only [add_im, ofReal_im, add_zero, pow_two, mul_im]
    nlinarith [hx.1, hx.2]
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold sqrtQ
  exact (differentiableAt_id.cpow (differentiableAt_const _) h1).mul
    ((DifferentiableAt.cpow (f := fun z : ℂ ↦ z ^ 2 + a) (by fun_prop) (differentiableAt_const _)
      h2))

/-- The closed second quadrant below `i√a`; it contains the path `upperPath` (except its initial
point `i√a`, where `sqrtQ` vanishes). -/
def closedQuadrant (a : ℝ) : Set ℂ := {x | x.re ≤ 0 ∧ 0 ≤ x.im ∧ x.im < √a}

/-- **The branch on the path is the continuation through the upper half-plane**: `sqrtQ` is
continuous on the closed quadrant below `i√a`, so its values on the imaginary segment and on the
negative axis are the boundary values of the holomorphic branch in the quadrant.

v3: l. 5743–5744 -/
theorem continuousOn_sqrtQ_closedQuadrant {a : ℝ} (ha : 0 < a) :
    ContinuousOn (sqrtQ a) (closedQuadrant a) := by
  intro x hx
  have hw : 0 < (2⁻¹ : ℂ).re := by norm_num
  have hK : closedQuadrant a ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz ↦ hz.2.1
  -- the second factor is continuous at `x`
  have h2 : ContinuousAt (fun z : ℂ ↦ (z ^ 2 + a) ^ (2⁻¹ : ℂ)) x := by
    have him2 : x.im ^ 2 < a := by
      have := Real.sq_sqrt ha.le
      nlinarith [hx.2.1, hx.2.2, Real.sqrt_nonneg a]
    have hz : 0 ≤ (x ^ 2 + a).re ∨ (x ^ 2 + a).im ≠ 0 := by
      by_cases h : (x ^ 2 + a).im = 0
      · left
        simp only [add_im, ofReal_im, add_zero, pow_two, mul_im] at h
        simp only [add_re, ofReal_re, pow_two, mul_re]
        rcases mul_eq_zero.mp (show x.re * x.im = 0 by linarith) with h' | h'
        · rw [h']; nlinarith
        · rw [h']; nlinarith
      · exact Or.inr h
    exact (continuousAt_cpow_const_of_re_pos hz hw).comp (f := fun z : ℂ ↦ z ^ 2 + a)
      (by fun_prop)
  -- the first factor is continuous within the closed upper half-plane at `x`
  have h1 : ContinuousWithinAt (fun z : ℂ ↦ z ^ (2⁻¹ : ℂ)) {z : ℂ | 0 ≤ z.im} x := by
    by_cases hz : 0 ≤ x.re ∨ x.im ≠ 0
    · exact (continuousAt_cpow_const_of_re_pos hz hw).continuousWithinAt
    · rw [not_or, not_le, not_not] at hz
      have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0] at hz; simp at hz
      have hlog : ContinuousWithinAt (fun z ↦ exp (log z * 2⁻¹)) {z : ℂ | 0 ≤ z.im} x :=
        ((continuousWithinAt_log_of_re_neg_of_im_zero hz.1 hz.2).mul
          (continuousWithinAt_const (b := (2⁻¹ : ℂ)))).cexp
      refine hlog.congr_of_eventuallyEq ?_ (cpow_def_of_ne_zero hx0 _)
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hx0)] with z hz0
      exact cpow_def_of_ne_zero hz0 _
  exact ((h1.mono hK).mul h2.continuousWithinAt)

/-- Both pieces of `upperPath` lie in `closedQuadrant a` (the imaginary segment without its
endpoints at `i√a` and `0`, and the whole negative-axis segment `[x₀, 0]`). -/
theorem upperPath_mem {a : ℝ} (ha : 0 < a) {x₀ : ℝ} (hx₀ : x₀ < 0) :
    (∀ t ∈ Ioo (0 : ℝ) 1, (I * √a) + t * (0 - I * √a) ∈ closedQuadrant a) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (0 : ℂ) + t * (x₀ - 0) ∈ closedQuadrant a := by
  have hsa := Real.sqrt_pos.mpr ha
  refine ⟨fun t ht ↦ ⟨by simp, by simp; nlinarith [ht.2], by simp; nlinarith [ht.1]⟩,
    fun t ht ↦ ⟨by simp; nlinarith [ht.1], by simp, by simp [ha]⟩⟩

end K3Atoms.StripContour
