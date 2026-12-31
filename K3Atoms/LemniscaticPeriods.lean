module

public import Mathlib
public import K3Atoms.LegendrePeriods
public import K3Atoms.Mathlib.BetaMellin
public import K3Atoms.GammaValues

/-!
# The periods at the lemniscatic point `b = 0` as Beta values

Supports, in arXiv:2608.12191 (v3), App. `app:det`, "Check at the lemniscatic point"
(v3: l. 6875–6891): for `Q₀ = x³ + ax` with `a = −s² < 0` (roots `−s, 0, s`),
`|A_i| = s^{−1/2} B(1/4, 1/2)`, `|B_i| = s^{1/2} B(3/4, 1/2)`, "the two cross terms add with equal
phases", and "the Beta identity `B(1/4,1/2)B(3/4,1/2) = 4π` *is* the Legendre relation at this
point". The paper says the period evaluations are not machine-checked; here they are.

## Main results

* `integral_beta_one`, `integral_beta_x`: `∫₀¹ dt/√(t(1 − t²)) = B(1/4,1/2)/2` and
  `∫₀¹ t dt/√(t(1 − t²)) = B(3/4,1/2)/2` (from `BetaMellin.integral_cpow_mul_one_sub_rpow`,
  `p = 2`);
* `lemniscatic_periods`: on the explicit cycles of `PeriodLink` for `e = (−s, 0, s)`,
  `A(γ_A) = B(1/4,1/2)/√s`, `B(γ_A) = −√s B(3/4,1/2)`, `A(γ_B) = i B(1/4,1/2)/√s`,
  `B(γ_B) = i √s B(3/4,1/2)`;
* `lemniscatic_cross_terms`: `B(γ_A)A(γ_B) − A(γ_A)B(γ_B) = −2i B(1/4,1/2)B(3/4,1/2)`: the two
  cross terms are equal (equal phases), each `−i B(1/4,1/2)B(3/4,1/2)`;
* **`beta_identity_of_legendre`**: `B(1/4,1/2)B(3/4,1/2) = 4π` derived from Legendre's relation
  (`LegendrePeriods.legendre_periods`), independently of the Gamma-function proof in
  `GammaValues.beta_quarter_mul_beta_three_quarter`: the Beta identity is the Legendre relation at
  `b = 0`.

## References

* arXiv:2608.12191 (v3), App. `app:det`
-/

@[expose] public section

namespace K3Atoms.LemniscaticPeriods

open Real Set MeasureTheory intervalIntegral K3Atoms.PeriodLink K3Atoms.LegendrePeriods
open K3Atoms.RealPeriods K3Atoms.Periods

/-- `∫_a^b f = ∫_a^b g` for complex-valued `f = g` on `(a, b)`. -/
theorem integral_congr_Ioo_C {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (h : EqOn f g (Ioo a b)) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- On `(0, 1)`: `1/√(t(1 − t²)) = t^{−1/2}(1 − t²)^{−1/2}` and
`t/√(t(1 − t²)) = t^{1/2}(1 − t²)^{−1/2}`, as complex principal powers. -/
theorem beta_integrand {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (a : ℝ) :
    (((t ^ (a + 1 / 2) / √(t * (1 - t ^ 2)) : ℝ)) : ℂ)
      = (t : ℂ) ^ ((a + 1 : ℝ) - 1 : ℂ) * (1 - ((t ^ (2 : ℝ) : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1) := by
  have ht0 := ht.1
  have hy : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
  rw [Real.rpow_two, show (1 : ℂ) - ((t ^ 2 : ℝ) : ℂ) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show ((a + 1 : ℝ) : ℂ) - 1 = ((a : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) - 1 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_cpow hy.le, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_mul ht0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    Real.rpow_add ht0, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hy.le]
  have h1 : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
  have h2 : (1 - t ^ 2) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  field_simp

/-- `∫₀¹ dt/√(t(1 − t²)) = B(1/4,1/2)/2` (the period `A` at `b = 0`).

v3: l. 6876–6879 -/
theorem integral_beta_one :
    ((∫ t in (0 : ℝ)..1, 1 / √(t * (1 - t ^ 2)) : ℝ) : ℂ) =
      Complex.betaIntegral (1 / 4) (1 / 2) / 2 := by
  have h := (BetaMellin.integral_cpow_mul_one_sub_rpow (p := 2) two_pos
    (a := ((-1 / 2 + 1 : ℝ) : ℂ)) (b := 1 / 2) (by norm_num) (by norm_num)).2
  rw [show (((-1 / 2 + 1 : ℝ) : ℂ) / ((2 : ℝ) : ℂ)) = 1 / 4 by push_cast; norm_num] at h
  push_cast at h ⊢
  rw [← h, ← intervalIntegral.integral_ofReal]
  refine integral_congr_Ioo_C zero_le_one (fun t ht ↦ ?_)
  have := beta_integrand ht (-1 / 2)
  rw [show (-1 / 2 + 1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero] at this
  push_cast at this ⊢
  rw [this]

/-- `∫₀¹ t dt/√(t(1 − t²)) = B(3/4,1/2)/2` (the period `B` at `b = 0`).

v3: l. 6876–6879 -/
theorem integral_beta_x :
    ((∫ t in (0 : ℝ)..1, t / √(t * (1 - t ^ 2)) : ℝ) : ℂ) =
      Complex.betaIntegral (3 / 4) (1 / 2) / 2 := by
  have h := (BetaMellin.integral_cpow_mul_one_sub_rpow (p := 2) two_pos
    (a := ((1 / 2 + 1 : ℝ) : ℂ)) (b := 1 / 2) (by norm_num) (by norm_num)).2
  rw [show (((1 / 2 + 1 : ℝ) : ℂ) / ((2 : ℝ) : ℂ)) = 3 / 4 by push_cast; norm_num] at h
  push_cast at h ⊢
  rw [← h, ← intervalIntegral.integral_ofReal]
  refine integral_congr_Ioo_C zero_le_one (fun t ht ↦ ?_)
  have := beta_integrand ht (1 / 2)
  rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at this
  push_cast at this ⊢
  rw [this]

/-! ### The four real periods at `e = (−s, 0, s)` -/

variable {s : ℝ}

theorem Qr_scale (_hs : 0 < s) (t : ℝ) :
    -Qr (-s) 0 s (s * t) = s ^ 3 * (t * (1 - t ^ 2)) ∧
      Qr (-s) 0 s (-s * t) = s ^ 3 * (t * (1 - t ^ 2)) := by
  unfold Qr; constructor <;> ring

theorem sqrt_scale (hs : 0 < s) {X : ℝ} (_hX : 0 ≤ X) : √(s ^ 3 * X) = s * √s * √X := by
  rw [Real.sqrt_mul (by positivity), show s ^ 3 = s ^ 2 * s by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hs.le]

/-- Substitution `x = s t` on `[0, s]`. -/
theorem integral_zero_s (hs : 0 < s) (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..s, f x = s * ∫ t in (0 : ℝ)..1, f (s * t) := by
  have := intervalIntegral.integral_comp_mul_left f (c := s) hs.ne' (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at this
  rw [this]; field_simp

/-- Substitution `x = −s t` on `[−s, 0]`. -/
theorem integral_neg_s_zero (hs : 0 < s) (f : ℝ → ℝ) :
    ∫ x in (-s)..0, f x = s * ∫ t in (0 : ℝ)..1, f (-s * t) := by
  have := intervalIntegral.integral_comp_mul_left f (c := -s) (neg_ne_zero.mpr hs.ne')
      (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_symm (-s) 0] at this
  rw [this]; field_simp

theorem period_pt (hs : 0 < s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    s * ((c * (s * t)) / (s * √s * √(t * (1 - t ^ 2))))
      = c * √s * (t / √(t * (1 - t ^ 2))) ∧
    s * (1 / (s * √s * √(t * (1 - t ^ 2)))) = 1 / √s * (1 / √(t * (1 - t ^ 2))) := by
  have hX : 0 < t * (1 - t ^ 2) := mul_pos ht.1 (by nlinarith [ht.1, ht.2])
  have h1 : √(t * (1 - t ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hX).ne'
  have h2 : √s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have h3 : √s ^ 2 = s := Real.sq_sqrt hs.le
  constructor
  · field_simp; rw [h3]; ring
  · field_simp

/-- The four real periods at `e = (−s, 0, s)`, scaled to integrals over `(0, 1)`.

v3: l. 6876–6879 -/
theorem real_periods_lemniscatic (hs : 0 < s) :
    ∫ x in (-s)..0, 1 / √(Qr (-s) 0 s x) = 1 / √s * ∫ t in (0 : ℝ)..1, 1 / √(t * (1 - t ^ 2)) ∧
    ∫ x in (-s)..0, x / √(Qr (-s) 0 s x) = -√s * ∫ t in (0 : ℝ)..1, t / √(t * (1 - t ^ 2)) ∧
    ∫ x in (0 : ℝ)..s, 1 / √(-Qr (-s) 0 s x) = 1 / √s * ∫ t in (0 : ℝ)..1, 1 / √(t * (1 - t ^ 2)) ∧
    ∫ x in (0 : ℝ)..s, x / √(-Qr (-s) 0 s x) = √s * ∫ t in (0 : ℝ)..1, t / √(t * (1 - t ^ 2)) := by
  have hX : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ t * (1 - t ^ 2) := fun t ht ↦
    (mul_pos ht.1 (by nlinarith [ht.1, ht.2])).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_neg_s_zero hs, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine integral_congr_Ioo zero_le_one (fun t ht ↦ ?_)
    rw [(Qr_scale hs t).2, sqrt_scale hs (hX t ht)]
    exact (period_pt hs ht 1).2
  · rw [integral_neg_s_zero hs, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine integral_congr_Ioo zero_le_one (fun t ht ↦ ?_)
    rw [(Qr_scale hs t).2, sqrt_scale hs (hX t ht), show -s * t = -1 * (s * t) by ring]
    rw [(period_pt hs ht (-1)).1]; ring
  · rw [integral_zero_s hs, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine integral_congr_Ioo zero_le_one (fun t ht ↦ ?_)
    rw [(Qr_scale hs t).1, sqrt_scale hs (hX t ht)]
    exact (period_pt hs ht 1).2
  · rw [integral_zero_s hs, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine integral_congr_Ioo zero_le_one (fun t ht ↦ ?_)
    rw [(Qr_scale hs t).1, sqrt_scale hs (hX t ht), show s * t = 1 * (s * t) by ring]
    rw [(period_pt hs ht 1).1]; ring

open Complex in
/-- **The periods at the lemniscatic point**: for `Q₀ = x³ − s²x`, `s > 0`, with
roots `e = (−s, 0, s)` and the cycles `γ_A` around `[−s, 0]`, `γ_B` around `[0, s]`:
`A(γ_A) = B(1/4,1/2)/√s`, `B(γ_A) = −√s B(3/4,1/2)`, `A(γ_B) = i B(1/4,1/2)/√s`,
`B(γ_B) = i √s B(3/4,1/2)`. In particular `|A_i| = s^{−1/2}B(1/4,1/2)`, `|B_i| = s^{1/2}B(3/4,1/2)`.

v3: l. 6875–6879 -/
theorem lemniscatic_periods {Q : Polynomial ℂ} (hs : 0 < s)
    (hQ : ∀ z : ℂ, Q.eval z = (z - ((-s : ℝ) : ℂ)) * (z - ((0 : ℝ) : ℂ)) * (z - (s : ℂ))) :
    let h₁₂ : -s < 0 := by linarith
    perA (cycleA h₁₂ hs hQ).branch (cycleA h₁₂ hs hQ).circle
        = betaIntegral (1 / 4) (1 / 2) / (√s : ℝ) ∧
    perB (cycleA h₁₂ hs hQ).branch (cycleA h₁₂ hs hQ).circle
        = -(√s : ℝ) * betaIntegral (3 / 4) (1 / 2) ∧
    perA (cycleB h₁₂ hs hQ).branch (cycleB h₁₂ hs hQ).circle
        = I * betaIntegral (1 / 4) (1 / 2) / (√s : ℝ) ∧
    perB (cycleB h₁₂ hs hQ).branch (cycleB h₁₂ hs hQ).circle
        = I * (√s : ℝ) * betaIntegral (3 / 4) (1 / 2) := by
  intro h₁₂
  obtain ⟨⟨hA1, hAx⟩, ⟨hB1, hBx⟩, -⟩ := periods_AB_real h₁₂ hs hQ
  obtain ⟨r1, r2, r3, r4⟩ := real_periods_lemniscatic hs
  have hsq : ((√s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA1, r1]; push_cast
    have := integral_beta_one; rw [this]; field_simp
  · rw [hAx, r2]; push_cast
    have := integral_beta_x; rw [this]; ring
  · rw [hB1, r3]; push_cast
    have := integral_beta_one; rw [this]; field_simp
  · rw [hBx, r4]; push_cast
    have := integral_beta_x; rw [this]; ring

open Complex in
/-- **The cross terms at the lemniscatic point**: the two terms of
`B(γ_A)A(γ_B) − A(γ_A)B(γ_B)` are equal ("add with equal phases"), and
`B(γ_A)A(γ_B) − A(γ_A)B(γ_B) = −2i B(1/4,1/2)B(3/4,1/2)`.

v3: l. 6879–6883 -/
theorem lemniscatic_cross_terms {Q : Polynomial ℂ} (hs : 0 < s)
    (hQ : ∀ z : ℂ, Q.eval z = (z - ((-s : ℝ) : ℂ)) * (z - ((0 : ℝ) : ℂ)) * (z - (s : ℂ))) :
    let h₁₂ : -s < 0 := by linarith
    perB (cycleA h₁₂ hs hQ).branch (cycleA h₁₂ hs hQ).circle
        * perA (cycleB h₁₂ hs hQ).branch (cycleB h₁₂ hs hQ).circle
      = -(perA (cycleA h₁₂ hs hQ).branch (cycleA h₁₂ hs hQ).circle
        * perB (cycleB h₁₂ hs hQ).branch (cycleB h₁₂ hs hQ).circle) ∧
    perB (cycleA h₁₂ hs hQ).branch (cycleA h₁₂ hs hQ).circle
        * perA (cycleB h₁₂ hs hQ).branch (cycleB h₁₂ hs hQ).circle
      - perA (cycleA h₁₂ hs hQ).branch (cycleA h₁₂ hs hQ).circle
        * perB (cycleB h₁₂ hs hQ).branch (cycleB h₁₂ hs hQ).circle
      = -2 * I * (betaIntegral (1 / 4) (1 / 2) * betaIntegral (3 / 4) (1 / 2)) := by
  intro h₁₂
  obtain ⟨p1, p2, p3, p4⟩ := lemniscatic_periods hs hQ
  have hsq : ((√s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  rw [p1, p2, p3, p4]
  refine ⟨?_, ?_⟩
  · field_simp
  · field_simp; ring

open Complex in
/-- **The Beta identity is the Legendre relation at `b = 0`**: Legendre's relation
for the periods (`LegendrePeriods.legendre_periods`) at `e = (−s, 0, s)`, together with the period
evaluations of `lemniscatic_periods`, gives `B(1/4,1/2) B(3/4,1/2) = 4π`. This is a proof of the
Beta identity independent of `GammaValues.beta_quarter_mul_beta_three_quarter`.

v3: l. 6883–6886 -/
theorem beta_identity_of_legendre :
    betaIntegral (1 / 4) (1 / 2) * betaIntegral (3 / 4) (1 / 2) = 4 * π := by
  set Q : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.C 1 * Polynomial.X
  have hQ : ∀ z : ℂ, Q.eval z = (z - ((-1 : ℝ) : ℂ)) * (z - ((0 : ℝ) : ℂ)) *
      (z - ((1 : ℝ) : ℂ)) := by
    intro z; simp [Q]; ring
  have h1 := lemniscatic_cross_terms (s := 1) one_pos hQ
  have h2 := legendre_periods (Q := Q) (show (-1 : ℝ) < 0 by norm_num) one_pos hQ
  simp only at h1
  rw [h1.2] at h2
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have : -2 * I * (betaIntegral (1 / 4) (1 / 2) * betaIntegral (3 / 4) (1 / 2))
      = -2 * I * (4 * π) := by rw [h2]; ring
  exact mul_left_cancel₀ (by simp) this

/-- Consistency with the Gamma-function proof (`GammaValues`): both give `4π`.

v3: l. 6883–6884 -/
theorem beta_identity_consistent :
    Complex.betaIntegral (1 / 4) (1 / 2) * Complex.betaIntegral (3 / 4) (1 / 2)
      = 4 * π := GammaValues.beta_quarter_mul_beta_three_quarter

end K3Atoms.LemniscaticPeriods
