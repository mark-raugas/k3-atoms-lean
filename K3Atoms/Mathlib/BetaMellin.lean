module

public import Mathlib

/-!
# Beta and Mellin integrals (Mathlib candidates)

General-purpose lemmas on the Beta function and the Mellin transform of `1/(1 + u)`, used in
arXiv:2608.12191 (v3) in App. `app:det`:

* Route α (v3: l. 6756–6759): the Mellin integral
  `∫₀^∞ u^{ρ−1}(1+u)^{−1} du = π/sin πρ`, "continued to `ρ = 5/4` through the genus-one
  subtraction";
* the lemniscatic check of eq. `eq:app-symp` (v3: l. 6875–6891): period integrals as Beta values
  (`∫₀¹ x^{a−1}(1 − xⁿ)^{b−1} dx = B(a/n, b)/n`), and the Beta identity of
  `GammaValues.beta_quarter_mul_beta_three_quarter` in its general form.

## Main statements

All parameters are complex; `Complex.betaIntegral` and principal powers of positive reals are used.

* `integral_cpow_mul_one_sub_rpow`: for `p > 0`, `re a > 0`, `re b > 0`,
  `∫₀¹ x^{a−1}(1 − x^p)^{b−1} dx = B(a/p, b)/p`; `intervalIntegrable_cpow_mul_one_sub_rpow`;
* `integrableOn_mellin_one_add`, `integral_mellin_one_add`: for `0 < re s < 1`, the function
  `u ↦ u^{s−1}/(1 + u)` is integrable on `(0, ∞)` and its integral is `π / sin(πs)`;
* `integrableOn_mellin_one_add_sub`, `integral_mellin_one_add_sub`: for `1 < re s < 2`,
  `∫₀^∞ u^{s−1}(1/(1+u) − 1/u) du = π / sin(πs)` (the genus-one continuation);
* `betaIntegral_mul_betaIntegral_half`: `B(s, 1/2) B(s + 1/2, 1/2) = π/s` for `re s > 0`
  (the general form of `B(1/4,1/2)B(3/4,1/2) = 4π`).

## Implementation notes

None of these was found in Mathlib (v4.37.1): Mathlib has `Complex.betaIntegral`,
`Complex.Gamma_mul_Gamma_eq_betaIntegral`, `Complex.Gamma_mul_Gamma_one_sub` and the general
Mellin transform `mellin`, but no closed form for `mellin (fun u ↦ 1/(1+u))` and no
power-substitution form of the Beta integral.

## References

* arXiv:2608.12191 (v3), App. `app:det`, eq. `eq:app-symp`.
-/

@[expose] public section

namespace K3Atoms.BetaMellin

open Complex Set MeasureTheory intervalIntegral
open scoped Real

/-- A principal power of a positive real, as an exponential of the real logarithm. -/
theorem ofReal_cpow_eq_exp {x : ℝ} (hx : 0 < x) (c : ℂ) :
    (x : ℂ) ^ c = exp ((Real.log x : ℂ) * c) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le]

/-! ### The power substitution in the Beta integral -/

theorem image_rpow_Ioo {p : ℝ} (hp : 0 < p) : (fun x : ℝ ↦ x ^ p) '' Ioo 0 1 = Ioo 0 1 := by
  ext y
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨Real.rpow_pos_of_pos hx0 p, Real.rpow_lt_one hx0.le hx1 hp⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨y ^ (1 / p), ⟨Real.rpow_pos_of_pos hy0 _, Real.rpow_lt_one hy0.le hy1 (by positivity)⟩,
      ?_⟩
    rw [← Real.rpow_mul hy0.le, one_div_mul_cancel hp.ne', Real.rpow_one]

theorem hasDerivWithinAt_rpow_Ioo {p : ℝ} (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun x : ℝ ↦ x ^ p) (p * x ^ (p - 1)) (Ioo 0 1) x :=
  (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).hasDerivWithinAt

theorem injOn_rpow_Ioo {p : ℝ} (hp : 0 < p) : InjOn (fun x : ℝ ↦ x ^ p) (Ioo 0 1) :=
  (Real.rpow_left_injOn hp.ne').mono (fun _ hx ↦ le_of_lt hx.1)

/-- The Jacobian identity behind the power substitution: for `0 < x`,
`|p x^{p−1}| · (x^p)^{a/p − 1} (1 − x^p)^{b−1} = p · x^{a−1}(1 − x^p)^{b−1}`. -/
theorem jacobian_rpow {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 < x) (a w : ℂ) :
    |p * x ^ (p - 1)| • (((x ^ p : ℝ) : ℂ) ^ (a / p - 1) * w) = p * ((x : ℂ) ^ (a - 1) * w) := by
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  rw [abs_of_pos (mul_pos hp (Real.rpow_pos_of_pos hx _)), Complex.real_smul,
    ofReal_cpow_eq_exp hxp, ofReal_cpow_eq_exp hx, Real.log_rpow hx, ofReal_mul,
    Real.rpow_def_of_pos hx, ofReal_mul, ofReal_exp]
  have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have : exp (((Real.log x * (p - 1) : ℝ)) : ℂ) * exp ((p : ℂ) * (Real.log x : ℂ) * (a / p - 1))
      = exp ((Real.log x : ℂ) * (a - 1)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  calc ((p : ℂ) * exp (((Real.log x * (p - 1) : ℝ)) : ℂ))
        * (exp ((p : ℂ) * (Real.log x : ℂ) * (a / p - 1)) * w)
      = p * ((exp (((Real.log x * (p - 1) : ℝ)) : ℂ)
          * exp ((p : ℂ) * (Real.log x : ℂ) * (a / p - 1))) * w) := by ring
    _ = _ := by rw [this]

/-- The Beta integrand. -/
noncomputable def betaFun (u v : ℂ) (y : ℝ) : ℂ := (y : ℂ) ^ (u - 1) * (1 - (y : ℂ)) ^ (v - 1)

/-- The integrand of the power-substituted Beta integral. -/
noncomputable def powBetaFun (p : ℝ) (a b : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (a - 1) * (1 - ((x ^ p : ℝ) : ℂ)) ^ (b - 1)

theorem betaFun_comp_rpow {p : ℝ} (hp : 0 < p) (a b : ℂ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |p * x ^ (p - 1)| • betaFun (a / p) b (x ^ p) = p * powBetaFun p a b x := by
  unfold betaFun powBetaFun
  exact jacobian_rpow hp hx.1 _ _

theorem setIntegral_Ioo_eq_intervalIntegral (f : ℝ → ℂ) :
    ∫ x in Ioo (0 : ℝ) 1, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem integrableOn_betaFun {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    IntegrableOn (betaFun u v) (Ioo 0 1) :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (betaIntegral_convergent hu hv))

/-- Integrability of the power-substituted Beta integrand. -/
theorem integrableOn_powBetaFun {p : ℝ} (hp : 0 < p) {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (powBetaFun p a b) (Ioo 0 1) := by
  have hau : 0 < (a / p).re := by
    rw [div_ofReal_re]; exact div_pos ha hp
  have h := integrableOn_betaFun hau hb
  rw [← image_rpow_Ioo hp, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    hasDerivWithinAt_rpow_Ioo (injOn_rpow_Ioo hp)] at h
  have h' : IntegrableOn (fun x ↦ (p : ℂ)⁻¹ * (|p * x ^ (p - 1)| • betaFun (a / p) b (x ^ p)))
      (Ioo 0 1) := h.const_mul _
  refine h'.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
  simp only
  rw [betaFun_comp_rpow hp a b hx, ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr hp.ne'),
    one_mul]

/-- For `p > 0`, `re a > 0` and `re b > 0`, the integrand `x^{a−1}(1 − x^p)^{b−1}` is interval
integrable on `[0, 1]`. -/
theorem intervalIntegrable_cpow_mul_one_sub_rpow {p : ℝ} (hp : 0 < p) {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) :
    IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (a - 1) * (1 - ((x ^ p : ℝ) : ℂ)) ^ (b - 1))
      volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (integrableOn_powBetaFun hp ha hb)

/-- The change of variables `x = t^{1/p}` in the Beta integral, with **no** convergence
hypothesis: both sides are Bochner integrals related by the substitution, so outside the range
`re a, re b > 0` they are both the junk value `0`. Use `integral_cpow_mul_one_sub_rpow`, which
takes the convergence hypotheses and certifies integrability. -/
theorem integral_cpow_mul_one_sub_rpow' {p : ℝ} (hp : 0 < p) (a b : ℂ) :
    ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (a - 1) * (1 - ((x ^ p : ℝ) : ℂ)) ^ (b - 1)
      = betaIntegral (a / p) b / p := by
  have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hasDerivWithinAt_rpow_Ioo (injOn_rpow_Ioo hp) (betaFun (a / p) b)
  rw [image_rpow_Ioo hp, setIntegral_congr_fun measurableSet_Ioo
    (fun x hx ↦ betaFun_comp_rpow hp a b hx), MeasureTheory.integral_const_mul,
    setIntegral_Ioo_eq_intervalIntegral, setIntegral_Ioo_eq_intervalIntegral] at h
  have hb : betaIntegral (a / p) b = ∫ x in (0 : ℝ)..1, betaFun (a / p) b x := rfl
  rw [hb, h, mul_div_cancel_left₀ _ hp']
  rfl

/-- **The power substitution in the Beta integral**: for `p > 0` and
`re a, re b > 0`, the integrand is interval integrable on `[0, 1]` and
`∫₀¹ x^{a−1}(1 − x^p)^{b−1} dx = B(a/p, b)/p`.

v3: beyond (cf. l. 6876–6879) -/
theorem integral_cpow_mul_one_sub_rpow {p : ℝ} (hp : 0 < p) {a b : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) :
    IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (a - 1) * (1 - ((x ^ p : ℝ) : ℂ)) ^ (b - 1))
        volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (a - 1) * (1 - ((x ^ p : ℝ) : ℂ)) ^ (b - 1)
        = betaIntegral (a / p) b / p :=
  ⟨intervalIntegrable_cpow_mul_one_sub_rpow hp ha hb, integral_cpow_mul_one_sub_rpow' hp a b⟩

/-- The case `p = n` of `integral_cpow_mul_one_sub_rpow'`, with a natural power (no convergence
hypothesis: both sides vanish together outside `re a, re b > 0`). -/
theorem integral_cpow_mul_one_sub_pow {n : ℕ} (hn : 0 < n) (a b : ℂ) :
    ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (a - 1) * (1 - (x : ℂ) ^ n) ^ (b - 1)
      = betaIntegral (a / n) b / n := by
  have h := integral_cpow_mul_one_sub_rpow' (p := n) (by exact_mod_cast hn) a b
  simp only [ofReal_natCast] at h
  rw [← h]
  refine intervalIntegral.integral_congr (fun x _ ↦ ?_)
  simp only [Real.rpow_natCast, ofReal_pow]

/-! ### The Mellin integral `∫₀^∞ u^{s−1}/(1 + u) du = π / sin πs` -/

/-- The substitution `u = v/(1 − v)` maps `(0, 1)` onto `(0, ∞)`. -/
theorem image_div_one_sub : (fun v : ℝ ↦ v / (1 - v)) '' Ioo 0 1 = Ioi 0 := by
  ext u
  simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
    exact div_pos hv0 (by linarith)
  · intro hu
    refine ⟨u / (1 + u), ⟨div_pos hu (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
      ?_⟩
    have h1 : (1 : ℝ) + u ≠ 0 := by linarith
    field_simp
    ring

theorem hasDerivWithinAt_div_one_sub (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun v : ℝ ↦ v / (1 - v)) (1 / (1 - v) ^ 2) (Ioo 0 1) v := by
  have h1 : (1 : ℝ) - v ≠ 0 := by linarith [hv.2]
  have := (hasDerivAt_id' v).div ((hasDerivAt_id' v).const_sub 1) h1
  refine (this.congr_deriv ?_).hasDerivWithinAt
  ring

theorem injOn_div_one_sub : InjOn (fun v : ℝ ↦ v / (1 - v)) (Ioo 0 1) := by
  intro x hx y hy hxy
  have h1 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
  have h2 : (1 : ℝ) - y ≠ 0 := by linarith [hy.2]
  simp only at hxy
  field_simp at hxy
  linarith

/-- The Mellin integrand `u^{s−1}/(1 + u)`. -/
noncomputable def mellinFun (s : ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ (s - 1) / (1 + u)

theorem mellinFun_comp {s : ℂ} {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    |1 / (1 - v) ^ 2| • mellinFun s (v / (1 - v)) = betaFun s (1 - s) v := by
  have hv0 := hv.1
  have hw : 0 < 1 - v := by linarith [hv.2]
  unfold mellinFun betaFun
  rw [abs_of_pos (by positivity), Complex.real_smul,
    ofReal_cpow_eq_exp (div_pos hv0 hw), ofReal_cpow_eq_exp hv0,
    show (1 : ℂ) - (v : ℂ) = ((1 - v : ℝ) : ℂ) by push_cast; ring,
    ofReal_cpow_eq_exp hw, Real.log_div hv0.ne' hw.ne']
  push_cast
  set L := (Real.log (1 - v) : ℂ)
  set Lv := (Real.log v : ℂ)
  have hexpL : ((1 - v : ℝ) : ℂ) = exp L := by rw [← ofReal_exp, Real.exp_log hw]
  have hne : ((1 - v : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have e1 : (1 : ℂ) + (v : ℂ) / (1 - (v : ℂ)) = exp (-L) := by
    rw [Complex.exp_neg, ← hexpL]; push_cast at hne ⊢; field_simp; ring
  have e0 : (1 : ℂ) / (1 - (v : ℂ)) ^ 2 = exp (-(2 * L)) := by
    rw [Complex.exp_neg, show 2 * L = L + L by ring, Complex.exp_add, ← hexpL]
    push_cast at hne ⊢; field_simp
  rw [e1, e0, div_eq_mul_inv, ← Complex.exp_neg, neg_neg, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  ring

/-- The substitution `u = v/(1 − v)`; no convergence hypothesis (both sides are junk `0` together
outside `0 < re s < 1`). -/
theorem integral_mellinFun_eq_beta (s : ℂ) :
    ∫ u in Ioi (0 : ℝ), mellinFun s u = betaIntegral s (1 - s) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hasDerivWithinAt_div_one_sub injOn_div_one_sub (mellinFun s)
  rw [image_div_one_sub, setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ mellinFun_comp hv),
    setIntegral_Ioo_eq_intervalIntegral] at h
  exact h

/-- Integrability of `u^{s−1}/(1 + u)` on `(0, ∞)` for `0 < re s < 1`. -/
theorem integrableOn_mellin_one_add {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) / (1 + u)) (Ioi 0) := by
  have h := integrableOn_betaFun hs0 (show 0 < (1 - s).re by simp; linarith)
  change IntegrableOn (mellinFun s) (Ioi 0)
  rw [← image_div_one_sub, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    hasDerivWithinAt_div_one_sub injOn_div_one_sub]
  exact h.congr_fun (fun v hv ↦ (mellinFun_comp hv).symm) measurableSet_Ioo

/-- **The Mellin integral** (App. `app:det`, Route α): for `0 < re s < 1`,
`∫₀^∞ u^{s−1}/(1 + u) du = π / sin(πs)`.

v3: l. 6756–6759 -/
theorem integral_mellin_one_add {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) / (1 + u) = π / sin (π * s) := by
  change ∫ u in Ioi (0 : ℝ), mellinFun s u = _
  rw [integral_mellinFun_eq_beta, ← Gamma_mul_Gamma_one_sub,
    Gamma_mul_Gamma_eq_betaIntegral hs0 (by simp; linarith)]
  simp [Gamma_one]

/-- The genus-one subtraction is the shift `s ↦ s − 1`: for `u > 0`,
`u^{s−1}(1/(1+u) − 1/u) = −u^{(s−1)−1}/(1 + u)`. -/
theorem mellin_sub_eq {s : ℂ} {u : ℝ} (hu : 0 < u) :
    (u : ℂ) ^ (s - 1) * (1 / (1 + u) - 1 / u) = -((u : ℂ) ^ (s - 1 - 1) / (1 + u)) := by
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have h1 : (1 : ℂ) + u ≠ 0 := by
    rw [show (1 : ℂ) + u = ((1 + u : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.mpr (by linarith)
  conv_lhs => rw [show s - 1 = (s - 1 - 1) + 1 by ring, cpow_add _ _ hu', cpow_one]
  generalize (u : ℂ) ^ (s - 1 - 1) = w
  field_simp
  ring

/-- Integrability of the genus-one subtracted integrand for `1 < re s < 2`. -/
theorem integrableOn_mellin_one_add_sub {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re < 2) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * (1 / (1 + u) - 1 / u)) (Ioi 0) := by
  have h := (integrableOn_mellin_one_add (s := s - 1) (by simp; linarith) (by simp; linarith)).neg
  exact h.congr_fun (fun u hu ↦ (mellin_sub_eq hu).symm) measurableSet_Ioi

/-- **The genus-one continuation of the Mellin integral** (App. `app:det`, Route α,
used at `ρ = 5/4`): for `1 < re s < 2`,
`∫₀^∞ u^{s−1}(1/(1+u) − 1/u) du = π / sin(πs)`.

v3-note: The Mellin constant in eq:app-lindelof only; the Lindelöf asymptotic itself is not
formalised.

v3: l. 6756–6759; eq:app-lindelof, l. 6761 -/
theorem integral_mellin_one_add_sub {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re < 2) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * (1 / (1 + u) - 1 / u) = π / sin (π * s) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ mellin_sub_eq hu),
      MeasureTheory.integral_neg,
    integral_mellin_one_add (by simp; linarith) (by simp; linarith),
    show (π : ℂ) * (s - 1) = π * s - π by ring, Complex.sin_sub_pi]
  rw [div_neg, neg_neg]

/-- The value at `ρ = 5/4` used in App. `app:det` (eq. `eq:app-lindelof`):
`∫₀^∞ u^{1/4}(1/(1+u) − 1/u) du = π / sin(5π/4) = −π√2`.

v3-note: The Mellin constant in eq:app-lindelof only; the Lindelöf asymptotic itself is not
formalised.

v3: eq:app-lindelof, l. 6761 -/
theorem integral_mellin_five_quarters :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((5 / 4 : ℂ) - 1) * (1 / (1 + u) - 1 / u)
      = -(π * Real.sqrt 2 : ℝ) := by
  rw [integral_mellin_one_add_sub (by norm_num) (by norm_num)]
  have hs : Complex.sin (π * (5 / 4 : ℂ)) = ((Real.sin (5 * π / 4) : ℝ) : ℂ) := by
    rw [ofReal_sin]; push_cast; ring_nf
  have h54 : Real.sin (5 * π / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 5 * π / 4 = π / 4 + π by ring, Real.sin_add_pi, Real.sin_pi_div_four]
  rw [hs, h54]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  push_cast
  rw [div_eq_iff (by simp)]
  linear_combination (-(π : ℂ) / 2) * this

/-! ### `B(s, 1/2) B(s + 1/2, 1/2) = π / s` -/

/-- **The general form of the Beta identity** `B(1/4,1/2)B(3/4,1/2) = 4π`: for `re s > 0`,
`B(s, 1/2) · B(s + 1/2, 1/2) = π / s`.

v3: beyond (cf. l. 6883–6884) -/
theorem betaIntegral_mul_betaIntegral_half {s : ℂ} (hs : 0 < s.re) :
    betaIntegral s (1 / 2) * betaIntegral (s + 1 / 2) (1 / 2) = π / s := by
  have hh : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hs2 : 0 < (s + 1 / 2).re := by simp; linarith
  have h1 := Gamma_mul_Gamma_eq_betaIntegral hs hh
  have h2 := Gamma_mul_Gamma_eq_betaIntegral hs2 hh
  have hG1 : Gamma (s + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos hs2
  have hG2 : Gamma (s + 1 / 2 + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have hhalf : Gamma (1 / 2 : ℂ) ^ 2 = π := by
    rw [Gamma_one_half_eq, ← cpow_natCast, ← cpow_mul]
    · norm_num
    · simp [Complex.log_im, Complex.arg_ofReal_of_nonneg Real.pi_pos.le, Real.pi_pos]
    · simp [Complex.log_im, Complex.arg_ofReal_of_nonneg Real.pi_pos.le, Real.pi_pos.le]
  have hs1 : s + 1 / 2 + 1 / 2 = s + 1 := by ring
  rw [hs1, Gamma_add_one s hs0] at h2 hG2
  have hB1 : betaIntegral s (1 / 2) = Gamma s * Gamma (1 / 2) / Gamma (s + 1 / 2) := by
    rw [eq_div_iff hG1, h1]; ring
  have hB2 : betaIntegral (s + 1 / 2) (1 / 2)
      = Gamma (s + 1 / 2) * Gamma (1 / 2) / (s * Gamma s) := by
    rw [eq_div_iff hG2, h2]; ring
  rw [hB1, hB2, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hG1 hG2) hs0]
  linear_combination s * Gamma s * Gamma (s + 1 / 2) * hhalf

end K3Atoms.BetaMellin
