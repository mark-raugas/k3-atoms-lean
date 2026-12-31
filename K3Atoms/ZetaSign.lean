module

public import Mathlib

/-!
# The sign in the zeta-normalised determinant (finite model)

Supports, in arXiv:2608.12191 (v3), the sign in eq. `eq:det-zetanorm`
(v3: eq:det-zetanorm, l. 5022):
```
  Δ_ζ(a) = e^{−ζ_D'(0) + a ζ_D(1)} ∏_ρ (1 + a/λ_ρ) e^{−a/λ_ρ}
```

The genus-one canonical product has logarithmic
derivative `0` at `a = 0`, so `Δ_ζ'(0)/Δ_ζ(0) = +ζ_D(1)`; κ₁ = D'(0)/D(0) − ζ_D(1)
(v3: l. 5041–5042) uses the same sign.

## Main definitions

* `canonProd`: the genus-one canonical product of a finite family.
* `zetaF`, `detZeta`: the finite zeta function and zeta-regularised determinant.

## Main results

* `detZeta_eq`: eq. `eq:det-zetanorm` for a finite family, with sign `+ a ζ(1)`.
* `logDeriv_canonProd_zero`, `logDeriv_zetanorm_zero`: the logarithmic derivatives at `a = 0`.
* `wrong_sign_forces_zeta_one_zero`: the opposite sign fails unless `ζ(1) = 0`.

## Implementation notes

Everything here is for a **finite** family `λ_i ≠ 0`, where every step is elementary and
the zeta function `ζ(s) = ∑ λ_i^{−s}` is entire: then
`exp(−∂_s|_{s=0} ∑ (λ_i + a)^{−s}) = ∏ (λ_i + a) = e^{−ζ'(0) + a ζ(1)} ∏ (1 + a/λ_i) e^{−a/λ_i}`
exactly (`detZeta_eq`), and the opposite sign `−a ζ(1)` fails unless `ζ(1) = 0`
(`wrong_sign_forces_zeta_one_zero`).

The infinite case (zeta regularisation, meromorphic continuation, `ζ_D` regular at
`s = 0, 1`) is not formalized, and the finite model does not prove it. What it isolates
is the step that fixes the sign: the canonical product has logarithmic derivative `0` at
`a = 0` (`logDeriv_canonProd_zero`; the same computation applies factor by factor to
the convergent infinite genus-one product), so the logarithmic derivative at `0` of the
right side equals the coefficient of `a` in the exponent (`logDeriv_zetanorm_zero`), and
it must equal `ζ(1)`.

## References

* arXiv:2608.12191 (v3), eq. `eq:det-zetanorm`
-/

@[expose] public section

open Complex Finset

namespace K3Atoms.ZetaSign

variable {ι : Type*} (S : Finset ι) (lam : ι → ℂ)

/-- The genus-one (Weierstrass) canonical product `∏ (1 + a/λ_i) e^{−a/λ_i}`.

v3: eq:det-zetanorm, l. 5022 -/
noncomputable def canonProd (a : ℂ) : ℂ := ∏ i ∈ S, (1 + a / lam i) * exp (-(a / lam i))

/-- Finite zeta function `ζ(s) = ∑ λ_i^{−s}` (principal branch). -/
noncomputable def zetaF (s : ℂ) : ℂ := ∑ i ∈ S, lam i ^ (-s)

/-- Finite zeta-regularised determinant `Δ_ζ(a) = exp(−∂_s|_{s=0} ∑ (λ_i + a)^{−s})`.

v3: eq:det-zetanorm, l. 5022 -/
noncomputable def detZeta (a : ℂ) : ℂ :=
  exp (-deriv (fun s : ℂ ↦ ∑ i ∈ S, (lam i + a) ^ (-s)) (0 : ℂ))

variable {S lam}

theorem canonProd_zero : canonProd S lam 0 = 1 := by
  simp [canonProd]

/-- Each factor `(1 + a/λ) e^{−a/λ}` has derivative `0` at `a = 0`. -/
theorem hasDerivAt_factor (l : ℂ) :
    HasDerivAt (fun a : ℂ ↦ (1 + a / l) * exp (-(a / l))) 0 0 := by
  have h1 : HasDerivAt (fun a : ℂ ↦ 1 + a / l) (1 / l) 0 :=
    ((hasDerivAt_id (0 : ℂ)).div_const l).const_add 1
  have h2 : HasDerivAt (fun a : ℂ ↦ exp (-(a / l))) (exp (-(0 / l)) * (-(1 / l))) 0 :=
    (((hasDerivAt_id (0 : ℂ)).div_const l).neg).cexp
  convert h1.mul h2 using 1
  simp

/-- The canonical product has derivative `0` at `a = 0`. -/
theorem hasDerivAt_canonProd : HasDerivAt (fun a ↦ canonProd S lam a) 0 0 := by
  classical
  have := HasDerivAt.fun_finsetProd (u := S) (x := (0 : ℂ))
    (f := fun i a ↦ (1 + a / lam i) * exp (-(a / lam i))) (f' := fun _ ↦ 0)
    (fun i _ ↦ hasDerivAt_factor (lam i))
  unfold canonProd
  simpa using this

/-- The logarithmic derivative of the canonical product at `a = 0` is `0`.

v3: l. 5029–5031 -/
theorem logDeriv_canonProd_zero : logDeriv (canonProd S lam) 0 = 0 := by
  rw [logDeriv_apply, show canonProd S lam = fun a ↦ canonProd S lam a from rfl,
    hasDerivAt_canonProd.deriv, zero_div]

theorem zetaF_one : zetaF S lam 1 = ∑ i ∈ S, (lam i)⁻¹ := by
  simp [zetaF, cpow_neg_one]

theorem hasDerivAt_zetaF (hlam : ∀ i ∈ S, lam i ≠ 0) (s : ℂ) :
    HasDerivAt (zetaF S lam) (∑ i ∈ S, -(lam i ^ (-s) * log (lam i))) s := by
  have := HasDerivAt.fun_sum (u := S) (x := s) (A := fun i t ↦ lam i ^ (-t))
    (A' := fun i ↦ lam i ^ (-s) * log (lam i) * (-1))
    (fun i hi ↦ ((hasDerivAt_id s).neg).const_cpow (Or.inl (hlam i hi)))
  rw [show zetaF S lam = fun y ↦ ∑ i ∈ S, lam i ^ (-y) from rfl]
  convert this using 1
  exact sum_congr rfl fun i _ ↦ by ring

/-- `ζ'(0) = −∑ log λ_i`. -/
theorem deriv_zetaF_zero (hlam : ∀ i ∈ S, lam i ≠ 0) :
    deriv (zetaF S lam) 0 = -∑ i ∈ S, log (lam i) := by
  rw [(hasDerivAt_zetaF hlam 0).deriv]
  simp [sum_neg_distrib]

/-- The finite product identity behind the sign:
`∏ (1 + a/λ_i) = e^{a ∑ 1/λ_i} ∏ (1 + a/λ_i) e^{−a/λ_i}`. -/
theorem prod_eq_exp_mul_canonProd (a : ℂ) :
    ∏ i ∈ S, (1 + a / lam i) = exp (a * ∑ i ∈ S, (lam i)⁻¹) * canonProd S lam a := by
  rw [canonProd, mul_sum, exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have h0 : a * (lam i)⁻¹ + -(a / lam i) = 0 := by ring
  rw [mul_left_comm, ← Complex.exp_add, h0, Complex.exp_zero, mul_one]

/-- The zeta-normalised form, exact for every `a`:
`∏ (λ_i + a) = e^{−ζ'(0) + a ζ(1)} ∏ (1 + a/λ_i) e^{−a/λ_i}` (sign `+ a ζ(1)`).

v3: eq:det-zetanorm, l. 5022 -/
theorem prod_eq_zetanorm (hlam : ∀ i ∈ S, lam i ≠ 0) (a : ℂ) :
    ∏ i ∈ S, (lam i + a)
      = exp (-deriv (zetaF S lam) 0 + a * zetaF S lam 1) * canonProd S lam a := by
  rw [deriv_zetaF_zero hlam, zetaF_one, neg_neg, Complex.exp_add, mul_assoc,
    ← prod_eq_exp_mul_canonProd, exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [exp_log (hlam i hi)]
  field_simp [hlam i hi]

/-- `∂_s|_{s=0} ∑ (λ_i + a)^{−s} = −∑ log(λ_i + a)`, hence `Δ_ζ(a) = ∏ (λ_i + a)` when no
`λ_i + a` vanishes.

v3: eq:det-zetanorm, l. 5022 -/
theorem detZeta_eq_prod (a : ℂ) (ha : ∀ i ∈ S, lam i + a ≠ 0) :
    detZeta S lam a = ∏ i ∈ S, (lam i + a) := by
  have h := hasDerivAt_zetaF (S := S) (lam := fun i ↦ lam i + a) ha 0
  have hfun : (fun s ↦ ∑ i ∈ S, (lam i + a) ^ (-s)) = zetaF S (fun i ↦ lam i + a) := rfl
  rw [detZeta, hfun, h.deriv]
  simp only [neg_zero, cpow_zero, one_mul, sum_neg_distrib, neg_neg, exp_sum]
  exact prod_congr rfl fun i hi ↦ exp_log (ha i hi)

/-- **eq. `eq:det-zetanorm`, finite model.**
`Δ_ζ(a) = e^{−ζ'(0) + a ζ(1)} ∏ (1 + a/λ_i) e^{−a/λ_i}`.

v3: eq:det-zetanorm, l. 5022; l. 5029–5032 -/
theorem detZeta_eq (hlam : ∀ i ∈ S, lam i ≠ 0) (a : ℂ) (ha : ∀ i ∈ S, lam i + a ≠ 0) :
    detZeta S lam a
      = exp (-deriv (zetaF S lam) 0 + a * zetaF S lam 1) * canonProd S lam a := by
  rw [detZeta_eq_prod a ha, prod_eq_zetanorm hlam]

/-- `Δ_ζ'(0)/Δ_ζ(0) = +ζ(1)`, computed from the zeta-normalised form.

v3: l. 5029–5031 -/
theorem logDeriv_zetanorm_zero :
    logDeriv (fun a ↦ exp (-deriv (zetaF S lam) 0 + a * zetaF S lam 1) * canonProd S lam a) 0
      = zetaF S lam 1 := by
  set c := -deriv (zetaF S lam) 0
  set z := zetaF S lam 1
  have he : HasDerivAt (fun a : ℂ ↦ exp (c + a * z)) (exp (c + 0 * z) * (1 * z)) 0 :=
    (((hasDerivAt_id (0 : ℂ)).mul_const z).const_add c).cexp
  have hp := he.fun_mul (hasDerivAt_canonProd (S := S) (lam := lam))
  rw [logDeriv_apply, hp.deriv, canonProd_zero]
  have : exp (c + 0 * z) ≠ 0 := exp_ne_zero _
  field_simp
  simp

/-- With the opposite sign the identity would force `ζ(1) = 0`: if
`∏ (λ_i + a) = e^{−ζ'(0) − a ζ(1)} ∏ (1 + a/λ_i) e^{−a/λ_i}` for all `a`, then `ζ(1) = 0`.

v3: beyond (cf. eq:det-zetanorm, l. 5022) -/
theorem wrong_sign_forces_zeta_one_zero (hlam : ∀ i ∈ S, lam i ≠ 0)
    (h : ∀ a, ∏ i ∈ S, (lam i + a)
      = exp (-deriv (zetaF S lam) 0 - a * zetaF S lam 1) * canonProd S lam a) :
    zetaF S lam 1 = 0 := by
  set c := -deriv (zetaF S lam) 0
  set z := zetaF S lam 1
  -- derivative at 0 of the true right-hand side, `+ a z`
  have hplus : ∀ a, ∏ i ∈ S, (lam i + a) = exp (c + a * z) * canonProd S lam a :=
    prod_eq_zetanorm hlam
  have he1 : HasDerivAt (fun a : ℂ ↦ exp (c + a * z)) (exp (c + 0 * z) * (1 * z)) 0 :=
    (((hasDerivAt_id (0 : ℂ)).mul_const z).const_add c).cexp
  have he2 : HasDerivAt (fun a : ℂ ↦ exp (c - a * z)) (exp (c - 0 * z) * (-(1 * z))) 0 :=
    (((hasDerivAt_id (0 : ℂ)).mul_const z).const_sub c).cexp
  have d1 := (he1.fun_mul (hasDerivAt_canonProd (S := S) (lam := lam))).deriv
  have d2 := (he2.fun_mul (hasDerivAt_canonProd (S := S) (lam := lam))).deriv
  have hfun : (fun a ↦ exp (c + a * z) * canonProd S lam a)
      = (fun a ↦ exp (c - a * z) * canonProd S lam a) := by
    funext a; rw [← hplus a, h a]
  rw [hfun, d2, canonProd_zero] at d1
  have hne : exp c ≠ 0 := exp_ne_zero _
  simp only [zero_mul, add_zero, sub_zero, one_mul, mul_one, mul_zero] at d1
  have : exp c * (2 * z) = 0 := by linear_combination -d1
  simpa [hne] using this

end K3Atoms.ZetaSign
