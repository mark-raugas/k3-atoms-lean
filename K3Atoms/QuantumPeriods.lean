module

public import Mathlib

/-!
# Quantum periods of the cubic oscillator: the Z₂ and Z₄ reductions

Supports §`subsec:det-qp` (v3: subsec:det-qp, l. 4701) of arXiv:2608.12191:

* the Riccati/WKB recursion `Q₀ = ħ P' + P²`, `s₂ = Q₀''/(8 Q₀^{3/2}) − 5 Q₀'²/(32 Q₀^{5/2})`
  (v3: l. 4703–4710);
* eq. `eq:det-Z2red` (v3: eq:det-Z2red, l. 4728): `Z₂ = (a²/(4Δ)) A − (9b/(8Δ)) B`;
* the `Z₄` reduction (v3: l. 5258–5262):
  `Δ³ α₄ = −(63/640) a b (788 a³ − 2457 b²)`, `Δ³ β₄ = −(21/320) a² (308 a³ − 5697 b²)`;
* the footnote (v3: l. 5263–5271) comparing the coefficient `2457` of `b²` in `α₄` with the
  value `2467` in Ito–Mariño–Shu (A.21): only `2457` admits a certificate.

Conventions: `Q = x³ + a x + b`, `y² = Q`, `Δ = 4a³ + 27b²`, and
`s_n = N_n / y^{3n−1}` for `n ≥ 1` with `N_n ∈ K[x]`.

## Main definitions

* `cubic`, `disc`: the cubic `Q` and its discriminant `Δ`;
* `gdOp`: the Griffiths–Dwork operator;
* `N1`–`N4`, `wkb`: the WKB coefficients;
* `P2`, `P4`, `alpha2`, `beta2`, `alpha4`, `beta4`: the certificate data and coefficients.

## Main results

1. *Riccati recursion* (`N1_eq`, `riccati_N2`, `riccati_N3`, `riccati_N4`): the
   explicit `N₁, …, N₄` satisfy the polynomial form of the WKB recursion
   `2 N_n = −(N_{n−1}' Q − ((3n−4)/2) N_{n−1} Q') − ∑_{i=1}^{n−1} N_i N_{n−i}`,
   over any field of characteristic zero.
2. *Griffiths–Dwork certificates* (`Z2_certificate`, `Z4_certificate`):
   `Δ N₂ = (α₂ + β₂ x) Q² + P₂' Q − (3/2) P₂ Q'` and
   `Δ³ N₄ = (α₄ + β₄ x) Q⁵ + P₄' Q − (9/2) P₄ Q'` as polynomial identities, with `P₂'`, `P₄'`
   the formal derivatives (`Polynomial.derivative`); `derivative_P2`, `derivative_P4` check
   the explicit derivatives `dP₂`, `dP₄` of the generated data against them.
3. *Uniqueness* (`gd_unique_Z2`, `gd_unique_Z4`): if `Δ ≠ 0`, the form
   `(α + β x) dx/y` is exact as `d(R/y^e)` only when `α = β = 0`. Hence the
   coefficients of the reduction are forced (`Z2_coeffs_unique`,
   `Z4_coeffs_unique`), and the IMS value `2467` admits no certificate whenever
   `Δ ≠ 0` and `a b ≠ 0` (`Z4_no_certificate_2467`). On the symmetric slice `b = 0`:
   `Z₂ = A/(16a)` and `Z₄ = −(1617/5120) a^{−4} B` at the level of coefficients
   (`Z2_symmetric_slice`, `Z4_symmetric_slice`) (v3: l. 4796; l. 5272–5274); the
   period-level statements are `Periods.Z2_slice_period`, `Periods.Z4_slice_period`.
   Uniqueness is relative to the Griffiths–Dwork ansatz (exact part `d(R/y^e)` with `R`
   polynomial), not the cohomological independence of `dx/y`, `x dx/y`.
4. *Real analysis* (`wkb_riccati_*`, `Z2_exact_form`, `Z4_exact_form`): for real
   `a, b` and `x` with `Q(x) > 0`, the functions `s_n = N_n/√Q^{3n−1}` satisfy the
   Riccati recursion order by order through `ħ⁴` with genuine derivatives
   (`deriv`), and `Δ s₂ = (α₂ + β₂ x)/y + d/dx(P₂/y³)`,
   `Δ³ s₄ = (α₄ + β₄ x)/y + d/dx(P₄/y⁹)` pointwise.

## Implementation notes

### The period-level statements (companion modules)

These identities of forms are turned into identities of periods elsewhere in the library:
`Periods.Z2_period`, `Periods.Z4_period` give `Δ ∮_γ s₂ = α₂ ∮_γ dz/y + β₂ ∮_γ z dz/y` and
its `Z₄` analogue for every holomorphic branch `y` of `√Q` and every closed `C¹` path `γ`;
`RealPeriods` and `PeriodLink` construct explicit cycles on the real three-root locus, express
`A`, `B` on them as real integrals over the segments between the roots, and prove
eq. `eq:det-Z2red` in the paper's form (`PeriodLink.Z2red_paper`) and `A = 2∂_b Z₀`,
`B = 2∂_a Z₀`; `LegendrePeriods` evaluates the periods by complete elliptic integrals and
proves eq. `eq:app-symp`. Not formalized: that the two cycles form a basis of the homology of
the elliptic curve.

The polynomial data were produced by `scripts/gen_qp_data.py` (sympy) and
`scripts/fill_qp_template.py`; nothing from sympy is trusted, every identity is
re-proved here.

## References

* arXiv:2608.12191 (v3), §`subsec:det-qp`, eq. `eq:det-Z2red`
* Ito–Mariño–Shu, (A.21)
-/

@[expose] public section

open Polynomial

namespace K3Atoms.QuantumPeriods

section Defs

variable {K : Type*} [Field K]

/-- The cubic `Q = x³ + a x + b`.

v3: l. 4254 -/
noncomputable def cubic (a b : K) : K[X] := X ^ 3 + C a * X + C b

/-- The discriminant `Δ = 4a³ + 27b²` (paper's normalisation).

v3: l. 4263 -/
def disc (a b : K) : K := 4 * a ^ 3 + 27 * b ^ 2

/-- Griffiths–Dwork operator: `d(R / y^e) = gdOp e R / y^(e+2)` where `y² = Q`. -/
noncomputable def gdOp (a b e : K) (R : K[X]) : K[X] :=
  derivative R * cubic a b - C (e / 2) * R * derivative (cubic a b)

/-- `s₁ = N₁ / y²`. -/
noncomputable def N1 (a : K) : K[X] :=
        C (-3/4) * X ^ 2
    + C (-a/4)

/-- `s₂ = N₂ / y⁵`. -/
noncomputable def N2 (a b : K) : K[X] :=
        C (-21/32) * X ^ 4
    + C (-3*a/16) * X ^ 2
    + C (3*b/4) * X
    + C (-5*a^2/32)

/-- `s₃ = N₃ / y⁸`. -/
noncomputable def N3 (a b : K) : K[X] :=
        C (-105/64) * X ^ 6
    + C (-21*a/64) * X ^ 4
    + C (69*b/16) * X ^ 3
    + C (-51*a^2/64) * X ^ 2
    + C (15*a*b/16) * X
    + C (-3*(5*a^3 + 8*b^2)/64)

/-- `s₄ = N₄ / y¹¹`. -/
noncomputable def N4 (a b : K) : K[X] :=
        C (-13041/2048) * X ^ 8
    + C (-231*a/512) * X ^ 6
    + C (3591*b/128) * X ^ 5
    + C (-4899*a^2/1024) * X ^ 4
    + C (633*a*b/64) * X ^ 3
    + C (-3*(445*a^3 + 1584*b^2)/512) * X ^ 2
    + C (327*a^2*b/128) * X
    + C (-a*(1105*a^3 + 2688*b^2)/2048)

/-- Primitive for the `Z₂` reduction: `Δ s₂ dx = (α₂ + β₂ x) dx/y + d(P₂/y³)`. -/
noncomputable def P2 (a b : K) : K[X] :=
        C (9*b/4) * X ^ 5
    + C (a^2/2) * X ^ 4
    + C (15*a*b/4) * X ^ 3
    + C ((28*a^3 + 171*b^2)/16) * X ^ 2
    + C (2*a^2*b) * X
    + C (a*(20*a^3 + 207*b^2)/48)

/-- The derivative of `P₂` as supplied by the sympy certificate. -/
noncomputable def dP2 (a b : K) : K[X] :=
        C (45*b/4) * X ^ 4
    + C (2*a^2) * X ^ 3
    + C (45*a*b/4) * X ^ 2
    + C ((28*a^3 + 171*b^2)/8) * X
    + C (2*a^2*b)

/-- Primitive for the `Z₄` reduction: `Δ³ s₄ dx = (α₄ + β₄ x) dx/y + d(P₄/y⁹)`. -/
noncomputable def P4 (a b : K) : K[X] :=
        C (21*a^2*(308*a^3 - 5697*b^2)/160) * X ^ 14
    + C (63*a*b*(-788*a^3 + 2457*b^2)/320) * X ^ 13
    + C (49*a^3*(308*a^3 - 5697*b^2)/80) * X ^ 12
    + C (-21*a^2*b*(1892*a^3 + 4995*b^2)/80) * X ^ 11
    + C (63*a*(1760*a^6 - 36044*a^3*b^2 + 10881*b^4)/320) * X ^ 10
    + C (-7*a^3*b*(10892*a^3 + 205713*b^2)/160) * X ^ 9
    + C (21*a^2*(4720*a^6 - 117768*a^3*b^2 + 16443*b^4)/320) * X ^ 8
    + C (189*a*b*(-8*a^6 - 12842*a^3*b^2 + 3105*b^4)/160) * X ^ 7
    + C (7*(135616*a^9 - 2355216*a^6*b^2 - 297108*a^3*b^4 + 12223143*b^6)/5120) * X ^ 6
    + C (21*a^2*b*(2980*a^6 - 167789*a^3*b^2 + 51624*b^4)/320) * X ^ 5
    + C (21*a*(7360*a^9 - 156432*a^6*b^2 - 2247468*a^3*b^4 + 1592217*b^6)/5120) * X ^ 4
    + C (-b*(93120*a^9 + 7534288*a^6*b^2 + 28212732*a^3*b^4 + 55092717*b^6)/1280) * X ^ 3
    + C (3*a^2*(43200*a^9 + 1025328*a^6*b^2 - 786428*a^3*b^4 + 16999497*b^6)/5120) * X ^ 2
    + C (-3*a*b*(13760*a^9 + 257136*a^6*b^2 + 2886468*a^3*b^4 + 3508353*b^6)/1280) * X
    + C ((353600*a^12 + 7690320*a^9*b^2 + 59579676*a^6*b^4 + 156252159*a^3*b^6 + 182815704*b^8)/46080)

/-- The derivative of `P₄` as supplied by the sympy certificate. -/
noncomputable def dP4 (a b : K) : K[X] :=
        C (147*a^2*(308*a^3 - 5697*b^2)/80) * X ^ 13
    + C (819*a*b*(-788*a^3 + 2457*b^2)/320) * X ^ 12
    + C (147*a^3*(308*a^3 - 5697*b^2)/20) * X ^ 11
    + C (-231*a^2*b*(1892*a^3 + 4995*b^2)/80) * X ^ 10
    + C (63*a*(55*a^6 - 9011*a^3*b^2/8 + 10881*b^4/32)) * X ^ 9
    + C (-63*a^3*b*(10892*a^3 + 205713*b^2)/160) * X ^ 8
    + C (21*a^2*(118*a^6 - 14721*a^3*b^2/5 + 16443*b^4/40)) * X ^ 7
    + C (1323*a*b*(-8*a^6 - 12842*a^3*b^2 + 3105*b^4)/160) * X ^ 6
    + C (21*(135616*a^9 - 2355216*a^6*b^2 - 297108*a^3*b^4 + 12223143*b^6)/2560) * X ^ 5
    + C (21*a^2*b*(2980*a^6 - 167789*a^3*b^2 + 51624*b^4)/64) * X ^ 4
    + C (21*a*(7360*a^9 - 156432*a^6*b^2 - 2247468*a^3*b^4 + 1592217*b^6)/1280) * X ^ 3
    + C (-3*b*(93120*a^9 + 7534288*a^6*b^2 + 28212732*a^3*b^4 + 55092717*b^6)/1280) * X ^ 2
    + C (3*a^2*(43200*a^9 + 1025328*a^6*b^2 - 786428*a^3*b^4 + 16999497*b^6)/2560) * X
    + C (-3*a*b*(13760*a^9 + 257136*a^6*b^2 + 2886468*a^3*b^4 + 3508353*b^6)/1280)

/-- `Δ Z₂ = α₂ A + β₂ B` (eq. `det-Z2red`).

v3: eq:det-Z2red, l. 4728 -/
def alpha2 (a _b : K) : K := a ^ 2 / 4
/-- `Δ Z₂ = α₂ A + β₂ B` (eq. `det-Z2red`).

v3: eq:det-Z2red, l. 4728 -/
def beta2 (_a b : K) : K := -(9 / 8) * b

/-- `Δ³ α₄` as printed in the paper: coefficient `2457`.

v3: l. 5258–5262 -/
def alpha4 (a b : K) : K := -(63 / 640) * a * b * (788 * a ^ 3 - 2457 * b ^ 2)
/-- `Δ³ β₄`.

v3: l. 5258–5262 -/
def beta4 (a b : K) : K := -(21 / 320) * a ^ 2 * (308 * a ^ 3 - 5697 * b ^ 2)
/-- The value printed in Ito–Mariño–Shu (A.21): coefficient `2467`.

v3: l. 5263–5265 -/
def alpha4IMS (a b : K) : K := -(63 / 640) * a * b * (788 * a ^ 3 - 2467 * b ^ 2)

end Defs

section Algebra

variable {K : Type*} [Field K] (a b : K)

theorem derivative_cubic : derivative (cubic a b) = C 3 * X ^ 2 + C a := by
  rw [cubic]
  simp only [derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_C, add_zero]
  norm_num

theorem gdOp_eq (e : K) (R : K[X]) : gdOp a b e R =
    derivative R * X ^ 3 + C a * (derivative R * X) + C b * derivative R
    - C (e / 2) * (C 3 * (R * X ^ 2)) - C (e / 2) * (C a * R) := by
  rw [gdOp, derivative_cubic, cubic]
  ring

theorem gdOp_sub (e : K) (R S : K[X]) : gdOp a b e R - gdOp a b e S = gdOp a b e (R - S) := by
  simp only [gdOp, derivative_sub]
  ring

/-- Coefficient of `x^(m+2)` in `R' Q − (e/2) R Q'`. -/
theorem coeff_gdOp_add_two (e : K) (R : K[X]) (m : ℕ) :
    (gdOp a b e R).coeff (m + 2) =
      ((m : K) - 3 * e / 2) * R.coeff m + a * ((m : K) + 2 - e / 2) * R.coeff (m + 2)
        + b * ((m : K) + 3) * R.coeff (m + 3) := by
  have h3 : (derivative R * X ^ 3).coeff (m + 2) = (m : K) * R.coeff m := by
    rcases m with _ | k
    · simp [coeff_mul_X_pow']
    · rw [show k + 1 + 2 = k + 3 by ring, coeff_mul_X_pow, coeff_derivative]; push_cast; ring
  have h1 : (derivative R * X).coeff (m + 2) = R.coeff (m + 2) * ((m : K) + 2) := by
    rw [show m + 2 = (m + 1) + 1 by ring, coeff_mul_X, coeff_derivative]; push_cast; ring
  have h2 : (R * X ^ 2).coeff (m + 2) = R.coeff m := coeff_mul_X_pow R 2 m
  rw [gdOp_eq]
  simp only [coeff_sub, coeff_add, coeff_C_mul, h3, h1, h2, coeff_derivative]
  push_cast
  ring

theorem coeff_gdOp_zero (e : K) (R : K[X]) :
    (gdOp a b e R).coeff 0 = -(a * e / 2) * R.coeff 0 + b * R.coeff 1 := by
  rw [gdOp_eq]
  simp [coeff_derivative, mul_comm]
  ring

theorem coeff_gdOp_one (e : K) (R : K[X]) :
    (gdOp a b e R).coeff 1 = a * (1 - e / 2) * R.coeff 1 + 2 * b * R.coeff 2 := by
  rw [gdOp_eq]
  simp [coeff_derivative, coeff_mul_X_pow']
  ring

/-- If `deg R = d`, the top coefficient of `gdOp e R` is `(d − 3e/2) · lc(R)`; for odd
`e` this never vanishes, so `deg (gdOp e R) = d + 2`. -/
theorem natDegree_le_of_gdOp (e : ℕ) (he : Odd e) (R : K[X]) [CharZero K] (D : ℕ)
    (h : (gdOp a b e R).natDegree ≤ D + 2) : R.natDegree ≤ D := by
  by_contra hd
  replace hd := not_le.mp hd
  have hc := coeff_gdOp_add_two a b e R R.natDegree
  rw [coeff_eq_zero_of_natDegree_lt (by omega),
    coeff_eq_zero_of_natDegree_lt (n := R.natDegree + 2) (by omega),
    coeff_eq_zero_of_natDegree_lt (n := R.natDegree + 3) (by omega)] at hc
  have hR : R ≠ 0 := by rintro rfl; simp at hd
  have hne : ((R.natDegree : K) - 3 * (e : K) / 2) ≠ 0 := by
    intro h0
    have h2 : ((2 * R.natDegree : ℕ) : K) = ((3 * e : ℕ) : K) := by
      push_cast; linear_combination 2 * h0
    have := Nat.cast_injective h2
    obtain ⟨k, rfl⟩ := he
    omega
  have : R.leadingCoeff = 0 := by
    have := hc.symm
    simp only [mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hne
  exact hR (leadingCoeff_eq_zero.mp this)

end Algebra

section Riccati

variable {K : Type*} [Field K] [CharZero K] (a b : K)

/-- Order `ħ¹`: `2 y s₁ = −s₀' = −Q'/(2y)`, i.e. `N₁ = −Q'/4`.

v3: l. 4706 -/
theorem N1_eq : N1 a = C (-1 / 4) * derivative (cubic a b) := by
  apply Polynomial.funext; intro x
  simp [N1, cubic, derivative_pow]
  ring

/-- Order `ħ²` (paper: `s₂ = Q''/(8Q^{3/2}) − 5Q'²/(32Q^{5/2})`).

v3: l. 4704–4710 -/
theorem riccati_N2 : C 2 * N2 a b = -gdOp a b 2 (N1 a) - N1 a * N1 a := by
  apply Polynomial.funext; intro x
  simp [N1, N2, gdOp, cubic, derivative_pow]
  ring

/-- The closed form of `s₂` printed in the paper: `N₂ = (4 Q Q'' − 5 Q'²)/32`.

v3: l. 4707–4710 -/
theorem N2_eq_paper : N2 a b =
    C (1 / 32) * (C 4 * cubic a b * derivative (derivative (cubic a b))
      - C 5 * derivative (cubic a b) ^ 2) := by
  apply Polynomial.funext; intro x
  simp [N2, cubic, derivative_pow]
  ring

/-- Order `ħ³`.

v3: l. 4738–4740 -/
theorem riccati_N3 :
    C 2 * N3 a b = -gdOp a b 5 (N2 a b) - (N1 a * N2 a b + N2 a b * N1 a) := by
  apply Polynomial.funext; intro x
  simp [N1, N2, N3, gdOp, cubic, derivative_pow]
  ring

/-- Order `ħ⁴`.

v3: l. 4738–4740 -/
theorem riccati_N4 :
    C 2 * N4 a b = -gdOp a b 8 (N3 a b)
      - (N1 a * N3 a b + N2 a b * N2 a b + N3 a b * N1 a) := by
  apply Polynomial.funext; intro x
  simp [N1, N2, N3, N4, gdOp, cubic, derivative_pow]
  ring

end Riccati

section Certificates

variable {K : Type*} [Field K] [CharZero K] (a b : K)

/-- The sympy-supplied `dP₂` is the `x`-derivative of `P₂`. -/
theorem derivative_P2 : derivative (P2 a b) = dP2 a b := by
  apply Polynomial.funext; intro x
  simp [P2, dP2, derivative_pow]
  ring

/-- The sympy-supplied `dP₄` is the `x`-derivative of `P₄`. -/
theorem derivative_P4 : derivative (P4 a b) = dP4 a b := by
  apply Polynomial.funext; intro x
  simp [P4, dP4, derivative_pow]
  ring

/-- Griffiths–Dwork certificate for `Z₂` (eq. `det-Z2red`):
`Δ N₂ = (α₂ + β₂ x) Q² + P₂' Q − (3/2) P₂ Q'`, i.e. `Δ s₂ dx = (α₂ + β₂ x) dx/y + d(P₂/y³)`.

v3: eq:det-Z2red, l. 4728; l. 4735–4738 -/
theorem Z2_certificate :
    C (disc a b) * N2 a b
      = (C (alpha2 a b) + C (beta2 a b) * X) * cubic a b ^ 2 + gdOp a b 3 (P2 a b) := by
  apply Polynomial.funext; intro x
  simp [N2, P2, gdOp, cubic, disc, alpha2, beta2, derivative_pow]
  ring

/-- Griffiths–Dwork certificate for `Z₄` with the paper's `2457`:
`Δ³ N₄ = (α₄ + β₄ x) Q⁵ + P₄' Q − (9/2) P₄ Q'`.

v3: l. 4735–4738; l. 5258–5262 -/
theorem Z4_certificate :
    C (disc a b ^ 3) * N4 a b
      = (C (alpha4 a b) + C (beta4 a b) * X) * cubic a b ^ 5 + gdOp a b 9 (P4 a b) := by
  apply Polynomial.funext; intro x
  simp [N4, P4, gdOp, cubic, disc, alpha4, beta4, derivative_pow]
  ring

end Certificates

section Uniqueness

variable {K : Type*} [Field K] [CharZero K] (a b : K)

theorem lhsZ2_expand (α β : K) : (C α + C β * X) * cubic a b ^ 2 =
        C (β) * X ^ 7
    + C (α) * X ^ 6
    + C (2*a*β) * X ^ 5
    + C (2*(a*α + b*β)) * X ^ 4
    + C (a^2*β + 2*α*b) * X ^ 3
    + C (a*(a*α + 2*b*β)) * X ^ 2
    + C (b*(2*a*α + b*β)) * X
    + C (α*b^2) := by
  apply Polynomial.funext; intro x; simp [cubic]; ring

theorem lhsZ4_expand (α β : K) : (C α + C β * X) * cubic a b ^ 5 =
        C (β) * X ^ 16
    + C (α) * X ^ 15
    + C (5*a*β) * X ^ 14
    + C (5*(a*α + b*β)) * X ^ 13
    + C (5*(2*a^2*β + α*b)) * X ^ 12
    + C (10*a*(a*α + 2*b*β)) * X ^ 11
    + C (10*(a^3*β + 2*a*α*b + b^2*β)) * X ^ 10
    + C (10*(a^3*α + 3*a^2*b*β + α*b^2)) * X ^ 9
    + C (5*a*(a^3*β + 6*a*α*b + 6*b^2*β)) * X ^ 8
    + C (5*(a^4*α + 4*a^3*b*β + 6*a*α*b^2 + 2*b^3*β)) * X ^ 7
    + C (a^5*β + 20*a^3*α*b + 30*a^2*b^2*β + 10*α*b^3) * X ^ 6
    + C (a*(a^4*α + 5*a^3*b*β + 30*a*α*b^2 + 20*b^3*β)) * X ^ 5
    + C (5*b*(a^4*α + 2*a^3*b*β + 4*a*α*b^2 + b^3*β)) * X ^ 4
    + C (5*b^2*(2*a^3*α + 2*a^2*b*β + α*b^2)) * X ^ 3
    + C (5*a*b^3*(2*a*α + b*β)) * X ^ 2
    + C (b^4*(5*a*α + b*β)) * X
    + C (α*b^5) := by
  apply Polynomial.funext; intro x; simp [cubic]; ring

/-- If `Δ ≠ 0`, then `(α + β x) dx/y = d(R/y³)` forces `α = β = 0` (within the
Griffiths–Dwork ansatz, `R` polynomial).

v3: l. 4738–4740 -/
theorem gd_unique_Z2 (hΔ : disc a b ≠ 0) (α β : K) (R : K[X])
    (h : (C α + C β * X) * cubic a b ^ 2 = gdOp a b 3 R) : α = 0 ∧ β = 0 := by
  have hdeg : R.natDegree ≤ 5 := by
    apply natDegree_le_of_gdOp a b 3 (by decide) R 5
    rw [Nat.cast_ofNat, ← h, cubic]; compute_degree
  have hz : ∀ n, 5 < n → R.coeff n = 0 := fun n hn ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoef : ∀ m, ((C α + C β * X) * cubic a b ^ 2).coeff m = (gdOp a b 3 R).coeff m :=
    fun m ↦ by rw [h]
  rw [lhsZ2_expand] at hcoef
  have h0 := hcoef 0
  have h1 := hcoef 1
  have h2 := hcoef (0 + 2)
  have h3 := hcoef (1 + 2)
  have h4 := hcoef (2 + 2)
  have h5 := hcoef (3 + 2)
  have h6 := hcoef (4 + 2)
  have h7 := hcoef (5 + 2)
  rw [coeff_gdOp_zero] at h0
  rw [coeff_gdOp_one] at h1
  rw [coeff_gdOp_add_two] at h2 h3 h4 h5 h6 h7
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceAdd, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, one_ne_zero,
    zero_ne_one, add_zero, zero_add] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [hz 6 (by norm_num), hz 7 (by norm_num), hz 8 (by norm_num)] at *
  have hΔ2 : disc a b ^ 2 ≠ 0 := pow_ne_zero _ hΔ
  constructor
  · apply (mul_eq_zero.mp _).resolve_left hΔ2
    unfold disc
    linear_combination (-20*a^3 + 189*b^2) * h0
      + (72*a^2*b) * h1
      + (a*(20*a^3 - 189*b^2)/3) * h2
      + (-2*b*(8*a^3 - 27*b^2)) * h3
      + (a^2*(4*a^3 + 135*b^2)/3) * h4
      + (-8*a*b*(a^3 + 27*b^2)/3) * h5
      + ((20*a^6 + 291*a^3*b^2 + 1296*b^4)/3) * h6
      + (2*a^2*b*(8*a^3 + 81*b^2)/3) * h7
  · apply (mul_eq_zero.mp _).resolve_left hΔ2
    unfold disc
    linear_combination (216*a*b) * h0
      + (28*a^3 - 135*b^2) * h1
      + (-72*a^2*b) * h2
      + (-a*(4*a^3 - 81*b^2)) * h3
      + (4*b*(2*a^3 - 27*b^2)) * h4
      + (-a^2*(4*a^3 + 63*b^2)) * h5
      + (4*a*b*(2*a^3 + 27*b^2)) * h6
      + (28*a^6 + 361*a^3*b^2 + 1080*b^4) * h7

/-- If `Δ ≠ 0`, then `(α + β x) dx/y = d(R/y⁹)` forces `α = β = 0` (within the
Griffiths–Dwork ansatz, `R` polynomial).

v3: l. 4738–4740; l. 5268–5271 -/
theorem gd_unique_Z4 (hΔ : disc a b ≠ 0) (α β : K) (R : K[X])
    (h : (C α + C β * X) * cubic a b ^ 5 = gdOp a b 9 R) : α = 0 ∧ β = 0 := by
  have hdeg : R.natDegree ≤ 14 := by
    apply natDegree_le_of_gdOp a b 9 (by decide) R 14
    rw [Nat.cast_ofNat, ← h, cubic]; compute_degree
  have hz : ∀ n, 14 < n → R.coeff n = 0 := fun n hn ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoef : ∀ m, ((C α + C β * X) * cubic a b ^ 5).coeff m = (gdOp a b 9 R).coeff m :=
    fun m ↦ by rw [h]
  rw [lhsZ4_expand] at hcoef
  have h0 := hcoef 0
  have h1 := hcoef 1
  have h2 := hcoef (0 + 2)
  have h3 := hcoef (1 + 2)
  have h4 := hcoef (2 + 2)
  have h5 := hcoef (3 + 2)
  have h6 := hcoef (4 + 2)
  have h7 := hcoef (5 + 2)
  have h8 := hcoef (6 + 2)
  have h9 := hcoef (7 + 2)
  have h10 := hcoef (8 + 2)
  have h11 := hcoef (9 + 2)
  have h12 := hcoef (10 + 2)
  have h13 := hcoef (11 + 2)
  have h14 := hcoef (12 + 2)
  have h15 := hcoef (13 + 2)
  have h16 := hcoef (14 + 2)
  rw [coeff_gdOp_zero] at h0
  rw [coeff_gdOp_one] at h1
  rw [coeff_gdOp_add_two] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceAdd, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, one_ne_zero,
    zero_ne_one, add_zero, zero_add]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rw [hz 15 (by norm_num), hz 16 (by norm_num), hz 17 (by norm_num)] at *
  have hΔ5 : disc a b ^ 5 ≠ 0 := pow_ne_zero _ hΔ
  constructor
  · apply (mul_eq_zero.mp _).resolve_left hΔ5
    unfold disc
    linear_combination (3*b*(2226064*a^6 - 34053480*a^3*b^2 + 31511025*b^4)/35) * h0
      + (2*a^2*(442000*a^6 - 32384232*a^3*b^2 + 124064865*b^4)/105) * h1
      + (-a*b*(2226064*a^6 - 34053480*a^3*b^2 + 31511025*b^4)/35) * h2
      + (-2*(123760*a^9 - 9868968*a^6*b^2 + 46997415*a^3*b^4 - 11343969*b^6)/105) * h3
      + (a^2*b*(1605520*a^6 - 33472872*a^3*b^2 + 63703665*b^4)/105) * h4
      + (2*a*(17680*a^9 - 2363880*a^6*b^2 + 21308265*a^3*b^4 - 15125292*b^6)/105) * h5
      + (-b*(188720*a^9 - 10072440*a^6*b^2 + 42929595*a^3*b^4 - 9552816*b^6)/105) * h6
      + (2*a^2*(1040*a^9 + 333160*a^6*b^2 - 8591535*a^3*b^4 + 17846649*b^6)/105) * h7
      + (-a*b*(3152*a^9 + 589240*a^6*b^2 - 8502435*a^3*b^4 + 7429968*b^6)/35) * h8
      + (2*(400*a^12 + 26520*a^9*b^2 + 2119185*a^6*b^4 - 16251840*a^3*b^6 + 5143824*b^8)/105) * h9
      + (-a^2*b*(2992*a^9 + 155720*a^6*b^2 + 8761635*a^3*b^4 - 37733040*b^6)/105) * h10
      + (2*a*(400*a^12 + 17064*a^9*b^2 + 351465*a^6*b^4 + 9255465*a^3*b^6 - 17146080*b^8)/105) * h11
      + (-b*(2416*a^12 + 93160*a^9*b^2 + 1658655*a^6*b^4 + 33572880*a^3*b^6 - 29393280*b^8)/105) * h12
      + (2*a^2*(1040*a^12 + 37784*a^9*b^2 + 571225*a^6*b^4 + 4788612*a^3*b^6 + 38432880*b^8)/105) * h13
      + (-a*b*(5680*a^12 + 192776*a^9*b^2 + 2669835*a^6*b^4 + 19776960*a^3*b^6 + 127370880*b^8)/105) * h14
      + (2*(17680*a^15 + 610920*a^12*b^2 + 8499745*a^9*b^4 + 59843889*a^6*b^6 + 216911520*a^3*b^8 + 382112640*b^10)/105) * h15
      + (a^2*b*(49680*a^12 + 1546840*a^9*b^2 + 18738265*a^6*b^4 + 107599968*a^3*b^6 + 267805440*b^8)/105) * h16
  · apply (mul_eq_zero.mp _).resolve_left hΔ5
    unfold disc
    linear_combination (2*a*(538384*a^6 - 34442280*a^3*b^2 + 105781545*b^4)/35) * h0
      + (-3*b*(2707984*a^6 - 33146280*a^3*b^2 + 15677145*b^4)/35) * h1
      + (-2*a^2*(538384*a^6 - 34442280*a^3*b^2 + 105781545*b^4)/105) * h2
      + (a*b*(2360848*a^6 - 33353640*a^3*b^2 + 30093849*b^4)/35) * h3
      + (2*(117040*a^9 - 9606744*a^6*b^2 + 48936555*a^3*b^4 - 12269070*b^6)/105) * h4
      + (-a^2*b*(1319440*a^6 - 33975720*a^3*b^2 + 73343961*b^4)/105) * h5
      + (-2*a*(6160*a^9 - 1996680*a^6*b^2 + 23641065*a^3*b^4 - 19652382*b^6)/105) * h6
      + (b*(60080*a^9 - 9303480*a^6*b^2 + 53258067*a^3*b^4 - 14434200*b^6)/105) * h7
      + (-2*a^2*(1232*a^9 + 128440*a^6*b^2 - 8862075*a^3*b^4 + 25407108*b^6)/105) * h8
      + (a*b*(3280*a^9 + 240760*a^6*b^2 - 10145115*a^3*b^4 + 12258864*b^6)/35) * h9
      + (-2*(784*a^12 + 38040*a^9*b^2 + 1126665*a^6*b^4 - 22564980*a^3*b^6 + 10497600*b^8)/105) * h10
      + (a^2*b*(4912*a^9 + 208520*a^6*b^2 + 5012955*a^3*b^4 - 64851840*b^6)/105) * h11
      + (-2*a*(1232*a^12 + 45720*a^9*b^2 + 738645*a^6*b^4 + 8019810*a^3*b^6 - 36041760*b^8)/105) * h12
      + (b*(5872*a^12 + 207400*a^9*b^2 + 3119031*a^6*b^4 + 29957040*a^3*b^6 - 92378880*b^8)/105) * h13
      + (-2*a^2*(6160*a^12 + 208952*a^9*b^2 + 2859145*a^6*b^4 + 20047230*a^3*b^6 + 79198560*b^8)/105) * h14
      + (a*b*(35760*a^12 + 1148360*a^9*b^2 + 14613987*a^6*b^4 + 92239560*a^3*b^6 + 303730560*b^8)/105) * h15
      + (2*(117040*a^15 + 3887880*a^12*b^2 + 51420155*a^9*b^4 + 337230936*a^6*b^6 + 1085374080*a^3*b^8 + 1293304320*b^10)/105) * h16

/-- The `Z₂` reduction coefficients are forced when `Δ ≠ 0` (within the Griffiths–Dwork
ansatz).

v3: l. 4738–4740 -/
theorem Z2_coeffs_unique (hΔ : disc a b ≠ 0) (α β : K) (P : K[X])
    (h : C (disc a b) * N2 a b = (C α + C β * X) * cubic a b ^ 2 + gdOp a b 3 P) :
    α = alpha2 a b ∧ β = beta2 a b := by
  have key : (C (α - alpha2 a b) + C (β - beta2 a b) * X) * cubic a b ^ 2
      = gdOp a b 3 (P2 a b - P) := by
    rw [← gdOp_sub, map_sub, map_sub]
    linear_combination Z2_certificate a b - h
  obtain ⟨h1, h2⟩ := gd_unique_Z2 a b hΔ _ _ _ key
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

/-- The `Z₄` reduction coefficients are forced when `Δ ≠ 0` (within the Griffiths–Dwork
ansatz): `Δ³ α₄` has the coefficient `2457`.

v3: l. 5268–5271 -/
theorem Z4_coeffs_unique (hΔ : disc a b ≠ 0) (α β : K) (P : K[X])
    (h : C (disc a b ^ 3) * N4 a b = (C α + C β * X) * cubic a b ^ 5 + gdOp a b 9 P) :
    α = alpha4 a b ∧ β = beta4 a b := by
  have key : (C (α - alpha4 a b) + C (β - beta4 a b) * X) * cubic a b ^ 5
      = gdOp a b 9 (P4 a b - P) := by
    rw [← gdOp_sub, map_sub, map_sub]
    linear_combination Z4_certificate a b - h
  obtain ⟨h1, h2⟩ := gd_unique_Z4 a b hΔ _ _ _ key
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

/-- The value `2467` of Ito–Mariño–Shu (A.21) admits no Griffiths–Dwork certificate at any
`(a, b)` with `Δ ≠ 0` and `a b ≠ 0`, whatever `β` and `P`.

v3: l. 5268–5271 -/
theorem Z4_no_certificate_2467 (hΔ : disc a b ≠ 0) (hab : a * b ≠ 0) :
    ¬ ∃ (β : K) (P : K[X]),
      C (disc a b ^ 3) * N4 a b = (C (alpha4IMS a b) + C β * X) * cubic a b ^ 5 + gdOp a b 9 P := by
  rintro ⟨β, P, h⟩
  have h1 := (Z4_coeffs_unique a b hΔ _ _ _ h).1
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  have : (63 / 64 : K) * (a * b) * b ^ 2 = 0 := by
    unfold alpha4IMS alpha4 at h1; linear_combination h1
  simp [hab, hb] at this

/-- Symmetric slice `b = 0` of eq. `det-Z2red`: `Z₂ = A/(16a)`, as coefficients (the period
statement is `Periods.Z2_slice_period`).

v3: l. 4796; l. 5272–5274 -/
theorem Z2_symmetric_slice (ha : a ≠ 0) :
    alpha2 a 0 / disc a 0 = 1 / (16 * a) ∧ beta2 a (0 : K) / disc a 0 = 0 := by
  refine ⟨?_, by simp [beta2]⟩
  unfold alpha2 disc
  field_simp
  ring

/-- Symmetric slice `b = 0` of the `Z₄` reduction:
`Z₄ = −(1617/5120) a^{−4} B`, as coefficients (the period statement is
`Periods.Z4_slice_period`).

v3: l. 5272–5273 -/
theorem Z4_symmetric_slice (ha : a ≠ 0) :
    alpha4 a (0 : K) / disc a 0 ^ 3 = 0 ∧ beta4 a 0 / disc a 0 ^ 3 = -(1617 / 5120) / a ^ 4 := by
  refine ⟨by simp [alpha4], ?_⟩
  unfold beta4 disc
  field_simp
  ring

end Uniqueness

section RealAnalysis

/-! ### The real-analytic meaning: genuine derivatives on `{Q > 0}` -/

variable (a b : ℝ)

/-- `d/dx (N / y^e) = gdOp e N / y^(e+2)` with `y = √Q`, wherever `Q > 0`. -/
theorem hasDerivAt_div_sqrt_pow (N : ℝ[X]) (e : ℕ) {x : ℝ} (hx : 0 < (cubic a b).eval x) :
    HasDerivAt (fun t ↦ N.eval t / √((cubic a b).eval t) ^ e)
      ((gdOp a b e N).eval x / √((cubic a b).eval x) ^ (e + 2)) x := by
  have hy := ((cubic a b).hasDerivAt x).sqrt hx.ne'
  have hyp := hy.pow e
  have hypos : 0 < √((cubic a b).eval x) := Real.sqrt_pos.mpr hx
  have := (N.hasDerivAt x).div hyp (pow_ne_zero _ hypos.ne')
  simp only [Pi.pow_apply] at this
  convert this using 1
  have hy2 : √((cubic a b).eval x) ^ 2 = (cubic a b).eval x := Real.sq_sqrt hx.le
  set y := √((cubic a b).eval x)
  simp only [gdOp, eval_sub, eval_mul, eval_C]
  rw [← hy2]
  rcases e with _ | k
  · field_simp; ring
  · field_simp
    push_cast
    ring

/-- The WKB coefficients `s₀ = y`, `s_n = N_n / y^{3n−1}` (`n = 1, …, 4`) as real functions. -/
noncomputable def wkb : ℕ → ℝ → ℝ
  | 0 => fun x ↦ √((cubic a b).eval x)
  | 1 => fun x ↦ (N1 a).eval x / √((cubic a b).eval x) ^ 2
  | 2 => fun x ↦ (N2 a b).eval x / √((cubic a b).eval x) ^ 5
  | 3 => fun x ↦ (N3 a b).eval x / √((cubic a b).eval x) ^ 8
  | 4 => fun x ↦ (N4 a b).eval x / √((cubic a b).eval x) ^ 11
  | _ => fun _ ↦ 0

variable {a b}

/-- Order `ħ⁰` of `Q = ħ P' + P²`: `s₀² = Q`.

v3: l. 4704–4706 -/
theorem wkb_riccati_0 {x : ℝ} (hx : 0 < (cubic a b).eval x) :
    wkb a b 0 x ^ 2 = (cubic a b).eval x :=
  Real.sq_sqrt hx.le

/-- Order `ħ¹`: `s₀' + 2 s₀ s₁ = 0`.

v3: l. 4704–4706 -/
theorem wkb_riccati_1 {x : ℝ} (hx : 0 < (cubic a b).eval x) :
    deriv (wkb a b 0) x + ∑ i ∈ Finset.range 2, wkb a b i x * wkb a b (1 - i) x = 0 := by
  have hd := ((cubic a b).hasDerivAt x).sqrt hx.ne'
  have hypos : 0 < √((cubic a b).eval x) := Real.sqrt_pos.mpr hx
  have hN1 := congrArg (eval x) (N1_eq a b)
  simp only [eval_mul, eval_C] at hN1
  rw [show wkb a b 0 = fun t ↦ √((cubic a b).eval t) from rfl, hd.deriv]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wkb, hN1]
  field_simp
  ring

/-- Order `ħ²`: `s₁' + 2 s₀ s₂ + s₁² = 0`.

v3: l. 4704–4710 -/
theorem wkb_riccati_2 {x : ℝ} (hx : 0 < (cubic a b).eval x) :
    deriv (wkb a b 1) x + ∑ i ∈ Finset.range 3, wkb a b i x * wkb a b (2 - i) x = 0 := by
  have hd := hasDerivAt_div_sqrt_pow a b (N1 a) 2 hx
  have hypos : 0 < √((cubic a b).eval x) := Real.sqrt_pos.mpr hx
  have hr := congrArg (eval x) (riccati_N2 a b)
  simp only [eval_mul, eval_C, eval_sub, eval_neg] at hr
  rw [show wkb a b 1 = fun t ↦ (N1 a).eval t / √((cubic a b).eval t) ^ 2 from rfl, hd.deriv]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wkb]
  push_cast
  set y := √((cubic a b).eval x)
  calc _ = ((gdOp a b 2 (N1 a)).eval x + 2 * (N2 a b).eval x + (N1 a).eval x * (N1 a).eval x)
        / y ^ 4 := by field_simp; ring
    _ = 0 := by rw [show (gdOp a b 2 (N1 a)).eval x + 2 * (N2 a b).eval x
          + (N1 a).eval x * (N1 a).eval x = 0 by linear_combination hr]; simp

/-- Order `ħ³`: `s₂' + 2 s₀ s₃ + 2 s₁ s₂ = 0`.

v3: l. 4738–4740 -/
theorem wkb_riccati_3 {x : ℝ} (hx : 0 < (cubic a b).eval x) :
    deriv (wkb a b 2) x + ∑ i ∈ Finset.range 4, wkb a b i x * wkb a b (3 - i) x = 0 := by
  have hd := hasDerivAt_div_sqrt_pow a b (N2 a b) 5 hx
  have hypos : 0 < √((cubic a b).eval x) := Real.sqrt_pos.mpr hx
  have hr := congrArg (eval x) (riccati_N3 a b)
  simp only [eval_mul, eval_C, eval_sub, eval_neg, eval_add] at hr
  rw [show wkb a b 2 = fun t ↦ (N2 a b).eval t / √((cubic a b).eval t) ^ 5 from rfl, hd.deriv]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wkb]
  push_cast
  set y := √((cubic a b).eval x)
  calc _ = ((gdOp a b 5 (N2 a b)).eval x + 2 * (N3 a b).eval x
          + 2 * (N1 a).eval x * (N2 a b).eval x) / y ^ 7 := by field_simp; ring
    _ = 0 := by rw [show (gdOp a b 5 (N2 a b)).eval x + 2 * (N3 a b).eval x
          + 2 * (N1 a).eval x * (N2 a b).eval x = 0 by linear_combination hr]; simp

/-- Order `ħ⁴`: `s₃' + 2 s₀ s₄ + 2 s₁ s₃ + s₂² = 0`.

v3: l. 4738–4740 -/
theorem wkb_riccati_4 {x : ℝ} (hx : 0 < (cubic a b).eval x) :
    deriv (wkb a b 3) x + ∑ i ∈ Finset.range 5, wkb a b i x * wkb a b (4 - i) x = 0 := by
  have hd := hasDerivAt_div_sqrt_pow a b (N3 a b) 8 hx
  have hypos : 0 < √((cubic a b).eval x) := Real.sqrt_pos.mpr hx
  have hr := congrArg (eval x) (riccati_N4 a b)
  simp only [eval_mul, eval_C, eval_sub, eval_neg, eval_add] at hr
  rw [show wkb a b 3 = fun t ↦ (N3 a b).eval t / √((cubic a b).eval t) ^ 8 from rfl, hd.deriv]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wkb]
  push_cast
  set y := √((cubic a b).eval x)
  calc _ = ((gdOp a b 8 (N3 a b)).eval x + 2 * (N4 a b).eval x
          + 2 * (N1 a).eval x * (N3 a b).eval x + (N2 a b).eval x * (N2 a b).eval x)
          / y ^ 10 := by field_simp; ring
    _ = 0 := by rw [show (gdOp a b 8 (N3 a b)).eval x + 2 * (N4 a b).eval x
          + 2 * (N1 a).eval x * (N3 a b).eval x + (N2 a b).eval x * (N2 a b).eval x = 0 by
            linear_combination hr]; simp

/-- `Δ s₂ = (α₂ + β₂ x)/y + d/dx (P₂ / y³)` on `{Q > 0}`: integrating over a cycle gives
eq. `det-Z2red`.

v3: eq:det-Z2red, l. 4728; l. 4735–4738 -/
theorem Z2_exact_form {x : ℝ} (hx : 0 < (cubic a b).eval x) :
    disc a b * wkb a b 2 x
      = (alpha2 a b + beta2 a b * x) / √((cubic a b).eval x)
        + deriv (fun t ↦ (P2 a b).eval t / √((cubic a b).eval t) ^ 3) x := by
  rw [(hasDerivAt_div_sqrt_pow a b (P2 a b) 3 hx).deriv]
  have hc := congrArg (eval x) (Z2_certificate a b)
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow] at hc
  have hypos : 0 < √((cubic a b).eval x) := Real.sqrt_pos.mpr hx
  have hy2 : √((cubic a b).eval x) ^ 2 = (cubic a b).eval x := Real.sq_sqrt hx.le
  simp only [wkb]
  push_cast
  set y := √((cubic a b).eval x)
  rw [← hy2] at hc
  field_simp
  linear_combination y ^ 0 * hc

/-- `Δ³ s₄ = (α₄ + β₄ x)/y + d/dx (P₄ / y⁹)` on `{Q > 0}` (coefficient `2457`).

v3: l. 4735–4738; l. 5258–5262 -/
theorem Z4_exact_form {x : ℝ} (hx : 0 < (cubic a b).eval x) :
    disc a b ^ 3 * wkb a b 4 x
      = (alpha4 a b + beta4 a b * x) / √((cubic a b).eval x)
        + deriv (fun t ↦ (P4 a b).eval t / √((cubic a b).eval t) ^ 9) x := by
  rw [(hasDerivAt_div_sqrt_pow a b (P4 a b) 9 hx).deriv]
  have hc := congrArg (eval x) (Z4_certificate a b)
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow] at hc
  have hypos : 0 < √((cubic a b).eval x) := Real.sqrt_pos.mpr hx
  have hy2 : √((cubic a b).eval x) ^ 2 = (cubic a b).eval x := Real.sq_sqrt hx.le
  simp only [wkb]
  push_cast
  set y := √((cubic a b).eval x)
  rw [← hy2] at hc
  field_simp
  linear_combination y ^ 0 * hc

end RealAnalysis

end K3Atoms.QuantumPeriods
