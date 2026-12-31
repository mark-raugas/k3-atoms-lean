module

public import Mathlib
public import TauCeti.Analysis.Complex.CanonicalProduct.LogDeriv
public import TauCeti.Analysis.Complex.GrowthOrder.Logarithmic
public import K3Atoms.DetAmbiguity
public import K3Atoms.ZetaReflection
public import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic

/-!
# Hadamard factorisation of the determinant: `D(a) = e^{κ₀ + κ₁a} Δ_ζ(a)`

Formalizes eq. `eq:det-zetanorm` (as a definition) and eq. `eq:det-kappa` of arXiv:2608.12191
(v3), with the paper's formulas for `κ₀` and `κ₁`.

## Main definitions

* `canonProd λ a = ∏' i, E₁(−a/λ_i) = ∏_ρ (1 + a/λ_ρ) e^{−a/λ_ρ}`, the genus-one canonical
  product of a family `λ : ι → ℂ` (multiplicity by repetition), with Tau Ceti's primary factor
  `E₁(u) = (1 − u) eᵘ`.
* `zetaDet λ ζ'₀ ζ₁ a = e^{−ζ'₀ + a ζ₁} canonProd λ a`: Voros's product formula for the
  zeta-normalised determinant `Δ_ζ` (eq. `eq:det-zetanorm`), with `ζ'₀ = ζ_D′(0)` and
  `ζ₁ = ζ_D(1)` as parameters.
* `kappa0 D ζ'₀ = log D(0) + ζ'₀` and `kappa1 D ζ₁ = D′(0)/D(0) − ζ₁` (the paper's formulas, with
  the principal logarithm; only `e^{κ₀}` matters).

## Main results

For `λ_i ≠ 0` with `∑ |λ_i|^{−2} < ∞`:
* `differentiable_zetaDet`: `Δ_ζ` is entire; `zetaDet_zero`: `Δ_ζ(0) = e^{−ζ'₀}`;
  `hasDerivAt_zetaDet_zero`: `Δ_ζ′(0) = ζ₁ Δ_ζ(0)` (the sign of the `a ζ_D(1)` term).
* `analyticOrderAt_zetaDet`: the analytic order of `Δ_ζ` at `z` is `#{i | −λ_i = z}`.
* `orderLE_zetaDet`: if `∑ |λ_i|^{−τ} < ∞` with `1 ≤ τ ≤ 2`, `Δ_ζ` has order at most `τ` (the
  canonical product has order at most the convergence exponent; Borel's bound at genus one).
* `exists_hadamard_zetaDet`: an entire `D` of order `< 2` with the same analytic orders as `Δ_ζ`
  at every point satisfies `D = e^{κ₀ + κ₁a} Δ_ζ` for some `κ₀, κ₁` (eq. `eq:det-kappa`).
* `hadamard_kappa`: the same with `κ₀ = kappa0`, `κ₁ = kappa1` (and `D(0) ≠ 0` is automatic).
* `hadamard_of_zeroData`: the statements of the fields `hadamard` and `zetanorm_zero` of
  `K3Atoms.HWKB.DetDataCore`, from `K3Atoms.ZetaReflection.ZeroData` with `σ₀ < 2`.

## What is assumed

Nothing beyond the hypotheses: the zero family, its convergence exponent `< 2`, an entire `D` of
order `< 2`, and that the zeros of `D` are the `−λ_i` with multiplicity (equality of analytic
orders at every point). The factorisation `D = h Δ_ζ` with `h` zero-free is derived (via the
genus-one Hadamard factorisations of `D` and `Δ_ζ`, which share the canonical product), not
assumed. The parameters `ζ'₀`, `ζ₁` are free: their identification with `ζ_D′(0)` and the
continued value `ζ_D(1)`, and the second equality of eq. `eq:det-zetanorm` (Voros's
zeta-regularised form), are not formalized. In the paper the convergence exponent is `5/4`
(the order of `D`), which lies in `(1, 2)`: genus one is the correct genus.

## References

* arXiv:2608.12191 (v3), eq. `eq:det-zetanorm`, eq. `eq:det-kappa`
* A. Voros, *Spectral functions, special functions and the Selberg zeta function*,
  Comm. Math. Phys. **110** (1987)
-/

@[expose] public section

namespace K3Atoms.DetHadamard

open Complex Filter Topology TauCeti

variable {ι : Type*}

/-! ### The genus-one factor -/

/-- The genus-one primary factor at `u = −a/λ` is `(1 + a/λ) e^{−a/λ}`. -/
theorem weierstrassFactor_one_neg_inv_mul (l a : ℂ) :
    weierstrassFactor 1 (-l⁻¹ * a) = (1 + a / l) * cexp (-(a / l)) := by
  rw [weierstrassFactor_one_left, div_eq_mul_inv]
  ring_nf

/-- Borel's bound at genus one: `‖E₁(u)‖ ≤ e^{2‖u‖^τ}` for `1 ≤ τ ≤ 2`. -/
theorem norm_weierstrassFactor_one_le_exp_rpow {τ : ℝ} (h1 : 1 ≤ τ) (h2 : τ ≤ 2) (u : ℂ) :
    ‖weierstrassFactor 1 u‖ ≤ Real.exp (2 * ‖u‖ ^ τ) := by
  rcases le_total ‖u‖ 1 with hu | hu
  · refine (norm_weierstrassFactor_le_exp 1 u).trans (Real.exp_le_exp.mpr ?_)
    have h := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg u) hu (by linarith) h2
    rw [Real.rpow_two] at h
    norm_num
    linarith
  · refine (norm_weierstrassFactor_one_le_exp u).trans (Real.exp_le_exp.mpr ?_)
    have h := Real.rpow_le_rpow_of_exponent_le hu h1
    rw [Real.rpow_one] at h
    linarith

/-! ### The canonical product -/

/-- The genus-one canonical product `∏_ρ (1 + a/λ_ρ) e^{−a/λ_ρ}` over a family `λ`
(see `weierstrassFactor_one_neg_inv_mul`).

v3: eq:det-zetanorm, l. 5022 -/
noncomputable def canonProd (lam : ι → ℂ) (a : ℂ) : ℂ :=
  ∏' i, weierstrassFactor 1 (-(lam i)⁻¹ * a)

@[simp]
theorem canonProd_zero (lam : ι → ℂ) : canonProd lam 0 = 1 := by
  simp [canonProd, weierstrassFactor_zero]

variable {lam : ι → ℂ}

theorem summable_norm_neg_inv_sq (h2 : Summable fun i ↦ ‖lam i‖ ^ (-2 : ℝ)) :
    Summable fun i ↦ ‖-(lam i)⁻¹‖ ^ 2 := by
  refine h2.congr fun i ↦ ?_
  rw [norm_neg, norm_inv, Real.rpow_neg (norm_nonneg _), Real.rpow_two, inv_pow]

theorem differentiable_canonProd (h2 : Summable fun i ↦ ‖lam i‖ ^ (-2 : ℝ)) :
    Differentiable ℂ (canonProd lam) :=
  differentiable_tprod_weierstrassFactor_one _ (summable_norm_neg_inv_sq h2)

/-- The canonical product vanishes at `z` to the order `#{i | −λ_i = z}`. -/
theorem analyticOrderAt_canonProd (hlam : ∀ i, lam i ≠ 0)
    (h2 : Summable fun i ↦ ‖lam i‖ ^ (-2 : ℝ)) (z : ℂ) :
    analyticOrderAt (canonProd lam) z = ({i | -lam i = z}.ncard : ℕ∞) := by
  have h := analyticOrderAt_tprod_weierstrassFactor_one _ (summable_norm_neg_inv_sq h2) z
  have hset : {i | -(lam i)⁻¹ * z = 1} = {i | -lam i = z} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    rw [neg_mul, neg_eq_iff_eq_neg, inv_mul_eq_iff_eq_mul₀ (hlam i), mul_neg_one, eq_comm]
  rw [hset] at h
  exact h

/-- `‖∏ E₁(−z/λ_i)‖ ≤ e^{2 (∑ |λ_i|^{−τ}) ‖z‖^τ}` for `1 ≤ τ ≤ 2`. -/
theorem norm_canonProd_le {τ : ℝ} (h1 : 1 ≤ τ) (h2 : τ ≤ 2)
    (hτ : Summable fun i ↦ ‖lam i‖ ^ (-τ)) (z : ℂ) :
    ‖canonProd lam z‖ ≤ Real.exp (2 * (∑' i, ‖lam i‖ ^ (-τ)) * ‖z‖ ^ τ) := by
  have hterm (i : ι) : ‖-(lam i)⁻¹ * z‖ ^ τ = ‖lam i‖ ^ (-τ) * ‖z‖ ^ τ := by
    rw [norm_mul, norm_neg, norm_inv,
      Real.mul_rpow (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _),
      Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
  let c : ι → ℝ := fun i ↦ 2 * ‖z‖ ^ τ * ‖lam i‖ ^ (-τ)
  have hc : Summable c := hτ.mul_left _
  have hfac (i : ι) : ‖weierstrassFactor 1 (-(lam i)⁻¹ * z)‖ ≤ Real.exp (c i) := by
    refine (norm_weierstrassFactor_one_le_exp_rpow h1 h2 _).trans_eq ?_
    rw [hterm]
    simp only [c]
    ring_nf
  have htsum : ∑' i, c i = 2 * (∑' i, ‖lam i‖ ^ (-τ)) * ‖z‖ ^ τ := by
    simp only [c]
    rw [tsum_mul_left]
    ring
  rw [← htsum]
  exact norm_tprod_le_exp_of_sum_le hfac fun s ↦ hc.sum_le_tsum s fun _ _ ↦ by positivity

/-- The canonical product has order at most `τ` when `∑ |λ_i|^{−τ} < ∞`, `1 ≤ τ ≤ 2`. -/
theorem orderLE_canonProd {τ : ℝ} (h1 : 1 ≤ τ) (h2 : τ ≤ 2)
    (hτ : Summable fun i ↦ ‖lam i‖ ^ (-τ)) : OrderLE (canonProd lam) τ := by
  set S := ∑' i, ‖lam i‖ ^ (-τ)
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine orderLE_of_eventually_log_one_add_norm_le_mul_rpow (C := Real.log 2 + 2 * S)
    (.of_forall fun z ↦ ?_)
  have hb := norm_canonProd_le h1 h2 hτ z
  have hz1 : 1 ≤ (1 + ‖z‖) ^ τ := Real.one_le_rpow (by linarith [norm_nonneg z]) (by linarith)
  have hz2 : ‖z‖ ^ τ ≤ (1 + ‖z‖) ^ τ :=
    Real.rpow_le_rpow (norm_nonneg z) (by linarith) (by linarith)
  have hE : 1 ≤ Real.exp (2 * S * ‖z‖ ^ τ) := Real.one_le_exp (by positivity)
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc Real.log (1 + ‖canonProd lam z‖) ≤ Real.log (2 * Real.exp (2 * S * ‖z‖ ^ τ)) :=
        Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + 2 * S * ‖z‖ ^ τ := by
        rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
    _ ≤ (Real.log 2 + 2 * S) * (1 + ‖z‖) ^ τ := by
        nlinarith [mul_le_mul_of_nonneg_left hz2 (by positivity : 0 ≤ 2 * S),
          mul_le_mul_of_nonneg_left hz1 hl]

/-- `∂_a canonProd |_{a=0} = 0`: the genus-one factors are `1 + O(a²)`. -/
theorem hasDerivAt_canonProd_zero (h2 : Summable fun i ↦ ‖lam i‖ ^ (-2 : ℝ)) :
    HasDerivAt (canonProd lam) 0 0 := by
  have hl := logDeriv_tprod_weierstrassFactor_one_pow (fun i ↦ -(lam i)⁻¹) (fun _ ↦ 1)
    (by simpa using summable_norm_neg_inv_sq h2) (z := 0) (fun i _ ↦ by simp)
  simp only [pow_one, Nat.cast_one, logDerivWeierstrassFactorOneMul_def, mul_zero,
    zero_div, tsum_zero, logDeriv_apply, weierstrassFactor_zero, tprod_one, div_one] at hl
  have hd : deriv (canonProd lam) 0 = 0 := hl
  have h := ((differentiable_canonProd h2) 0).hasDerivAt
  rwa [hd] at h

/-! ### Voros's product for `Δ_ζ` -/

/-- **Voros's product** (eq. `eq:det-zetanorm`): the zeta-normalised determinant
`Δ_ζ(a) = e^{−ζ_D′(0) + a ζ_D(1)} ∏_ρ (1 + a/λ_ρ) e^{−a/λ_ρ}`, with `ζ'₀ = ζ_D′(0)` and
`ζ₁ = ζ_D(1)` given.

v3: eq:det-zetanorm, l. 5022 -/
noncomputable def zetaDet (lam : ι → ℂ) (ζ'₀ ζ₁ : ℂ) (a : ℂ) : ℂ :=
  cexp (-ζ'₀ + a * ζ₁) * canonProd lam a

variable {ζ'₀ ζ₁ : ℂ}

/-- `Δ_ζ(0) = e^{−ζ_D′(0)}` (eq. `eq:det-zetanorm` at `a = 0`). No hypothesis is needed: every
primary factor is `1` at `0`.

v3: eq:det-zetanorm, l. 5022 -/
@[simp]
theorem zetaDet_zero (lam : ι → ℂ) (ζ'₀ ζ₁ : ℂ) : zetaDet lam ζ'₀ ζ₁ 0 = cexp (-ζ'₀) := by
  simp [zetaDet]

theorem zetaDet_ne_zero_at_zero (lam : ι → ℂ) (ζ'₀ ζ₁ : ℂ) : zetaDet lam ζ'₀ ζ₁ 0 ≠ 0 := by
  rw [zetaDet_zero]
  exact exp_ne_zero _

theorem differentiable_zetaDet (h2 : Summable fun i ↦ ‖lam i‖ ^ (-2 : ℝ)) :
    Differentiable ℂ (zetaDet lam ζ'₀ ζ₁) := by
  have := differentiable_canonProd h2
  unfold zetaDet
  fun_prop

/-- **The sign of the `a ζ_D(1)` term**: `Δ_ζ′(0) = ζ₁ Δ_ζ(0)`, i.e.
`∂_a log Δ_ζ |_{a=0} = ζ_D(1)`.

v3: l. 4895–4896 -/
theorem hasDerivAt_zetaDet_zero (h2 : Summable fun i ↦ ‖lam i‖ ^ (-2 : ℝ)) :
    HasDerivAt (zetaDet lam ζ'₀ ζ₁) (ζ₁ * cexp (-ζ'₀)) 0 := by
  have he : HasDerivAt (fun a ↦ cexp (-ζ'₀ + a * ζ₁)) (cexp (-ζ'₀ + 0 * ζ₁) * ζ₁) 0 := by
    have := (((hasDerivAt_id (0 : ℂ)).mul_const ζ₁).const_add (-ζ'₀)).cexp
    simpa using this
  have h := he.mul (hasDerivAt_canonProd_zero h2)
  simp only [canonProd_zero, zero_mul, add_zero, mul_one, mul_zero] at h
  rw [mul_comm]
  exact h

/-- The zeros of `Δ_ζ` are the `−λ_i`, with multiplicity: its analytic order at `z` is
`#{i | −λ_i = z}`.

v3: eq:det-zetanorm, l. 5022 -/
theorem analyticOrderAt_zetaDet (hlam : ∀ i, lam i ≠ 0)
    (h2 : Summable fun i ↦ ‖lam i‖ ^ (-2 : ℝ)) (z : ℂ) :
    analyticOrderAt (zetaDet lam ζ'₀ ζ₁) z = ({i | -lam i = z}.ncard : ℕ∞) := by
  have he : AnalyticAt ℂ (fun a ↦ cexp (-ζ'₀ + a * ζ₁)) z := by fun_prop
  have hp : AnalyticAt ℂ (canonProd lam) z := (differentiable_canonProd h2).analyticAt z
  rw [show zetaDet lam ζ'₀ ζ₁ = (fun a ↦ cexp (-ζ'₀ + a * ζ₁)) * canonProd lam from rfl,
    analyticOrderAt_mul he hp, he.analyticOrderAt_eq_zero.mpr (exp_ne_zero _), zero_add,
    analyticOrderAt_canonProd hlam h2]

/-- `Δ_ζ` has order at most `τ` when `∑ |λ_i|^{−τ} < ∞`, `1 ≤ τ ≤ 2`. -/
theorem orderLE_zetaDet {τ : ℝ} (h1 : 1 ≤ τ) (h2 : τ ≤ 2)
    (hτ : Summable fun i ↦ ‖lam i‖ ^ (-τ)) : OrderLE (zetaDet lam ζ'₀ ζ₁) τ := by
  have he : OrderLE (fun a ↦ cexp (-ζ'₀ + a * ζ₁)) τ := by
    have := ((orderLE_cexp_mul ζ₁).const_mul (cexp (-ζ'₀))).mono h1
    convert this using 1
    funext a
    rw [Complex.exp_add, mul_comm a]
  exact he.mul (orderLE_canonProd h1 h2 hτ)

/-! ### Hadamard: `D = e^{κ₀ + κ₁a} Δ_ζ` -/

/-- An entire `D` with the same analytic orders as `Δ_ζ` does not vanish at `0`. -/
theorem ne_zero_at_zero_of_analyticOrderAt_eq {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    (hord : ∀ z, analyticOrderAt D z = analyticOrderAt (zetaDet lam ζ'₀ ζ₁) z)
    (h2 : Summable fun i ↦ ‖lam i‖ ^ (-2 : ℝ)) : D 0 ≠ 0 := by
  have hΔ : analyticOrderAt (zetaDet lam ζ'₀ ζ₁) 0 = 0 :=
    ((differentiable_zetaDet h2).analyticAt 0).analyticOrderAt_eq_zero.mpr
      (zetaDet_ne_zero_at_zero lam ζ'₀ ζ₁)
  exact (hD.analyticAt 0).analyticOrderAt_eq_zero.mp ((hord 0).trans hΔ)

/-- **Hadamard factorisation in `a`** (eq. `eq:det-kappa`). Let `∑ |λ_i|^{−τ} < ∞` for some
`1 ≤ τ < 2` (and `∑ |λ_i|^{−2} < ∞`), and let `D` be entire of order `ρ < 2` with the same
analytic order as `Δ_ζ` at every point (the zeros of `D` are the `−λ_i`, with multiplicity).
Then `D = e^{κ₀ + κ₁a} Δ_ζ`. Both `D` and `Δ_ζ` have genus-one Hadamard factorisations
(`K3Atoms.DetAmbiguity.exists_hadamard`) with the same canonical product, so
`D = e^{P − Q} Δ_ζ` with `deg (P − Q) ≤ 1`: the argument of `lem:det-ambiguity` in `a`.

v3: eq:det-kappa, l. 5034 -/
theorem exists_hadamard_zetaDet
    (h2 : Summable fun i ↦ ‖lam i‖ ^ (-2 : ℝ)) {τ : ℝ} (h1τ : 1 ≤ τ) (hτ2 : τ < 2)
    (hτ : Summable fun i ↦ ‖lam i‖ ^ (-τ)) {D : ℂ → ℂ} (hD : Differentiable ℂ D) {ρ : ℝ}
    (hρ : ρ < 2) (hDo : OrderLE D ρ)
    (hord : ∀ z, analyticOrderAt D z = analyticOrderAt (zetaDet lam ζ'₀ ζ₁) z) :
    ∃ κ₀ κ₁ : ℂ, ∀ a, D a = cexp (κ₀ + κ₁ * a) * zetaDet lam ζ'₀ ζ₁ a := by
  set Δ := zetaDet lam ζ'₀ ζ₁
  have hΔ : Differentiable ℂ Δ := differentiable_zetaDet h2
  have hr : max ρ τ < ((1 : ℕ) : ℝ) + 1 := by
    push_cast
    exact max_lt (by linarith) (by linarith)
  obtain ⟨P, hP, hPD⟩ := DetAmbiguity.exists_hadamard hD
    ⟨0, ne_zero_at_zero_of_analyticOrderAt_eq hD hord h2⟩ (hDo.mono (le_max_left _ _)) hr
  obtain ⟨Q, hQ, hQΔ⟩ := DetAmbiguity.exists_hadamard hΔ ⟨0, zetaDet_ne_zero_at_zero lam ζ'₀ ζ₁⟩
    ((orderLE_zetaDet h1τ hτ2.le hτ).mono (le_max_right _ _)) hr
  have hnat (z : ℂ) : analyticOrderNatAt D z = analyticOrderNatAt Δ z := by
    simp only [analyticOrderNatAt, hord z]
  have hDQ (z : ℂ) : D z = cexp ((P - Q).eval z) * Δ z := by
    rw [hPD z, hQΔ z, Polynomial.eval_sub, Complex.exp_sub]
    simp only [hnat]
    field_simp
  have hR : (P - Q).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le hP hQ)
  refine ⟨(P - Q).coeff 0, (P - Q).coeff 1, fun a ↦ ?_⟩
  rw [hDQ a]
  congr 2
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hR]
  simp [add_comm]

/-- The paper's `κ₀ = log D(0) + ζ_D′(0)` (principal logarithm; only `e^{κ₀}` enters).

v3: l. 4906–4907 -/
noncomputable def kappa0 (D : ℂ → ℂ) (ζ'₀ : ℂ) : ℂ := log (D 0) + ζ'₀

/-- The paper's `κ₁ = D′(0)/D(0) − ζ_D(1)`.

v3: l. 4906–4907 -/
noncomputable def kappa1 (D : ℂ → ℂ) (ζ₁ : ℂ) : ℂ := deriv D 0 / D 0 - ζ₁

/-- From `D = e^{κ₀ + κ₁a} Δ`, `Δ(0) = e^{−ζ'₀}` and `Δ′(0) = ζ₁ Δ(0)`: `e^{κ₀} = D(0) e^{ζ'₀}`
and `D′(0)/D(0) = κ₁ + ζ₁`. -/
theorem kappa_of_hadamard {D Δ : ℂ → ℂ} {κ₀ κ₁ : ℂ}
    (hDΔ : ∀ a, D a = cexp (κ₀ + κ₁ * a) * Δ a) (hΔ0 : Δ 0 = cexp (-ζ'₀))
    (hΔd : HasDerivAt Δ (ζ₁ * cexp (-ζ'₀)) 0) :
    cexp κ₀ = D 0 * cexp ζ'₀ ∧ deriv D 0 / D 0 = κ₁ + ζ₁ := by
  have hD : D = fun a ↦ cexp (κ₀ + κ₁ * a) * Δ a := funext hDΔ
  have hD0 : D 0 = cexp κ₀ * cexp (-ζ'₀) := by rw [hDΔ, hΔ0, mul_zero, add_zero]
  refine ⟨by rw [hD0, mul_assoc, ← Complex.exp_add, neg_add_cancel, exp_zero, mul_one], ?_⟩
  have he : HasDerivAt (fun a ↦ cexp (κ₀ + κ₁ * a)) (cexp (κ₀ + κ₁ * 0) * κ₁) 0 := by
    have := (((hasDerivAt_id (0 : ℂ)).const_mul κ₁).const_add κ₀).cexp
    simpa using this
  have hderiv : deriv D 0 = (κ₁ + ζ₁) * (cexp κ₀ * cexp (-ζ'₀)) := by
    rw [hD, show (fun a ↦ cexp (κ₀ + κ₁ * a) * Δ a) = (fun a ↦ cexp (κ₀ + κ₁ * a)) * Δ from rfl,
      (he.mul hΔd).deriv, hΔ0]
    simp only [mul_zero, add_zero]
    ring
  rw [hderiv, hD0, mul_div_assoc, div_self (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)),
    mul_one]

/-- **eq. `eq:det-kappa` with the paper's constants**: under the hypotheses of
`exists_hadamard_zetaDet`, `D(a) = e^{κ₀ + κ₁a} Δ_ζ(a)` with `κ₀ = log D(0) + ζ_D′(0)` and
`κ₁ = D′(0)/D(0) − ζ_D(1)` (`D(0) ≠ 0` is automatic).

v3: eq:det-kappa, l. 5034 -/
theorem hadamard_kappa
    (h2 : Summable fun i ↦ ‖lam i‖ ^ (-2 : ℝ)) {τ : ℝ} (h1τ : 1 ≤ τ) (hτ2 : τ < 2)
    (hτ : Summable fun i ↦ ‖lam i‖ ^ (-τ)) {D : ℂ → ℂ} (hD : Differentiable ℂ D) {ρ : ℝ}
    (hρ : ρ < 2) (hDo : OrderLE D ρ)
    (hord : ∀ z, analyticOrderAt D z = analyticOrderAt (zetaDet lam ζ'₀ ζ₁) z) (a : ℂ) :
    D a = cexp (kappa0 D ζ'₀ + kappa1 D ζ₁ * a) * zetaDet lam ζ'₀ ζ₁ a := by
  obtain ⟨k₀, k₁, hk⟩ := exists_hadamard_zetaDet h2 h1τ hτ2 hτ hD hρ hDo hord
  obtain ⟨he, hd⟩ := kappa_of_hadamard hk (zetaDet_zero lam ζ'₀ ζ₁) (hasDerivAt_zetaDet_zero h2)
  have hD0 := ne_zero_at_zero_of_analyticOrderAt_eq hD hord h2
  have hk₁ : kappa1 D ζ₁ = k₁ := by rw [kappa1, hd, add_sub_cancel_right]
  have hk₀ : cexp (kappa0 D ζ'₀) = cexp k₀ := by
    rw [kappa0, Complex.exp_add, exp_log hD0, he]
  rw [hk a, Complex.exp_add (kappa0 D ζ'₀), Complex.exp_add k₀, hk₀, hk₁]

/-! ### From `ZeroData`: the fields of `DetDataCore` -/

/-- An exponent in `[1, 2)` strictly above `σ₀`, for `σ₀ < 2`. -/
noncomputable def orderExponent (σ₀ : ℝ) : ℝ := max 1 ((σ₀ + 2) / 2)

theorem one_le_orderExponent (σ₀ : ℝ) : 1 ≤ orderExponent σ₀ := le_max_left _ _

theorem lt_orderExponent {σ₀ : ℝ} (h : σ₀ < 2) : σ₀ < orderExponent σ₀ :=
  lt_max_of_lt_right (by linarith)

theorem orderExponent_lt_two {σ₀ : ℝ} (h : σ₀ < 2) : orderExponent σ₀ < 2 :=
  max_lt (by norm_num) (by linarith)

/-- For zero data with `σ₀ < 2`, `Δ_ζ` has order `< 2` (namely at most `orderExponent σ₀`; at
most every `τ ∈ [1, 2]` with `τ > σ₀` by `orderLE_zetaDet`). -/
theorem orderLE_zetaDet_of_zeroData (Z : ZetaReflection.ZeroData ι) (hσ : Z.σ₀ < 2) :
    OrderLE (zetaDet Z.lam ζ'₀ ζ₁) (orderExponent Z.σ₀) :=
  orderLE_zetaDet (one_le_orderExponent _) (orderExponent_lt_two hσ).le
    (Z.summable _ (lt_orderExponent hσ))

/-- **The fields `hadamard` and `zetanorm_zero` of `K3Atoms.HWKB.DetDataCore`**, derived: for an
`ι`-family of zeros `Z` (`K3Atoms.ZetaReflection.ZeroData`, the family used for the reflection
of `ζ_D`) with `σ₀ < 2`, an entire `D` of order `ρ < 2` whose analytic order at every `z` is
`#{i | −λ_i = z}`, and any constants `ζ'₀`, `ζ₁`, the choices `Δζ := zetaDet Z.lam ζ'₀ ζ₁`,
`κ₀ := kappa0 D ζ'₀`, `κ₁ := kappa1 D ζ₁` satisfy
`∀ a, D a = exp (κ₀ + κ₁ * a) * Δζ a` and `Δζ 0 = exp (-ζ'₀)`.

v3: eq:det-kappa, l. 5034; eq:det-zetanorm, l. 5022 -/
theorem hadamard_of_zeroData (Z : ZetaReflection.ZeroData ι) (hσ : Z.σ₀ < 2)
    {D : ℂ → ℂ} (hD : Differentiable ℂ D) {ρ : ℝ} (hρ : ρ < 2) (hDo : OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞)) (ζ'₀ ζ₁ : ℂ) :
    (∀ a, D a = cexp (kappa0 D ζ'₀ + kappa1 D ζ₁ * a) * zetaDet Z.lam ζ'₀ ζ₁ a) ∧
      zetaDet Z.lam ζ'₀ ζ₁ 0 = cexp (-ζ'₀) := by
  have h2 := Z.summable 2 hσ
  refine ⟨hadamard_kappa h2 (one_le_orderExponent _) (orderExponent_lt_two hσ)
    (Z.summable _ (lt_orderExponent hσ)) hD hρ hDo
    (fun z ↦ (hzeros z).trans (analyticOrderAt_zetaDet Z.lam_ne_zero h2 z).symm),
    zetaDet_zero _ _ _⟩

/-! ### Non-vacuity -/

/-- The hypotheses of `hadamard_of_zeroData` are satisfiable by an infinite family: the two-ray
model `K3Atoms.ZetaReflection.ZeroData.twoRay` (`σ₀ = 5/4`, the paper's exponent), with
`D(a) = e^{1 + 2a} Δ_ζ(a)` and `ζ'₀ = ζ₁ = 0`; the theorem then returns the factorisation with
`κ₀ = log D(0)`, `κ₁ = D′(0)/D(0)`. -/
example : let Z := ZetaReflection.ZeroData.twoRay
    let D := fun a ↦ cexp (1 + 2 * a) * zetaDet Z.lam 0 0 a
    ∀ a, D a = cexp (kappa0 D 0 + kappa1 D 0 * a) * zetaDet Z.lam 0 0 a := by
  intro Z D
  have hσ : Z.σ₀ < 2 := by
    show (5 / 4 : ℝ) < 2
    norm_num
  have h2 := Z.summable 2 hσ
  have hΔ : Differentiable ℂ (zetaDet Z.lam 0 0) := differentiable_zetaDet h2
  have he : Differentiable ℂ fun a : ℂ ↦ cexp (1 + 2 * a) := by fun_prop
  have hD : Differentiable ℂ D := he.mul hΔ
  have hDo : OrderLE D (orderExponent Z.σ₀) := by
    have h1 := ((orderLE_cexp_mul (2 : ℂ)).const_mul (cexp 1)).mono (one_le_orderExponent Z.σ₀)
    have h1' : OrderLE (fun a : ℂ ↦ cexp (1 + 2 * a)) (orderExponent Z.σ₀) := by
      convert h1 using 1
      funext a
      rw [Complex.exp_add]
    exact h1'.mul (orderLE_zetaDet_of_zeroData Z hσ)
  have hzeros (z : ℂ) : analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞) := by
    have ha : AnalyticAt ℂ (fun a : ℂ ↦ cexp (1 + 2 * a)) z := he.analyticAt z
    rw [show D = (fun a : ℂ ↦ cexp (1 + 2 * a)) * zetaDet Z.lam 0 0 from rfl,
      analyticOrderAt_mul ha (hΔ.analyticAt z),
      ha.analyticOrderAt_eq_zero.mpr (exp_ne_zero _), zero_add,
      analyticOrderAt_zetaDet Z.lam_ne_zero h2 z]
  exact (hadamard_of_zeroData Z hσ hD (orderExponent_lt_two hσ) hDo hzeros 0 0).1

end K3Atoms.DetHadamard
