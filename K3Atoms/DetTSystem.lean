module

public import Mathlib
public import K3Atoms.SpecialValues
public import K3Atoms.ZetaReflection

/-!
# The `A₂` `T`-system of the spectral determinant and its consequences on the Stokes ray

Supports, in arXiv:2608.12191 (v3), Lemma `lem:det-tsystem` (the functional
equation `D(a) D(ω⁻²a) = 4e^{iπ/5} + 2e^{iπ/10} D(ω⁻¹a)`) and the real-part statement of the
corollary on the Stokes ray `arg a = π/5` (median sum, weight `½`), together with Lemma
`lem:det-reflection` in the form used there.

Throughout, `e₁₀ = e^{iπ/10}` (`SpecialValues.e10`), `ω = e₁₀⁴`, `κ₀ = log 2 + iπ/10`, so
`e^{κ₀} = 2e₁₀`, `4e^{iπ/5} = 4e₁₀²`, and `d = e^{−κ₀} D` (`dn`).

## The `T`-system from Wronskians (Lemma `lem:det-tsystem`)

The proof in the paper is the Plücker relation `[02][13] = [01][23] + [03][12]` for the
Wronskians `[jk] = W[y_j, y_k]` of Sibuya's solutions `y_k(x,a) = y₀(ω^{−k}x, ω^{−2k}a)`,
together with the value `[01] = 2ω^{3/4} = 2e₁₀³` of the adjacent Wronskian. Wronskians are
independent of `x`, so it suffices to work with the Cauchy data of `y₀(·, a)` at `x = 0`:
`y(a) = y₀(0,a)`, `v(a) = ∂ₓy₀(0,a)`. Then `y_k` has Cauchy data
`(y(ω^{−2k}a), ω^{−k} v(ω^{−2k}a))` at `0`, and

* `adjW q y v a = [01](a) = y(a) · q v(q²a) − v(a) y(q²a)`,
* `detW q y v a = [02](a) = y(a) · q² v(q⁴a) − v(a) y(q⁴a) = D(a)`,

with `q = ω⁻¹`. `detW_tsystem` proves: if `q⁵ = 1` and `[01] ≡ w` is constant, then
`D(a) D(q²a) = q w² − q³ w D(q a)`. With `w = 2e₁₀³` the constants are `4e₁₀²` and `2e₁₀`
(`SibuyaCauchy.tsystem`). The reflection Lemma `lem:det-reflection` follows in the same model
from the reality `conj (y₀(x̄, ā)) = y₀(x, a)` (`SibuyaCauchy.reflection`), and so does Sibuya's
value `D(0) = (1 + ω) · 2e^{−iπ/10}` (`SibuyaCauchy.D_zero`), the input `hsib` of `DetLGMain`.

## Main definitions

* `kappa0`, `dn`: `κ₀ = log 2 + iπ/10` and `d = e^{−κ₀} D`.
* `TSystem D`: eq. `eq:det-tsystem`; `Reflection D`: eq. `eq:det-reflection`.
* `adjW`, `detW`: the Wronskians `[01]`, `[02]` in terms of the Cauchy data at `x = 0`.
* `SibuyaCauchy`: the Cauchy data `y, v` of Sibuya's solution with the two inputs: the adjacent
  Wronskian `[01] ≡ 2e₁₀³` (Sibuya's asymptotics) and real-normalisation.

## Main results

* `detW_tsystem` (Plücker), `SibuyaCauchy.tsystem`, `SibuyaCauchy.reflection`,
  `SibuyaCauchy.D_zero`; non-vacuity: `SibuyaCauchy.const` (constant Cauchy data, `d ≡ φ`).
* `tsystem_iff_dn`: the normalised form `d(a) d(ω⁻²a) = 1 + d(ω⁻¹a)`.
* `Reflection.dn_refl`: `d(ω⁻¹ ā) = conj d(a)`; `Reflection.eq_zero_iff`: the zero set is
  `ι`-invariant.
* On the Stokes ray (`conj a = ω⁻¹ a`, i.e. `a ∈ e^{iπ/5} ℝ`): `normSq_dn_on_ray`
  (`|d(a)|² = 1 + d(ω⁻¹a)`), `dn_rot_real_on_ray` (`d(ω⁻¹a)` is real),
  `re_log_sub_on_ray` (`Re(log D − κ₀ − T) = ½ log(1 + d(ω⁻¹a))` for every purely imaginary
  `T` and every branch of `log D`), `re_log_sub_on_ray_exp` (the form `½ log(1 + e^X)`),
  `re_Zm_on_ray` (every truncation of the period series is purely imaginary on the ray, given
  `K_{2k} = P_k e^{iπν_k/5}`, eq. `eq:lg-Kreal`), and the combination `sr_median_re`.
* `re_lateral_of_jump`: the median algebra (`S₋ = −conj S₊` and a real jump `J` give
  `Re S₊ = J/2`, median sum imaginary).

## What is assumed

`TSystem` and `Reflection` are hypotheses of the consequences; both are *derived* in the
Cauchy-data model `SibuyaCauchy`, whose two fields are the analytic inputs (Sibuya's adjacent
Wronskian, real-normalisation of `y₀`). The identification of `d(ω⁻¹a)` with the Borel-summed
Voros symbol `e^{X}` (Theorem `thm:det-stokes`) is not formalized; `re_log_sub_on_ray_exp`
takes `d(ω⁻¹a) = e^X` as a hypothesis.
-/

@[expose] public section

open Complex ComplexConjugate K3Atoms.SpecialValues Finset
open scoped Real

namespace K3Atoms.DetTSystem

/-! ### Constants -/

/-- `κ₀ = log 2 + iπ/10`, the constant of Prop. `prop:det-log2` and of the `T`-system.

v3: beyond (cf. lem:det-tsystem, l. 7579) -/
noncomputable def kappa0 : ℂ := (Real.log 2 : ℂ) + π * I / 10

theorem exp_kappa0 : exp kappa0 = 2 * e10 := by
  rw [kappa0, Complex.exp_add, ← ofReal_exp, Real.exp_log (by norm_num), e10]
  push_cast; ring

theorem e10_pow_twenty : e10 ^ 20 = 1 := by
  rw [show (20 : ℕ) = 10 * 2 by rfl, pow_mul, e10_pow_ten]; norm_num

theorem e10_inv : e10⁻¹ = e10 ^ 19 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ']
  exact e10_pow_twenty

theorem exp_neg_kappa0 : exp (-kappa0) = e10 ^ 19 / 2 := by
  rw [Complex.exp_neg, exp_kappa0, mul_inv, e10_inv]
  ring

theorem omega_inv_eq_e10 : ω⁻¹ = e10 ^ 16 := by
  rw [omega_eq]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add]
  exact e10_pow_twenty

theorem conj_e10 : conj e10 = e10 ^ 19 := by
  have h0 := e10_ne_zero
  have hc : conj e10 = e10⁻¹ := by
    rw [e10, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp only [map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat]
    ring
  rw [hc, e10_inv]

theorem conj_exp_neg_kappa0 : conj (exp (-kappa0)) = e10 / 2 := by
  rw [exp_neg_kappa0, map_div₀, map_pow, conj_e10, ← pow_mul, map_ofNat,
    show 19 * 19 = 20 * 18 + 1 by norm_num, pow_succ, pow_mul, e10_pow_twenty, one_pow, one_mul]

theorem conj_omega_inv' : conj ω⁻¹ = ω := ZetaReflection.conj_omega_inv

/-- `d = e^{−κ₀} D`.

v3: beyond (cf. lem:det-tsystem, l. 7579) -/
noncomputable def dn (D : ℂ → ℂ) (a : ℂ) : ℂ := exp (-kappa0) * D a

theorem D_eq_exp_kappa0_mul_dn (D : ℂ → ℂ) (a : ℂ) : D a = exp kappa0 * dn D a := by
  rw [dn, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-! ### The two functional equations -/

/-- **The `T`-system** (Lemma `lem:det-tsystem`, eq. `eq:det-tsystem`):
`D(a) D(ω⁻²a) = 4e^{iπ/5} + 2e^{iπ/10} D(ω⁻¹a)` for all `a`, with `e^{iπ/10} = e₁₀`.

v3: beyond (cf. lem:det-tsystem, l. 7579) -/
def TSystem (D : ℂ → ℂ) : Prop :=
  ∀ a : ℂ, D a * D (ω⁻¹ ^ 2 * a) = 4 * e10 ^ 2 + 2 * e10 * D (ω⁻¹ * a)

/-- **The reflection** (Lemma `lem:det-reflection`, eq. `eq:det-reflection`):
`D(ω⁻¹ ā) = −ω³ conj D(a)` for all `a`; the form of the hypothesis of
`SpecialValues.reflection_at_zero`.

v3: lem:det-reflection, l. 5432 -/
def Reflection (D : ℂ → ℂ) : Prop :=
  ∀ a : ℂ, D (ω⁻¹ * conj a) = -ω ^ 3 * conj (D a)

/-- **The normalised `T`-system**: `D` satisfies eq. `eq:det-tsystem` iff `d = e^{−κ₀}D`
satisfies `d(a) d(ω⁻²a) = 1 + d(ω⁻¹a)`, the `A₂` exchange relation (period five).

v3: beyond (cf. lem:det-tsystem, l. 7579) -/
theorem tsystem_iff_dn (D : ℂ → ℂ) :
    TSystem D ↔ ∀ a : ℂ, dn D a * dn D (ω⁻¹ ^ 2 * a) = 1 + dn D (ω⁻¹ * a) := by
  simp only [dn, exp_neg_kappa0]
  refine forall_congr' fun a ↦ ?_
  constructor
  · intro h
    linear_combination (e10 ^ 38 / 4) * h
      + (e10 ^ 20 + 1 + e10 ^ 19 * D (ω⁻¹ * a) / 2) * e10_pow_twenty
  · intro h
    linear_combination 4 * e10 ^ 2 * h
      + (-(D a * D (ω⁻¹ ^ 2 * a)) * (e10 ^ 20 + 1) + 2 * e10 * D (ω⁻¹ * a)) * e10_pow_twenty

/-- The reflection for `d`: `d(ω⁻¹ ā) = conj d(a)`, as `−ω³ e^{κ̄₀} = e^{κ₀}`.

v3: beyond (cf. lem:det-reflection, l. 5432) -/
theorem Reflection.dn_refl {D : ℂ → ℂ} (hR : Reflection D) (a : ℂ) :
    dn D (ω⁻¹ * conj a) = conj (dn D a) := by
  rw [DetTSystem.dn, DetTSystem.dn, hR, map_mul, conj_exp_neg_kappa0, exp_neg_kappa0,
    neg_omega_cube]
  linear_combination (conj (D a) / 2) * e10 * e10_pow_twenty

/-- The zero set of `D` is invariant under `ι(a) = ω⁻¹ ā`.

v3: lem:det-reflection, l. 5432 -/
theorem Reflection.eq_zero_iff {D : ℂ → ℂ} (hR : Reflection D) (a : ℂ) :
    D (ω⁻¹ * conj a) = 0 ↔ D a = 0 := by
  have hω : -ω ^ 3 ≠ 0 := by rw [neg_omega_cube]; exact pow_ne_zero _ e10_ne_zero
  rw [hR, mul_eq_zero, map_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hω, Or.inr⟩

/-! ### The `T`-system from the Plücker relation -/

section Plucker

variable (q : ℂ) (y v : ℂ → ℂ)

/-- The adjacent Wronskian `[01](a) = W[y₀, y₁]` from the Cauchy data `(y(a), v(a))` of `y₀`
at `x = 0`, with `q = ω⁻¹`: `y₁` has Cauchy data `(y(q²a), q v(q²a))`.

v3: beyond (cf. lem:det-tsystem, l. 7579) -/
def adjW (a : ℂ) : ℂ := y a * (q * v (q ^ 2 * a)) - v a * y (q ^ 2 * a)

/-- The Wronskian `[02](a) = W[y₀, y₂] = D(a)` from the Cauchy data at `x = 0`.

v3: beyond (cf. lem:det-tsystem, l. 7579) -/
def detW (a : ℂ) : ℂ := y a * (q ^ 2 * v (q ^ 4 * a)) - v a * y (q ^ 4 * a)

variable {q}

/-- **The `T`-system from the Plücker relation** (proof of Lemma `lem:det-tsystem`): for
`q⁵ = 1` and a constant adjacent Wronskian `[01] ≡ w`,
`D(a) D(q²a) = q w² − q³ w D(q a)`, `D = [02]`.

v3: beyond (cf. lem:det-tsystem, l. 7579) -/
theorem detW_tsystem (h5 : q ^ 5 = 1) {w : ℂ} (hw : ∀ a, adjW q y v a = w) (a : ℂ) :
    detW q y v a * detW q y v (q ^ 2 * a) = q * w ^ 2 - q ^ 3 * w * detW q y v (q * a) := by
  have e1 : q ^ 4 * (q ^ 2 * a) = q * a := by linear_combination (q * a) * h5
  have e2 : q ^ 4 * (q * a) = a := by linear_combination a * h5
  have e3 : q ^ 2 * (q ^ 2 * a) = q ^ 4 * a := by ring
  have e4 : q ^ 2 * (q ^ 4 * a) = q * a := by linear_combination (q * a) * h5
  have ha := hw a
  have hb := hw (q ^ 2 * a)
  have hc := hw (q ^ 4 * a)
  simp only [adjW, detW, e1, e2, e3, e4] at ha hb hc ⊢
  linear_combination q * (y (q ^ 4 * a) * (q * v (q * a)) - v (q ^ 4 * a) * y (q * a)) * ha
    + q * w * hc
    - q ^ 3 * (y (q * a) * (q ^ 2 * v a) - v (q * a) * y a) * hb
    + (y (q ^ 2 * a) * (q * v (q ^ 4 * a)) - v (q ^ 2 * a) * y (q ^ 4 * a)) * y (q * a) * v a
      * h5

end Plucker

/-- **Sibuya's solution through its Cauchy data at `x = 0`.** `y a = y₀(0,a)`,
`v a = ∂ₓy₀(0,a)` for the subdominant solution `y₀` of `−y″ + (x³ + ax)y = 0` normalised on
the positive axis. The two fields are the analytic inputs of Lemmas `lem:det-tsystem` and
`lem:det-reflection`: the adjacent Wronskian `[01] = 2ω^{3/4} = 2e^{3iπ/10}` (Sibuya's
asymptotics on the common sector of `y₀` and `y₁`) and real-normalisation
`conj (y₀(x̄, ā)) = y₀(x, a)` at `x = 0`. `D = [02]` is then `SibuyaCauchy.D`.

v3: beyond (cf. lem:det-tsystem, l. 7579; lem:det-reflection, l. 5432) -/
structure SibuyaCauchy where
  /-- `y₀(0, a)`. -/
  y : ℂ → ℂ
  /-- `∂ₓ y₀(0, a)`. -/
  v : ℂ → ℂ
  /-- The adjacent Wronskian `W[y₀, y₁] = 2e₁₀³ = 2ω^{3/4}`, independent of `a`. -/
  adjacent : ∀ a, adjW ω⁻¹ y v a = 2 * e10 ^ 3
  /-- `y₀` is real for real `a` on the real axis: `conj (y(ā)) = y(a)`. -/
  real_y : ∀ a, conj (y (conj a)) = y a
  /-- `conj (v(ā)) = v(a)`. -/
  real_v : ∀ a, conj (v (conj a)) = v a

namespace SibuyaCauchy

variable (S : SibuyaCauchy)

/-- `D(a) = W[y₀, y₂](a)`.

v3: beyond (cf. lem:det-tsystem, l. 7579) -/
noncomputable def D (a : ℂ) : ℂ := detW ω⁻¹ S.y S.v a

theorem omega_inv_pow_five : ω⁻¹ ^ 5 = 1 := by
  rw [omega_inv_eq_e10, ← pow_mul]
  rw [show 16 * 5 = 20 * 4 by rfl, pow_mul, e10_pow_twenty, one_pow]

/-- **Lemma `lem:det-tsystem` from the Cauchy data**: `D = [02]` satisfies the `T`-system.

v3: beyond (cf. lem:det-tsystem, l. 7579) -/
theorem tsystem : TSystem S.D := by
  intro a
  have h := detW_tsystem S.y S.v omega_inv_pow_five S.adjacent a
  simp only [D]
  rw [h, omega_inv_eq_e10]
  linear_combination 4 * e10 ^ 2 * e10_pow_twenty
    - 2 * e10 * detW (e10 ^ 16) S.y S.v (e10 ^ 16 * a) * e10 ^ 10 * (e10 ^ 20 + 1) * e10_pow_twenty
    - 2 * e10 * detW (e10 ^ 16) S.y S.v (e10 ^ 16 * a) * e10_pow_ten

/-- **Lemma `lem:det-reflection` from the Cauchy data**: real-normalisation of `y₀` gives
`D(ω⁻¹ā) = −ω³ conj D(a)`.

v3: beyond (cf. lem:det-reflection, l. 5432) -/
theorem reflection : Reflection S.D := by
  intro a
  have hq := omega_inv_pow_five
  have hy : ∀ z, conj (S.y z) = S.y (conj z) := fun z ↦ by
    simpa using S.real_y (conj z)
  have hv : ∀ z, conj (S.v z) = S.v (conj z) := fun z ↦ by
    simpa using S.real_v (conj z)
  have hcq : conj ω⁻¹ = ω⁻¹ ^ 4 := by
    rw [conj_omega_inv', omega_inv_eq_e10, omega_eq, ← pow_mul]
    linear_combination (-(e10 ^ 4) * (e10 ^ 40 + e10 ^ 20 + 1)) * e10_pow_twenty
  have hω3 : -ω ^ 3 = -(ω⁻¹ ^ 2) := by
    rw [neg_omega_cube, omega_inv_eq_e10, ← pow_mul]
    linear_combination e10 ^ 2 * e10_pow_ten + e10 ^ 12 * e10_pow_twenty
  have e1 : ω⁻¹ ^ 4 * (ω⁻¹ * conj a) = conj a := by linear_combination conj a * hq
  have e2 : (ω⁻¹ ^ 4) ^ 4 * conj a = ω⁻¹ * conj a := by
    linear_combination (ω⁻¹ * conj a) * (1 + ω⁻¹ ^ 5 + ω⁻¹ ^ 10) * hq
  simp only [D, detW, map_sub, map_mul, map_pow, hy, hv, e1, e2, hcq, hω3]
  linear_combination (S.y (conj a) * S.v (ω⁻¹ * conj a)) * (1 + ω⁻¹ ^ 5) * hq

/-- **Sibuya's value of `D(0)`** from the Cauchy data: `D(0) = (1 + ω)·2e^{−iπ/10}`, the
hypothesis `hsib` of `DetLGMain` (at `a = 0`, `[02] = (q + 1)[01]`).

v3: beyond (cf. lem:det-tsystem, l. 7579) -/
theorem D_zero : S.D 0 = (1 + ω) * (2 * exp (-(π * I / 10))) := by
  have h := S.adjacent 0
  simp only [adjW, mul_zero] at h
  simp only [D, detW, mul_zero]
  rw [omega_inv_eq_e10] at h ⊢
  rw [Complex.exp_neg, ← e10, e10_inv, omega_eq]
  have hq : S.y 0 * S.v 0 * (e10 ^ 16 - 1) = 2 * e10 ^ 3 := by linear_combination h
  linear_combination (e10 ^ 16 + 1) * hq - 2 * e10 ^ 3 * e10_pow_twenty

/-- **Non-vacuity**: constant Cauchy data `y ≡ 1`, `v ≡ −1/sin(π/5)` satisfy both inputs. Then
`D ≡ D(0) = 4cos(π/5)e₁₀` and `d ≡ φ` (`const_dn`), the constant solution of `d² = 1 + d`.

v3: beyond (cf. lem:det-tsystem, l. 7579) -/
noncomputable def const : SibuyaCauchy where
  y := fun _ ↦ 1
  v := fun _ ↦ ((-1 / Real.sin (π / 5) : ℝ) : ℂ)
  adjacent := by
    intro a
    have hs0 : Real.sin (π / 5) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
    have hs : ((Real.sin (π / 5) : ℝ) : ℂ) * (2 * e10 ^ 5) = e10 ^ 2 - e10 ^ 38 := by
      rw [sin_pi_div_five_e10, e10_pow_five, ← inv_pow, e10_inv, ← pow_mul]
      field_simp
      ring
    have hs0' : ((Real.sin (π / 5) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs0
    simp only [adjW, omega_inv_eq_e10, ofReal_div, ofReal_neg, ofReal_one]
    field_simp
    linear_combination (-(e10 ^ 18)) * hs
      + (2 * e10 ^ 3 * ((Real.sin (π / 5) : ℝ) : ℂ) - 1 + e10 ^ 16 * (e10 ^ 20 + 1))
        * e10_pow_twenty
  real_y := fun _ ↦ by simp
  real_v := fun _ ↦ conj_ofReal _

theorem const_D (a : ℂ) : const.D a = D00 := by
  have h : const.D a = const.D 0 := rfl
  rw [h, D_zero, one_add_omega_mul_wronskian]

/-- In the constant model `d ≡ φ`.

v3: beyond (cf. lem:det-tsystem, l. 7579) -/
theorem const_dn (a : ℂ) : dn const.D a = (Real.goldenRatio : ℂ) := by
  rw [dn, const_D, exp_neg_kappa0, D00_eq_two_goldenRatio_mul]
  linear_combination (Real.goldenRatio : ℂ) * e10_pow_twenty

end SibuyaCauchy

/-! ### The truncated period series -/

/-- `ν_k = 5/4 − 5k/2`, the exponent of `Z_{2k}`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
noncomputable def nu (k : ℕ) : ℝ := 5 / 4 - 5 / 2 * k

/-- `Z_N(γ₋)(a) = ∑_{k<N} K_{2k} a^{ν_k}` (eq. `eq:lg-ZN`, principal powers); `K k = K_{2k}`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
noncomputable def Zm (K : ℕ → ℂ) (N : ℕ) (a : ℂ) : ℂ :=
  ∑ k ∈ range N, K k * a ^ (nu k : ℂ)

/-- `Z_N(γ₊)(a) = ∑_{k<N} (−i)(−1)^k K_{2k} a^{ν_k}` (eq. `eq:lg-ZN`).

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
noncomputable def Zp (K : ℕ → ℂ) (N : ℕ) (a : ℂ) : ℂ :=
  ∑ k ∈ range N, -I * (-1) ^ k * K k * a ^ (nu k : ℂ)

theorem log_ofReal_mul_exp {r : ℝ} (hr : 0 < r) {θ : ℝ} (h1 : -π < θ) (h2 : θ ≤ π) :
    log ((r : ℂ) * exp (θ * I)) = Real.log r + θ * I := by
  have he : (r : ℂ) * exp (θ * I) = exp ((Real.log r : ℂ) + θ * I) := by
    rw [Complex.exp_add, ← ofReal_exp, Real.exp_log hr]
  rw [he, log_exp] <;> simp [h1, h2]

/-! ### The Stokes ray `arg a = π/5` -/

/-- The ray `a = r e^{iπ/5}` satisfies `conj a = ω⁻¹ a`: `ω⁻²a = ι(a)` and `ω⁻¹a` is fixed by `ι`.

v3: beyond (cf. lem:det-reflection, l. 5432) -/
theorem conj_on_ray (r : ℝ) : conj ((r : ℂ) * e10 ^ 2) = ω⁻¹ * ((r : ℂ) * e10 ^ 2) := by
  rw [map_mul, conj_ofReal, map_pow, conj_e10, omega_inv_eq_e10, ← pow_mul]
  linear_combination (r : ℂ) * e10 ^ 18 * e10_pow_twenty

theorem Reflection.dn_rot_two_on_ray {D : ℂ → ℂ} (hR : Reflection D) {a : ℂ}
    (ha : conj a = ω⁻¹ * a) : dn D (ω⁻¹ ^ 2 * a) = conj (dn D a) := by
  have h := hR.dn_refl a
  rwa [ha, ← mul_assoc, ← pow_two] at h

/-- On the ray, `d(ω⁻¹a)` is real (`ι` fixes `ω⁻¹a`).

v3: beyond (cf. lem:det-reflection, l. 5432) -/
theorem Reflection.dn_rot_real_on_ray {D : ℂ → ℂ} (hR : Reflection D) {a : ℂ}
    (ha : conj a = ω⁻¹ * a) : conj (dn D (ω⁻¹ * a)) = dn D (ω⁻¹ * a) := by
  have hω : ω ≠ 0 := by rw [omega_eq]; exact pow_ne_zero _ e10_ne_zero
  have h := hR.dn_refl (ω⁻¹ * a)
  rw [map_mul, conj_omega_inv', ha, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hω, one_mul] at h
  exact h.symm

/-- **`|d(a)|² = 1 + d(ω⁻¹a)` on the Stokes ray** (first identity of eq. `eq:sr-median`), from
the `T`-system and the reflection.

v3: beyond (cf. lem:det-tsystem, l. 7579; lem:det-reflection, l. 5432) -/
theorem normSq_dn_on_ray {D : ℂ → ℂ} (hT : TSystem D) (hR : Reflection D) {a : ℂ}
    (ha : conj a = ω⁻¹ * a) : ((‖dn D a‖ ^ 2 : ℝ) : ℂ) = 1 + dn D (ω⁻¹ * a) := by
  rw [← (tsystem_iff_dn D).1 hT a, hR.dn_rot_two_on_ray ha, Complex.mul_conj,
    normSq_eq_norm_sq]

theorem norm_sq_dn_on_ray {D : ℂ → ℂ} (hT : TSystem D) (hR : Reflection D) {a : ℂ}
    (ha : conj a = ω⁻¹ * a) : ‖dn D a‖ ^ 2 = 1 + (dn D (ω⁻¹ * a)).re := by
  have h := congrArg re (normSq_dn_on_ray hT hR ha)
  rwa [ofReal_re, add_re, one_re] at h

/-- **The real part on the Stokes ray** (cor. on the Stokes ray, eq. `eq:sr-median`, real part):
for every branch `L` of `log D(a)` and every purely imaginary `T`,
`Re(L − κ₀ − T) = ½ log(1 + d(ω⁻¹a))`.

v3: beyond (cf. lem:det-tsystem, l. 7579; lem:det-reflection, l. 5432) -/
theorem re_log_sub_on_ray {D : ℂ → ℂ} (hT : TSystem D) (hR : Reflection D) {a L T : ℂ}
    (ha : conj a = ω⁻¹ * a) (hL : exp L = D a) (hT0 : T.re = 0) :
    (L - kappa0 - T).re = Real.log (1 + (dn D (ω⁻¹ * a)).re) / 2 := by
  have hn := norm_sq_dn_on_ray hT hR ha
  have hdn : ‖dn D a‖ = Real.exp L.re / 2 := by
    rw [dn, norm_mul, exp_neg_kappa0, ← hL, Complex.norm_exp, norm_div, norm_pow, norm_e10]
    simp only [one_pow, Complex.norm_ofNat]
    ring
  have hk : kappa0.re = Real.log 2 := by
    rw [kappa0, add_re, ofReal_re]; simp
  rw [← hn, hdn, Real.log_pow, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  simp only [sub_re, hk, hT0]
  push_cast; ring

/-- The same with `d(ω⁻¹a) = e^X`, `X` real: `Re(L − κ₀ − T) = ½ log(1 + e^X)`.

v3: beyond (cf. lem:det-tsystem, l. 7579; lem:det-reflection, l. 5432) -/
theorem re_log_sub_on_ray_exp {D : ℂ → ℂ} (hT : TSystem D) (hR : Reflection D) {a L T : ℂ}
    {X : ℝ} (ha : conj a = ω⁻¹ * a) (hL : exp L = D a) (hT0 : T.re = 0)
    (hX : dn D (ω⁻¹ * a) = (Real.exp X : ℂ)) :
    (L - kappa0 - T).re = Real.log (1 + Real.exp X) / 2 := by
  rw [re_log_sub_on_ray hT hR ha hL hT0, hX, ofReal_re]

/-- **Every truncation is purely imaginary on the ray**: if `K_{2k} = P_k e^{iπν_k/5}` with
`P_k` real (eq. `eq:lg-Kreal`), then `Re Z_N(γ₋)(r e^{iπ/5}) = 0` for `r > 0`
(`Z_{2k}(γ₋)(a) = i(−1)^k P_k r^{ν_k}`).

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem re_Zm_on_ray {K : ℕ → ℂ} (P : ℕ → ℝ) (hK : ∀ k, K k = P k * exp (π * I * nu k / 5))
    (N : ℕ) {r : ℝ} (hr : 0 < r) : (Zm K N ((r : ℂ) * e10 ^ 2)).re = 0 := by
  have hpos : (0 : ℝ) < π := Real.pi_pos
  have hlog : log ((r : ℂ) * e10 ^ 2) = Real.log r + ((π / 5 : ℝ) : ℂ) * I := by
    rw [← exp_two_e10, log_ofReal_mul_exp hr (by linarith) (by linarith)]
  have hne : (r : ℂ) * e10 ^ 2 ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (pow_ne_zero _ e10_ne_zero)
  have hterm : ∀ k, K k * ((r : ℂ) * e10 ^ 2) ^ (nu k : ℂ) =
      ((P k * Real.exp (Real.log r * nu k) * (-1) ^ k : ℝ) : ℂ) * I := by
    intro k
    rw [cpow_def_of_ne_zero hne, hlog, hK, mul_assoc, ← Complex.exp_add]
    have harg : π * I * (nu k : ℂ) / 5 + (Real.log r + ((π / 5 : ℝ) : ℂ) * I) * (nu k : ℂ)
        = ((Real.log r * nu k : ℝ) : ℂ) + π * I * 2⁻¹ + (k : ℂ) * (-(π * I)) := by
      simp only [nu]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_natCast_mul, exp_neg_pi_mul_I,
      ← ofReal_exp]
    have hI : exp (π * I * 2⁻¹) = I := by
      rw [show (π : ℂ) * I * 2⁻¹ = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
        ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hI]; push_cast; ring
  rw [Zm, re_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hterm, mul_I_re, ofReal_im, neg_zero]

/-- **Cor. on the Stokes ray, real part, assembled**: for `a = r e^{iπ/5}`, `r > 0`, the
`T`-system, the reflection and `K_{2k} = P_k e^{iπν_k/5}` give, for every `N` and every branch
`L` of `log D(a)`, `Re(L − κ₀ − Z_N(γ₋)(a)) = ½ log(1 + d(ω⁻¹a))`.

v3: beyond (cf. lem:det-tsystem, l. 7579; lem:det-reflection, l. 5432; thm:det-twoterm, l. 7622) -/
theorem sr_median_re {D : ℂ → ℂ} (hT : TSystem D) (hR : Reflection D) {K : ℕ → ℂ} (P : ℕ → ℝ)
    (hK : ∀ k, K k = P k * exp (π * I * nu k / 5)) (N : ℕ) {r : ℝ} (hr : 0 < r) {L : ℂ}
    (hL : exp L = D ((r : ℂ) * e10 ^ 2)) :
    (L - kappa0 - Zm K N ((r : ℂ) * e10 ^ 2)).re =
      Real.log (1 + (dn D (ω⁻¹ * ((r : ℂ) * e10 ^ 2))).re) / 2 :=
  re_log_sub_on_ray hT hR (conj_on_ray r) hL (re_Zm_on_ray P hK N hr)

/-- **The median algebra**: if the lateral sums satisfy `S₋ = −conj S₊` and the jump
`S₊ − S₋ = J` is real, then `Re S₊ = J/2` and the median `½(S₊ + S₋)` is imaginary.

v3: beyond (cf. conj:jumps, l. 6302) -/
theorem re_lateral_of_jump {Sp Sm : ℂ} {J : ℝ} (hconj : Sm = -conj Sp) (hjump : Sp - Sm = J) :
    Sp.re = J / 2 ∧ ((Sp + Sm) / 2).re = 0 := by
  subst hconj
  have h := congrArg re hjump
  simp only [add_re, conj_re, ofReal_re, sub_neg_eq_add] at h
  constructor
  · linarith
  · simp

end K3Atoms.DetTSystem
