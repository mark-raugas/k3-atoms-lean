module

public import Mathlib
public import K3Atoms.PeriodLink
public import K3Atoms.Mathlib.EllipticLegendre

/-!
# The Legendre relation for the periods of `y² = Q` (eq. `eq:app-symp`)

Supports, in arXiv:2608.12191 (v3), App. `app:det`, "The symplectic constant" (v3: l. 6844–6891):

  `dZ(γ₁) ∧ dZ(γ₂) = ¼(B₁A₂ − A₁B₂) da ∧ db = ±2πi da ∧ db`   (eq. `eq:app-symp`),

with `A_i = ∮_{γ_i} dx/y`, `B_i = ∮_{γ_i} x dx/y`, `dZ_i = ½(B_i da + A_i db)`.

The paper proves it by the Riemann bilinear relation and a residue at `∞`. Here it is proved on
the **real three-root locus** `Q(x) = (x − e₁)(x − e₂)(x − e₃)`, `e₁ < e₂ < e₃` (all real `(a, b)`
with `Δ < 0`), for the explicit cycles `γ_A` (around `[e₁, e₂]`) and `γ_B` (around `[e₂, e₃]`) of
`RealPeriods`/`PeriodLink`, by reducing the periods to complete elliptic integrals and applying
Legendre's relation `EllipticLegendre.legendre_relation`.

## Main definitions

* `modulus`: the elliptic modulus `m = (e₂ − e₁)/(e₃ − e₁)`.

## Main results

* `integral_sin_sq_subst`, `integral_sin_sq_subst'`: `x = α + (β − α) sin²φ` and
  `x = β − (β − α) sin²φ` on `[α, β]` (one-dimensional change of variables; no integrability
  hypothesis, the singular endpoints are handled by the Jacobian formula on `(0, π/2)`);
* `integral_A_one`, `integral_A_x`, `integral_B_one`, `integral_B_x`: with
  `m = (e₂ − e₁)/(e₃ − e₁)` and `k = 2/√(e₃ − e₁)`,
  `∫_{e₁}^{e₂} dx/√Q = k K(m)`, `∫_{e₁}^{e₂} x dx/√Q = k (e₃ K(m) − (e₃ − e₁) E(m))`,
  `∫_{e₂}^{e₃} dx/√(−Q) = k K(1 − m)`,
  `∫_{e₂}^{e₃} x dx/√(−Q) = k (e₁ K(1 − m) + (e₃ − e₁) E(1 − m))`;
* `legendre_real_periods`: `a₁b₂ − b₁a₂ = 2π` for the four real integrals;
* **`legendre_periods`**: `B(γ_A) A(γ_B) − A(γ_A) B(γ_B) = −8πi`;
* **`app_symp`**: for `Z₀` of `PeriodLink` (the periods `∮ y_{a′,b′} dz` along the fixed cycles),
  `∂_a Z_A ∂_b Z_B − ∂_b Z_A ∂_a Z_B = ¼(B_A A_B − A_A B_B) = −2πi`: eq. `eq:app-symp` with the
  sign `−` for the ordered pair `(γ_A, γ_B)` of positively oriented circles;
* **`app_symp_total`**: the same as an identity of 2-forms on `ℂ²`,
  `dZ_A ∧ dZ_B = ¼(B_A A_B − A_A B_B) da ∧ db = −2πi da ∧ db`, with `dZ_A`, `dZ_B` the total
  (Fréchet) differentials of `Z₀` at the base point (`PeriodLink.hasFDerivAt_Z0`).

## Implementation notes

Complex roots (every `(a, b)` with `Δ ≠ 0`): `K3Atoms.LegendreComplex` (`legendre_periods_complex`,
`app_symp_complex`, `app_symp_cubic`), which takes its constant from `legendre_periods` here.

## References

* arXiv:2608.12191 (v3), App. `app:det`, eq. `eq:app-symp`
-/

@[expose] public section

namespace K3Atoms.LegendrePeriods

open Real Set MeasureTheory intervalIntegral K3Atoms.EllipticLegendre
open K3Atoms.PeriodLink K3Atoms.RealPeriods K3Atoms.Periods

/-! ### The substitution `x = α + (β − α) sin²φ` -/

theorem sin_pos_of_mem {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) (π / 2)) : 0 < sin φ :=
  sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, pi_pos])

theorem cos_pos_of_mem {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) (π / 2)) : 0 < cos φ :=
  cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], hφ.2⟩

theorem image_sin_sq {α β : ℝ} (h : α < β) :
    (fun φ ↦ α + (β - α) * sin φ ^ 2) '' Ioo 0 (π / 2) = Ioo α β := by
  ext x
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have hs := sin_pos_of_mem hφ
    have hs1 : sin φ < 1 := by
      rw [← sin_pi_div_two]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hφ.1, pi_pos]) le_rfl hφ.2
    have hb : 0 < β - α := by linarith
    have h0 := mul_pos hb (pow_pos hs 2)
    have h1 : (β - α) * sin φ ^ 2 < (β - α) * 1 :=
      mul_lt_mul_of_pos_left (by nlinarith) hb
    constructor <;> linarith
  · rintro ⟨hx1, hx2⟩
    set y := √((x - α) / (β - α))
    have hq0 : 0 < (x - α) / (β - α) := div_pos (by linarith) (by linarith)
    have hq1 : (x - α) / (β - α) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hy0 : 0 < y := sqrt_pos.mpr hq0
    have hy1 : y < 1 := (sqrt_lt' one_pos).mpr (by simpa using hq1)
    refine ⟨arcsin y, ⟨arcsin_pos.mpr hy0, ?_⟩, ?_⟩
    · exact (arcsin_lt_pi_div_two).mpr hy1
    · rw [sin_arcsin (by linarith) hy1.le, sq_sqrt hq0.le]
      field_simp
      ring

theorem injOn_sin_sq {α β : ℝ} (h : α < β) :
    InjOn (fun φ ↦ α + (β - α) * sin φ ^ 2) (Ioo 0 (π / 2)) := by
  intro x hx y hy hxy
  simp only at hxy
  have hsq : sin x ^ 2 = sin y ^ 2 := by
    have hba : β - α ≠ 0 := by linarith
    have := mul_left_cancel₀ hba (add_left_cancel hxy)
    exact this
  have hs : sin x = sin y :=
    (sq_eq_sq₀ (sin_pos_of_mem hx).le (sin_pos_of_mem hy).le).mp hsq
  exact injOn_sin ⟨by linarith [hx.1, pi_pos], hx.2.le⟩ ⟨by linarith [hy.1, pi_pos], hy.2.le⟩ hs

theorem hasDerivWithinAt_sin_sq (α β : ℝ) (φ : ℝ) :
    HasDerivWithinAt (fun φ ↦ α + (β - α) * sin φ ^ 2) (2 * (β - α) * sin φ * cos φ)
      (Ioo 0 (π / 2)) φ := by
  have := (((hasDerivAt_sin φ).pow 2).const_mul (β - α)).const_add α
  refine (this.congr_deriv ?_).hasDerivWithinAt
  simp; ring

theorem integral_Ioo_eq (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- `∫_a^b f = ∫_a^b g` when `f = g` on `(a, b)`. -/
theorem integral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : EqOn f g (Ioo a b)) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [← integral_Ioo_eq f hab, ← integral_Ioo_eq g hab]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- **The substitution `x = α + (β − α) sin²φ`** on `[α, β]`, for any `g` (the integrals are
Bochner integrals; both sides are `0` together if `g` is not integrable). -/
theorem integral_sin_sq_subst (g : ℝ → ℝ) {α β : ℝ} (h : α < β) :
    ∫ x in α..β, g x
      = ∫ φ in (0 : ℝ)..π / 2, 2 * (β - α) * sin φ * cos φ * g (α + (β - α) * sin φ ^ 2) := by
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun φ _ ↦ hasDerivWithinAt_sin_sq α β φ) (injOn_sin_sq h) g
  rw [image_sin_sq h] at this
  rw [← integral_Ioo_eq _ h.le, this, ← integral_Ioo_eq _ hpi]
  refine setIntegral_congr_fun measurableSet_Ioo (fun φ hφ ↦ ?_)
  have hs := sin_pos_of_mem hφ
  have hc := cos_pos_of_mem hφ
  simp only [smul_eq_mul]
  rw [abs_of_pos (by have : 0 < β - α := by linarith
                     positivity)]

/-- **The substitution `x = β − (β − α) sin²φ`** on `[α, β]`. -/
theorem integral_sin_sq_subst' (g : ℝ → ℝ) {α β : ℝ} (h : α < β) :
    ∫ x in α..β, g x
      = ∫ φ in (0 : ℝ)..π / 2, 2 * (β - α) * sin φ * cos φ * g (β - (β - α) * sin φ ^ 2) := by
  rw [integral_sin_sq_subst g h]
  have := intervalIntegral.integral_comp_sub_left
    (fun φ ↦ 2 * (β - α) * sin φ * cos φ * g (α + (β - α) * sin φ ^ 2)) (a := 0) (b := π / 2)
    (π / 2)
  simp only [sub_zero, sub_self] at this
  rw [← this]
  refine intervalIntegral.integral_congr (fun φ _ ↦ ?_)
  simp only [sin_pi_div_two_sub, cos_pi_div_two_sub]
  have : α + (β - α) * cos φ ^ 2 = β - (β - α) * sin φ ^ 2 := by
    have := sin_sq_add_cos_sq φ
    linear_combination (β - α) * this
  rw [this]
  ring

/-! ### The four real periods as complete elliptic integrals -/

variable {e₁ e₂ e₃ : ℝ}

/-- The modulus `m = (e₂ − e₁)/(e₃ − e₁) ∈ (0, 1)`. -/
noncomputable def modulus (e₁ e₂ e₃ : ℝ) : ℝ := (e₂ - e₁) / (e₃ - e₁)

theorem modulus_pos (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) : 0 < modulus e₁ e₂ e₃ :=
  div_pos (by linarith) (by linarith)

theorem modulus_lt_one (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) : modulus e₁ e₂ e₃ < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

theorem one_sub_modulus (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) :
    1 - modulus e₁ e₂ e₃ = (e₃ - e₂) / (e₃ - e₁) := by
  unfold modulus
  have : e₃ - e₁ ≠ 0 := by linarith
  field_simp
  ring

/-- On `[e₁, e₂]` after `x = e₁ + (e₂ − e₁) sin²φ`:
`Q = (e₂ − e₁)² sin²φ cos²φ · (e₃ − e₁)(1 − m sin²φ)`. -/
theorem Qr_sub_A (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) (φ : ℝ) :
    Qr e₁ e₂ e₃ (e₁ + (e₂ - e₁) * sin φ ^ 2)
      = ((e₂ - e₁) * sin φ * cos φ) ^ 2 * ((e₃ - e₁) * (1 - modulus e₁ e₂ e₃ * sin φ ^ 2)) := by
  unfold Qr modulus
  have h31 : e₃ - e₁ ≠ 0 := by linarith
  have hc : cos φ ^ 2 = 1 - sin φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
  field_simp
  rw [hc]
  ring

/-- On `[e₂, e₃]` after `x = e₃ − (e₃ − e₂) sin²φ`:
`−Q = (e₃ − e₂)² sin²φ cos²φ · (e₃ − e₁)(1 − (1 − m) sin²φ)`. -/
theorem Qr_sub_B (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) (φ : ℝ) :
    -Qr e₁ e₂ e₃ (e₃ - (e₃ - e₂) * sin φ ^ 2)
      = ((e₃ - e₂) * sin φ * cos φ) ^ 2 *
          ((e₃ - e₁) * (1 - (1 - modulus e₁ e₂ e₃) * sin φ ^ 2)) := by
  rw [one_sub_modulus h₁₂ h₂₃]
  unfold Qr
  have h31 : e₃ - e₁ ≠ 0 := by linarith
  have hc : cos φ ^ 2 = 1 - sin φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
  field_simp
  rw [hc]
  ring

/-- The Jacobian factor against the square root: for `p > 0`, `w > 0`,
`2p / √(p² w) = 2/√w`. -/
theorem two_mul_div_sqrt {p w : ℝ} (hp : 0 < p) (hw : 0 < w) :
    2 * p * (1 / √(p ^ 2 * w)) = 2 / √w := by
  rw [sqrt_mul (sq_nonneg p), sqrt_sq hp.le]
  have : √w ≠ 0 := (sqrt_pos.mpr hw).ne'
  field_simp

theorem sqrt_e31_radicand {m φ : ℝ} (_hm : m < 1) (h31 : 0 < e₃ - e₁) :
    √((e₃ - e₁) * (1 - m * sin φ ^ 2)) = √(e₃ - e₁) * √(1 - m * sin φ ^ 2) :=
  sqrt_mul h31.le _

/-- Pointwise algebra for `B(γ_A)`: with `D² = 1 − mS²` and `e₂ − e₁ = m(e₃ − e₁)`,
`x = e₁ + (e₂ − e₁)S² = e₃ − (e₃ − e₁)D²`. -/
theorem alg_A {e₁ e₂ e₃ m S D R : ℝ} (hD : D ≠ 0) (hR : R ≠ 0) (hsq : D ^ 2 = 1 - m * S ^ 2)
    (hmd : e₂ - e₁ = m * (e₃ - e₁)) :
    (e₁ + (e₂ - e₁) * S ^ 2) * (2 / (R * D)) = 2 / R * (e₃ * (1 / D) - (e₃ - e₁) * D) := by
  calc (e₁ + (e₂ - e₁) * S ^ 2) * (2 / (R * D)) = (e₃ - (e₃ - e₁) * D ^ 2) * (2 / (R * D)) := by
        rw [hsq]; congr 1; linear_combination S ^ 2 * hmd
    _ = _ := by field_simp

/-- Pointwise algebra for `B(γ_B)`: with `D² = 1 − m′S²` and `e₃ − e₂ = m′(e₃ − e₁)`,
`x = e₃ − (e₃ − e₂)S² = e₁ + (e₃ − e₁)D²`. -/
theorem alg_B {e₁ e₂ e₃ m S D R : ℝ} (hD : D ≠ 0) (hR : R ≠ 0) (hsq : D ^ 2 = 1 - m * S ^ 2)
    (hmd : e₃ - e₂ = m * (e₃ - e₁)) :
    (e₃ - (e₃ - e₂) * S ^ 2) * (2 / (R * D)) = 2 / R * (e₁ * (1 / D) + (e₃ - e₁) * D) := by
  calc (e₃ - (e₃ - e₂) * S ^ 2) * (2 / (R * D)) = (e₁ + (e₃ - e₁) * D ^ 2) * (2 / (R * D)) := by
        rw [hsq]; congr 1; linear_combination (-S ^ 2) * hmd
    _ = _ := by field_simp

/-- `∫_{e₁}^{e₂} dx/√Q = (2/√(e₃ − e₁)) K(m)`. -/
theorem integral_A_one (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) :
    ∫ x in e₁..e₂, 1 / √(Qr e₁ e₂ e₃ x)
      = 2 / √(e₃ - e₁) * ellipticK (modulus e₁ e₂ e₃) := by
  have h31 : 0 < e₃ - e₁ := by linarith
  have hm := modulus_lt_one h₁₂ h₂₃
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  rw [integral_sin_sq_subst _ h₁₂, ellipticK, ← intervalIntegral.integral_const_mul]
  refine integral_congr_Ioo hpi (fun φ hφ ↦ ?_)
  have hp : 0 < (e₂ - e₁) * sin φ * cos φ :=
    mul_pos (mul_pos (by linarith) (sin_pos_of_mem hφ)) (cos_pos_of_mem hφ)
  have hw := mul_pos h31 (radicand_pos hm φ)
  rw [Qr_sub_A h₁₂ h₂₃, show 2 * (e₂ - e₁) * sin φ * cos φ * (1 / √(((e₂ - e₁) * sin φ * cos φ) ^ 2
      * ((e₃ - e₁) * (1 - modulus e₁ e₂ e₃ * sin φ ^ 2))))
      = 2 * ((e₂ - e₁) * sin φ * cos φ) * (1 / √(((e₂ - e₁) * sin φ * cos φ) ^ 2
      * ((e₃ - e₁) * (1 - modulus e₁ e₂ e₃ * sin φ ^ 2)))) by ring,
    two_mul_div_sqrt hp hw, sqrt_e31_radicand hm h31]
  have h1 : √(e₃ - e₁) ≠ 0 := (sqrt_pos.mpr h31).ne'
  have h2 : √(1 - modulus e₁ e₂ e₃ * sin φ ^ 2) ≠ 0 := (sqrt_pos.mpr (radicand_pos hm φ)).ne'
  field_simp

/-- `∫_{e₁}^{e₂} x dx/√Q = (2/√(e₃ − e₁))(e₃ K(m) − (e₃ − e₁) E(m))`. -/
theorem integral_A_x (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) :
    ∫ x in e₁..e₂, x / √(Qr e₁ e₂ e₃ x)
      = 2 / √(e₃ - e₁) * (e₃ * ellipticK (modulus e₁ e₂ e₃)
          - (e₃ - e₁) * ellipticE (modulus e₁ e₂ e₃)) := by
  have h31 : 0 < e₃ - e₁ := by linarith
  have hm := modulus_lt_one h₁₂ h₂₃
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  rw [integral_sin_sq_subst _ h₁₂, ellipticK, ellipticE, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((intervalIntegrable_inv_sqrt hm).const_mul _)
      ((intervalIntegrable_sqrt _).const_mul _),
    ← intervalIntegral.integral_const_mul]
  refine integral_congr_Ioo hpi (fun φ hφ ↦ ?_)
  have hp : 0 < (e₂ - e₁) * sin φ * cos φ :=
    mul_pos (mul_pos (by linarith) (sin_pos_of_mem hφ)) (cos_pos_of_mem hφ)
  have hw := mul_pos h31 (radicand_pos hm φ)
  rw [Qr_sub_A h₁₂ h₂₃, show ∀ X : ℝ,
      2 * (e₂ - e₁) * sin φ * cos φ * (X / √(((e₂ - e₁) * sin φ * cos φ) ^ 2
      * ((e₃ - e₁) * (1 - modulus e₁ e₂ e₃ * sin φ ^ 2))))
      = X * (2 * ((e₂ - e₁) * sin φ * cos φ) * (1 / √(((e₂ - e₁) * sin φ * cos φ) ^ 2
      * ((e₃ - e₁) * (1 - modulus e₁ e₂ e₃ * sin φ ^ 2))))) by intro X; ring,
    two_mul_div_sqrt hp hw, sqrt_e31_radicand hm h31]
  have h1 : √(e₃ - e₁) ≠ 0 := (sqrt_pos.mpr h31).ne'
  have hu := radicand_pos hm φ
  have h2 : √(1 - modulus e₁ e₂ e₃ * sin φ ^ 2) ≠ 0 := (sqrt_pos.mpr hu).ne'
  have hsq : √(1 - modulus e₁ e₂ e₃ * sin φ ^ 2) ^ 2 = 1 - modulus e₁ e₂ e₃ * sin φ ^ 2 :=
    sq_sqrt hu.le
  have hmd : e₂ - e₁ = modulus e₁ e₂ e₃ * (e₃ - e₁) := by
    unfold modulus; field_simp
  exact alg_A h2 h1 hsq hmd

/-- `∫_{e₂}^{e₃} dx/√(−Q) = (2/√(e₃ − e₁)) K(1 − m)`. -/
theorem integral_B_one (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) :
    ∫ x in e₂..e₃, 1 / √(-Qr e₁ e₂ e₃ x)
      = 2 / √(e₃ - e₁) * ellipticK (1 - modulus e₁ e₂ e₃) := by
  have h31 : 0 < e₃ - e₁ := by linarith
  have hm : 1 - modulus e₁ e₂ e₃ < 1 := by linarith [modulus_pos h₁₂ h₂₃]
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  rw [integral_sin_sq_subst' _ h₂₃, ellipticK, ← intervalIntegral.integral_const_mul]
  refine integral_congr_Ioo hpi (fun φ hφ ↦ ?_)
  have hp : 0 < (e₃ - e₂) * sin φ * cos φ :=
    mul_pos (mul_pos (by linarith) (sin_pos_of_mem hφ)) (cos_pos_of_mem hφ)
  have hw := mul_pos h31 (radicand_pos hm φ)
  rw [Qr_sub_B h₁₂ h₂₃, show 2 * (e₃ - e₂) * sin φ * cos φ * (1 / √(((e₃ - e₂) * sin φ * cos φ) ^ 2
      * ((e₃ - e₁) * (1 - (1 - modulus e₁ e₂ e₃) * sin φ ^ 2))))
      = 2 * ((e₃ - e₂) * sin φ * cos φ) * (1 / √(((e₃ - e₂) * sin φ * cos φ) ^ 2
      * ((e₃ - e₁) * (1 - (1 - modulus e₁ e₂ e₃) * sin φ ^ 2)))) by ring,
    two_mul_div_sqrt hp hw, sqrt_e31_radicand hm h31]
  have h1 : √(e₃ - e₁) ≠ 0 := (sqrt_pos.mpr h31).ne'
  have h2 : √(1 - (1 - modulus e₁ e₂ e₃) * sin φ ^ 2) ≠ 0 :=
    (sqrt_pos.mpr (radicand_pos hm φ)).ne'
  field_simp

/-- `∫_{e₂}^{e₃} x dx/√(−Q) = (2/√(e₃ − e₁))(e₁ K(1 − m) + (e₃ − e₁) E(1 − m))`. -/
theorem integral_B_x (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) :
    ∫ x in e₂..e₃, x / √(-Qr e₁ e₂ e₃ x)
      = 2 / √(e₃ - e₁) * (e₁ * ellipticK (1 - modulus e₁ e₂ e₃)
          + (e₃ - e₁) * ellipticE (1 - modulus e₁ e₂ e₃)) := by
  have h31 : 0 < e₃ - e₁ := by linarith
  have hm : 1 - modulus e₁ e₂ e₃ < 1 := by linarith [modulus_pos h₁₂ h₂₃]
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  rw [integral_sin_sq_subst' _ h₂₃, ellipticK, ellipticE, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((intervalIntegrable_inv_sqrt hm).const_mul _)
      ((intervalIntegrable_sqrt _).const_mul _),
    ← intervalIntegral.integral_const_mul]
  refine integral_congr_Ioo hpi (fun φ hφ ↦ ?_)
  have hp : 0 < (e₃ - e₂) * sin φ * cos φ :=
    mul_pos (mul_pos (by linarith) (sin_pos_of_mem hφ)) (cos_pos_of_mem hφ)
  have hw := mul_pos h31 (radicand_pos hm φ)
  rw [Qr_sub_B h₁₂ h₂₃, show ∀ X : ℝ,
      2 * (e₃ - e₂) * sin φ * cos φ * (X / √(((e₃ - e₂) * sin φ * cos φ) ^ 2
      * ((e₃ - e₁) * (1 - (1 - modulus e₁ e₂ e₃) * sin φ ^ 2))))
      = X * (2 * ((e₃ - e₂) * sin φ * cos φ) * (1 / √(((e₃ - e₂) * sin φ * cos φ) ^ 2
      * ((e₃ - e₁) * (1 - (1 - modulus e₁ e₂ e₃) * sin φ ^ 2))))) by intro X; ring,
    two_mul_div_sqrt hp hw, sqrt_e31_radicand hm h31]
  have h1 : √(e₃ - e₁) ≠ 0 := (sqrt_pos.mpr h31).ne'
  have hu := radicand_pos hm φ
  have h2 : √(1 - (1 - modulus e₁ e₂ e₃) * sin φ ^ 2) ≠ 0 := (sqrt_pos.mpr hu).ne'
  have hsq : √(1 - (1 - modulus e₁ e₂ e₃) * sin φ ^ 2) ^ 2
      = 1 - (1 - modulus e₁ e₂ e₃) * sin φ ^ 2 := sq_sqrt hu.le
  have hmd : e₃ - e₂ = (1 - modulus e₁ e₂ e₃) * (e₃ - e₁) := by
    rw [one_sub_modulus h₁₂ h₂₃]; field_simp
  exact alg_B h2 h1 hsq hmd

/-! ### Legendre's relation for the periods -/

/-- **The Legendre relation for the real periods**: with `a₁ = ∫_{e₁}^{e₂} dx/√Q`,
`b₁ = ∫_{e₁}^{e₂} x dx/√Q`, `a₂ = ∫_{e₂}^{e₃} dx/√(−Q)`, `b₂ = ∫_{e₂}^{e₃} x dx/√(−Q)`:
`a₁b₂ − b₁a₂ = 2π`.

v3: beyond (cf. eq:app-symp, l. 6849; l. 6883–6886) -/
theorem legendre_real_periods (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃) :
    (∫ x in e₁..e₂, 1 / √(Qr e₁ e₂ e₃ x)) * (∫ x in e₂..e₃, x / √(-Qr e₁ e₂ e₃ x))
      - (∫ x in e₁..e₂, x / √(Qr e₁ e₂ e₃ x)) * (∫ x in e₂..e₃, 1 / √(-Qr e₁ e₂ e₃ x))
      = 2 * π := by
  rw [integral_A_one h₁₂ h₂₃, integral_A_x h₁₂ h₂₃, integral_B_one h₁₂ h₂₃,
    integral_B_x h₁₂ h₂₃]
  have h31 : 0 < e₃ - e₁ := by linarith
  have hL := legendre_relation (modulus_pos h₁₂ h₂₃) (modulus_lt_one h₁₂ h₂₃)
  have hs : √(e₃ - e₁) ^ 2 = e₃ - e₁ := sq_sqrt h31.le
  have h1 : √(e₃ - e₁) ≠ 0 := (sqrt_pos.mpr h31).ne'
  set K := ellipticK (modulus e₁ e₂ e₃)
  set K' := ellipticK (1 - modulus e₁ e₂ e₃)
  set E := ellipticE (modulus e₁ e₂ e₃)
  set E' := ellipticE (1 - modulus e₁ e₂ e₃)
  have : 2 / √(e₃ - e₁) * K * (2 / √(e₃ - e₁) * (e₁ * K' + (e₃ - e₁) * E'))
      - 2 / √(e₃ - e₁) * (e₃ * K - (e₃ - e₁) * E) * (2 / √(e₃ - e₁) * K')
      = 4 / √(e₃ - e₁) ^ 2 * ((e₃ - e₁) * (E * K' + E' * K - K * K')) := by
    field_simp; ring
  rw [this, hL, hs]
  field_simp
  ring

open Complex in
/-- **Legendre's relation for the explicit cycles** (eq. `eq:app-symp`, the bilinear combination):
for `Q(z) = (z − e₁)(z − e₂)(z − e₃)` with `e₁ < e₂ < e₃` and the positively oriented circles
`γ_A` around `[e₁, e₂]` and `γ_B` around `[e₂, e₃]` (`RealPeriods.cycleA`, `cycleB`),
`B(γ_A) A(γ_B) − A(γ_A) B(γ_B) = −8πi`; in particular `|B₁A₂ − A₁B₂| = 8π`.

v3-note: Real three-root locus, explicit cycles (complex roots: `LegendreComplex.legendre_periods_complex`).

v3: eq:app-symp, l. 6849; l. 6873–6875 -/
theorem legendre_periods {Q : Polynomial ℂ} (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) :
    perB (cycleA h₁₂ h₂₃ hQ).branch (cycleA h₁₂ h₂₃ hQ).circle
        * perA (cycleB h₁₂ h₂₃ hQ).branch (cycleB h₁₂ h₂₃ hQ).circle
      - perA (cycleA h₁₂ h₂₃ hQ).branch (cycleA h₁₂ h₂₃ hQ).circle
        * perB (cycleB h₁₂ h₂₃ hQ).branch (cycleB h₁₂ h₂₃ hQ).circle
      = -8 * π * I := by
  obtain ⟨⟨hA1, hAx⟩, ⟨hB1, hBx⟩, -⟩ := periods_AB_real h₁₂ h₂₃ hQ
  rw [hA1, hAx, hB1, hBx]
  have h := legendre_real_periods h₁₂ h₂₃
  have h' : ((∫ x in e₁..e₂, 1 / √(Qr e₁ e₂ e₃ x) : ℝ) : ℂ)
        * ((∫ x in e₂..e₃, x / √(-Qr e₁ e₂ e₃ x) : ℝ) : ℂ)
      - ((∫ x in e₁..e₂, x / √(Qr e₁ e₂ e₃ x) : ℝ) : ℂ)
        * ((∫ x in e₂..e₃, 1 / √(-Qr e₁ e₂ e₃ x) : ℝ) : ℂ) = 2 * π := by
    exact_mod_cast congrArg (fun r : ℝ ↦ (r : ℂ)) h
  linear_combination (-4 : ℂ) * I * h'

open Complex in
/-- **eq. `eq:app-symp`** on the real three-root locus: for the periods
`Z_A = Z₀(γ_A)`, `Z_B = Z₀(γ_B)` of `PeriodLink.Z0` (when `Q = x³ + ax + b`, `Z₀(a′, b′)` is the
period of a branch of `√(x³ + a′x + b′)` along the fixed cycle, `PeriodLink.deformed_sq`), the
coefficient of `da ∧ db` in `dZ_A ∧ dZ_B` at `(a, b)` is
`∂_a Z_A ∂_b Z_B − ∂_b Z_A ∂_a Z_B = ¼(B_A A_B − A_A B_B) = −2πi`.

The derivatives are the partial derivatives at the base point (`PeriodLink.hasDerivAt_Z0_a`,
`_b`); since `Z₀` is jointly differentiable (`PeriodLink.hasFDerivAt_Z0`) this combination is the
`da ∧ db` coefficient of `dZ_A ∧ dZ_B`, stated as a 2-form in `app_symp_total`. No hypothesis
`Q = x³ + ax + b` is imposed: the identity holds for any real three-root cubic, `a, b` label the
base point, and the combination is translation invariant. Real three-root locus (`Δ < 0`); for
complex roots see `LegendreComplex.app_symp_complex`.

v3-note: Partial-derivative form (the total-differential form is `app_symp_total`); real three-root
locus (complex roots: `LegendreComplex.app_symp_complex`); `a, b` are base-point labels
(translation invariant, no hypothesis `Q = x³ + ax + b`).

v3: eq:app-symp, l. 6849 -/
theorem app_symp {Q : Polynomial ℂ} (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) (a b : ℂ) :
    let YA := (cycleA h₁₂ h₂₃ hQ).branch
    let γA := (cycleA h₁₂ h₂₃ hQ).circle
    let YB := (cycleB h₁₂ h₂₃ hQ).branch
    let γB := (cycleB h₁₂ h₂₃ hQ).circle
    deriv (fun a' ↦ Z0 YA γA a b a' b) a * deriv (fun b' ↦ Z0 YB γB a b a b') b
        - deriv (fun b' ↦ Z0 YA γA a b a b') b * deriv (fun a' ↦ Z0 YB γB a b a' b) a
      = (perB YA γA * perA YB γB - perA YA γA * perB YB γB) / 4 ∧
    deriv (fun a' ↦ Z0 YA γA a b a' b) a * deriv (fun b' ↦ Z0 YB γB a b a b') b
        - deriv (fun b' ↦ Z0 YA γA a b a b') b * deriv (fun a' ↦ Z0 YB γB a b a' b) a
      = -2 * π * I := by
  intro YA γA YB γB
  have e : deriv (fun a' ↦ Z0 YA γA a b a' b) a * deriv (fun b' ↦ Z0 YB γB a b a b') b
        - deriv (fun b' ↦ Z0 YA γA a b a b') b * deriv (fun a' ↦ Z0 YB γB a b a' b) a
      = (perB YA γA * perA YB γB - perA YA γA * perB YB γB) / 4 := by
    rw [(hasDerivAt_Z0_a YA γA a b).deriv, (hasDerivAt_Z0_b YB γB a b).deriv,
      (hasDerivAt_Z0_b YA γA a b).deriv, (hasDerivAt_Z0_a YB γB a b).deriv]
    ring
  refine ⟨e, ?_⟩
  rw [e, legendre_periods h₁₂ h₂₃ hQ]
  ring

open Complex in
/-- **eq. `eq:app-symp` with total differentials**, on the real three-root locus: for
`Z_A = Z₀(γ_A)`, `Z_B = Z₀(γ_B)` as functions of `(a′, b′) ∈ ℂ²` and their total differentials
`dZ_A`, `dZ_B` at the base point `(a, b)` (Fréchet derivatives, `PeriodLink.hasFDerivAt_Z0`:
`dZ_i = ½(B_i da + A_i db)`), the 2-form `dZ_A ∧ dZ_B`, evaluated on any pair of tangent vectors
`v, w ∈ ℂ²`, is
`dZ_A(v) dZ_B(w) − dZ_A(w) dZ_B(v) = ¼(B_A A_B − A_A B_B)(da ∧ db)(v, w) = −2πi (da ∧ db)(v, w)`,
with `(da ∧ db)(v, w) = v₁w₂ − v₂w₁`. The sign `−` is that of the ordered pair `(γ_A, γ_B)` of
positively oriented circles.

v3-note: Real three-root locus (`Δ < 0`), explicit cycles, at the base point; `a, b` are
base-point labels (translation invariant, no hypothesis `Q = x³ + ax + b`). Complex `(a, b)` with
`Δ ≠ 0`: `LegendreComplex.app_symp_complex`, `app_symp_cubic`.

v3: eq:app-symp, l. 6849; l. 6846–6848 -/
theorem app_symp_total {Q : Polynomial ℂ} (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃)
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) (a b : ℂ) :
    let YA := (cycleA h₁₂ h₂₃ hQ).branch
    let γA := (cycleA h₁₂ h₂₃ hQ).circle
    let YB := (cycleB h₁₂ h₂₃ hQ).branch
    let γB := (cycleB h₁₂ h₂₃ hQ).circle
    let dZA := fderiv ℂ (fun p : ℂ × ℂ ↦ Z0 YA γA a b p.1 p.2) (a, b)
    let dZB := fderiv ℂ (fun p : ℂ × ℂ ↦ Z0 YB γB a b p.1 p.2) (a, b)
    ∀ v w : ℂ × ℂ,
      dZA v * dZB w - dZA w * dZB v
          = (perB YA γA * perA YB γB - perA YA γA * perB YB γB) / 4 * (v.1 * w.2 - v.2 * w.1) ∧
      dZA v * dZB w - dZA w * dZB v = -2 * π * I * (v.1 * w.2 - v.2 * w.1) := by
  intro YA γA YB γB dZA dZB v w
  have e : dZA v * dZB w - dZA w * dZB v
      = (perB YA γA * perA YB γB - perA YA γA * perB YB γB) / 4 * (v.1 * w.2 - v.2 * w.1) := by
    simp only [dZA, dZB, (hasFDerivAt_Z0 YA γA a b).fderiv, (hasFDerivAt_Z0 YB γB a b).fderiv]
    simp
    ring
  refine ⟨e, ?_⟩
  rw [e, legendre_periods h₁₂ h₂₃ hQ]
  ring

end K3Atoms.LegendrePeriods
