module

public import Mathlib
public import K3Atoms.CubicKTheory

/-!
# The inequalities of Theorem `thm:G3` (Steps 1–3)

Supports Theorem `thm:G3` (v3: thm:G3, l. 3936) of arXiv:2608.12191 (v3): the numerical part of
Steps 1–3, for `−1/3 < β < −1/4` and `0 < α < −β`. The categorical inputs (tilt stability of line
bundles, nested walls, [MS20, Lemma 2.4], [BBFHMRS], and Bott vanishing for `Ω^j_{ℙ⁴}(j)|_Y`,
which excludes `c₁(J) ≥ 0` in `mu_sub_le`) stay cited.

## Main definitions

* `Region`: the region `−1/3 < β < −1/4`, `0 < α < −β`;
* `nu`: the tilt slope `ν_{α,β}`; `ZFP`: the central charge `Z(α, β)`;
* `centre`: the centre of the numerical wall.

## Main results

* Step 1: `nu_O`, `nu_O_pos`: `ν(O) = (α² − β²)/2β > 0`; `EOmega_eq`, `EOmega_data`:
  `ch E_Ω = 5 ch O − ch O(1) = (4, −1, −1/2)`, `μ = −1/4`, `Δ = 5`; `nu_E`, `nu_E_neg`:
  `ν(E_Ω) = (2β² + β − 1/2 − 2α²)/(−1 − 4β) < 0`; `mu_sub_le`: a subsheaf of rank `j ≤ 3` with
  `c₁ < 0` has `μ ≤ −1/j ≤ −1/3 < −1/4` (μ-stability); `mu_F_le`: if `c₁(E/F) ≥ 1`, then
  `μ(F) ≤ −1/2 < β`; `ms20_bound`: `r ≥ 5 ⇒ r(r − R) ≥ 5`, so `Δ/(4r(r − R)) ≤ 1/4`;
  `wall_centre`, `wall_radius`, `wall_on_circle`: the numerical wall of `E_Ω` through
  `(α₁, β)` has centre `x = (β² + α₁² + 1/4)/(2β + 1/2) < −1` and radius `ρ² = (x + 1/4)² − 5/16`
  `> 1/4`, and passes through `(β, α₁)`.
* Step 2: `pos_quadratic`: `3α² + 3β² + 3β + 2 > 0`; `orient_xi`:
  `Im(conj Z(ξ₁) Z(ξ₂)) = (27/2)(3α² + 3β² + 3β + 2)` (v3: l. 2904–2905; `CubicKTheory.xi1`,
  `xi2`); hence `Z(ξ₁)`, `Z(ξ₂)` are `ℝ`-linearly independent (`ZFP_injective`), the injectivity of
  `V` used for the support property.
* Step 3: `Ky_data`: `ch K_y = (3, −1, −1/2)` (`KrzSelection.Kx_eq`); `imZ_Ky1`, `imZ_Ky1_pos`:
  `Im Z(α, β)(K_y[1]) = H³(1/2 − β − (3/2)(β² − α²)) > 0`.

## Implementation notes

Chern characters are written `(R, C, D) = (ch₀, ch₁H²/H³, ch₂H/H³)` as in the proof; for an ambient
class `c₀ + c₁h + c₂h² + c₃h³` on `Y` these are `(c₀, c₁, c₂)`. Twisted characters
`ch^β = ch · e^{−βH}` give the tilt slope
`ν_{α,β} = (ch₂^β − α²ch₀/2)/ch₁^β` (`nu`) and the central charge
`Z(α, β) = H²ch₁^β + i(H ch₂^β − α²H³ch₀^β/2)` with `H³ = 3` (`ZFP`).

## References

* arXiv:2608.12191 (v3), Theorem `thm:G3`;
* [MS20, Lemma 2.4];
* [BBFHMRS].
-/

@[expose] public section

namespace K3Atoms.G3Inequalities

open KrzSelection

/-- The region of Theorem `thm:G3`.

v3: thm:G3, l. 3936; l. 3940–3941 -/
def Region (α β : ℝ) : Prop := -1 / 3 < β ∧ β < -1 / 4 ∧ 0 < α ∧ α < -β

/-- `ch₁^β = C − βR`. -/
def ch1b (β R C : ℝ) : ℝ := C - β * R

/-- `ch₂^β = D − βC + β²R/2`. -/
noncomputable def ch2b (β R C D : ℝ) : ℝ := D - β * C + β ^ 2 * R / 2

/-- The tilt slope `ν_{α,β} = (ch₂^β − α²ch₀/2)/ch₁^β`.

v3: l. 3961–3964 -/
noncomputable def nu (α β R C D : ℝ) : ℝ := (ch2b β R C D - α ^ 2 * R / 2) / ch1b β R C

/-! ### Step 1 -/

/-- `ν_{α,β}(O) = (α² − β²)/2β`.

v3: l. 3967–3968 -/
theorem nu_O (α β : ℝ) (hβ : β ≠ 0) : nu α β 1 0 0 = (α ^ 2 - β ^ 2) / (2 * β) := by
  unfold nu ch2b ch1b
  field_simp
  ring

/-- **`ν_{α,β}(O) > 0`** on the region.

v3: l. 3966–3970 -/
theorem nu_O_pos {α β : ℝ} (h : Region α β) : 0 < nu α β 1 0 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [nu_O α β (by linarith)]
  apply div_pos_of_neg_of_neg
  · nlinarith
  · linarith

/-- `ch E_Ω = 5 ch O − ch O(1)` (Euler sequence `0 → Ω(1) → O⁵ → O(1) → 0` restricted to `Y`).

v3: l. 3970–3971 -/
theorem EOmega_eq : (fun m ↦ 5 * chO 0 m - chO 1 m) = cls 4 (-1) (-1 / 2) (-1 / 6) := by
  funext m; rcases m with _ | _ | _ | _ | m <;> simp [chO, cls] <;> norm_num

/-- `(R, C, D) = (4, −1, −1/2)`, `μ = −1/4`, `Δ = C² − 2RD = 5`.

v3-note: Arithmetic on the values `(4, −1, −1/2)` as written (not derived from `EOmega_eq`).

v3: l. 3970–3971 -/
theorem EOmega_data : ((-1 : ℝ) / 4 = -1 / 4) ∧ ((-1 : ℝ) ^ 2 - 2 * 4 * (-1 / 2) = 5) := by
  norm_num

/-- `ν_{α,β}(E_Ω)` in closed form.

v3: l. 3977–3978 -/
theorem nu_E (α β : ℝ) :
    nu α β 4 (-1) (-1 / 2) = (2 * β ^ 2 + β - 1 / 2 - 2 * α ^ 2) / (-1 - 4 * β) := by
  unfold nu ch2b ch1b
  congr 1 <;> ring

/-- **`ν_{α,β}(E_Ω) < 0`** on the region.

v3: l. 3977–3978 -/
theorem nu_E_neg {α β : ℝ} (h : Region α β) : nu α β 4 (-1) (-1 / 2) < 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [nu_E α β]
  apply div_neg_of_neg_of_pos
  · nlinarith
  · linarith

/-- **The slope arithmetic of μ-stability of `E_Ω`:** a subsheaf `J` of rank
`j ∈ {1, 2, 3}` with `c₁(J) < 0` has `μ(J) ≤ −1/j ≤ −1/3 < μ(E_Ω) = −1/4`.

v3-note: `c₁(J) < 0` is a hypothesis; that `c₁(J) ≥ 0` is impossible (Bott vanishing for
`Ω^j_{ℙ⁴}(j)|_Y` and the restriction sequence) is a cited input, not formalised.

v3: l. 3972–3976 -/
theorem mu_sub_le (c : ℤ) (hc : c < 0) (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    (c : ℝ) / j ≤ -1 / j ∧ (-1 : ℝ) / j ≤ -1 / 3 ∧ (-1 : ℝ) / 3 < -1 / 4 := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hc' : (c : ℝ) ≤ -1 := by exact_mod_cast (show c ≤ -1 by omega)
  have hj3' : (j : ℝ) ≤ 3 := by exact_mod_cast hj3
  refine ⟨div_le_div_of_nonneg_right hc' hjpos.le, ?_, by norm_num⟩
  rw [div_le_div_iff₀ hjpos (by norm_num)]
  linarith

/-- If `F ⊂ E_Ω` has rank `4` and `E_Ω/F` is torsion with `c₁ ≥ 1`, then
`μ(F) ≤ −1/2 < β`.

v3: l. 3986–3988 -/
theorem mu_F_le {β : ℝ} (hβ : -1 / 3 < β) (t : ℤ) (ht : 1 ≤ t) :
    ((-1 - t : ℤ) : ℝ) / 4 ≤ -1 / 2 ∧ (-1 : ℝ) / 2 < β := by
  have : ((-1 - t : ℤ) : ℝ) ≤ -2 := by exact_mod_cast (show -1 - t ≤ -2 by omega)
  constructor <;> linarith

/-- **The [MS20, Lemma 2.4] bound:** for `r ≥ 5` and `R = 4`, `r(r − R) ≥ 5`, so
`ρ² ≤ Δ/(4r(r − R)) ≤ 1/4` with `Δ = 5`.

v3: l. 3989–3991 -/
theorem ms20_bound {r : ℝ} (hr : 5 ≤ r) : 5 ≤ r * (r - 4) ∧ 5 / (4 * (r * (r - 4))) ≤ 1 / 4 := by
  have h5 : 5 ≤ r * (r - 4) := by nlinarith
  refine ⟨h5, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- The centre of the numerical wall of `E_Ω` through `(α₁, β)`.

v3: l. 3993–3995 -/
noncomputable def centre (α₁ β : ℝ) : ℝ := (β ^ 2 + α₁ ^ 2 + 1 / 4) / (2 * β + 1 / 2)

/-- The wall is the circle of centre `x` and radius `ρ² = (x − μ)² − Δ/R² = (x + 1/4)² − 5/16`
through `(β, α₁)`.

v3: l. 3993–3996 -/
theorem wall_on_circle (α₁ β : ℝ) (hβ : 2 * β + 1 / 2 ≠ 0) :
    (β - centre α₁ β) ^ 2 + α₁ ^ 2 = (centre α₁ β + 1 / 4) ^ 2 - 5 / 16 := by
  have key : centre α₁ β * (2 * β + 1 / 2) = β ^ 2 + α₁ ^ 2 + 1 / 4 := by
    unfold centre; exact div_mul_cancel₀ _ hβ
  nlinarith [key]

/-- **The wall centre is `< −1`**, as `(β + 1)² + α₁² > 1/4`.

v3: l. 3993–3995 -/
theorem wall_centre {β α₁ : ℝ} (h1 : -1 / 3 < β) (h2 : β < -1 / 4) : centre α₁ β < -1 := by
  have hden : 2 * β + 1 / 2 < 0 := by linarith
  have hfar : 1 / 4 < (β + 1) ^ 2 + α₁ ^ 2 := by nlinarith [sq_nonneg α₁]
  unfold centre
  rw [div_lt_iff_of_neg hden]
  nlinarith

/-- **The wall radius exceeds `1/2`:** `ρ² = (x + 1/4)² − 5/16 > 1/4`, contradicting the
[MS20] bound.

v3: l. 3996–3997 -/
theorem wall_radius {β α₁ : ℝ} (h1 : -1 / 3 < β) (h2 : β < -1 / 4) :
    1 / 4 < (centre α₁ β + 1 / 4) ^ 2 - 5 / 16 := by
  have := wall_centre (α₁ := α₁) h1 h2
  nlinarith

/-! ### Step 2: orientation and injectivity of `V` -/

/-- **`3α² + 3β² + 3β + 2 > 0`** (for all real `α`, `β`).

v3: l. 4012–4015 -/
theorem pos_quadratic (α β : ℝ) : 0 < 3 * α ^ 2 + 3 * β ^ 2 + 3 * β + 2 := by
  nlinarith [sq_nonneg α, sq_nonneg (β + 1 / 2)]

/-- `Z(α, β) = H²ch₁^β + i(H ch₂^β − α²H³ch₀^β/2)`, `H³ = 3`, on `(R, C, D)`.

v3: l. 2905–2906; l. 4023–4024 -/
noncomputable def ZFP (α β R C D : ℝ) : ℂ := ⟨3 * ch1b β R C, 3 * (ch2b β R C D - α ^ 2 * R / 2)⟩

/-- **Orientation on `K_num(Ku(Y))`:** with `ξ₁ = (6, −3, −1/2)`, `ξ₂ = (27, −12, −3)`
(`CubicKTheory.xi1_eq`, `xi2_eq`), `Im(conj Z(ξ₁) Z(ξ₂)) = (27/2)(3α² + 3β² + 3β + 2)`.

v3: l. 2904–2906 -/
theorem orient_xi (α β : ℝ) :
    ((starRingEnd ℂ) (ZFP α β 6 (-3) (-1 / 2)) * ZFP α β 27 (-12) (-3)).im =
      27 / 2 * (3 * α ^ 2 + 3 * β ^ 2 + 3 * β + 2) := by
  simp [ZFP, ch1b, ch2b, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Two complex numbers with `Im(conj z₁ z₂) ≠ 0` are `ℝ`-linearly independent. -/
theorem real_indep {z₁ z₂ : ℂ} (h : ((starRingEnd ℂ) z₁ * z₂).im ≠ 0) {x y : ℝ}
    (hxy : (x : ℂ) * z₁ + (y : ℂ) * z₂ = 0) : x = 0 ∧ y = 0 := by
  have him : ((starRingEnd ℂ) z₁ * ((x : ℂ) * z₁ + (y : ℂ) * z₂)).im = 0 := by rw [hxy]; simp
  have hy : y = 0 := by
    have : ((starRingEnd ℂ) z₁ * ((x : ℂ) * z₁ + (y : ℂ) * z₂)).im =
        y * ((starRingEnd ℂ) z₁ * z₂).im := by
      simp [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [this] at him
    exact (mul_eq_zero.mp him).resolve_right h
  subst hy
  have hz₁ : z₁ ≠ 0 := by rintro rfl; simp at h
  simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_eq_zero, Complex.ofReal_eq_zero] at hxy
  exact ⟨hxy.resolve_right hz₁, rfl⟩

/-- **`V` is injective on `K_num(Ku(Y))_ℝ`:** `Z(ξ₁)`, `Z(ξ₂)` are `ℝ`-linearly independent.

v3: l. 4012–4015 -/
theorem ZFP_injective (α β : ℝ) {x y : ℝ}
    (hxy : (x : ℂ) * ZFP α β 6 (-3) (-1 / 2) + (y : ℂ) * ZFP α β 27 (-12) (-3) = 0) :
    x = 0 ∧ y = 0 := by
  refine real_indep ?_ hxy
  rw [orient_xi]
  have := pos_quadratic α β
  positivity

/-! ### Step 3 -/

/-- `ch K_y = 4 ch O − ch I_y(1) = (3, −1, −1/2)` (`KrzSelection.Kx`).

v3: l. 4020–4022 -/
theorem Ky_data : Kx = cls 3 (-1) (-1 / 2) (1 / 6) := Kx_eq

/-- `Im Z(α, β)(K_y[1]) = H³(1/2 − β − (3/2)(β² − α²))`, `H³ = 3`.

v3: l. 4023–4024 -/
theorem imZ_Ky1 (α β : ℝ) :
    (ZFP α β (-3) 1 (1 / 2)).im = 3 * (1 / 2 - β - 3 / 2 * (β ^ 2 - α ^ 2)) := by
  simp [ZFP, ch2b]; ring

/-- **`Im Z(α, β)(K_y[1]) > 0`** on the region, so `K_y[1] ∈ 𝒜(α, β)`.

v3: l. 4023–4026 -/
theorem imZ_Ky1_pos {α β : ℝ} (h : Region α β) : 0 < (ZFP α β (-3) 1 (1 / 2)).im := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [imZ_Ky1]
  nlinarith [sq_nonneg α]

end K3Atoms.G3Inequalities
