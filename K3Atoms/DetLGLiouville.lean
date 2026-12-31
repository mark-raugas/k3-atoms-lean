module

public import Mathlib
public import K3Atoms.DetLG

/-!
# Scaling and the Liouville transformation (Steps 1 and 2 of Theorem `thm:det-lg`)

The elementary parts of Steps 1 and 2 of the proof of Theorem `thm:det-lg` (v3,
App. `app:det-lg`), for `y'' = (x³ + ax)y`, `u = a^{5/4}` (principal), `f(ξ) = ξ³ + ξ`,
`G(ξ) = (2/5)ξ^{5/2} + ξ^{1/2}`:

* **scaling** (Step 1): `Y(ξ) = y(a^{1/2}ξ)` solves `Y'' = u² f Y`, the Wronskians are related
  by `W_ξ = a^{1/2} W_x`, and, when `½ arg a + arg ξ ∈ (−π, π]`,
  `(a^{1/2}ξ)^s = a^{s/2} ξ^s` and `E(a^{1/2}ξ, a) = u G(ξ)`;
* **the Liouville transformation** (Step 2): for `g` with `g⁴ f = 1` (a branch of `f^{−1/4}`)
  and `Φ′ = g^{−2}`, `Y = g · (𝒲 ∘ Φ)` has `Y'' = g''·(𝒲 ∘ Φ) + g^{−3}·(𝒲'' ∘ Φ)`, so that
  `Y'' = u² f Y ⇔ 𝒲'' = (u² + ψ)𝒲` with `ψ = −g³g'' = (4ff'' − 5f'²)/(16f³)`, the Schwarzian
  potential of eq. `eq:lg-liouville` (v3); and the same along a trajectory
  `γ : ℝ → ℂ`, `γ′ = g(γ)²` (a line `ℓ_c` of the image strip, parametrised by `Re ζ`), which is
  the form used downstream.

## Main results

* `log_cpow_half`, `arg_cpow_half`, `cpow_half_cpow`, `mul_cpow_scale`: branch identities;
* `cpow_half_sq`, `cpow_scaling_sq`, `cpow_three_eighths_scaling`, `scaleE`: Step 1 exponents;
* `scale_hasDerivAt`, `scale_wronskian`: Step 1 for solutions;
* `schwarzian_eq`: `−g³g'' = (4ff'' − 5f'²)/(16f³)` from `g⁴f = 1`;
* `liouville_hasDerivAt`, `liouville_hasDerivAt'`, `liouville_ode_iff`: Step 2 on open sets of
  `ℂ`;
* `liouville_line`: Step 2 along a trajectory.

## References

* arXiv:2608.12191 (v3), Lemma `lem:det-strip`, Prop. `prop:det-log2`; App. `app:det-lg` (Theorem
  `thm:det-lg`)
* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 6 §1, Ch. 10
-/

@[expose] public section

namespace K3Atoms.DetLG

open Complex Filter Topology Set

/-! ### Branch identities for the scaling -/

/-- `log (a^{1/2}) = (log a)/2` for `a ≠ 0` (principal branches). -/
theorem log_cpow_half {a : ℂ} (ha : a ≠ 0) : log (a ^ (1 / 2 : ℂ)) = log a / 2 := by
  have him : (log a * (1 / 2 : ℂ)).im = arg a / 2 := by
    rw [mul_im, log_im, log_re]; norm_num; ring
  rw [cpow_def_of_ne_zero ha, log_exp]
  · ring
  · rw [him]; linarith [neg_pi_lt_arg a, Real.pi_pos]
  · rw [him]; linarith [arg_le_pi a, Real.pi_pos]

/-- `arg (a^{1/2}) = (arg a)/2` (principal branches). -/
theorem arg_cpow_half (a : ℂ) : arg (a ^ (1 / 2 : ℂ)) = arg a / 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [← log_im, log_cpow_half ha, div_ofNat_im, log_im]

/-- `(a^{1/2})^s = a^{s/2}` (principal branches). -/
theorem cpow_half_cpow (a s : ℂ) : (a ^ (1 / 2 : ℂ)) ^ s = a ^ (s / 2) := by
  have him : (log a * (1 / 2 : ℂ)).im = arg a / 2 := by
    rw [mul_im, log_im, log_re]; norm_num; ring
  rw [← cpow_mul _ (by rw [him]; linarith [neg_pi_lt_arg a, Real.pi_pos])
    (by rw [him]; linarith [arg_le_pi a, Real.pi_pos])]
  congr 1; ring

/-- **The branch condition of Step 1**: if `½ arg a + arg ξ ∈ (−π, π]`, then
`(a^{1/2}ξ)^s = a^{s/2} ξ^s`; e.g. `(a^{1/2}ξ)^{−3/4} = a^{−3/8} ξ^{−3/4}`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem mul_cpow_scale {a ξ : ℂ} (h : arg a / 2 + arg ξ ∈ Ioc (-Real.pi) Real.pi) (s : ℂ) :
    (a ^ (1 / 2 : ℂ) * ξ) ^ s = a ^ (s / 2) * ξ ^ s := by
  rw [mul_cpow (by rwa [arg_cpow_half]), cpow_half_cpow]

/-- `(a^{1/2})² = a`. -/
theorem cpow_half_sq (a : ℂ) : (a ^ (1 / 2 : ℂ)) ^ 2 = a := by
  rw [← cpow_natCast, cpow_half_cpow]; norm_num

/-- `a² a^{1/2} = (a^{5/4})²` for `a ≠ 0`: the coefficient `u²` of Step 1. -/
theorem cpow_scaling_sq {a : ℂ} (ha : a ≠ 0) :
    a ^ 2 * a ^ (1 / 2 : ℂ) = (a ^ (5 / 4 : ℂ)) ^ 2 := by
  rw [← cpow_natCast a 2, ← cpow_add _ _ ha, ← cpow_mul_nat]
  norm_num

/-- `a^{3/8} a^{3/8} a^{1/2} = a^{5/4}` for `a ≠ 0` (Steps 6 and 7). -/
theorem cpow_three_eighths_scaling {a : ℂ} (ha : a ≠ 0) :
    a ^ (3 / 8 : ℂ) * a ^ (3 / 8 : ℂ) * a ^ (1 / 2 : ℂ) = a ^ (5 / 4 : ℂ) := by
  rw [← cpow_add _ _ ha, ← cpow_add _ _ ha]; norm_num

/-- Sibuya's exponent `E(x, a) = (2/5) x^{5/2} + a x^{1/2}` (principal powers). -/
noncomputable def sibE (x a : ℂ) : ℂ := 2 / 5 * x ^ (5 / 2 : ℂ) + a * x ^ (1 / 2 : ℂ)

/-- `G(ξ) = (2/5) ξ^{5/2} + ξ^{1/2}` (principal powers). -/
noncomputable def lgG (ξ : ℂ) : ℂ := 2 / 5 * ξ ^ (5 / 2 : ℂ) + ξ ^ (1 / 2 : ℂ)

/-- **Step 1**: `E(a^{1/2}ξ, a) = u G(ξ)`, `u = a^{5/4}`, when `½ arg a + arg ξ ∈ (−π, π]`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem scaleE {a ξ : ℂ} (ha : a ≠ 0) (h : arg a / 2 + arg ξ ∈ Ioc (-Real.pi) Real.pi) :
    sibE (a ^ (1 / 2 : ℂ) * ξ) a = a ^ (5 / 4 : ℂ) * lgG ξ := by
  have h1 : a * a ^ ((1 / 2 : ℂ) / 2) = a ^ (5 / 4 : ℂ) := by
    conv_lhs => arg 1; rw [← cpow_one a]
    rw [← cpow_add _ _ ha]; norm_num
  rw [sibE, lgG, mul_cpow_scale h, mul_cpow_scale h,
    show a * (a ^ ((1 / 2 : ℂ) / 2) * ξ ^ (1 / 2 : ℂ)) = a ^ (5 / 4 : ℂ) * ξ ^ (1 / 2 : ℂ) by
      rw [← mul_assoc, h1]]
  norm_num; ring

/-! ### Step 1 for solutions -/

/-- **Step 1 (scaling)**: if `y'' = (x³ + ax) y` and `c² = a`, `a²c = u²`, then
`Y(ξ) = y(cξ)` solves `Y'' = u²(ξ³ + ξ) Y`, with `Y′(ξ) = c y′(cξ)`. For `c = a^{1/2}`,
`u = a^{5/4}` the two conditions are `cpow_half_sq` and `cpow_scaling_sq`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem scale_hasDerivAt {y y' : ℂ → ℂ} {a c u : ℂ} (hy : ∀ x, HasDerivAt y (y' x) x)
    (hy' : ∀ x, HasDerivAt y' ((x ^ 3 + a * x) * y x) x) (hc : c ^ 2 = a)
    (hu : a ^ 2 * c = u ^ 2) (ξ : ℂ) :
    HasDerivAt (fun η ↦ y (c * η)) (c * y' (c * ξ)) ξ ∧
      HasDerivAt (fun η ↦ c * y' (c * η)) (u ^ 2 * (ξ ^ 3 + ξ) * y (c * ξ)) ξ := by
  have hl : HasDerivAt (fun η : ℂ ↦ c * η) c ξ := by
    simpa using (hasDerivAt_id ξ).const_mul c
  refine ⟨?_, ?_⟩
  · have := (hy (c * ξ)).comp ξ hl
    simpa [Function.comp_def, mul_comm] using this
  · refine (((hy' (c * ξ)).comp ξ hl).const_mul c).congr_deriv ?_
    rw [← hu, ← hc]; ring

/-- **Step 1 (Wronskians)**: `W_ξ[y(c·), z(c·)](ξ) = c W_x[y, z](cξ)`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem scale_wronskian (y y' z z' : ℂ → ℂ) (c ξ : ℂ) :
    y (c * ξ) * (c * z' (c * ξ)) - c * y' (c * ξ) * z (c * ξ) =
      c * (y (c * ξ) * z' (c * ξ) - y' (c * ξ) * z (c * ξ)) := by
  ring

/-! ### The Liouville transformation (Step 2) -/

/-- If `h = c` on a neighbourhood of `ξ` and `h` has derivative `h'` at `ξ`, then `h' = 0`. -/
theorem hasDerivAt_eq_zero_of_eventuallyEq {h : ℂ → ℂ} {h' c ξ : ℂ} (hh : HasDerivAt h h' ξ)
    (hc : h =ᶠ[𝓝 ξ] fun _ ↦ c) : h' = 0 :=
  hh.unique ((hasDerivAt_const ξ c).congr_of_eventuallyEq hc)

/-- **The Schwarzian potential** (eq. `eq:lg-liouville`, v3): if `g⁴ f = 1` on an
open set `U` (`g` a branch of `f^{−1/4}`), then on `U`
`−g³ g'' = (4 f f'' − 5 f'²) / (16 f³)`.

v3: beyond (cf. lem:det-strip, l. 5717) -/
theorem schwarzian_eq {f f' f'' g g' g'' : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hfg : ∀ ξ ∈ U, g ξ ^ 4 * f ξ = 1) (hf : ∀ ξ ∈ U, HasDerivAt f (f' ξ) ξ)
    (hf' : ∀ ξ ∈ U, HasDerivAt f' (f'' ξ) ξ) (hg : ∀ ξ ∈ U, HasDerivAt g (g' ξ) ξ)
    (hg' : ∀ ξ ∈ U, HasDerivAt g' (g'' ξ) ξ) {ξ : ℂ} (hξ : ξ ∈ U) :
    -(g ξ ^ 3 * g'' ξ) = (4 * f ξ * f'' ξ - 5 * f' ξ ^ 2) / (16 * f ξ ^ 3) := by
  -- first derivative of `g⁴ f = 1`
  have h1 : ∀ η ∈ U, 4 * g η ^ 3 * g' η * f η + g η ^ 4 * f' η = 0 := by
    intro η hη
    have := hasDerivAt_eq_zero_of_eventuallyEq (((hg η hη).pow 4).mul (hf η hη)) (c := 1)
      (by filter_upwards [hU.mem_nhds hη] with z hz using hfg z hz)
    norm_num at this ⊢; linear_combination this
  -- second derivative
  have hd2 := ((((hg ξ hξ).pow 3).const_mul 4).mul (hg' ξ hξ)).mul (hf ξ hξ) |>.add
    (((hg ξ hξ).pow 4).mul (hf' ξ hξ))
  have h2 := hasDerivAt_eq_zero_of_eventuallyEq hd2 (c := 0)
    (by filter_upwards [hU.mem_nhds hξ] with z hz using h1 z hz)
  simp only [Pi.mul_apply, Pi.pow_apply] at h2
  norm_num at h2
  have e0 := hfg ξ hξ
  have e1 := h1 ξ hξ
  have hg0 : g ξ ≠ 0 := by rintro h; rw [h] at e0; simp at e0
  have hf0 : f ξ ≠ 0 := by rintro h; rw [h] at e0; simp at e0
  rw [eq_div_iff (by positivity)]
  have hP : 4 * g' ξ * f ξ = -(g ξ * f' ξ) := by
    have : g ξ ^ 3 * (4 * g' ξ * f ξ + g ξ * f' ξ) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hg0
    · linear_combination h
  linear_combination (-(4 * f ξ ^ 2)) * h2 + (4 * f ξ * f'' ξ - 5 * f' ξ ^ 2) * e0 +
    (12 * g ξ ^ 2 * f ξ ^ 2 * g' ξ + 5 * g ξ ^ 3 * f ξ * f' ξ) * hP

/-- **The Liouville transformation, first derivative** (Step 2): for `Φ′ = g^{−2}`,
`(g · (𝒲 ∘ Φ))′ = g′ · (𝒲 ∘ Φ) + g^{−1} · (𝒲′ ∘ Φ)`.

v3: beyond (cf. lem:det-strip, l. 5717) -/
theorem liouville_hasDerivAt {g g' Φ 𝒲 𝒲' : ℂ → ℂ} {ξ : ℂ} (hg : HasDerivAt g (g' ξ) ξ)
    (hΦ : HasDerivAt Φ ((g ξ ^ 2)⁻¹) ξ) (h0 : g ξ ≠ 0) (hW : HasDerivAt 𝒲 (𝒲' (Φ ξ)) (Φ ξ)) :
    HasDerivAt (fun η ↦ g η * 𝒲 (Φ η)) (g' ξ * 𝒲 (Φ ξ) + (g ξ)⁻¹ * 𝒲' (Φ ξ)) ξ := by
  refine (hg.mul (hW.comp ξ hΦ)).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp

/-- **The Liouville transformation, second derivative** (Step 2): for `Φ′ = g^{−2}`,
`(g′ · (𝒲 ∘ Φ) + g^{−1} · (𝒲′ ∘ Φ))′ = g″ · (𝒲 ∘ Φ) + g^{−3} · (𝒲″ ∘ Φ)`.

v3: beyond (cf. lem:det-strip, l. 5717) -/
theorem liouville_hasDerivAt' {g g' g'' Φ 𝒲 𝒲' 𝒲'' : ℂ → ℂ} {ξ : ℂ}
    (hg : HasDerivAt g (g' ξ) ξ) (hg' : HasDerivAt g' (g'' ξ) ξ)
    (hΦ : HasDerivAt Φ ((g ξ ^ 2)⁻¹) ξ) (h0 : g ξ ≠ 0) (hW : HasDerivAt 𝒲 (𝒲' (Φ ξ)) (Φ ξ))
    (hW' : HasDerivAt 𝒲' (𝒲'' (Φ ξ)) (Φ ξ)) :
    HasDerivAt (fun η ↦ g' η * 𝒲 (Φ η) + (g η)⁻¹ * 𝒲' (Φ η))
      (g'' ξ * 𝒲 (Φ ξ) + (g ξ ^ 3)⁻¹ * 𝒲'' (Φ ξ)) ξ := by
  refine ((hg'.mul (hW.comp ξ hΦ)).add ((hg.inv h0).mul (hW'.comp ξ hΦ))).congr_deriv ?_
  simp only [Function.comp_apply, Pi.inv_apply]
  field_simp
  ring

/-- **The Liouville transformation as an ODE identity** (Step 2, eq. `eq:lg-liouville` of v3): with
`g⁴ f = 1`, `Y = g · (𝒲 ∘ Φ)` and `Y″ = g″ · (𝒲 ∘ Φ) + g^{−3} · (𝒲″ ∘ Φ)` (`liouville_hasDerivAt'`),
`Y″ = u² f Y` holds at a point iff `𝒲″ = (u² + ψ)𝒲` there, with `ψ = −g³g″` (`= (4ff″ −
5f′²)/(16f³)` by `schwarzian_eq`).

v3: beyond (cf. lem:det-strip, l. 5717) -/
theorem liouville_ode_iff {g g'' f W W'' u : ℂ} (h0 : g ≠ 0) (hfg : g ^ 4 * f = 1) :
    g'' * W + (g ^ 3)⁻¹ * W'' = u ^ 2 * f * (g * W) ↔ W'' = (u ^ 2 + -(g ^ 3 * g'')) * W := by
  have hinv : g ^ 3 * (g ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 h0)
  constructor
  · intro h
    linear_combination g ^ 3 * h - W'' * hinv + u ^ 2 * W * hfg
  · intro h
    linear_combination (g ^ 3)⁻¹ * h - g'' * W * hinv - u ^ 2 * W * (g ^ 3)⁻¹ * hfg +
      u ^ 2 * W * f * g * hinv

/-- **The Liouville transformation along a trajectory** (Step 2): let `γ : ℝ → ℂ` satisfy
`γ′ = g(γ)²` (the line `ℓ_c` of the image strip, parametrised by `Re ζ`, `Φ′ = g^{−2}`), with
`g⁴ f = 1` along `γ`. If `Y″ = u² f Y`, then `𝒲(t) = Y(γ t)/g(γ t)` has derivative
`𝒲′(t) = Y′(γ t) g(γ t) − Y(γ t) g′(γ t)`, and `𝒲″ = (u² − g³g″)(γ t) 𝒲`.

v3: beyond (cf. lem:det-strip, l. 5717) -/
theorem liouville_line {Y Y' g g' g'' f : ℂ → ℂ} {γ : ℝ → ℂ} {u : ℂ}
    (hγ : ∀ t, HasDerivAt γ (g (γ t) ^ 2) t) (hg : ∀ t, HasDerivAt g (g' (γ t)) (γ t))
    (hg' : ∀ t, HasDerivAt g' (g'' (γ t)) (γ t)) (hfg : ∀ t, g (γ t) ^ 4 * f (γ t) = 1)
    (hY : ∀ t, HasDerivAt Y (Y' (γ t)) (γ t))
    (hY' : ∀ t, HasDerivAt Y' (u ^ 2 * f (γ t) * Y (γ t)) (γ t)) (t : ℝ) :
    HasDerivAt (fun s ↦ Y (γ s) / g (γ s)) (Y' (γ t) * g (γ t) - Y (γ t) * g' (γ t)) t ∧
      HasDerivAt (fun s ↦ Y' (γ s) * g (γ s) - Y (γ s) * g' (γ s))
        ((u ^ 2 + -(g (γ t) ^ 3 * g'' (γ t))) * (Y (γ t) / g (γ t))) t := by
  have h0 : g (γ t) ≠ 0 := by
    intro h; have := hfg t; rw [h] at this; simp at this
  have e := hfg t
  constructor
  · refine (((hY t).comp t (hγ t)).div ((hg t).comp t (hγ t)) h0).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
  · refine ((((hY' t).comp t (hγ t)).mul ((hg t).comp t (hγ t))).sub
      (((hY t).comp t (hγ t)).mul ((hg' t).comp t (hγ t)))).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    linear_combination u ^ 2 * Y (γ t) * e

end K3Atoms.DetLG
