import Mathlib
import K3Atoms.LevinSingleRay

/-!
# The two-ray indicator of the determinant's canonical product

Formalizes Lemma `lem:det-tworay` (v3: lem:det-tworay, l. 5203) and Remark `rem:det-oneray`
(v3: rem:det-oneray, l. 5252) of arXiv:2608.12191: for `ρ = 5/4`, a genus-one canonical product
`P` with zeros on the rays `arg a = π` and `arg a = 3π/5`, of counting function
`n(r) = c r^ρ (1 + o(1))` on each, has completely regular growth with the three-arc indicator
`h = A` on `[0, 3π/5]`, `A + C` on `[3π/5, π]`, `C` on `[π, 2π]`,
`A(θ) = β cos (5θ/4 − 3π/4)`, `C(θ) = β cos (5θ/4 − 5π/4)`, `β = 2πc`.

## Definitions (after Levin, *Distribution of zeros of entire functions*, Ch. I–III)

In `K3Atoms.LevinGrowth` (namespace `K3Atoms.DetTwoRay`): the growth `indicator` (`limsup` in
`EReal`, `log 0 = −∞`), Levin's `C₀`-sets `IsC0Set`, completely regular growth `IsCRG`, regular
density `RegularDensity` (`n(r) = c r^ρ (1 + o(1))`), the genus-one single-ray product
`rayProduct t ψ` and Levin's single-ray indicator `rayIndicator ρ c ψ`
(`h_ψ(θ) = (πc / sin πρ) cos ρ(θ − ψ − π)` on `ψ ≤ θ ≤ ψ + 2π`). Here: `twoRayProduct t₁ t₂`,
the canonical product over both families (indexed by `ℕ ⊕ ℕ`), on the rays `arg a = π` and
`arg a = 3π/5`.

## What is assumed (cited inputs, as hypotheses; no axioms)

The printed proof cites two facts from [Lev, Ch. II–III]: Levin's single-ray theorem (the ray
product has completely regular growth with indicator `h_ψ`) and the product theorem for
completely regular growth. The single-ray theorem *off the zero ray* is proved
(`K3Atoms.LevinSingleRay`: Abel summation, the Mellin integral of `K3Atoms.LevinIntegrals`, and
the `o(1)` error by dominated convergence). `LevinInputs` keeps what remains:

* `single_ray_on`: the indicator of the single-ray product on its own zero ray is `h_ψ(ψ)`;
* `single_ray_near`: near the zero ray, `log |P(z)| / |z|^ρ − h_ψ(arg z) → 0` outside a `C₀`-set;
* `mul`: the product of two entire functions of completely regular growth has completely regular
  growth, and the indicators add (Levin, Ch. III §3). The paper's "indicators of products with
  zeros on distinct rays add" is this fact applied to the two single-ray products.

From these and the proved part, `LevinInputs.single_ray` is Levin's single-ray theorem.

## What is proved

* `twoRayProduct_eq_mul`: the two-ray product is the product of the single-ray ones.
* `prefactor_eq`: `πc / sin (5π/4) = −β/√2`.
* `rayIndicator_pi_of_mem_Icc_zero_pi`, …: the six entries of the proof table in `u = 5θ/4`.
* `arc_sum_one`, `arc_sum_two`, `arc_sum_three`, `rayIndicator_add_eq_threeArc`: the sums are
  `A`, `A + C`, `C`.
* `indicator_twoRayProduct_of_off_rays` (**unconditional**): off the two zero rays the indicator
  of the two-ray product is the three-arc formula; in particular `indicator_twoRayProduct_zero`:
  `h(0) = −β/√2` (the positive axis is off both rays).
* `LevinInputs.det_tworay`: **Lemma `lem:det-tworay`** (completely regular growth, all `θ`),
  conditional; `threeArc_zero`, `threeArc_pi`: `h(0) = −β/√2`, `h(π) = β` for the formula.
* Remark `rem:det-oneray`: `oneray_pi_zero`, `oneray_pi_pi`, `oneray_reflected_zero`,
  `oneray_reflected_pi`, `oneray_comparison`; unconditionally, `indicator_oneray_zero`: the one-ray
  product has the same indicator `−β/√2` at `θ = 0` as the two-ray product.
* Consistency: `isCRG_one` (constants have completely regular growth with `h = 0`, as `mul`
  requires of `1 * 1`), and `threeArc_continuous_at_seams`: the three-arc formula is continuous on
  the circle, as every indicator must be.

Every printed constant checks out.
-/

namespace K3Atoms.DetTwoRay

open Complex Filter Topology Set
open scoped ENNReal NNReal

/-- The zeros of the two-ray product: `t₁ k e^{iπ}` and `t₂ k e^{3πi/5}`. -/
noncomputable def twoRayZeros (t₁ t₂ : ℕ → ℝ) : ℕ ⊕ ℕ → ℂ :=
  Sum.elim (fun k ↦ t₁ k * exp (Real.pi * I)) (fun k ↦ t₂ k * exp ((3 * Real.pi / 5 : ℝ) * I))

/-- The genus-one canonical product with zeros on the two rays `arg a = π`, `arg a = 3π/5`.

v3: lem:det-tworay, l. 5203 -/
noncomputable def twoRayProduct (t₁ t₂ : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∏' i, weierstrassFactor 1 (z / twoRayZeros t₁ t₂ i)

/-- **The two-ray canonical product is the product of the single-ray ones.**

v3: beyond (cf. lem:det-tworay, l. 5203; l. 5234) -/
theorem twoRayProduct_eq_mul {ρ c : ℝ} {t₁ t₂ : ℕ → ℝ} (h₁ : RegularDensity ρ c t₁)
    (h₂ : RegularDensity ρ c t₂) (hρ0 : 0 < ρ) (hρ2 : ρ < 2) :
    twoRayProduct t₁ t₂ = rayProduct t₁ Real.pi * rayProduct t₂ (3 * Real.pi / 5) := by
  funext z
  exact Multipliable.tprod_sum (multipliable_rayProduct h₁ hρ0 hρ2 _ z)
    (multipliable_rayProduct h₂ hρ0 hρ2 _ z)

/-! ### Constants and the proof table (`ρ = 5/4`, `β = 2πc`, `u = 5θ/4`) -/

theorem sin_five_pi_div_four : Real.sin (Real.pi * (5 / 4)) = -(√2 / 2) := by
  rw [show Real.pi * (5 / 4) = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_four]

theorem cos_five_pi_div_four : Real.cos (5 * Real.pi / 4) = -(√2 / 2) := by
  rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_four]

theorem sin_five_pi_div_four' : Real.sin (5 * Real.pi / 4) = -(√2 / 2) := by
  rw [← sin_five_pi_div_four]; ring_nf

theorem cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four]

theorem sin_three_pi_div_four : Real.sin (3 * Real.pi / 4) = √2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_four]

/-- **The prefactor**: for `ρ = 5/4`, `πc / sin πρ = −β/√2` with `β = 2πc`.

v3: lem:det-tworay, l. 5203; l. 5234–5235 -/
theorem prefactor_eq (c : ℝ) :
    Real.pi * c / Real.sin (Real.pi * (5 / 4)) = -(2 * Real.pi * c / √2) := by
  rw [sin_five_pi_div_four]
  have : (√2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- Proof table, row 1 and 2, `h_π`: `h_π = −(β/√2) cos u` on `0 ≤ θ ≤ π`.

v3: lem:det-tworay, l. 5203; l. 5236–5248 -/
theorem rayIndicator_pi_of_mem_Icc_zero_pi (c : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    rayIndicator (5 / 4) c Real.pi θ = -(2 * Real.pi * c / √2) * Real.cos (5 / 4 * θ) := by
  rw [rayIndicator_of_mem_Icc_sub ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩, prefactor_eq]
  congr 2; ring

/-- Proof table, row 3, `h_π`: `h_π = −(β/√2) sin u` on `π ≤ θ ≤ 2π`.

v3: lem:det-tworay, l. 5203; l. 5236–5248 -/
theorem rayIndicator_pi_of_mem_Icc_pi_two_pi (c : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc Real.pi (2 * Real.pi)) :
    rayIndicator (5 / 4) c Real.pi θ = -(2 * Real.pi * c / √2) * Real.sin (5 / 4 * θ) := by
  rw [rayIndicator_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩, prefactor_eq]
  congr 1
  rw [show 5 / 4 * (θ - Real.pi - Real.pi) = 5 / 4 * θ - Real.pi / 2 - 2 * Real.pi by ring,
    Real.cos_sub_two_pi, Real.cos_sub_pi_div_two]

/-- Proof table, row 1, `h_{3π/5}`: `h_{3π/5} = (β/√2) sin u` on `0 ≤ θ ≤ 3π/5`.

v3: lem:det-tworay, l. 5203; l. 5236–5248 -/
theorem rayIndicator_three_pi_div_five_of_mem_Icc_zero (c : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (3 * Real.pi / 5)) :
    rayIndicator (5 / 4) c (3 * Real.pi / 5) θ =
      (2 * Real.pi * c / √2) * Real.sin (5 / 4 * θ) := by
  rw [rayIndicator_of_mem_Icc_sub ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩, prefactor_eq,
    show 5 / 4 * (θ + 2 * Real.pi - 3 * Real.pi / 5 - Real.pi) = 5 / 4 * θ + Real.pi / 2 by
      ring, Real.cos_add_pi_div_two]
  ring

/-- Proof table, rows 2 and 3, `h_{3π/5}`: `h_{3π/5} = −(β/√2) cos u` on `3π/5 ≤ θ ≤ 2π`.

v3: lem:det-tworay, l. 5203; l. 5236–5248 -/
theorem rayIndicator_three_pi_div_five_of_mem_Icc (c : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc (3 * Real.pi / 5) (2 * Real.pi)) :
    rayIndicator (5 / 4) c (3 * Real.pi / 5) θ =
      -(2 * Real.pi * c / √2) * Real.cos (5 / 4 * θ) := by
  rw [rayIndicator_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩, prefactor_eq,
    show 5 / 4 * (θ - 3 * Real.pi / 5 - Real.pi) = 5 / 4 * θ - 2 * Real.pi by ring,
    Real.cos_sub_two_pi]

/-! ### The three-arc indicator -/

/-- `A(θ) = β cos (5θ/4 − 3π/4)`.

v3: eq:det-threearc, l. 5209 -/
noncomputable def arcA (β θ : ℝ) : ℝ := β * Real.cos (5 / 4 * θ - 3 * Real.pi / 4)

/-- `C(θ) = β cos (5θ/4 − 5π/4)`.

v3: eq:det-threearc, l. 5209 -/
noncomputable def arcC (β θ : ℝ) : ℝ := β * Real.cos (5 / 4 * θ - 5 * Real.pi / 4)

/-- **The three-arc indicator** eq. `eq:det-threearc` on `[0, 2π)`, extended `2π`-periodically:
`A` on `[0, 3π/5]`, `A + C` on `(3π/5, π]`, `C` on `(π, 2π)`.

v3: eq:det-threearc, l. 5209 -/
noncomputable def threeArc (β θ : ℝ) : ℝ :=
  let x := toIcoMod Real.two_pi_pos 0 θ
  if x ≤ 3 * Real.pi / 5 then arcA β x
  else if x ≤ Real.pi then arcA β x + arcC β x else arcC β x

/-- First arc: `h_π + h_{3π/5} = A` on `0 ≤ θ ≤ 3π/5`.

v3: lem:det-tworay, l. 5203; l. 5249 -/
theorem arc_sum_one (c : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 (3 * Real.pi / 5)) :
    rayIndicator (5 / 4) c Real.pi θ + rayIndicator (5 / 4) c (3 * Real.pi / 5) θ =
      arcA (2 * Real.pi * c) θ := by
  rw [rayIndicator_pi_of_mem_Icc_zero_pi c ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩,
    rayIndicator_three_pi_div_five_of_mem_Icc_zero c hθ, arcA, Real.cos_sub,
    cos_three_pi_div_four, sin_three_pi_div_four]
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Second arc: `h_π + h_{3π/5} = A + C` on `3π/5 ≤ θ ≤ π`.

v3: lem:det-tworay, l. 5203; l. 5249 -/
theorem arc_sum_two (c : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (3 * Real.pi / 5) Real.pi) :
    rayIndicator (5 / 4) c Real.pi θ + rayIndicator (5 / 4) c (3 * Real.pi / 5) θ =
      arcA (2 * Real.pi * c) θ + arcC (2 * Real.pi * c) θ := by
  rw [rayIndicator_pi_of_mem_Icc_zero_pi c ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩,
    rayIndicator_three_pi_div_five_of_mem_Icc c ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩,
    arcA, arcC, Real.cos_sub, Real.cos_sub, cos_three_pi_div_four, sin_three_pi_div_four,
    cos_five_pi_div_four, sin_five_pi_div_four']
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Third arc: `h_π + h_{3π/5} = C` on `π ≤ θ ≤ 2π`.

v3: lem:det-tworay, l. 5203; l. 5249 -/
theorem arc_sum_three (c : ℝ) {θ : ℝ} (hθ : θ ∈ Icc Real.pi (2 * Real.pi)) :
    rayIndicator (5 / 4) c Real.pi θ + rayIndicator (5 / 4) c (3 * Real.pi / 5) θ =
      arcC (2 * Real.pi * c) θ := by
  rw [rayIndicator_pi_of_mem_Icc_pi_two_pi c hθ,
    rayIndicator_three_pi_div_five_of_mem_Icc c ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩,
    arcC, Real.cos_sub, cos_five_pi_div_four, sin_five_pi_div_four']
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- **The indicators add up to the three-arc formula**, for every `θ`.

v3: lem:det-tworay, l. 5203; l. 5234–5249 -/
theorem rayIndicator_add_eq_threeArc (c : ℝ) :
    (fun θ ↦ rayIndicator (5 / 4) c Real.pi θ) +
        (fun θ ↦ rayIndicator (5 / 4) c (3 * Real.pi / 5) θ) =
      threeArc (2 * Real.pi * c) := by
  funext θ
  simp only [Pi.add_apply]
  rw [← rayIndicator_toIcoMod _ _ Real.pi, ← rayIndicator_toIcoMod _ _ (3 * Real.pi / 5)]
  have hx := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
  rw [zero_add] at hx
  set x := toIcoMod Real.two_pi_pos 0 θ
  simp only [threeArc]
  split_ifs with h1 h2
  · exact arc_sum_one c ⟨hx.1, h1⟩
  · exact arc_sum_two c ⟨(not_le.1 h1).le, h2⟩
  · exact arc_sum_three c ⟨(not_le.1 h2).le, hx.2.le⟩

/-- `h(0) = −β/√2`.

v3: lem:det-tworay, l. 5203 -/
theorem threeArc_zero (β : ℝ) : threeArc β 0 = -(β / √2) := by
  have h0 : toIcoMod Real.two_pi_pos 0 0 = 0 := (toIcoMod_eq_self _).2
    ⟨le_rfl, by linarith [Real.pi_pos]⟩
  simp only [threeArc, h0, show (0 : ℝ) ≤ 3 * Real.pi / 5 by positivity, ite_true, arcA,
    mul_zero, zero_sub, Real.cos_neg, cos_three_pi_div_four]
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `h(π) = β`.

v3: lem:det-tworay, l. 5203 -/
theorem threeArc_pi (β : ℝ) : threeArc β Real.pi = β := by
  have h0 : toIcoMod Real.two_pi_pos 0 Real.pi = Real.pi := (toIcoMod_eq_self _).2
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have h1 : ¬ Real.pi ≤ 3 * Real.pi / 5 := by linarith [Real.pi_pos]
  simp only [threeArc, h0, h1, ite_false, le_rfl, ite_true, arcA, arcC]
  rw [show 5 / 4 * Real.pi - 3 * Real.pi / 4 = Real.pi / 2 by ring,
    show 5 / 4 * Real.pi - 5 * Real.pi / 4 = 0 by ring, Real.cos_pi_div_two, Real.cos_zero]
  ring

/-- **Consistency**: the three-arc formula is continuous on the circle, as every indicator is
(Levin, Ch. I §16): `C(3π/5) = 0`, `A(π) = 0`, and `C(2π) = A(0)`.

v3: beyond (cf. eq:det-threearc, l. 5209) -/
theorem threeArc_continuous_at_seams (β : ℝ) :
    arcC β (3 * Real.pi / 5) = 0 ∧ arcA β Real.pi = 0 ∧ arcC β (2 * Real.pi) = arcA β 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [arcC, show 5 / 4 * (3 * Real.pi / 5) - 5 * Real.pi / 4 = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  · rw [arcA, show 5 / 4 * Real.pi - 3 * Real.pi / 4 = Real.pi / 2 by ring,
      Real.cos_pi_div_two, mul_zero]
  · rw [arcC, arcA, show 5 / 4 * (2 * Real.pi) - 5 * Real.pi / 4 = 5 * Real.pi / 4 by ring,
      mul_zero, zero_sub, Real.cos_neg, cos_five_pi_div_four, cos_three_pi_div_four]

/-! ### The two-ray indicator off the zero rays (unconditional) -/

/-- **The two-ray indicator off the zero rays** (unconditional): for `θ` off the rays
`θ ≡ π` and `θ ≡ 3π/5`, the indicator of the two-ray product is the three-arc formula
(the single-ray theorem off the zero ray, `K3Atoms.LevinSingleRay`, for each factor; there the
logarithms add without any product theorem).

v3: lem:det-tworay, l. 5203; l. 5234–5249
v3-note: Proved only off the two zero rays; completely regular growth and the values on the rays
(`h(π) = β`) are conditional on `LevinInputs` (`LevinInputs.det_tworay`). -/
theorem indicator_twoRayProduct_of_off_rays {c : ℝ} {t₁ t₂ : ℕ → ℝ}
    (h₁ : RegularDensity (5 / 4) c t₁) (h₂ : RegularDensity (5 / 4) c t₂) {θ : ℝ}
    (hθ₁ : Real.sin ((θ - Real.pi) / 2) ≠ 0)
    (hθ₂ : Real.sin ((θ - 3 * Real.pi / 5) / 2) ≠ 0) :
    indicator (twoRayProduct t₁ t₂) (5 / 4) θ = threeArc (2 * Real.pi * c) θ := by
  have hρ0 : (0 : ℝ) < 5 / 4 := by norm_num
  have hρ1 : (1 : ℝ) < 5 / 4 := by norm_num
  have hρ2 : (5 / 4 : ℝ) < 2 := by norm_num
  rw [twoRayProduct_eq_mul h₁ h₂ hρ0 hρ2, ← rayIndicator_add_eq_threeArc, Pi.add_apply]
  have hne : ∀ r : ℝ, 0 ≤ r → rayProduct t₁ Real.pi (r * exp (θ * I)) ≠ 0 ∧
      rayProduct t₂ (3 * Real.pi / 5) (r * exp (θ * I)) ≠ 0 := fun r hr ↦
    ⟨LevinSingleRay.rayProduct_ne_zero h₁ hρ0 hρ2 hθ₁ hr,
      LevinSingleRay.rayProduct_ne_zero h₂ hρ0 hρ2 hθ₂ hr⟩
  refine LevinSingleRay.indicator_eq_of_tendsto
    ((eventually_ge_atTop 0).mono fun r hr ↦ mul_ne_zero (hne r hr).1 (hne r hr).2) ?_
  refine ((LevinSingleRay.tendsto_log_norm_rayProduct h₁ hρ1 hρ2 hθ₁).add
    (LevinSingleRay.tendsto_log_norm_rayProduct h₂ hρ1 hρ2 hθ₂)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [Pi.mul_apply, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hne r hr).1)
    (norm_ne_zero_iff.2 (hne r hr).2), add_div]

/-- **`h(0) = −β/√2`, unconditionally**: the positive axis is off both zero rays.

v3: lem:det-tworay, l. 5203; l. 5222 -/
theorem indicator_twoRayProduct_zero {c : ℝ} {t₁ t₂ : ℕ → ℝ}
    (h₁ : RegularDensity (5 / 4) c t₁) (h₂ : RegularDensity (5 / 4) c t₂) :
    indicator (twoRayProduct t₁ t₂) (5 / 4) 0 = ((-(2 * Real.pi * c / √2) : ℝ) : EReal) := by
  have h3 : 0 < Real.sin (3 * Real.pi / 5 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rw [indicator_twoRayProduct_of_off_rays h₁ h₂ ?_ ?_, threeArc_zero]
  · rw [zero_sub, neg_div, Real.sin_neg, Real.sin_pi_div_two]; norm_num
  · rw [zero_sub, neg_div, Real.sin_neg]; exact neg_ne_zero.2 h3.ne'

/-! ### The cited inputs and the lemma -/

/-- **The cited inputs that remain** (Levin, *Distribution of zeros of entire functions*,
Ch. I–III), as hypotheses. The single-ray theorem off the zero ray is proved
(`K3Atoms.LevinSingleRay.tendstoUniformlyOn_log_norm_rayProduct`); what remains is:

* `single_ray_on`: for `1 < ρ < 2` and zeros of regular density `c r^ρ` on the ray `arg a = ψ`,
  the indicator of the genus-one product on the zero ray itself is `h_ψ(ψ)` (Levin derives it
  from the continuity of indicators, Ch. I);
* `single_ray_near`: near the zero ray, `log |P(z)| / |z|^ρ − h_ψ(arg z) → 0` as `|z| → ∞`
  outside a `C₀`-set (Levin's lower bound for canonical products outside `C₀`-sets, from the
  Boutroux–Cartan estimate);
* `mul`: products of entire functions of completely regular growth have completely regular
  growth, with the sum of the indicators (Ch. III §3).

The first two are what the full single-ray theorem adds to the proved part (`single_ray`).

v3: lem:det-tworay, l. 5203; l. 5226–5234
v3-note: The single-ray theorem on and near the zero ray (outside a `C₀`-set) and the product
theorem for completely regular growth are hypotheses (`LevinInputs`), not proved; off the zero
ray the single-ray theorem is proved (`K3Atoms.LevinSingleRay`). -/
structure LevinInputs : Prop where
  single_ray_on : ∀ {ρ c : ℝ} {t : ℕ → ℝ}, 1 < ρ → ρ < 2 → RegularDensity ρ c t → ∀ ψ : ℝ,
    indicator (rayProduct t ψ) ρ ψ = rayIndicator ρ c ψ ψ
  single_ray_near : ∀ {ρ c : ℝ} {t : ℕ → ℝ}, 1 < ρ → ρ < 2 → RegularDensity ρ c t → ∀ ψ : ℝ,
    ∃ E, IsC0Set E ∧ ∀ ε > 0, ∃ δ > 0, ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ E →
      |Real.sin ((arg z - ψ) / 2)| < δ → rayProduct t ψ z ≠ 0 ∧
        |Real.log ‖rayProduct t ψ z‖ / ‖z‖ ^ ρ - rayIndicator ρ c ψ (arg z)| < ε
  mul : ∀ {f g : ℂ → ℂ} {ρ : ℝ} {h₁ h₂ : ℝ → ℝ}, 0 < ρ → Differentiable ℂ f →
    Differentiable ℂ g → IsCRG f ρ h₁ → IsCRG g ρ h₂ → IsCRG (f * g) ρ (h₁ + h₂)

/-- **Levin's single-ray theorem**: for `1 < ρ < 2` and zeros on the ray `arg a = ψ` of regular
density `c r^ρ`, the genus-one product has completely regular growth with indicator `h_ψ`. Off
the zero ray this is `K3Atoms.LevinSingleRay.tendstoUniformlyOn_log_norm_rayProduct`; on and
near the ray it uses `LevinInputs.single_ray_on`, `LevinInputs.single_ray_near`.

v3: lem:det-tworay, l. 5203; l. 5226–5232
v3-note: Conditional on `LevinInputs` (on and near the zero ray only). -/
theorem LevinInputs.single_ray (L : LevinInputs) {ρ c : ℝ} {t : ℕ → ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < 2) (h : RegularDensity ρ c t) (ψ : ℝ) :
    IsCRG (rayProduct t ψ) ρ (rayIndicator ρ c ψ) := by
  have hρ0 : 0 < ρ := by linarith
  refine ⟨fun θ ↦ ?_, ?_⟩
  · by_cases hθ : Real.sin ((θ - ψ) / 2) = 0
    · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hθ
      have hθ' : θ = ψ + n * (2 * Real.pi) := by linarith
      have h1 : indicator (rayProduct t ψ) ρ θ = indicator (rayProduct t ψ) ρ ψ := by
        unfold indicator
        rw [hθ', show ((ψ + n * (2 * Real.pi) : ℝ) : ℂ) * I = ψ * I + n * (2 * Real.pi * I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have h2 : rayIndicator ρ c ψ θ = rayIndicator ρ c ψ ψ := by
        rw [hθ', ← zsmul_eq_mul]
        simp only [rayIndicator, toIcoMod_add_zsmul]
      rw [h1, h2, L.single_ray_on hρ1 hρ2 h ψ]
    · exact LevinSingleRay.indicator_rayProduct h hρ1 hρ2 hθ
  · obtain ⟨E, hE, hnear⟩ := L.single_ray_near hρ1 hρ2 h ψ
    refine ⟨E, hE, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, R₀, hR₀⟩ := hnear ε hε
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1
      (LevinSingleRay.tendstoUniformlyOn_log_norm_rayProduct h hρ1 hρ2 ψ hδ) ε hε)
    refine ⟨max R₀ R₁, fun z hz hzE ↦ ?_⟩
    by_cases hs : |Real.sin ((arg z - ψ) / 2)| < δ
    · exact hR₀ z ((le_max_left _ _).trans hz) hzE hs
    · push Not at hs
      have hne := LevinSingleRay.rayProduct_ne_zero h hρ0 hρ2 (abs_pos.1 (hδ.trans_le hs))
        (norm_nonneg z)
      have hd := hR₁ ‖z‖ ((le_max_right _ _).trans hz) (arg z) hs
      rw [Complex.norm_mul_exp_arg_mul_I] at hne hd
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact ⟨hne, hd⟩

/-- **Lemma `lem:det-tworay`**: the genus-one canonical product with zeros on the rays
`arg a = π` and `arg a = 3π/5`, of counting function `c r^{5/4} (1 + o(1))` on each, has
completely regular growth with the three-arc indicator eq. `eq:det-threearc`, `β = 2πc`.

v3: lem:det-tworay, l. 5203; l. 5234–5249
v3-note: Conditional on `LevinInputs` (Levin's single-ray theorem and the product theorem for
completely regular growth). -/
theorem LevinInputs.det_tworay (L : LevinInputs) {c : ℝ} {t₁ t₂ : ℕ → ℝ}
    (h₁ : RegularDensity (5 / 4) c t₁) (h₂ : RegularDensity (5 / 4) c t₂) :
    IsCRG (twoRayProduct t₁ t₂) (5 / 4) (threeArc (2 * Real.pi * c)) := by
  have hρ0 : (0 : ℝ) < 5 / 4 := by norm_num
  have hρ1 : (1 : ℝ) < 5 / 4 := by norm_num
  have hρ2 : (5 / 4 : ℝ) < 2 := by norm_num
  rw [twoRayProduct_eq_mul h₁ h₂ hρ0 hρ2, ← rayIndicator_add_eq_threeArc]
  exact L.mul hρ0 (differentiable_rayProduct h₁ hρ0 hρ2 _)
    (differentiable_rayProduct h₂ hρ0 hρ2 _) (L.single_ray hρ1 hρ2 h₁ _)
    (L.single_ray hρ1 hρ2 h₂ _)

/-- **`h(0) = −β/√2` and `h(π) = β`** for the indicator of the two-ray product.

v3: lem:det-tworay, l. 5203; l. 5222
v3-note: `h(π) = β` is conditional on `LevinInputs`; `h(0) = −β/√2` holds unconditionally
(`indicator_twoRayProduct_zero`). -/
theorem LevinInputs.det_tworay_values (L : LevinInputs) {c : ℝ} {t₁ t₂ : ℕ → ℝ}
    (h₁ : RegularDensity (5 / 4) c t₁) (h₂ : RegularDensity (5 / 4) c t₂) :
    indicator (twoRayProduct t₁ t₂) (5 / 4) 0 = ((-(2 * Real.pi * c / √2) : ℝ) : EReal) ∧
      indicator (twoRayProduct t₁ t₂) (5 / 4) Real.pi = ((2 * Real.pi * c : ℝ) : EReal) := by
  have H := (L.det_tworay h₁ h₂).1
  exact ⟨indicator_twoRayProduct_zero h₁ h₂, by rw [H, threeArc_pi]⟩

/-! ### Remark `rem:det-oneray` -/

/-- The resonance family alone (zeros on `arg a = π`) has completely regular growth with indicator
`h_π` (Levin's single-ray theorem, `LevinInputs.single_ray`).

v3: rem:det-oneray, l. 5252
v3-note: Conditional on `LevinInputs`; off the zero ray the indicator is `h_π` unconditionally
(`K3Atoms.LevinSingleRay.indicator_rayProduct`). -/
theorem LevinInputs.oneray (L : LevinInputs) {c : ℝ} {t : ℕ → ℝ}
    (h : RegularDensity (5 / 4) c t) :
    IsCRG (rayProduct t Real.pi) (5 / 4) (rayIndicator (5 / 4) c Real.pi) :=
  L.single_ray (by norm_num) (by norm_num) h _

/-- `h_π(0) = −β/√2`.

v3: rem:det-oneray, l. 5252 -/
theorem oneray_pi_zero (c : ℝ) :
    rayIndicator (5 / 4) c Real.pi 0 = -(2 * Real.pi * c / √2) := by
  rw [rayIndicator_pi_of_mem_Icc_zero_pi c ⟨le_rfl, Real.pi_pos.le⟩]; simp

/-- `h_π(π) = β/2`.

v3: rem:det-oneray, l. 5252 -/
theorem oneray_pi_pi (c : ℝ) : rayIndicator (5 / 4) c Real.pi Real.pi = 2 * Real.pi * c / 2 := by
  rw [rayIndicator_pi_of_mem_Icc_zero_pi c ⟨Real.pi_pos.le, le_rfl⟩,
    show 5 / 4 * Real.pi = 5 * Real.pi / 4 by ring, cos_five_pi_div_four]
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- `h_{3π/5}(0) = 0`.

v3: rem:det-oneray, l. 5252 -/
theorem oneray_reflected_zero (c : ℝ) : rayIndicator (5 / 4) c (3 * Real.pi / 5) 0 = 0 := by
  rw [rayIndicator_three_pi_div_five_of_mem_Icc_zero c ⟨le_rfl, by positivity⟩]; simp

/-- `h_{3π/5}(π) = β/2`.

v3: rem:det-oneray, l. 5252 -/
theorem oneray_reflected_pi (c : ℝ) :
    rayIndicator (5 / 4) c (3 * Real.pi / 5) Real.pi = 2 * Real.pi * c / 2 := by
  rw [rayIndicator_three_pi_div_five_of_mem_Icc c
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    show 5 / 4 * Real.pi = 5 * Real.pi / 4 by ring, cos_five_pi_div_four]
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Remark `rem:det-oneray`**: the growth along the positive axis is the same with or without
the reflected family (`h_π(0) + h_{3π/5}(0) = h_π(0)`), while along the zero ray the corner height
`h(π) = β` is twice the one-ray value `h_π(π) = β/2`.

v3: rem:det-oneray, l. 5252 -/
theorem oneray_comparison (c : ℝ) :
    threeArc (2 * Real.pi * c) 0 = rayIndicator (5 / 4) c Real.pi 0 ∧
      threeArc (2 * Real.pi * c) Real.pi = 2 * rayIndicator (5 / 4) c Real.pi Real.pi := by
  rw [threeArc_zero, threeArc_pi, oneray_pi_zero, oneray_pi_pi]
  constructor <;> ring

/-- **The positive axis, unconditionally**: the resonance family alone has indicator
`h_π(0) = −β/√2` at `θ = 0`, the same as the two-ray product (`indicator_twoRayProduct_zero`).

v3: rem:det-oneray, l. 5252 -/
theorem indicator_oneray_zero {c : ℝ} {t : ℕ → ℝ} (h : RegularDensity (5 / 4) c t) :
    indicator (rayProduct t Real.pi) (5 / 4) 0 = ((-(2 * Real.pi * c / √2) : ℝ) : EReal) := by
  rw [LevinSingleRay.indicator_rayProduct h (by norm_num) (by norm_num), oneray_pi_zero]
  rw [zero_sub, neg_div, Real.sin_neg, Real.sin_pi_div_two]; norm_num

end K3Atoms.DetTwoRay
