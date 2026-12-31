module

public import Mathlib
public import K3Atoms.RealPeriods
public import K3Atoms.LoopPeriodsPrimitive

/-!
# A branch of `√Q` on the plane cut along three parallel rays, and its primitives

Supports, in arXiv:2608.12191 (v3), App. `app:det`, "The symplectic constant" (v3: l. 6844–6891):
the periods over arbitrary lifted loops (beyond the paper). For roots `e₀, e₁, e₂` with distinct
real parts, cut the plane along the downward vertical rays `Rᵢ = {re = re eᵢ, im ≤ im eᵢ}`. On the
cut plane `U` the product of principal square roots is a holomorphic branch `yU` of
`√Q`, `Q(z) = ∏ (z − eᵢ)`; `ω/yU` (`ω = g(z) dz`, `g` entire) has a primitive `F` on `U`. Near the
open ray `Rᵢ` a second branch `yAlt i` continues `yU` across `Rᵢ` from the left; it is `−yU` on the
right, and `ω/yAlt i` has a primitive `G i` on a vertical strip around `Rᵢ`. Then `F − G i` is
constant on the left of `Rᵢ`, `F + G i` on the right; the sum `J i` of the two constants is the
jump datum of the cut `Rᵢ`.

## Main definitions

* `cutPlane e`: the plane cut along the three rays; `cubic e`: `Q`;
* `yU e`, `yAlt e i`: the branch on the cut plane and its continuation across `Rᵢ`;
* `stripV e i`: the strip around `Rᵢ` cut along the upward ray from `eᵢ`;
* `Fprim e g`, `Gprim e g i`: the primitives; `jump e g i`: the jump datum `J i`.

## Main results

* `yU_sq`, `yU_ne_zero`, `differentiableAt_yU`: `yU` is a nowhere vanishing holomorphic branch;
* `yAlt_eq_left`, `yAlt_eq_right`: `yAlt i = yU` left of `Rᵢ`, `= −yU` right of it;
* `hasDerivAt_Fprim`, `hasDerivAt_Gprim`: the primitives;
* `Fprim_sub_Gprim_left`, `Fprim_add_Gprim_right`: the two constants on either side of `Rᵢ`.

## Implementation notes

The rays are vertical (downward); for roots with distinct real parts this is a generic choice of
the cut direction. Rotating `ℂ` reduces any generic direction to this one. The primitives are
wedge integrals (`LoopPeriodsPrimitive`); the constancy uses connectedness of the half-strips.

## References

* arXiv:2608.12191 (v3), App. `app:det`, eq. `eq:app-symp`
-/

@[expose] public section

namespace K3Atoms.LoopPeriods

open Complex Set Metric Filter Topology
open K3Atoms.RealPeriods (psqrt psqrt_sq psqrt_ne_zero psqrt_re_nonneg)

/-! ### Principal square roots of rotated linear factors -/

/-- `√(−i(z − a))`, holomorphic off the downward ray from `a`. -/
noncomputable def sqf (a z : ℂ) : ℂ := psqrt (-I * (z - a))

/-- `i √(i(z − a))`, holomorphic off the upward ray from `a`. -/
noncomputable def sqfAlt (a z : ℂ) : ℂ := I * psqrt (I * (z - a))

theorem sqf_sq (a z : ℂ) : sqf a z ^ 2 = -I * (z - a) := psqrt_sq _

theorem sqfAlt_sq (a z : ℂ) : sqfAlt a z ^ 2 = -I * (z - a) := by
  rw [sqfAlt, mul_pow, psqrt_sq, I_sq]; ring

theorem mem_slitPlane_down {a z : ℂ} (h : z.re = a.re → a.im < z.im) :
    -I * (z - a) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hr : z.re = a.re
  · left; simpa using h hr
  · right; simp only [mul_im, neg_re, I_re, neg_zero, sub_im, zero_mul, neg_im, I_im,
      sub_re, zero_add, ne_eq]
    exact fun h ↦ hr (by linarith)

theorem mem_slitPlane_up {a z : ℂ} (h : z.re = a.re → z.im < a.im) :
    I * (z - a) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hr : z.re = a.re
  · left; simpa using h hr
  · right; simp only [mul_im, I_re, sub_im, zero_mul, I_im, sub_re, one_mul, zero_add, ne_eq]
    exact sub_ne_zero.mpr hr

theorem differentiableAt_sqf {a z : ℂ} (h : z.re = a.re → a.im < z.im) :
    DifferentiableAt ℂ (sqf a) z :=
  ((differentiableAt_id.sub_const a).const_mul (-I)).cpow_const (mem_slitPlane_down h)

theorem differentiableAt_sqfAlt {a z : ℂ} (h : z.re = a.re → z.im < a.im) :
    DifferentiableAt ℂ (sqfAlt a) z :=
  (((differentiableAt_id.sub_const a).const_mul I).cpow_const (mem_slitPlane_up h)).const_mul I

theorem sqf_ne_zero {a z : ℂ} (h : z.re = a.re → a.im < z.im) : sqf a z ≠ 0 :=
  psqrt_ne_zero (slitPlane_ne_zero (mem_slitPlane_down h))

/-- `v.im = 2 Re √v Im √v`. -/
theorem im_eq_psqrt (v : ℂ) : v.im = 2 * (psqrt v).re * (psqrt v).im := by
  conv_lhs => rw [← psqrt_sq v]
  simp [sq]; ring

/-- Across the negative real axis: `i √(−v) = √v` for `Im v > 0`. -/
theorem I_mul_psqrt_neg_of_im_pos {v : ℂ} (hv : 0 < v.im) : I * psqrt (-v) = psqrt v := by
  have h1 := im_eq_psqrt v
  have h2 := im_eq_psqrt (-v)
  have r1 := psqrt_re_nonneg v
  have r2 := psqrt_re_nonneg (-v)
  rw [neg_im] at h2
  have hs : (psqrt v).re > 0 := by
    rcases r1.lt_or_eq with h | h
    · exact h
    · rw [← h] at h1; linarith
  have ht : (psqrt (-v)).im < 0 := by
    by_contra! hc; nlinarith
  have hsq : psqrt v ^ 2 = (I * psqrt (-v)) ^ 2 := by
    rw [mul_pow, psqrt_sq, psqrt_sq, I_sq]; ring
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
  · exact h.symm
  · exfalso
    have := congrArg re h
    simp at this
    linarith

/-- Across the negative real axis: `i √(−v) = −√v` for `Im v < 0`. -/
theorem I_mul_psqrt_neg_of_im_neg {v : ℂ} (hv : v.im < 0) : I * psqrt (-v) = -psqrt v := by
  have h1 := im_eq_psqrt v
  have h2 := im_eq_psqrt (-v)
  have r1 := psqrt_re_nonneg v
  have r2 := psqrt_re_nonneg (-v)
  rw [neg_im] at h2
  have hs : (psqrt v).re > 0 := by
    rcases r1.lt_or_eq with h | h
    · exact h
    · rw [← h] at h1; linarith
  have ht : 0 < (psqrt (-v)).im := by
    by_contra! hc; nlinarith
  have hsq : psqrt v ^ 2 = (I * psqrt (-v)) ^ 2 := by
    rw [mul_pow, psqrt_sq, psqrt_sq, I_sq]; ring
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
  · exfalso
    have := congrArg re h
    simp at this
    linarith
  · rw [h]; ring

theorem sqfAlt_eq_left {a z : ℂ} (h : z.re < a.re) : sqfAlt a z = sqf a z := by
  have hv : 0 < (-I * (z - a)).im := by simp; linarith
  rw [sqfAlt, sqf, ← I_mul_psqrt_neg_of_im_pos hv]; ring_nf

theorem sqfAlt_eq_right {a z : ℂ} (h : a.re < z.re) : sqfAlt a z = -sqf a z := by
  have hv : (-I * (z - a)).im < 0 := by simp; linarith
  rw [sqfAlt, sqf, ← I_mul_psqrt_neg_of_im_neg hv]; ring_nf

/-! ### The cut plane and the branch -/

variable (e : Fin 3 → ℂ)

/-- The cubic `Q(z) = ∏ (z − eᵢ)`. -/
noncomputable def cubic (z : ℂ) : ℂ := ∏ i, (z - e i)

/-- The plane cut along the downward rays `Rᵢ = {re = re eᵢ, im ≤ im eᵢ}`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
def cutPlane : Set ℂ := ⋂ i, {z | z.re = (e i).re → (e i).im < z.im}

/-- The branch `yU(z) = √(−i) ∏ √(−i(z − eᵢ))` of `√Q` on the cut plane.

v3: beyond (cf. eq:app-symp, l. 6849) -/
noncomputable def yU (z : ℂ) : ℂ := psqrt (-I) * ∏ i, sqf (e i) z

/-- The continuation of `yU` across `Rᵢ` from the left: the factor of `eᵢ` is `sqfAlt`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
noncomputable def yAlt (i : Fin 3) (z : ℂ) : ℂ :=
  psqrt (-I) * ∏ j, if j = i then sqfAlt (e j) z else sqf (e j) z

variable {e}

theorem isOpen_cutPlane : IsOpen (cutPlane e) := by
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have : {z : ℂ | z.re = (e i).re → (e i).im < z.im} =
      {z | z.re ≠ (e i).re} ∪ {z | (e i).im < z.im} := by
    ext z; simp only [mem_ofPred_eq, mem_union]; tauto
  rw [this]
  exact (isOpen_ne_fun continuous_re continuous_const).union
    (isOpen_lt continuous_const continuous_im)

theorem neg_I_pow_four : (-I) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp

theorem prod_neg_I_mul (z : ℂ) : ∏ i, (-I * (z - e i)) = -I * (-I) ^ 2 * cubic e z := by
  rw [cubic, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- `yU² = Q`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem yU_sq (z : ℂ) : yU e z ^ 2 = cubic e z := by
  rw [yU, mul_pow, psqrt_sq, ← Finset.prod_pow]
  simp_rw [sqf_sq]
  rw [prod_neg_I_mul]
  linear_combination (cubic e z) * neg_I_pow_four

theorem yAlt_sq (i : Fin 3) (z : ℂ) : yAlt e i z ^ 2 = cubic e z := by
  rw [yAlt, mul_pow, psqrt_sq, ← Finset.prod_pow]
  have : ∀ j, (if j = i then sqfAlt (e j) z else sqf (e j) z) ^ 2 = -I * (z - e j) := by
    intro j; split_ifs
    · exact sqfAlt_sq _ _
    · exact sqf_sq _ _
  simp_rw [this]
  rw [prod_neg_I_mul]
  linear_combination (cubic e z) * neg_I_pow_four

theorem psqrt_neg_I_ne : psqrt (-I) ≠ 0 := psqrt_ne_zero (by simp)

theorem yU_ne_zero {z : ℂ} (hz : z ∈ cutPlane e) : yU e z ≠ 0 := by
  rw [cutPlane, mem_iInter] at hz
  exact mul_ne_zero psqrt_neg_I_ne (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sqf_ne_zero (hz i))

theorem differentiableAt_yU {z : ℂ} (hz : z ∈ cutPlane e) : DifferentiableAt ℂ (yU e) z := by
  rw [cutPlane, mem_iInter] at hz
  have : DifferentiableAt ℂ (fun z ↦ ∏ i, sqf (e i) z) z :=
    DifferentiableAt.fun_finsetProd fun i _ ↦ differentiableAt_sqf (hz i)
  exact this.const_mul _

/-- On the left of `Rᵢ`, `yAlt i = yU`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem yAlt_eq_left {i : Fin 3} {z : ℂ} (h : z.re < (e i).re) : yAlt e i z = yU e z := by
  rw [yAlt, yU]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · subst hj; exact sqfAlt_eq_left h
  · rfl

/-- On the right of `Rᵢ`, `yAlt i = −yU`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem yAlt_eq_right {i : Fin 3} {z : ℂ} (h : (e i).re < z.re) : yAlt e i z = -yU e z := by
  rw [yAlt, yU]
  have : ∀ j, (if j = i then sqfAlt (e j) z else sqf (e j) z) =
      (if j = i then -1 else 1) * sqf (e j) z := by
    intro j; split_ifs with hj
    · subst hj; rw [sqfAlt_eq_right h]; ring
    · ring
  simp_rw [this]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

/-! ### The strip around a cut -/

/-- The half-width of the strip around `Rᵢ`: the distance from `re eᵢ` to the other real parts.
-/
noncomputable def δ (e : Fin 3 → ℂ) (i : Fin 3) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ if j = i then 1 else |(e j).re - (e i).re|

/-- The vertical strip of half-width `δ` around `Rᵢ`, cut along the upward ray from `eᵢ`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
noncomputable def stripV (e : Fin 3 → ℂ) (i : Fin 3) : Set ℂ :=
  re ⁻¹' Ioo ((e i).re - δ e i) ((e i).re + δ e i) ∩ {z | z.re = (e i).re → z.im < (e i).im}

/-- The left half-strip of `Rᵢ`. -/
noncomputable def halfL (e : Fin 3 → ℂ) (i : Fin 3) : Set ℂ :=
  {z | (e i).re - δ e i < z.re} ∩ {z | z.re < (e i).re}

/-- The right half-strip of `Rᵢ`. -/
noncomputable def halfR (e : Fin 3 → ℂ) (i : Fin 3) : Set ℂ :=
  {z | (e i).re < z.re} ∩ {z | z.re < (e i).re + δ e i}

section Strip

variable (hre : Function.Injective fun i ↦ (e i).re)
include hre

theorem δ_pos (i : Fin 3) : 0 < δ e i := by
  rw [δ, Finset.lt_inf'_iff]
  intro j _
  split_ifs with hj
  · exact one_pos
  · exact abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hj (hre h))

omit hre in
theorem δ_le {i j : Fin 3} (hj : j ≠ i) : δ e i ≤ |(e j).re - (e i).re| := by
  have := Finset.inf'_le (fun j ↦ if j = i then 1 else |(e j).re - (e i).re|)
    (Finset.mem_univ j)
  simp only [hj, ↓reduceIte] at this
  exact this

omit hre in
theorem re_ne_of_strip {i j : Fin 3} (hj : j ≠ i) {z : ℂ}
    (hz : z.re ∈ Ioo ((e i).re - δ e i) ((e i).re + δ e i)) : z.re ≠ (e j).re := by
  intro h
  have := δ_le (e := e) hj
  rw [h] at hz
  have : |(e j).re - (e i).re| < δ e i := abs_sub_lt_iff.mpr ⟨by linarith [hz.2], by
    linarith [hz.1]⟩
  linarith

omit hre in
theorem halfL_subset (i : Fin 3) : halfL e i ⊆ cutPlane e ∩ stripV e i := by
  intro z hz
  have hz1 : (e i).re - δ e i < z.re := hz.1
  have hz2 : z.re < (e i).re := hz.2
  have hs : z.re ∈ Ioo ((e i).re - δ e i) ((e i).re + δ e i) :=
    ⟨hz1, by linarith⟩
  refine ⟨mem_iInter.mpr fun j ↦ fun h ↦ ?_, hs, fun h ↦ absurd h (ne_of_lt hz.2)⟩
  by_cases hj : j = i
  · subst hj; exact absurd h (ne_of_lt hz.2)
  · exact absurd h (re_ne_of_strip hj hs)

omit hre in
theorem halfR_subset (i : Fin 3) : halfR e i ⊆ cutPlane e ∩ stripV e i := by
  intro z hz
  have hz1 : (e i).re < z.re := hz.1
  have hz2 : z.re < (e i).re + δ e i := hz.2
  have hs : z.re ∈ Ioo ((e i).re - δ e i) ((e i).re + δ e i) :=
    ⟨by linarith, hz2⟩
  refine ⟨mem_iInter.mpr fun j ↦ fun h ↦ ?_, hs, fun h ↦ absurd h (ne_of_gt hz.1)⟩
  by_cases hj : j = i
  · subst hj; exact absurd h (ne_of_gt hz.1)
  · exact absurd h (re_ne_of_strip hj hs)

omit hre in
theorem yAlt_ne_zero {i : Fin 3} {z : ℂ} (hz : z ∈ stripV e i) : yAlt e i z ≠ 0 := by
  refine mul_ne_zero psqrt_neg_I_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  split_ifs with hj
  · subst hj
    exact mul_ne_zero I_ne_zero (psqrt_ne_zero (slitPlane_ne_zero (mem_slitPlane_up hz.2)))
  · exact sqf_ne_zero fun h ↦ absurd h (re_ne_of_strip hj hz.1)

omit hre in
theorem differentiableAt_yAlt {i : Fin 3} {z : ℂ} (hz : z ∈ stripV e i) :
    DifferentiableAt ℂ (yAlt e i) z := by
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_finsetProd fun j _ ↦ ?_) _
  split_ifs with hj
  · subst hj; exact differentiableAt_sqfAlt hz.2
  · exact differentiableAt_sqf fun h ↦ absurd h (re_ne_of_strip hj hz.1)

end Strip

theorem isOpen_stripV (i : Fin 3) : IsOpen (stripV e i) := by
  refine (isOpen_Ioo.preimage continuous_re).inter ?_
  have : {z : ℂ | z.re = (e i).re → z.im < (e i).im} =
      {z | z.re ≠ (e i).re} ∪ {z | z.im < (e i).im} := by
    ext z; simp only [mem_ofPred_eq, mem_union]; tauto
  rw [this]
  exact (isOpen_ne_fun continuous_re continuous_const).union
    (isOpen_lt continuous_im continuous_const)

/-! ### The primitives and the jump data -/

/-- Base point of the primitive on the cut plane: above all the tips. -/
noncomputable def baseU (e : Fin 3 → ℂ) : ℂ := ((∑ i, |(e i).im| + 1 : ℝ) : ℂ) * I

/-- Base point of the primitive on the strip around `Rᵢ`: below the tip `eᵢ`. -/
noncomputable def baseV (e : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  ((e i).re : ℂ) + (((e i).im - 1 : ℝ) : ℂ) * I

theorem wedgeStar_cutPlane : WedgeStar (baseU e) (cutPlane e) := by
  refine wedgeStar_iInter fun i ↦ wedgeStar_down ?_
  have h1 : (e i).im ≤ |(e i).im| := le_abs_self _
  have h2 : |(e i).im| ≤ ∑ j, |(e j).im| :=
    Finset.single_le_sum (f := fun j ↦ |(e j).im|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  simp [baseU]; linarith

theorem wedgeStar_stripV (hre : Function.Injective fun i ↦ (e i).re) (i : Fin 3) :
    WedgeStar (baseV e i) (stripV e i) := by
  have hδ := δ_pos hre i
  refine wedgeStar_inter (wedgeStar_strip ?_) (wedgeStar_up ?_)
  · simp [baseV, hδ]
  · simp [baseV]

variable (e)

/-- The integrand `g/yU` on the cut plane. -/
noncomputable def fU (g : ℂ → ℂ) (z : ℂ) : ℂ := g z / yU e z

/-- The integrand `g/yAlt i` on the strip around `Rᵢ`. -/
noncomputable def fAlt (g : ℂ → ℂ) (i : Fin 3) (z : ℂ) : ℂ := g z / yAlt e i z

/-- The primitive `F` of `g dz/yU` on the cut plane (wedge integral from `baseU`).

v3: beyond (cf. eq:app-symp, l. 6849) -/
noncomputable def Fprim (g : ℂ → ℂ) (w : ℂ) : ℂ := wedgeIntegral (baseU e) w (fU e g)

/-- The primitive `G i` of `g dz/yAlt i` on the strip around `Rᵢ`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
noncomputable def Gprim (g : ℂ → ℂ) (i : Fin 3) (w : ℂ) : ℂ :=
  wedgeIntegral (baseV e i) w (fAlt e g i)

/-- The constant `F − G i` on the left of `Rᵢ` (value at a reference point). -/
noncomputable def constL (g : ℂ → ℂ) (i : Fin 3) : ℂ :=
  Fprim e g (((e i).re - δ e i / 2 : ℝ) : ℂ) - Gprim e g i (((e i).re - δ e i / 2 : ℝ) : ℂ)

/-- The constant `F + G i` on the right of `Rᵢ` (value at a reference point). -/
noncomputable def constR (g : ℂ → ℂ) (i : Fin 3) : ℂ :=
  Fprim e g (((e i).re + δ e i / 2 : ℝ) : ℂ) + Gprim e g i (((e i).re + δ e i / 2 : ℝ) : ℂ)

/-- The **jump datum** `J i` of the cut `Rᵢ`: the sum of the constant values of `F − G i` left of
`Rᵢ` and `F + G i` right of it (`Fprim_sub_Gprim_left`, `Fprim_add_Gprim_right`). As `G i` is
continuous across the open ray, `J i` is the sum of the one-sided limits of `F` at any point of the
open ray (this limit form is not used).

v3: beyond (cf. eq:app-symp, l. 6849) -/
noncomputable def jump (g : ℂ → ℂ) (i : Fin 3) : ℂ := constL e g i + constR e g i

variable {e}

theorem differentiableOn_fU {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    DifferentiableOn ℂ (fU e g) (cutPlane e) := fun _ hz ↦
  ((hg _).div (differentiableAt_yU hz) (yU_ne_zero hz)).differentiableWithinAt

theorem differentiableOn_fAlt {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (i : Fin 3) : DifferentiableOn ℂ (fAlt e g i) (stripV e i) :=
  fun _ hz ↦ ((hg _).div (differentiableAt_yAlt hz)
    (yAlt_ne_zero hz)).differentiableWithinAt

/-- `F′ = g/yU` on the cut plane.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem hasDerivAt_Fprim {g : ℂ → ℂ} (hg : Differentiable ℂ g) {z : ℂ} (hz : z ∈ cutPlane e) :
    HasDerivAt (Fprim e g) (fU e g z) z :=
  hasDerivAt_wedgeIntegral_of_wedgeStar wedgeStar_cutPlane (differentiableOn_fU hg) hz

/-- `(G i)′ = g/yAlt i` on the strip around `Rᵢ`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem hasDerivAt_Gprim (hre : Function.Injective fun i ↦ (e i).re) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {i : Fin 3} {z : ℂ} (hz : z ∈ stripV e i) :
    HasDerivAt (Gprim e g i) (fAlt e g i z) z :=
  hasDerivAt_wedgeIntegral_of_wedgeStar (wedgeStar_stripV hre i)
    (differentiableOn_fAlt hg i) hz

/-- **`F − G i` is constant on the left of `Rᵢ`.**

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem Fprim_sub_Gprim_left (hre : Function.Injective fun i ↦ (e i).re) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {i : Fin 3} {z : ℂ} (hz : z ∈ halfL e i) :
    Fprim e g z - Gprim e g i z = constL e g i := by
  have hδ := δ_pos hre i
  have hopen : IsOpen (halfL e i) :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hconv : Convex ℝ (halfL e i) := (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have hd : ∀ w ∈ halfL e i, HasDerivAt (fun w ↦ Fprim e g w - Gprim e g i w) 0 w := by
    intro w hw
    have h := halfL_subset i hw
    have := (hasDerivAt_Fprim hg h.1).sub (hasDerivAt_Gprim hre hg h.2)
    rwa [fU, fAlt, yAlt_eq_left hw.2, sub_self] at this
  have hp : (((e i).re - δ e i / 2 : ℝ) : ℂ) ∈ halfL e i := by
    simp only [halfL, mem_inter_iff, mem_ofPred_eq, ofReal_re]; constructor <;> linarith
  refine hopen.is_const_of_deriv_eq_zero hconv.isPreconnected
    (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hd w hw).deriv) hz hp

/-- **`F + G i` is constant on the right of `Rᵢ`.**

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem Fprim_add_Gprim_right (hre : Function.Injective fun i ↦ (e i).re) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {i : Fin 3} {z : ℂ} (hz : z ∈ halfR e i) :
    Fprim e g z + Gprim e g i z = constR e g i := by
  have hδ := δ_pos hre i
  have hopen : IsOpen (halfR e i) :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hconv : Convex ℝ (halfR e i) := (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have hd : ∀ w ∈ halfR e i, HasDerivAt (fun w ↦ Fprim e g w + Gprim e g i w) 0 w := by
    intro w hw
    have h := halfR_subset i hw
    have := (hasDerivAt_Fprim hg h.1).add (hasDerivAt_Gprim hre hg h.2)
    rwa [fU, fAlt, yAlt_eq_right hw.1, div_neg, add_neg_cancel] at this
  have hp : (((e i).re + δ e i / 2 : ℝ) : ℂ) ∈ halfR e i := by
    simp only [halfR, mem_inter_iff, mem_ofPred_eq, ofReal_re]; constructor <;> linarith
  refine hopen.is_const_of_deriv_eq_zero hconv.isPreconnected
    (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hd w hw).deriv) hz hp

end K3Atoms.LoopPeriods
