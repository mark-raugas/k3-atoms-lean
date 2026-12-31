module

public import Mathlib

/-!
# The centroid obstruction and the spectra of `c₁ ⋆` for cubic fourfolds and threefolds

The phase slopes of the three nonzero eigenvalues of `c₁⋆` on a cubic fourfold, the degenerate set
of rays, and the spectra of `c₁⋆` on the ambient quantum rings of the cubic fourfold and
threefold. Supports arXiv:2608.12191 (v3).

## Main definitions

* `u`, `slope`: the eigenvalues `u_j = 9ζ₃^j` and the phase slopes `−Im(u_j e^{−iθ})/π`;
* `f4`, `g4`, `f3`, `g3`: the relations of the ambient quantum rings and their rescalings;
* `rescaleEquiv`: the isomorphism `K[X]/(g) ≅ K[X]/(f)` given by `X ↦ c·h`.

## Main results

* Lemma `lem:centroid` (v3: lem:centroid, l. 3474): the nonzero eigenvalues `u_j = 9ζ₃^j` of
  `c₁(X)⋆` on a cubic fourfold sum to `0`; the phase slopes `−Im(u_j e^{−iθ})/π` sum to `0`; on
  rays outside the degenerate set they are nonzero and pairwise distinct; and one is negative and
  one positive. We prove the last statement on **every** ray (`centroid_strict`): the three
  slopes cannot all vanish, so the slope `0` of `𝒜_X` is strictly interior to the
  exceptional slopes for all `θ`. The threefold case `u_± = ±T` is `threefold_slopes`.
* eq. `eq:degenerate` (v3: eq:degenerate, l. 2478): the degenerate set is exactly `(π/6)ℤ`
  (`degenerate_iff`).
* `subsec:threefold` (v3: subsec:threefold, l. 3446) and §`sec:cubic`: the ambient quantum ring of
  the cubic fourfold (v3: l. 2350–2352), `K[h]/(h²(h³ − 27))`, on which `c₁⋆ = 3h` has
  characteristic polynomial `X²(X³ − 729)` (`charpoly_fourfold`), eigenvalues exactly the roots of
  `X²(X³ − 729)` (`hasEigenvalue_fourfold_iff`) and a Jordan block at `0`
  (`fourfold_jordan_zero`); for the cubic threefold, `K[h]/(h²(h² − 27))` with `c₁⋆ = 2h` has
  characteristic polynomial `X²(X² − 108)` (`charpoly_threefold`), so `T² = 108` and `T = 6√3`
  (`T_eq`).

## Implementation notes

The ring presentations `K[h]/(h²(h³ − 27))` and `K[h]/(h²(h² − 27))` are definitions quoted from
[SS] (Givental); everything derived from them (spectrum, eigenvalues, Jordan block) is
unconditional.

## References

* arXiv:2608.12191 (v3), Lemma `lem:centroid`, eq. `eq:degenerate`, `subsec:threefold`,
  §`sec:cubic`
* [SS] (Givental)
-/

@[expose] public section

namespace K3Atoms.Centroid

open Complex Real Polynomial

/-! ### The three exceptional eigenvalues and their phase slopes -/

/-- `u_j = 9 ζ₃^j`, `ζ₃ = e^{2πi/3}`.

v3: lem:centroid, l. 3474; l. 2345–2346 -/
noncomputable def u (j : Fin 3) : ℂ := 9 * exp (2 * π * I / 3) ^ (j : ℕ)

/-- Phase slope of the `j`-th exceptional sector along the ray `θ`.

v3: lem:centroid, l. 3474 -/
noncomputable def slope (j : Fin 3) (θ : ℝ) : ℝ := -(u j * exp (-(θ * I))).im / π

theorem zeta3_isPrimitiveRoot : IsPrimitiveRoot (exp (2 * π * I / 3)) 3 := by
  rw [show (2 * π * I / 3 : ℂ) = 2 * π * I / (3 : ℕ) by norm_num]
  exact Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- **Centroid.** `u₀ + u₁ + u₂ = 9(1 + ζ₃ + ζ₃²) = 0`.

v3: lem:centroid, l. 3474 -/
theorem centroid_sum : ∑ j : Fin 3, u j = 0 := by
  have h := zeta3_isPrimitiveRoot.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [Fin.sum_univ_three, u, Fin.val_zero, Fin.val_one, Fin.val_two]
  linear_combination 9 * h

/-- The three phase slopes sum to zero.

v3: lem:centroid, l. 3474 -/
theorem slope_sum (θ : ℝ) : ∑ j : Fin 3, slope j θ = 0 := by
  simp only [slope, Fin.sum_univ_three]
  have h := congrArg (fun z ↦ (z * exp (-(θ * I))).im) centroid_sum
  simp only [Fin.sum_univ_three, add_mul, add_im, zero_mul, zero_im] at h
  simp only [neg_div]
  rw [← neg_add, ← neg_add, ← add_div, ← add_div, h]
  simp

/-- Explicit coordinates: `u₀ = 9`, `u₁ = 9(−1/2 + i√3/2)`, `u₂ = 9(−1/2 − i√3/2)`. -/
theorem u_coords :
    u 0 = 9 ∧ u 1 = ⟨-9 / 2, 9 * √3 / 2⟩ ∧ u 2 = ⟨-9 / 2, -(9 * √3 / 2)⟩ := by
  have hz : exp (2 * π * I / 3) = ⟨-1 / 2, √3 / 2⟩ := by
    rw [show (2 * π * I / 3 : ℂ) = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin]
    have hc : Real.cos (2 * π / 3) = -1 / 2 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    have hs : Real.sin (2 * π / 3) = √3 / 2 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    apply Complex.ext <;> simp [hc, hs]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by simp [u], ?_, ?_⟩
  · simp only [u, Fin.val_one, pow_one, hz]
    apply Complex.ext <;> simp <;> ring
  · simp only [u, Fin.val_two, hz]
    apply Complex.ext <;> simp [sq] <;> nlinarith [h3]

/-- `Im(u e^{−iθ}) = Im u · cos θ − Re u · sin θ`. -/
theorem im_mul_exp_neg (z : ℂ) (θ : ℝ) :
    (z * exp (-(θ * I))).im = z.im * Real.cos θ - z.re * Real.sin θ := by
  rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
    ← ofReal_sin]
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, Real.cos_neg, Real.sin_neg, add_re, add_im,
    mul_re]
  ring

/-- `a cos θ + b sin θ = 0` with `(a,b) = r(−sin c, cos c)`, `r ≠ 0`, iff `θ ∈ c + πℤ`. -/
theorem lin_trig_zero_iff {r c θ : ℝ} (hr : r ≠ 0) :
    r * Real.sin (θ - c) = 0 ↔ ∃ n : ℤ, θ = c + n * π := by
  rw [mul_eq_zero, or_iff_right hr, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by linarith⟩

/-- The six degenerate conditions as shifted sines (with `s := √3`). -/
theorem im_u0 (θ : ℝ) : (u 0 * exp (-(θ * I))).im = 9 * Real.sin (θ - π) := by
  rw [im_mul_exp_neg, u_coords.1, Real.sin_sub_pi]; simp

theorem im_u1 (θ : ℝ) : (u 1 * exp (-(θ * I))).im = 9 * Real.sin (θ - (-π / 3)) := by
  rw [im_mul_exp_neg, u_coords.2.1, Real.sin_sub, show -π / 3 = -(π / 3) by ring, Real.cos_neg,
    Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

theorem im_u2 (θ : ℝ) : (u 2 * exp (-(θ * I))).im = 9 * Real.sin (θ - π / 3) := by
  rw [im_mul_exp_neg, u_coords.2.2, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

theorem im_u01 (θ : ℝ) :
    ((u 0 - u 1) * exp (-(θ * I))).im = 9 * √3 * Real.sin (θ - 5 * π / 6) := by
  rw [im_mul_exp_neg, u_coords.1, u_coords.2.1, Real.sin_sub,
    show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp
  linear_combination (9 / 2 * Real.sin θ) * h3

theorem im_u02 (θ : ℝ) :
    ((u 0 - u 2) * exp (-(θ * I))).im = 9 * √3 * Real.sin (θ - (-5 * π / 6)) := by
  rw [im_mul_exp_neg, u_coords.1, u_coords.2.2, Real.sin_sub,
    show -5 * π / 6 = -(π - π / 6) by ring, Real.cos_neg, Real.sin_neg, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp
  linear_combination (9 / 2 * Real.sin θ) * h3

theorem im_u12 (θ : ℝ) :
    ((u 1 - u 2) * exp (-(θ * I))).im = 9 * √3 * Real.sin (θ - (-π / 2)) := by
  rw [im_mul_exp_neg, u_coords.2.1, u_coords.2.2, Real.sin_sub, show -π / 2 = -(π / 2) by ring,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem nine_sqrt3_ne : (9 * √3 : ℝ) ≠ 0 := by positivity

/-- `c + nπ` with `c = mπ/6` is a multiple of `π/6`. -/
theorem shift_mem {m : ℤ} {θ c : ℝ} (hc : c = m * π / 6) :
    (∃ n : ℤ, θ = c + n * π) → ∃ k : ℤ, θ = k * π / 6 := by
  rintro ⟨n, rfl⟩; exact ⟨m + 6 * n, by rw [hc]; push_cast; ring⟩

/-- **eq. `eq:degenerate`.** The degenerate set is `(π/6)ℤ`.

v3: eq:degenerate, l. 2478 -/
theorem degenerate_iff (θ : ℝ) :
    ((∃ i j : Fin 3, i ≠ j ∧ ((u i - u j) * exp (-(θ * I))).im = 0) ∨
        ∃ i : Fin 3, (u i * exp (-(θ * I))).im = 0) ↔
      ∃ k : ℤ, θ = k * π / 6 := by
  have h9 : (9 : ℝ) ≠ 0 := by norm_num
  have hsw : ∀ i j : Fin 3, ((u i - u j) * exp (-(θ * I))).im = 0 ↔
      ((u j - u i) * exp (-(θ * I))).im = 0 := by
    intro i j
    rw [show u j - u i = -(u i - u j) by ring, neg_mul, neg_im, neg_eq_zero]
  constructor
  · rintro (⟨i, j, hij, h⟩ | ⟨i, h⟩)
    · fin_cases i <;> fin_cases j <;> simp at hij
      all_goals (dsimp only at h; simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta,
          Fin.reduceFinMk] at h)
      all_goals first
        | (rw [im_u01, lin_trig_zero_iff nine_sqrt3_ne] at h; exact shift_mem (m := 5) (by ring) h)
        | (rw [im_u02, lin_trig_zero_iff nine_sqrt3_ne] at h; exact shift_mem (m := -5) (by ring) h)
        | (rw [im_u12, lin_trig_zero_iff nine_sqrt3_ne] at h; exact shift_mem (m := -3) (by ring) h)
        | (rw [hsw, im_u01, lin_trig_zero_iff nine_sqrt3_ne] at h;
           exact shift_mem (m := 5) (by ring) h)
        | (rw [hsw, im_u02, lin_trig_zero_iff nine_sqrt3_ne] at h;
           exact shift_mem (m := -5) (by ring) h)
        | (rw [hsw, im_u12, lin_trig_zero_iff nine_sqrt3_ne] at h;
           exact shift_mem (m := -3) (by ring) h)
    · fin_cases i <;>
      (dsimp only at h; simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at h)
      · rw [im_u0, lin_trig_zero_iff h9] at h; exact shift_mem (m := 6) (by ring) h
      · rw [im_u1, lin_trig_zero_iff h9] at h; exact shift_mem (m := -2) (by ring) h
      · rw [im_u2, lin_trig_zero_iff h9] at h; exact shift_mem (m := 2) (by ring) h
  · rintro ⟨k, rfl⟩
    have hr0 : 0 ≤ k % 6 := Int.emod_nonneg _ (by norm_num)
    have hr6 : k % 6 < 6 := Int.emod_lt_of_pos _ (by norm_num)
    have hk : k = k % 6 + 6 * (k / 6) := by omega
    generalize k % 6 = r at hr0 hr6 hk
    generalize k / 6 = n at hk
    subst hk
    interval_cases r
    · right; refine ⟨0, ?_⟩; rw [im_u0, lin_trig_zero_iff h9]
      exact ⟨n - 1, by push_cast; ring⟩
    · left; refine ⟨0, 2, by decide, ?_⟩; rw [im_u02, lin_trig_zero_iff nine_sqrt3_ne]
      exact ⟨n + 1, by push_cast; ring⟩
    · right; refine ⟨2, ?_⟩; rw [im_u2, lin_trig_zero_iff h9]
      exact ⟨n, by push_cast; ring⟩
    · left; refine ⟨1, 2, by decide, ?_⟩; rw [im_u12, lin_trig_zero_iff nine_sqrt3_ne]
      exact ⟨n + 1, by push_cast; ring⟩
    · right; refine ⟨1, ?_⟩; rw [im_u1, lin_trig_zero_iff h9]
      exact ⟨n + 1, by push_cast; ring⟩
    · left; refine ⟨0, 1, by decide, ?_⟩; rw [im_u01, lin_trig_zero_iff nine_sqrt3_ne]
      exact ⟨n, by push_cast; ring⟩

/-- On every ray the three slopes do not all vanish. -/
theorem slopes_not_all_zero (θ : ℝ) : ∃ j, slope j θ ≠ 0 := by
  by_contra h
  push Not at h
  have h0 := h 0; have h2 := h 2
  simp only [slope, neg_div, neg_eq_zero, div_eq_zero_iff, Real.pi_ne_zero, or_false] at h0 h2
  rw [im_u0] at h0; rw [im_u2] at h2
  have a : Real.sin θ = 0 := by rw [Real.sin_sub_pi] at h0; linarith
  rw [Real.sin_sub, a, Real.cos_pi_div_three, Real.sin_pi_div_three] at h2
  have hc : Real.cos θ = 0 := by
    have : (0 : ℝ) < √3 := by positivity
    nlinarith
  have := Real.sin_sq_add_cos_sq θ
  rw [a, hc] at this; norm_num at this

/-- **Lemma `lem:centroid`, on every ray.** Some exceptional slope is negative and some is
positive: the slope `0` of `𝒜_X` is strictly interior, so `𝒜_X` is never first or last.

v3: lem:centroid, l. 3474 -/
theorem centroid_strict (θ : ℝ) : ∃ i j, slope i θ < 0 ∧ 0 < slope j θ := by
  have hs := slope_sum θ
  simp only [Fin.sum_univ_three] at hs
  obtain ⟨j, hj⟩ := slopes_not_all_zero θ
  rcases lt_or_gt_of_ne hj with hneg | hpos
  · -- some slope is negative, so another is positive
    by_contra hc
    push Not at hc
    have : ∀ k, slope k θ ≤ 0 := fun k ↦ by
      by_contra hk; push Not at hk; exact absurd (hc j k hneg) (not_le.mpr hk)
    fin_cases j <;> simp at hneg <;> linarith [this 0, this 1, this 2]
  · by_contra hc
    push Not at hc
    have : ∀ k, 0 ≤ slope k θ := fun k ↦ by
      by_contra hk; push Not at hk; exact absurd (hc k j hk) (not_le.mpr hpos)
    fin_cases j <;> simp at hpos <;> linarith [this 0, this 1, this 2]

/-- **Lemma `lem:centroid`, as printed.** Off the degenerate set `(π/6)ℤ` the slopes are nonzero,
pairwise distinct, and of both signs.

v3: lem:centroid, l. 3474 -/
theorem centroid_interior (θ : ℝ) (hθ : ∀ k : ℤ, θ ≠ k * π / 6) :
    (∀ j, slope j θ ≠ 0) ∧ Function.Injective (slope · θ) ∧
      ∃ i j, slope i θ < 0 ∧ 0 < slope j θ := by
  have hnd : ¬ ((∃ i j : Fin 3, i ≠ j ∧ ((u i - u j) * exp (-(θ * I))).im = 0) ∨
      ∃ i : Fin 3, (u i * exp (-(θ * I))).im = 0) := by
    rw [degenerate_iff]; rintro ⟨k, hk⟩; exact hθ k hk
  push Not at hnd
  obtain ⟨hpair, hone⟩ := hnd
  refine ⟨fun j h ↦ ?_, fun i j h ↦ ?_, centroid_strict θ⟩
  · apply hone j
    simp only [slope, neg_div, neg_eq_zero, div_eq_zero_iff, Real.pi_ne_zero, or_false] at h
    exact h
  · by_contra hij
    apply hpair i j hij
    simp only [slope] at h
    rw [div_left_inj₀ Real.pi_ne_zero, neg_inj] at h
    rw [sub_mul, sub_im, h, sub_self]

/-- **Threefold** (`u_± = ±T`, `T > 0`): the two slopes are opposite, nonzero iff `θ ∉ πℤ`,
and then one is negative and one positive (`Ku(Y)` always in the middle).

v3: lem:centroid, l. 3474 -/
theorem threefold_slopes (T θ : ℝ) (hT : 0 < T) :
    let s : ℝ → ℝ := fun v ↦ -((v : ℂ) * exp (-(θ * I))).im / π
    s T = -s (-T) ∧ (s T ≠ 0 ↔ ∀ n : ℤ, θ ≠ n * π) ∧
      ((∀ n : ℤ, θ ≠ n * π) → min (s T) (s (-T)) < 0 ∧ 0 < max (s T) (s (-T))) := by
  intro s
  have hs : ∀ v : ℝ, s v = v * Real.sin θ / π := by
    intro v; simp only [s, im_mul_exp_neg, ofReal_im, ofReal_re]; ring
  have key : s T ≠ 0 ↔ ∀ n : ℤ, θ ≠ n * π := by
    rw [hs, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero, not_or]
    simp only [hT.ne', not_false_eq_true, true_and, Real.pi_ne_zero, and_true]
    rw [Real.sin_eq_zero_iff]; push Not
    exact forall_congr' fun n ↦ ⟨fun h ↦ Ne.symm h, fun h ↦ Ne.symm h⟩
  refine ⟨by rw [hs, hs]; ring, key, fun hθ ↦ ?_⟩
  have hne := key.mpr hθ
  have hneg : s (-T) = -s T := by rw [hs, hs]; ring
  rw [hneg]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨by simp [h], by rw [lt_max_iff]; right; linarith⟩
  · exact ⟨by rw [min_lt_iff]; right; linarith, by simp [h]⟩

/-! ### The ambient quantum rings

`(H^•_amb(X), ⋆₀) ≅ K[h]/(h²(h³ − 27))` with `c₁ = 3h` for the cubic fourfold, and
`K[h]/(h²(h² − 27))` with `c₁ = 2h` for the cubic threefold. The characteristic polynomial of
`c₁⋆` is computed by transporting the power basis of `K[X]/(g)`, `g` the rescaled relation,
along the isomorphism `X ↦ c·h` (`rescaleEquiv`). -/

section Rings

variable {K : Type*} [Field K]

/-- Rescaling the root: if `g(c·h) = 0` in `K[X]/(f)` and `f(c⁻¹·h') = 0` in `K[X]/(g)`, then
`h' ↦ c·h` is an isomorphism `K[X]/(g) ≃ K[X]/(f)`. -/
@[no_expose] noncomputable def rescaleEquiv (f g : K[X]) (c : K) (hc : c ≠ 0)
    (hg : aeval (algebraMap K (AdjoinRoot f) c * AdjoinRoot.root f) g = 0)
    (hf : aeval (algebraMap K (AdjoinRoot g) c⁻¹ * AdjoinRoot.root g) f = 0) :
    AdjoinRoot g ≃ₐ[K] AdjoinRoot f :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom g (Algebra.ofId K _) _ (by rw [aeval_def] at hg;
                                                      convert hg; exact RingHom.ext fun _ ↦ rfl))
    (AdjoinRoot.liftAlgHom f (Algebra.ofId K _) _ (by rw [aeval_def] at hf;
                                                      convert hf; exact RingHom.ext fun _ ↦ rfl))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.coe_comp, Function.comp_apply, AdjoinRoot.liftAlgHom_root, map_mul,
        AlgHom.commutes, AlgHom.coe_id, id_eq]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.coe_comp, Function.comp_apply, AdjoinRoot.liftAlgHom_root, map_mul,
        AlgHom.commutes, AlgHom.coe_id, id_eq]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]))

theorem rescaleEquiv_root (f g : K[X]) (c : K) (hc : c ≠ 0) (hg hf) :
    rescaleEquiv f g c hc hg hf (AdjoinRoot.root g) = algebraMap K _ c * AdjoinRoot.root f := by
  simp [rescaleEquiv]

/-- The characteristic polynomial of multiplication by `c·h` on `K[X]/(f)`, in the power
basis `1, h, …`, is `g`. -/
theorem charpoly_rescale (f g : K[X]) (hfm : f.Monic) (hgm : g.Monic) (c : K) (hc : c ≠ 0)
    (hg : aeval (algebraMap K (AdjoinRoot f) c * AdjoinRoot.root f) g = 0)
    (hf : aeval (algebraMap K (AdjoinRoot g) c⁻¹ * AdjoinRoot.root g) f = 0) :
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hfm).basis
      (algebraMap K _ c * AdjoinRoot.root f)).charpoly = g := by
  set E := rescaleEquiv f g c hc hg hf
  set pb := (AdjoinRoot.powerBasis' hgm).map E
  have hgen : pb.gen = algebraMap K _ c * AdjoinRoot.root f := by
    simp [pb, PowerBasis.map, E, rescaleEquiv_root]
  have h1 := charpoly_leftMulMatrix pb
  rw [hgen] at h1
  have := Module.Free.of_basis pb.basis
  have := Module.Finite.of_basis pb.basis
  rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix] at h1 ⊢
  rw [h1, ← hgen]
  simp only [pb, PowerBasis.map]
  rw [minpoly.algEquiv_eq, AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hgm.ne_zero,
    hgm.leadingCoeff, inv_one, map_one, mul_one]


/-- The relation of the cubic fourfold, `h⁵ − 27h² = h²(h³ − 27)`.

v3: l. 2350–2352 -/
noncomputable def f4 : K[X] := X ^ 5 - C 27 * X ^ 2
/-- The rescaled relation, `X⁵ − 729X² = X²(X³ − 729)`. -/
noncomputable def g4 : K[X] := X ^ 5 - C 729 * X ^ 2
/-- The relation of the cubic threefold, `h⁴ − 27h² = h²(h² − 27)`.

v3: l. 3460–3463 -/
noncomputable def f3 : K[X] := X ^ 4 - C 27 * X ^ 2
/-- The rescaled relation, `X⁴ − 108X² = X²(X² − 108)`. -/
noncomputable def g3 : K[X] := X ^ 4 - C 108 * X ^ 2

theorem f4_monic : (f4 : K[X]).Monic := by unfold f4; monicity!
theorem g4_monic : (g4 : K[X]).Monic := by unfold g4; monicity!
theorem f3_monic : (f3 : K[X]).Monic := by unfold f3; monicity!
theorem g3_monic : (g3 : K[X]).Monic := by unfold g3; monicity!

theorem f4_eq : (f4 : K[X]) = X ^ 2 * (X ^ 3 - C 27) := by unfold f4; ring
theorem g4_eq : (g4 : K[X]) = X ^ 2 * (X ^ 3 - C 729) := by unfold g4; ring
theorem f3_eq : (f3 : K[X]) = X ^ 2 * (X ^ 2 - C 27) := by unfold f3; ring
theorem g3_eq : (g3 : K[X]) = X ^ 2 * (X ^ 2 - C 108) := by unfold g3; ring

variable [CharZero K]

omit [CharZero K] in
theorem root_rel {f : K[X]} {n m : ℕ} {a : K} (hf : f = X ^ n - C a * X ^ m) :
    AdjoinRoot.root f ^ n - algebraMap K _ a * AdjoinRoot.root f ^ m = 0 := by
  subst hf
  have h := AdjoinRoot.eval₂_root (X ^ n - C a * X ^ m)
  simpa [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, AdjoinRoot.algebraMap_eq] using h

/-- **Cubic fourfold.** In the basis `1, h, …, h⁴` of `K[h]/(h²(h³ − 27))`, multiplication by
`c₁ = 3h` has characteristic polynomial `X²(X³ − 729)`.

v3-note: Given the quantum-ring presentation quoted from [SS] (a definition here).

v3: l. 2345–2352 -/
theorem charpoly_fourfold :
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' (f4_monic (K := K))).basis
      (algebraMap K _ 3 * AdjoinRoot.root f4)).charpoly = X ^ 2 * (X ^ 3 - C 729) := by
  rw [← g4_eq]
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  refine charpoly_rescale _ _ f4_monic g4_monic 3 h3 ?_ ?_
  · have hr := root_rel (K := K) (f := f4) rfl
    simp only [show (g4 : K[X]) = X ^ 5 - C 729 * X ^ 2 from rfl, map_sub, map_mul, aeval_X_pow,
      map_ofNat] at hr ⊢
    linear_combination 243 * hr
  · have hr := root_rel (K := K) (f := g4) rfl
    set a := algebraMap K (AdjoinRoot (g4 : K[X])) 3⁻¹
    have ha : a * 3 = 1 := by
      rw [show (3 : AdjoinRoot (g4 : K[X])) = algebraMap K _ 3 from (map_ofNat _ 3).symm, ← map_mul,
        inv_mul_cancel₀ h3,
        map_one]
    simp only [show (f4 : K[X]) = X ^ 5 - C 27 * X ^ 2 from rfl, map_sub, map_mul, aeval_X_pow,
      map_ofNat] at hr ⊢
    linear_combination a ^ 5 * hr + 27 * a ^ 2 * AdjoinRoot.root g4 ^ 2 *
      (9 * a ^ 2 + 3 * a + 1) * ha

/-- **Cubic threefold.** In the basis `1, h, h², h³` of `K[h]/(h²(h² − 27))`, multiplication by
`c₁ = 2h` has characteristic polynomial `X²(X² − 108)`.

v3-note: Given the quantum-ring presentation quoted from [SS] (a definition here).

v3: l. 3460–3463 -/
theorem charpoly_threefold :
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' (f3_monic (K := K))).basis
      (algebraMap K _ 2 * AdjoinRoot.root f3)).charpoly = X ^ 2 * (X ^ 2 - C 108) := by
  rw [← g3_eq]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine charpoly_rescale _ _ f3_monic g3_monic 2 h2 ?_ ?_
  · have hr := root_rel (K := K) (f := f3) rfl
    simp only [show (g3 : K[X]) = X ^ 4 - C 108 * X ^ 2 from rfl, map_sub, map_mul, aeval_X_pow,
      map_ofNat] at hr ⊢
    linear_combination 16 * hr
  · have hr := root_rel (K := K) (f := g3) rfl
    set a := algebraMap K (AdjoinRoot (g3 : K[X])) 2⁻¹
    have ha : a * 2 = 1 := by
      rw [show (2 : AdjoinRoot (g3 : K[X])) = algebraMap K _ 2 from (map_ofNat _ 2).symm, ← map_mul,
        inv_mul_cancel₀ h2,
        map_one]
    simp only [show (f3 : K[X]) = X ^ 4 - C 27 * X ^ 2 from rfl, map_sub, map_mul, aeval_X_pow,
      map_ofNat] at hr ⊢
    linear_combination a ^ 4 * hr + 27 * a ^ 2 * AdjoinRoot.root g3 ^ 2 * (2 * a + 1) * ha

/-- **Eigenvalues, fourfold.** `μ` is an eigenvalue of `c₁⋆ = 3h` iff `μ²(μ³ − 729) = 0`.

v3-note: Given the quantum-ring presentation quoted from [SS] (a definition here).

v3: l. 2345–2352 -/
theorem hasEigenvalue_fourfold_iff (μ : K) :
    (Algebra.lmul K (AdjoinRoot (f4 : K[X]))
      (algebraMap K _ 3 * AdjoinRoot.root f4)).HasEigenvalue μ
      ↔ μ ^ 2 * (μ ^ 3 - 729) = 0 := by
  set b := (AdjoinRoot.powerBasis' (f4_monic (K := K))).basis
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← LinearMap.charpoly_toMatrix _ b,
    ← Algebra.leftMulMatrix_apply, charpoly_fourfold]
  simp [IsRoot]

/-- **Eigenvalues, threefold.** `μ` is an eigenvalue of `c₁⋆ = 2h` iff `μ²(μ² − 108) = 0`.

v3-note: Given the quantum-ring presentation quoted from [SS] (a definition here).

v3: l. 3460–3463 -/
theorem hasEigenvalue_threefold_iff (μ : K) :
    (Algebra.lmul K (AdjoinRoot (f3 : K[X]))
      (algebraMap K _ 2 * AdjoinRoot.root f3)).HasEigenvalue μ
      ↔ μ ^ 2 * (μ ^ 2 - 108) = 0 := by
  set b := (AdjoinRoot.powerBasis' (f3_monic (K := K))).basis
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← LinearMap.charpoly_toMatrix _ b,
    ← Algebra.leftMulMatrix_apply, charpoly_threefold]
  simp [IsRoot]

/-- **Jordan block at `0`, fourfold.** With `v = h³ − 27`: `c₁⋆ v ≠ 0` and `(c₁⋆)² v = 0`. Together
with the multiplicity `2` of `0` in `charpoly_fourfold`, the generalised `0`-eigenspace is one
Jordan block of size `2`.

v3: l. 2351–2354 -/
theorem fourfold_jordan_zero :
    let L := Algebra.lmul K (AdjoinRoot (f4 : K[X])) (algebraMap K _ 3 * AdjoinRoot.root f4)
    let v : AdjoinRoot (f4 : K[X]) := AdjoinRoot.root f4 ^ 3 - 27
    L v ≠ 0 ∧ L (L v) = 0 := by
  intro L v
  have hr := root_rel (K := K) (f := f4) rfl
  simp only [map_ofNat] at hr
  refine ⟨?_, ?_⟩
  · simp only [L, v, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', map_ofNat]
    intro h
    have hmk : AdjoinRoot.mk (f4 : K[X]) (C 3 * X ^ 4 - C 81 * X) = 0 := by
      rw [← h]; simp [AdjoinRoot.mk_X, map_ofNat]; ring
    rw [AdjoinRoot.mk_eq_zero] at hmk
    have hq : (C 3 * X ^ 4 - C 81 * X : K[X]) ≠ 0 := by
      intro h0
      have := congrArg (fun p : K[X] ↦ p.coeff 4) h0
      simp at this
    have hdeg := natDegree_le_of_dvd hmk hq
    have h5 : (f4 : K[X]).natDegree = 5 := by unfold f4; compute_degree!
    have h4 : (C 3 * X ^ 4 - C 81 * X : K[X]).natDegree ≤ 4 := by compute_degree
    omega
  · simp only [L, v, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', map_ofNat]
    linear_combination 9 * hr

end Rings

/-- Over `ℂ` the nonzero eigenvalues of the fourfold are exactly the `u_j = 9ζ₃^j`.

v3: l. 2345–2346 -/
theorem cube_eq_729_iff (μ : ℂ) : μ ^ 3 = 729 ↔ ∃ j : Fin 3, μ = u j := by
  constructor
  · intro h
    have h1 : (μ / 9) ^ 3 = 1 := by rw [div_pow, h]; norm_num
    obtain ⟨i, hi, hμ⟩ := zeta3_isPrimitiveRoot.eq_pow_of_pow_eq_one h1
    refine ⟨⟨i, hi⟩, ?_⟩
    simp only [u]
    rw [hμ]; field_simp
  · rintro ⟨j, rfl⟩
    simp only [u, mul_pow, ← pow_mul]
    rw [mul_comm (j : ℕ) 3, pow_mul, zeta3_isPrimitiveRoot.pow_eq_one, one_pow]
    norm_num

/-- **`T = 6√3`.** The positive root of `T² = 108`.

v3: l. 3461–3462 -/
theorem T_eq {T : ℝ} (hT : 0 < T) (h : T ^ 2 = 108) : T = 6 * √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < 6 * √3 := by positivity
  nlinarith [sq_nonneg (T - 6 * √3), sq_nonneg (T + 6 * √3)]


end K3Atoms.Centroid
