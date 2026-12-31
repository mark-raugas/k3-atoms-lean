module

public import Mathlib

/-!
# A simple eigenvalue of the quantum connection: the exact parts

Supports Lemma `lem:simple-asym` of arXiv:2608.12191v4 (v3: eq:simple-asym, l. 2603), and its
general form, under the same label, in the follow-on paper (in preparation). The lemma gives the
asymptotics of the flat section of a simple eigenvalue `u` of `K = c₁ ⋆_τ` for the quantum
connection `z ∂_z - z⁻¹ K + μ`, at any admissible ray, beside eigenvalues with non-semisimple
blocks. Its analytic part is the block decomposition of Wasow and Sibuya; the algebraic part,
formalised here, is what replaces the Fano condition and Property `𝒪` in
Galkin–Golyshev–Iritani, Lemma 3.2.2, and the elementary sign change behind the treatment of
the rays where two real parts `Re(u e^{-iθ})` coincide.

The pairing is an arbitrary symmetric bilinear form `B` (the Poincaré pairing on even classes),
`K` is self-adjoint and `μ` skew-adjoint for it.

## Main results

* `pair_eigen_range`: `B ψ₀ ((K - u) w) = 0` for a `u`-eigenvector `ψ₀`;
* `self_pair_ne_zero`: if `u` is simple (`V = ℂψ₀ ⊕ (K - u)V`) and `B` is nondegenerate,
  then `B ψ₀ ψ₀ ≠ 0`;
* `exponent_eq_zero`: the exponent `c` of the formal solution `e^{-u/z} z^c (ψ₀ + ψ₁ z + ⋯)`,
  defined by `(K - u) ψ₁ = (c + μ) ψ₀`, vanishes;
* `integral_idempotent`: for a Frobenius form `B x y = ℓ (x * y)`, `ℓ e = B e e` for an
  idempotent `e`, so the integral of the idempotent of a simple eigenvalue is nonzero
  (`integral_idempotent_ne_zero`);
* `re_tie_sign_change`: if `w ≠ 0` and `Re(w e^{-iθ}) = 0`, then `Re(w e^{-iφ})` takes both
  signs for `φ` arbitrarily close to `θ`.
-/

@[expose] public section

namespace K3Atoms.SimpleEigenvalue

open Complex

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A `u`-eigenvector of a self-adjoint `K` pairs to zero with the range of `K - u`. -/
theorem pair_eigen_range (B : LinearMap.BilinForm ℂ V) (K : V →ₗ[ℂ] V)
    (hK : ∀ x y, B (K x) y = B x (K y)) {u : ℂ} {ψ₀ : V} (h₀ : K ψ₀ = u • ψ₀) (w : V) :
    B ψ₀ (K w - u • w) = 0 := by
  rw [map_sub, map_smul, ← hK, h₀]
  simp

/-- The eigenline of a simple eigenvalue is not isotropic: if `V = ℂψ₀ + (K - u)V` and `B` is
nondegenerate, then `B ψ₀ ψ₀ ≠ 0`. -/
theorem self_pair_ne_zero (B : LinearMap.BilinForm ℂ V) (K : V →ₗ[ℂ] V)
    (hK : ∀ x y, B (K x) y = B x (K y)) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0)
    {u : ℂ} {ψ₀ : V} (hψ : ψ₀ ≠ 0) (h₀ : K ψ₀ = u • ψ₀)
    (hspan : ∀ v, ∃ a : ℂ, ∃ w : V, v = a • ψ₀ + (K w - u • w)) : B ψ₀ ψ₀ ≠ 0 := by
  intro h
  apply hψ
  apply hnd
  intro y
  obtain ⟨a, w, rfl⟩ := hspan y
  rw [map_add, map_smul, h, pair_eigen_range B K hK h₀ w]
  simp

/-- The exponent of the formal solution of a simple eigenvalue vanishes
(Galkin–Golyshev–Iritani, Lemma 3.2.2 and the end of the proof of Prop. 3.2.1, without the
Fano condition, Property `𝒪` or `τ = 0`). The order-`z` term of
`z² s' = (K - zμ) s` for `s = e^{-u/z} z^c (ψ₀ + ψ₁ z + ⋯)` is `(K - u) ψ₁ = (c + μ) ψ₀`. -/
theorem exponent_eq_zero (B : LinearMap.BilinForm ℂ V) (hB : ∀ x y, B x y = B y x)
    (K μ : V →ₗ[ℂ] V) (hK : ∀ x y, B (K x) y = B x (K y))
    (hμ : ∀ x y, B (μ x) y = -B x (μ y)) {u c : ℂ} {ψ₀ ψ₁ : V} (h₀ : K ψ₀ = u • ψ₀)
    (h₁ : K ψ₁ - u • ψ₁ = c • ψ₀ + μ ψ₀) (hn : B ψ₀ ψ₀ ≠ 0) : c = 0 := by
  have e1 : B ψ₀ (c • ψ₀ + μ ψ₀) = 0 := by
    rw [← h₁]; exact pair_eigen_range B K hK h₀ ψ₁
  have e2 : B ψ₀ (μ ψ₀) = 0 := by
    have h := hμ ψ₀ ψ₀
    rw [hB (μ ψ₀) ψ₀] at h
    have : (2 : ℂ) * B ψ₀ (μ ψ₀) = 0 := by linear_combination h
    simpa using this
  rw [map_add, map_smul, e2] at e1
  simp only [smul_eq_mul, add_zero, mul_eq_zero] at e1
  exact e1.resolve_right hn

/-- For a Frobenius form `B x y = ℓ (x * y)`, the integral of an idempotent is its square norm. -/
theorem integral_idempotent {A : Type*} [CommRing A] [Algebra ℂ A] (ℓ : A →ₗ[ℂ] ℂ) {e : A}
    (he : e * e = e) : ℓ e = ℓ (e * e) := by
  rw [he]

/-- The integral of the idempotent `e` of a non-isotropic line is nonzero. -/
theorem integral_idempotent_ne_zero {A : Type*} [CommRing A] [Algebra ℂ A] (ℓ : A →ₗ[ℂ] ℂ)
    {e : A} (he : e * e = e) (hn : ℓ (e * e) ≠ 0) : ℓ e ≠ 0 := by
  rwa [integral_idempotent ℓ he]

/-- `Re (v e^{-it}) = Re v cos t + Im v sin t`. -/
theorem re_mul_exp_neg (v : ℂ) (t : ℝ) :
    (v * exp (-(t : ℂ) * I)).re = v.re * Real.cos t + v.im * Real.sin t := by
  have : -(t : ℂ) * I = ((-t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, exp_mul_I]
  simp only [mul_re, add_re, add_im, ← ofReal_cos, ← ofReal_sin, ofReal_re, ofReal_im,
    mul_im, I_re, I_im, Real.cos_neg, Real.sin_neg]
  ring

/-- At a ray where two real parts tie, `Re((λ - u) e^{-iθ}) = 0` with `λ ≠ u`, the real part
takes both signs on every neighbourhood of `θ`. -/
theorem re_tie_sign_change {w : ℂ} (hw : w ≠ 0) {θ : ℝ}
    (h : (w * exp (-(θ : ℂ) * I)).re = 0) {ε : ℝ} (hε : 0 < ε) :
    (∃ φ, |φ - θ| < ε ∧ (w * exp (-(φ : ℂ) * I)).re < 0) ∧
      (∃ φ, |φ - θ| < ε ∧ 0 < (w * exp (-(φ : ℂ) * I)).re) := by
  set v := w * exp (-(θ : ℂ) * I) with hv
  have hv0 : v ≠ 0 := mul_ne_zero hw (exp_ne_zero _)
  have him : v.im ≠ 0 := by
    intro hi; exact hv0 (Complex.ext (by simpa using h) (by simpa using hi))
  set t := min ε 1 / 2 with ht
  have ht0 : 0 < t := by positivity
  have htε : t < ε := by
    have : min ε 1 ≤ ε := min_le_left _ _
    linarith
  have hsin : 0 < Real.sin t := by
    apply Real.sin_pos_of_pos_of_lt_pi ht0
    have : min ε 1 ≤ 1 := min_le_right _ _
    linarith [Real.pi_gt_three]
  have key : ∀ s : ℝ, (w * exp (-((θ + s : ℝ) : ℂ) * I)).re = v.im * Real.sin s := by
    intro s
    have : w * exp (-((θ + s : ℝ) : ℂ) * I) = v * exp (-(s : ℂ) * I) := by
      rw [hv, mul_assoc, ← exp_add]; congr 2; push_cast; ring
    rw [this, re_mul_exp_neg, h, zero_mul, zero_add]
  have hpos : 0 < v.im * Real.sin t ∨ v.im * Real.sin t < 0 := by
    rcases lt_or_gt_of_ne him with hi | hi
    · right; exact mul_neg_of_neg_of_pos hi hsin
    · left; exact mul_pos hi hsin
  have hneg : ∀ s : ℝ, v.im * Real.sin (-s) = -(v.im * Real.sin s) := by
    intro s; rw [Real.sin_neg]; ring
  have habs : |(θ + t) - θ| < ε ∧ |(θ + -t) - θ| < ε := by
    constructor
    · rw [add_sub_cancel_left, abs_of_pos ht0]; exact htε
    · rw [add_sub_cancel_left, abs_neg, abs_of_pos ht0]; exact htε
  rcases hpos with hp | hn
  · refine ⟨⟨θ + -t, habs.2, ?_⟩, ⟨θ + t, habs.1, ?_⟩⟩
    · rw [key, hneg]; linarith
    · rw [key]; exact hp
  · refine ⟨⟨θ + t, habs.1, ?_⟩, ⟨θ + -t, habs.2, ?_⟩⟩
    · rw [key]; exact hn
    · rw [key, hneg]; linarith

end K3Atoms.SimpleEigenvalue
