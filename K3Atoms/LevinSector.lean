module

public import Mathlib

/-!
# Phragmén–Lindelöf in a sector with a `ρ`-trigonometric majorant

A general complex-analysis input for the growth indicator (Levin, Ch. I §16): an entire function
of order `< π / (θ₂ − θ₁)` that is bounded by `C exp (r^ρ H(θ))` on the two edges of the sector
`θ₁ ≤ arg z ≤ θ₂`, where
`H(θ) = Re (Λ e^{iρθ})` is a `ρ`-trigonometric function and `ρ (θ₂ − θ₁) < π`, is bounded by
`C exp (r^ρ H(θ))` inside the sector.

## Main definitions

* `trigFun ρ Λ θ = Re (Λ e^{iρθ})`, the `ρ`-trigonometric functions `A cos ρθ + B sin ρθ`.

## Main results

* `norm_le_mul_exp_trigFun_of_sector`: the Phragmén–Lindelöf bound above.
* `trigFun_interp`: the `ρ`-trigonometric function through two prescribed values,
  `(b₁ sin ρ(θ₂ − θ) + b₂ sin ρ(θ − θ₁)) / sin ρ(θ₂ − θ₁)`, is a `trigFun`.

## Implementation notes

Everything is proved outright. No branch of `z^ρ` is needed: in the logarithmic coordinate
`z = e^w` the sector becomes the strip `θ₁ ≤ Im w ≤ θ₂`, `z^ρ` becomes `e^{ρw}`, and the bound is
Mathlib's `PhragmenLindelof.horizontal_strip` applied to `f(e^w) exp (−Λ e^{ρw})`. A Tau Ceti
candidate.

## References

* B. Ja. Levin, *Distribution of zeros of entire functions*, Ch. I §§14–16.
-/

@[expose] public section

namespace K3Atoms.LevinSector

open Complex Filter Topology Set Asymptotics

/-- The `ρ`-trigonometric function `θ ↦ Re (Λ e^{iρθ})`; these are the functions
`A cos ρθ + B sin ρθ`. -/
noncomputable def trigFun (ρ : ℝ) (Λ : ℂ) (θ : ℝ) : ℝ := (Λ * exp ((ρ * θ : ℝ) * I)).re

/-- `|Re (Λ e^{iρθ})| ≤ ‖Λ‖`. -/
theorem abs_trigFun_le (ρ : ℝ) (Λ : ℂ) (θ : ℝ) : |trigFun ρ Λ θ| ≤ ‖Λ‖ := by
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- In the logarithmic coordinate, `Re (Λ e^{ρw}) = e^{ρ Re w} H(Im w)`. -/
theorem re_mul_exp_mul (ρ : ℝ) (Λ w : ℂ) :
    (Λ * exp (ρ * w)).re = Real.exp (ρ * w.re) * trigFun ρ Λ w.im := by
  have hw : (ρ : ℂ) * w = ((ρ * w.re : ℝ) : ℂ) + ((ρ * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hw, exp_add, ← ofReal_exp, mul_left_comm, re_ofReal_mul, trigFun]

/-- The point `e^{log r + iθ} = r e^{iθ}`. -/
theorem exp_log_add_mul_I {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    exp ((Real.log r : ℂ) + θ * I) = r * exp (θ * I) := by
  rw [exp_add, ← ofReal_exp, Real.exp_log hr]

/-- **Phragmén–Lindelöf in a sector with a `ρ`-trigonometric majorant** (Levin, Ch. I §14): let
`f` be entire with `‖f z‖ ≤ exp (K (1 + ‖z‖^σ))`, `θ₁ < θ₂`, `σ (θ₂ − θ₁) < π`,
`ρ (θ₂ − θ₁) < π`, and `H = trigFun ρ Λ`. If `‖f(r e^{iθᵢ})‖ ≤ C exp (r^ρ H(θᵢ))` for `r > 0` on
both edges, then `‖f(r e^{iθ})‖ ≤ C exp (r^ρ H(θ))` for `r > 0` and `θ₁ ≤ θ ≤ θ₂`. -/
theorem norm_le_mul_exp_trigFun_of_sector {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {θ₁ θ₂ σ ρ K C : ℝ} (hθ : θ₁ < θ₂) (hσ : 0 ≤ σ) (hσπ : σ * (θ₂ - θ₁) < Real.pi)
    (hρ : 0 ≤ ρ) (hρπ : ρ * (θ₂ - θ₁) < Real.pi)
    (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ σ))) (Λ : ℂ)
    (h₁ : ∀ r : ℝ, 0 < r → ‖f (r * exp (θ₁ * I))‖ ≤ C * Real.exp (r ^ ρ * trigFun ρ Λ θ₁))
    (h₂ : ∀ r : ℝ, 0 < r → ‖f (r * exp (θ₂ * I))‖ ≤ C * Real.exp (r ^ ρ * trigFun ρ Λ θ₂))
    {r θ : ℝ} (hr : 0 < r) (hθ' : θ ∈ Icc θ₁ θ₂) :
    ‖f (r * exp (θ * I))‖ ≤ C * Real.exp (r ^ ρ * trigFun ρ Λ θ) := by
  set F : ℂ → ℂ := fun w ↦ f (exp w) * exp (-(Λ * exp (ρ * w))) with hF_def
  have hFd : Differentiable ℂ F := by
    simp only [hF_def]
    exact (hf.comp differentiable_exp).mul (by fun_prop)
  -- the norm of `F` in terms of `f`
  have hFn : ∀ w : ℂ, ‖F w‖ =
      ‖f (exp w)‖ * Real.exp (-(Real.exp (ρ * w.re) * trigFun ρ Λ w.im)) := by
    intro w
    rw [hF_def, norm_mul, norm_exp, neg_re, re_mul_exp_mul]
  have hpow : ∀ x : ℝ, Real.exp (ρ * x) = Real.exp x ^ ρ := fun x ↦ by
    rw [mul_comm, Real.exp_mul]
  -- the edges
  have hedge : ∀ θᵢ : ℝ, (∀ r : ℝ, 0 < r →
      ‖f (r * exp (θᵢ * I))‖ ≤ C * Real.exp (r ^ ρ * trigFun ρ Λ θᵢ)) →
      ∀ w : ℂ, w.im = θᵢ → ‖F w‖ ≤ C := by
    intro θᵢ hi w hw
    have hexp : exp w = (Real.exp w.re : ℝ) * exp (θᵢ * I) := by
      conv_lhs => rw [← re_add_im w]
      rw [hw, exp_add, ofReal_exp]
    rw [hFn, hexp, hw, hpow]
    have := hi _ (Real.exp_pos w.re)
    calc _ ≤ C * Real.exp (Real.exp w.re ^ ρ * trigFun ρ Λ θᵢ) *
          Real.exp (-(Real.exp w.re ^ ρ * trigFun ρ Λ θᵢ)) := by gcongr
      _ = C := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  -- the growth in the strip
  set c := max σ ρ
  have hc : c < Real.pi / (θ₂ - θ₁) := by
    rw [lt_div_iff₀ (sub_pos.2 hθ), max_mul_of_nonneg _ _ (sub_pos.2 hθ).le]
    exact max_lt hσπ hρπ
  have hgrowth : ∀ w : ℂ, ‖F w‖ ≤ Real.exp ((2 * |K| + ‖Λ‖) * Real.exp (c * |w.re|)) := by
    intro w
    have hE : 1 ≤ Real.exp (c * |w.re|) :=
      Real.one_le_exp (mul_nonneg (hσ.trans (le_max_left _ _)) (abs_nonneg _))
    have hσx : Real.exp (σ * w.re) ≤ Real.exp (c * |w.re|) :=
      Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (le_abs_self _) hσ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    have hρx : Real.exp (ρ * w.re) ≤ Real.exp (c * |w.re|) :=
      Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (le_abs_self _) hρ).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
    have h1 : ‖f (exp w)‖ ≤ Real.exp (|K| * (2 * Real.exp (c * |w.re|))) := by
      refine (hK _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_exp, ← Real.exp_mul, mul_comm w.re σ]
      calc K * (1 + Real.exp (σ * w.re)) ≤ |K| * (1 + Real.exp (σ * w.re)) :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
        _ ≤ |K| * (2 * Real.exp (c * |w.re|)) := by gcongr; linarith
    have h2 : -(Real.exp (ρ * w.re) * trigFun ρ Λ w.im) ≤ ‖Λ‖ * Real.exp (c * |w.re|) := by
      have := abs_trigFun_le ρ Λ w.im
      have hpos := Real.exp_pos (ρ * w.re)
      calc -(Real.exp (ρ * w.re) * trigFun ρ Λ w.im)
          ≤ Real.exp (ρ * w.re) * ‖Λ‖ := by
            rw [← mul_neg]; gcongr; linarith [neg_abs_le (trigFun ρ Λ w.im)]
        _ ≤ ‖Λ‖ * Real.exp (c * |w.re|) := by rw [mul_comm]; gcongr
    rw [hFn]
    calc _ ≤ Real.exp (|K| * (2 * Real.exp (c * |w.re|))) *
          Real.exp (‖Λ‖ * Real.exp (c * |w.re|)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hB : ∃ c < Real.pi / (θ₂ - θ₁), ∃ B, F =O[comap (_root_.abs ∘ re) atTop ⊓
      𝓟 (im ⁻¹' Ioo θ₁ θ₂)] fun w ↦ Real.exp (B * Real.exp (c * |w.re|)) := by
    refine ⟨c, hc, 2 * |K| + ‖Λ‖, IsBigO.of_bound 1 (Eventually.of_forall fun w ↦ ?_)⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    exact hgrowth w
  set w : ℂ := (Real.log r : ℂ) + θ * I
  have hwim : w.im = θ := by simp [w]
  have hwre : w.re = Real.log r := by simp [w]
  have hFw := PhragmenLindelof.horizontal_strip hFd.diffContOnCl hB (hedge θ₁ h₁)
    (hedge θ₂ h₂) (z := w) (hwim ▸ hθ'.1) (hwim ▸ hθ'.2)
  rw [hFn, hwre, hwim, hpow, Real.exp_log hr, exp_log_add_mul_I hr] at hFw
  calc ‖f (r * exp (θ * I))‖ = ‖f (r * exp (θ * I))‖ *
        Real.exp (-(r ^ ρ * trigFun ρ Λ θ)) * Real.exp (r ^ ρ * trigFun ρ Λ θ) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ C * Real.exp (r ^ ρ * trigFun ρ Λ θ) := by gcongr

/-- **The `ρ`-trigonometric interpolant**: for `s = sin ρ(θ₂ − θ₁) ≠ 0`, the function
`(b₁ sin ρ(θ₂ − θ) + b₂ sin ρ(θ − θ₁)) / s` (equal to `bᵢ` at `θᵢ`) is `trigFun ρ Λ` for
`Λ = i (b₁ e^{−iρθ₂} − b₂ e^{−iρθ₁}) / s`. -/
theorem trigFun_interp (ρ θ₁ θ₂ b₁ b₂ θ : ℝ) :
    trigFun ρ ((b₁ * I * exp ((-(ρ * θ₂) : ℝ) * I) - b₂ * I * exp ((-(ρ * θ₁) : ℝ) * I)) /
        (Real.sin (ρ * (θ₂ - θ₁)) : ℂ)) θ =
      (b₁ * Real.sin (ρ * (θ₂ - θ)) + b₂ * Real.sin (ρ * (θ - θ₁))) /
        Real.sin (ρ * (θ₂ - θ₁)) := by
  simp only [trigFun, exp_mul_I, ← ofReal_cos, ← ofReal_sin, div_mul_eq_mul_div, div_ofReal_re,
    sub_mul, sub_re, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
    Real.cos_neg, Real.sin_neg]
  rw [show ρ * (θ₂ - θ) = ρ * θ₂ - ρ * θ by ring, show ρ * (θ - θ₁) = ρ * θ - ρ * θ₁ by ring,
    Real.sin_sub, Real.sin_sub]
  ring

end K3Atoms.LevinSector
