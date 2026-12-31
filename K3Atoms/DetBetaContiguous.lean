/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K3Atoms.DetStokesOffSlice
public import K3Atoms.Mathlib.BetaMellin

/-!
# Loop periods of monomial differentials on `η² = t(1 − t²)` as Beta values

Supports arXiv:2608.12191v4: the contiguity step of the proof of Lemma `lem:lt-beta`(b), and
the closed form of the coefficients `zₙ` in the proof of Lemma `lem:det-disc`.

For `λ, μ ∈ ½ + ℤ` let `I(λ, μ) = ∮_γ t^λ(1 − t²)^μ dt` be the period of the monomial
differential on the curve `η² = t(1 − t²)`, over the cycle around the segment `[0, 1]`. The proof
of `lem:lt-beta`(b) uses three facts about `I`:

* (R1) `I(λ, μ) = I(λ, μ + 1) + I(λ + 2, μ)`, from `(1 − t²)^μ = (1 − t²)^{μ+1} + t²(1 − t²)^μ`;
* (R2) `(λ + 1) I(λ, μ + 1) = 2(μ + 1) I(λ + 2, μ)`, as the exact differential
  `d(t^{λ+1}(1 − t²)^{μ+1})` has period `0`;
* (S) for `λ, μ > −1` the cycle shrinks onto the segment: `I(λ, μ) = 2∫₀¹ t^λ(1 − t²)^μ dt`.

These are the contour inputs and are taken as hypotheses. From them alone, `I` is the Beta
quotient `B((λ + 1)/2, μ + 1)` on all of `(½ + ℤ)²`; this is proved here. We index
`λ = i + ½`, `μ = j + ½` with `i, j : ℤ`.

## Main results

* `betaLM_contig_one`, `betaLM_contig_two`: `B((λ + 1)/2, μ + 1)` satisfies (R1) and (R2);
* `loopInt_eq_betaLM`: for `λ, μ > −1` (`i, j ≥ −1`),
  `2∫₀¹ t^λ(1 − t²)^μ dt = B((λ + 1)/2, μ + 1)` (Mathlib's Beta integral);
* `contig_unique`: a function on `(½ + ℤ)²` satisfying (R1), (R2) that vanishes on
  `λ, μ ≥ −½` vanishes everywhere;
* `loop_eq_beta`: **every function satisfying (R1), (R2) and (S) equals
  `B((λ + 1)/2, μ + 1)` on `(½ + ℤ)²`.**

## What is not formalized

That the actual loop periods satisfy (R1), (R2) and (S): the curve, its cycle, the branch, and
the contour deformation of Step 5 of the proof of `thm:det-lg`.
-/

@[expose] public section

open Complex
open scoped Real

namespace K3Atoms.DetBetaContiguous

open DetTSystem.StokesB

/-- `B((λ + 1)/2, μ + 1)` at `λ = i + ½`, `μ = j + ½`.

v3: beyond (cf. thm:det-lg, l. 6978) -/
noncomputable def betaLM (i j : ℤ) : ℝ := Bq (((i : ℝ) + 3 / 2) / 2) ((j : ℝ) + 3 / 2)

/-- `2∫₀¹ t^λ(1 − t²)^μ dt` at `λ = i + ½`, `μ = j + ½`.

v3: beyond (cf. thm:det-lg, l. 6978) -/
noncomputable def loopInt (i j : ℤ) : ℂ :=
  2 * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ ((i : ℂ) + 1 / 2) * (1 - (t : ℂ) ^ 2) ^ ((j : ℂ) + 1 / 2)

/-- An integer plus `3/2` is not `0`. -/
theorem int_add_three_halves_ne (j : ℤ) : (j : ℝ) + 3 / 2 ≠ 0 := by
  intro h
  have : ((2 * j + 3 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have := Int.cast_eq_zero.mp this
  omega

/-- `(i + 3/2)/2 + j + 3/2 ≠ 0`. -/
theorem sum_ne (i j : ℤ) : ((i : ℝ) + 3 / 2) / 2 + ((j : ℝ) + 3 / 2) ≠ 0 := by
  intro h
  have : ((2 * i + 4 * j + 9 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have := Int.cast_eq_zero.mp this
  omega

/-- `B(x, y + 1) = y/(x + y) · B(x, y)` for `y ≠ 0`, `x + y ≠ 0`. -/
theorem Bq_succ_right {x y : ℝ} (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    Bq x (y + 1) = y / (x + y) * Bq x y := by
  unfold Bq
  rw [Real.Gamma_add_one hy, show x + (y + 1) = (x + y) + 1 by ring, Real.Gamma_add_one hxy]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- `B(x + 1, y) = x/(x + y) · B(x, y)` for `x ≠ 0`, `x + y ≠ 0`. -/
theorem Bq_succ_left {x y : ℝ} (hx : x ≠ 0) (hxy : x + y ≠ 0) :
    Bq (x + 1) y = x / (x + y) * Bq x y := by
  unfold Bq
  rw [Real.Gamma_add_one hx, show x + 1 + y = (x + y) + 1 by ring, Real.Gamma_add_one hxy]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem half_ne (i : ℤ) : ((i : ℝ) + 3 / 2) / 2 ≠ 0 := by
  have := int_add_three_halves_ne i
  intro h; apply this; linarith

theorem betaLM_shift_i (i j : ℤ) :
    betaLM (i + 2) j = Bq ((((i : ℝ) + 3 / 2) / 2) + 1) ((j : ℝ) + 3 / 2) := by
  unfold betaLM; congr 1; push_cast; ring

theorem betaLM_shift_j (i j : ℤ) :
    betaLM i (j + 1) = Bq (((i : ℝ) + 3 / 2) / 2) (((j : ℝ) + 3 / 2) + 1) := by
  unfold betaLM; congr 1; push_cast; ring

/-- **(R1) for the Beta values**: `B(λ, μ) = B(λ, μ + 1) + B(λ + 2, μ)` in the variables of
`I`.

v3: beyond (cf. thm:det-lg, l. 6978) -/
theorem betaLM_contig_one (i j : ℤ) : betaLM i j = betaLM i (j + 1) + betaLM (i + 2) j := by
  rw [betaLM_shift_i, betaLM_shift_j, Bq_succ_right (int_add_three_halves_ne j) (sum_ne i j),
    Bq_succ_left (half_ne i) (sum_ne i j)]
  have h := sum_ne i j
  have e : ((j : ℝ) + 3 / 2) / (((i : ℝ) + 3 / 2) / 2 + ((j : ℝ) + 3 / 2))
      + (((i : ℝ) + 3 / 2) / 2) / (((i : ℝ) + 3 / 2) / 2 + ((j : ℝ) + 3 / 2)) = 1 := by
    rw [← add_div, add_comm ((j : ℝ) + 3 / 2), div_self h]
  rw [← add_mul, e, one_mul]
  rfl

/-- **(R2) for the Beta values**: `(λ + 1) B(λ, μ + 1) = 2(μ + 1) B(λ + 2, μ)`.

v3: beyond (cf. thm:det-lg, l. 6978) -/
theorem betaLM_contig_two (i j : ℤ) :
    ((i : ℝ) + 3 / 2) * betaLM i (j + 1) = 2 * ((j : ℝ) + 3 / 2) * betaLM (i + 2) j := by
  rw [betaLM_shift_i, betaLM_shift_j, Bq_succ_right (int_add_three_halves_ne j) (sum_ne i j),
    Bq_succ_left (half_ne i) (sum_ne i j)]
  ring

/-- **The convergent range (S)**: for `λ, μ > −1`, `2∫₀¹ t^λ(1 − t²)^μ dt = B((λ + 1)/2, μ + 1)`.

v3: beyond (cf. thm:det-lg, l. 6978) -/
theorem loopInt_eq_betaLM {i j : ℤ} (hi : -1 ≤ i) (hj : -1 ≤ j) :
    loopInt i j = (betaLM i j : ℂ) := by
  have hi' : (-1 : ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (-1 : ℝ) ≤ j := by exact_mod_cast hj
  have ha : 0 < (((i : ℝ) + 3 / 2 : ℝ) : ℂ).re := by rw [ofReal_re]; linarith
  have hb : 0 < (((j : ℝ) + 3 / 2 : ℝ) : ℂ).re := by rw [ofReal_re]; linarith
  obtain ⟨-, h⟩ := BetaMellin.integral_cpow_mul_one_sub_rpow (p := 2) two_pos ha hb
  have e : ∀ t : ℝ, (t : ℂ) ^ ((((i : ℝ) + 3 / 2 : ℝ) : ℂ) - 1)
      * (1 - ((t ^ (2 : ℝ) : ℝ) : ℂ)) ^ ((((j : ℝ) + 3 / 2 : ℝ) : ℂ) - 1)
      = (t : ℂ) ^ ((i : ℂ) + 1 / 2) * (1 - (t : ℂ) ^ 2) ^ ((j : ℂ) + 1 / 2) := by
    intro t
    rw [Real.rpow_two]
    push_cast
    ring_nf
  simp_rw [e] at h
  unfold loopInt
  rw [h]
  -- the Beta integral as a Gamma quotient
  set s : ℂ := (((i : ℝ) + 3 / 2 : ℝ) : ℂ) / ((2 : ℝ) : ℂ)
  set u : ℂ := (((j : ℝ) + 3 / 2 : ℝ) : ℂ)
  have hs : 0 < s.re := by
    simp only [s, ← ofReal_div, ofReal_re]; linarith
  have hu : 0 < u.re := hb
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hs hu
  have hne : Complex.Gamma (s + u) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [add_re]; linarith)
  have hB : betaIntegral s u = Complex.Gamma s * Complex.Gamma u / Complex.Gamma (s + u) := by
    rw [hG]; field_simp
  rw [hB]
  have es : s = (((((i : ℝ) + 3 / 2) / 2 : ℝ)) : ℂ) := by simp only [s]; push_cast; ring
  have esu : s + u = (((((i : ℝ) + 3 / 2) / 2 + ((j : ℝ) + 3 / 2) : ℝ)) : ℂ) := by
    simp only [s, u]; push_cast; ring
  rw [esu, es, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  unfold betaLM Bq
  push_cast
  ring

/-- **Uniqueness for the contiguous relations**: a function on `(½ + ℤ)²` satisfying (R1) and
(R2) that vanishes on `λ, μ ≥ −½` vanishes everywhere. Every point is reached from that
quadrant by the steps `λ ↦ λ − 2`, `μ ↦ μ − 1`.

v3: beyond (cf. thm:det-lg, l. 6978) -/
theorem contig_unique (G : ℤ → ℤ → ℂ)
    (h1 : ∀ i j : ℤ, G i j = G i (j + 1) + G (i + 2) j)
    (h2 : ∀ i j : ℤ, ((i : ℂ) + 3 / 2) * G i (j + 1) = 2 * ((j : ℂ) + 3 / 2) * G (i + 2) j)
    (h0 : ∀ i j : ℤ, -1 ≤ i → -1 ≤ j → G i j = 0) : ∀ i j, G i j = 0 := by
  have nei : ∀ i : ℤ, ((i : ℂ) + 3 / 2) ≠ 0 := fun i h ↦ int_add_three_halves_ne i (by
    have := congrArg Complex.re h; simpa using this)
  -- the two propagation steps
  have pj : ∀ i j, G i (j + 1) = 0 → G i j = 0 := by
    intro i j h
    have := h2 i j
    rw [h, mul_zero] at this
    have h' : G (i + 2) j = 0 := by
      rcases mul_eq_zero.mp this.symm with h3 | h3
      · exact absurd (by simpa using h3) (nei j)
      · exact h3
    rw [h1, h, h', add_zero]
  have pi : ∀ i j, G (i + 2) j = 0 → G i j = 0 := by
    intro i j h
    have := h2 i j
    rw [h, mul_zero] at this
    have h' : G i (j + 1) = 0 := (mul_eq_zero.mp this).resolve_left (nei i)
    rw [h1, h, h', add_zero]
  -- first along `λ` in the half-plane `μ ≥ −½`
  have stepI : ∀ j, -1 ≤ j → ∀ n : ℕ, ∀ i : ℤ, -1 - (n : ℤ) ≤ i → G i j = 0 := by
    intro j hj n
    induction n with
    | zero => intro i hi; exact h0 i j (by simpa using hi) hj
    | succ n ih =>
      intro i hi
      rcases le_or_gt (-1 - (n : ℤ)) i with h | h
      · exact ih i h
      · exact pi i j (ih (i + 2) (by push_cast at hi; omega))
  have halfplane : ∀ i j, -1 ≤ j → G i j = 0 := fun i j hj ↦
    stepI j hj (Int.toNat (-1 - i)) i (by omega)
  -- then along `μ`
  have stepJ : ∀ n : ℕ, ∀ i j : ℤ, -1 - (n : ℤ) ≤ j → G i j = 0 := by
    intro n
    induction n with
    | zero => intro i j hj; exact halfplane i j (by simpa using hj)
    | succ n ih =>
      intro i j hj
      rcases le_or_gt (-1 - (n : ℤ)) j with h | h
      · exact ih i j h
      · exact pj i j (ih i (j + 1) (by push_cast at hj; omega))
  intro i j
  exact stepJ (Int.toNat (-1 - j)) i j (by omega)

/-- **The loop periods as Beta values** (Lemma `lem:lt-beta`(b), contiguity step): a function
`I` on `(½ + ℤ)²` with (R1), (R2), and equal to `2∫₀¹ t^λ(1 − t²)^μ dt` for `λ, μ ≥ −½` (S),
is `B((λ + 1)/2, μ + 1)` everywhere.

v3: beyond (cf. thm:det-lg, l. 6978)

v3-note: (R1), (R2) and (S) for the loop periods (the contour part) are hypotheses. -/
theorem loop_eq_beta (I : ℤ → ℤ → ℂ)
    (hR1 : ∀ i j : ℤ, I i j = I i (j + 1) + I (i + 2) j)
    (hR2 : ∀ i j : ℤ, ((i : ℂ) + 3 / 2) * I i (j + 1) = 2 * ((j : ℂ) + 3 / 2) * I (i + 2) j)
    (hS : ∀ i j : ℤ, -1 ≤ i → -1 ≤ j → I i j = loopInt i j) :
    ∀ i j, I i j = (betaLM i j : ℂ) := by
  have key := contig_unique (fun i j ↦ I i j - (betaLM i j : ℂ))
    (fun i j ↦ by
      have := betaLM_contig_one i j
      rw [hR1 i j]
      have e : ((betaLM i j : ℝ) : ℂ) = (betaLM i (j + 1) : ℂ) + (betaLM (i + 2) j : ℂ) := by
        rw [this]; push_cast; ring
      rw [e]; ring)
    (fun i j ↦ by
      have h := betaLM_contig_two i j
      have h' : ((i : ℂ) + 3 / 2) * (betaLM i (j + 1) : ℂ)
          = 2 * ((j : ℂ) + 3 / 2) * (betaLM (i + 2) j : ℂ) := by
        have := congrArg (fun x : ℝ ↦ (x : ℂ)) h
        push_cast at this
        exact this
      rw [mul_sub, mul_sub, hR2 i j, h'])
    (fun i j hi hj ↦ by rw [hS i j hi hj, loopInt_eq_betaLM hi hj, sub_self])
  intro i j
  exact sub_eq_zero.mp (key i j)

end K3Atoms.DetBetaContiguous
