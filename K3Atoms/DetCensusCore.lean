module

public import Mathlib
public import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# The elementary core of the zero census near the wall

Supports, in arXiv:2608.12191 (v3), the Rouché step of the proof of
Proposition `prop:det-zeros-eff` (zeros of `D` with `|a| ≥ ρ₀`). There, near the wall, the
zeros of `D` are the zeros of `F = 1 + e^{−Z₊} + ϱ₁`, and in the variable
`z = Z₊ + (2n + 1)πi` one has `1 + e^{−Z₊} = 1 − e^{−z}`. The step proved here:

* `norm_exp_neg_sub_one_ge`: `|e^{−z} − 1| ≥ 2|z| + 1 − e^{|z|}` for all `z`;
* `census_rouche`: if `0 < η ≤ 2π`, `ϱ` is holomorphic on `|z| ≤ η` and
  `|ϱ| < |1 − e^{−z}|` on `|z| = η`, then `1 − e^{−z} + ϱ(z)` has exactly one zero in `|z| < η`,
  and it is simple (Rouché's theorem, `TauCeti.rouche_add_existsUnique_eq_zero_and_deriv_ne_zero_iff`);
* `census_rouche_of_bound`: the same under `|ϱ| ≤ ε < 2η + 1 − e^{η}` on `|z| = η`;
* `margin_two_mul`: for `0 < ε ≤ 3/10`, `ε < 2η + 1 − e^{η}` with `η = 2ε` (the paper's choice).

## Not formalized

The transfer from `z` back to `a` (the conformal map `a ↦ Z₊ = βe^{3πi/4}a^{5/4}` on the sector
and the radii `r_n`), the minimum-modulus bound `|1 − e^{−z}| ≥ min(1, 2η + 1 − e^{η})` on
`{|Im z| ≤ π, |z| ≥ η}` used to localise the zeros, the certified bound `ϱ̄` of Lemma
`lem:det-lg-eff`, and the disjointness of the discs `U_n` (which rests on the numerical values
of `η_n`, `r_n`).
-/

@[expose] public section

open Complex Metric Finset
open scoped Real Nat

namespace K3Atoms.DetCensusCore

/-- **`|e^{−z} − 1| ≥ 2|z| + 1 − e^{|z|}`** (proof of Prop. `prop:det-zeros-eff`, Rouché step).

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem norm_exp_neg_sub_one_ge (z : ℂ) :
    2 * ‖z‖ + 1 - Real.exp ‖z‖ ≤ ‖exp (-z) - 1‖ := by
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (-z) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, norm_neg] at h
  have h2 : ‖z‖ ≤ ‖exp (-z) - 1‖ + ‖exp (-z) - (1 + -z)‖ := by
    have : z = (exp (-z) - (1 + -z)) - (exp (-z) - 1) := by ring
    calc ‖z‖ = ‖(exp (-z) - (1 + -z)) - (exp (-z) - 1)‖ := by rw [← this]
      _ ≤ ‖exp (-z) - (1 + -z)‖ + ‖exp (-z) - 1‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  linarith

theorem one_sub_exp_neg_eq_zero_iff {η : ℝ} (hη2 : η ≤ 2 * π) {z : ℂ} (hz : z ∈ ball (0 : ℂ) η) :
    1 - exp (-z) = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h1 : exp (-z) = 1 := by linear_combination -h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    have hz' : ‖z‖ < 2 * π := lt_of_lt_of_le (by simpa using hz) hη2
    have hnorm : ‖z‖ = |(n : ℝ)| * (2 * π) := by
      have : z = -(n * (2 * π * I)) := by linear_combination -hn
      rw [this, norm_neg, norm_mul, Complex.norm_intCast]
      simp [abs_of_pos Real.pi_pos]
    have hn0 : n = 0 := by
      rw [hnorm] at hz'
      have hlt : |(n : ℝ)| < 1 := by
        have := Real.pi_pos
        nlinarith
      have : |n| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.mp this
    have : -z = 0 := by rw [hn, hn0]; simp
    simpa using this
  · rintro rfl; simp

theorem hasDerivAt_one_sub_exp_neg (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ 1 - exp (-w)) (exp (-z)) z := by
  have h := ((hasDerivAt_id z).neg.cexp).const_sub 1
  simpa using h

/-- **The Rouché step** of Prop. `prop:det-zeros-eff`: for `0 < η ≤ 2π`, `ϱ` holomorphic on the
closed disc `|z| ≤ η` with `|ϱ(z)| < |1 − e^{−z}|` on `|z| = η`, the function
`1 − e^{−z} + ϱ(z)` has exactly one zero in `|z| < η`, and it is simple.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem census_rouche {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 2 * π) {ϱ : ℂ → ℂ}
    (hϱ : AnalyticOnNhd ℂ ϱ (closedBall 0 η))
    (hs : ∀ z ∈ sphere (0 : ℂ) η, ‖ϱ z‖ < ‖1 - exp (-z)‖) :
    (∃! z, z ∈ ball (0 : ℂ) η ∧ 1 - exp (-z) + ϱ z = 0) ∧
      ∀ z ∈ ball (0 : ℂ) η, 1 - exp (-z) + ϱ z = 0 →
        deriv (fun w ↦ 1 - exp (-w) + ϱ w) z ≠ 0 := by
  have hdiff : Differentiable ℂ (fun w : ℂ ↦ 1 - exp (-w)) := by fun_prop
  have hf : AnalyticOnNhd ℂ (fun w : ℂ ↦ 1 - exp (-w)) (closedBall 0 η) :=
    fun z _ ↦ hdiff.analyticAt z
  refine (TauCeti.rouche_add_existsUnique_eq_zero_and_deriv_ne_zero_iff hf hϱ hs).1 ⟨?_, ?_⟩
  · refine ⟨0, ⟨mem_ball_self hη, by simp⟩, ?_⟩
    rintro y ⟨hy, hy0⟩
    exact (one_sub_exp_neg_eq_zero_iff hη2 hy).1 hy0
  · intro z _ _
    rw [(hasDerivAt_one_sub_exp_neg z).deriv]
    exact exp_ne_zero _

/-- The Rouché step under the explicit bound `|ϱ| ≤ ε < 2η + 1 − e^{η}` on `|z| = η`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem census_rouche_of_bound {η ε : ℝ} (hη : 0 < η) (hη2 : η ≤ 2 * π) {ϱ : ℂ → ℂ}
    (hϱ : AnalyticOnNhd ℂ ϱ (closedBall 0 η)) (hb : ∀ z ∈ sphere (0 : ℂ) η, ‖ϱ z‖ ≤ ε)
    (hε : ε < 2 * η + 1 - Real.exp η) :
    (∃! z, z ∈ ball (0 : ℂ) η ∧ 1 - exp (-z) + ϱ z = 0) ∧
      ∀ z ∈ ball (0 : ℂ) η, 1 - exp (-z) + ϱ z = 0 →
        deriv (fun w ↦ 1 - exp (-w) + ϱ w) z ≠ 0 := by
  refine census_rouche hη hη2 hϱ fun z hz ↦ ?_
  have hn : ‖z‖ = η := by simpa using hz
  have h := norm_exp_neg_sub_one_ge z
  rw [hn] at h
  rw [norm_sub_rev]
  linarith [hb z hz]

/-- **The margin**: for `0 < ε ≤ 3/10` and `η = 2ε`, `ε < 2η + 1 − e^{η}` (the paper: "for
`η = 2ε` with `0 < ε ≤ 0.3` this exceeds `ε`").

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem margin_two_mul {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 3 / 10) :
    ε < 2 * (2 * ε) + 1 - Real.exp (2 * ε) := by
  have hx : |2 * ε| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.succ_eq_add_one] at h
  rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)] at h
  have h' := (abs_le.1 h).2
  norm_num at h'
  nlinarith [h0, h1]

end K3Atoms.DetCensusCore
