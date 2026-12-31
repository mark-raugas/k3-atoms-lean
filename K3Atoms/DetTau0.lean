module

public import Mathlib
public import K3Atoms.DetCensusEta

/-!
# The Borel radius: explicit inequalities

Supports arXiv:2608.12191v4 and the companion paper on the cubic oscillator (in preparation): the
explicit form of the smallness condition `|ħ| < τ₀⁻¹` of Theorem `thm:det-stokes` (v4) and of the
companion paper's Stokes theorem near the slice: the elementary inequalities behind the
principal-log threshold on the slice and the bound `H_{1,1/5} < 1.99` of the companion paper's
worked example.

The worked example uses the remainder bound of a certified Liouville–Green window,
`ϱ̄_j(r) = I_j/(2r) + ½(e^{V_j/r} − 1 − V_j/r)` (`rhoJ`), with the certified constants
`V₁ = 2.051669`, `I₁ = 0.585353`, `V₂ = 5.790105`, `I₂ = 0.585342` and
`β = 1.07606675165…` (enclosed by certified quadrature, so `β ≥ 1.0760667` enters as a
hypothesis). The slice uses `ϱ̄ = DetCensusEta.rhoBar` and `β ≥ 0.9585`.

* `rhoJ_antitone`: `ϱ̄_j` is antitone on `r > 0`;
* `rhoJ_one_lt`: `ϱ̄₁(r) < 0.906` for `r ≥ 1.55` (lower sector);
* `right_sector`: a zero with `|v| = r`, `Re v ≥ 0.99999 r` and
  `β Re v ≤ log(1 + ϱ̄₂(r))` has `r < 1.99` (right sector);
* `left_sector`: `−Re v ≤ log(1 + ϱ̄₁(r))/β` and `r ≥ 1.1` give `−Re v < 1.04`;
* `cos_eps_ge`: `cos(0.001π) ≥ 0.99999`;
* `eX_bound_199`, `eX_bound_4`: `e^{−βv}(1 + ϱ̄₁(v)) < 0.181` at `v = 1.99`, `< 0.0156`
  at `v = 4`;
* `slice_principal_log`: `e^{−2.2β}(1 + ϱ̄(2.2^{4/5})) < 0.38` for `β ≥ 0.9585`.
-/

@[expose] public section

open Real

namespace K3Atoms.DetTau0

/-- `ϱ̄_j(r) = I/(2r) + ½(e^{V/r} − 1 − V/r)`. -/
noncomputable def rhoJ (V I r : ℝ) : ℝ :=
  I / (2 * r) + (Real.exp (V / r) - 1 - V / r) / 2

/-- `t ↦ e^t − t` is monotone on `t ≥ 0`. -/
theorem exp_sub_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp a - a ≤ Real.exp b - b := by
  have h1 : Real.exp b = Real.exp a * Real.exp (b - a) := by
    rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (b - a)
  have h3 : 1 ≤ Real.exp a := Real.one_le_exp ha
  nlinarith

/-- `ϱ̄_j` is antitone on `r > 0`. -/
theorem rhoJ_antitone {V I r r' : ℝ} (hV : 0 ≤ V) (hI : 0 ≤ I) (hr : 0 < r) (h : r ≤ r') :
    rhoJ V I r' ≤ rhoJ V I r := by
  unfold rhoJ
  have hr' : 0 < r' := hr.trans_le h
  have h1 : I / (2 * r') ≤ I / (2 * r) :=
    div_le_div_of_nonneg_left hI (by positivity) (by linarith)
  have h2 : V / r' ≤ V / r := div_le_div_of_nonneg_left hV hr h
  have h3 := exp_sub_mono (div_nonneg hV hr'.le) h2
  linarith

/-- `exp x ≤ U ^ n` from `exp (x / n) ≤ U`. -/
theorem exp_le_pow {x U : ℝ} {n : ℕ} (hn : 0 < n) (h : Real.exp (x / n) ≤ U) :
    Real.exp x ≤ U ^ n := by
  have hx : x = (n : ℝ) * (x / n) := by field_simp
  rw [hx, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h n

/-- `L ^ n ≤ exp x` from `L ≤ exp (x / n)`, `0 ≤ L`. -/
theorem pow_le_exp {x L : ℝ} {n : ℕ} (hn : 0 < n) (hL : 0 ≤ L) (h : L ≤ Real.exp (x / n)) :
    L ^ n ≤ Real.exp x := by
  have hx : x = (n : ℝ) * (x / n) := by field_simp
  rw [hx, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ hL h n

/-- Upper Taylor bound `exp x ≤ Σ_{i<n} xⁱ/i! + xⁿ(n+1)/(n!·n)` on `[0,1]`, for `n = 10`. -/
theorem exp_upper {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720
      + x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 * 11 / (3628800 * 10) := by
  have he := Real.exp_bound' h0 h1 (n := 10) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he
  norm_num at he ⊢
  linarith

/-- Lower Taylor bound `Σ_{i<8} xⁱ/i! ≤ exp x` for `x ≥ 0`. -/
theorem exp_lower {x : ℝ} (h0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040
      ≤ Real.exp x := by
  have he := Real.sum_le_exp_of_nonneg h0 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he
  norm_num at he ⊢
  linarith

/-- Lower sector: `ϱ̄₁(1.55) < 0.906`. -/
theorem rhoJ_one_155 : rhoJ 2.051669 0.585353 1.55 < 0.906 := by
  unfold rhoJ
  have hE := exp_le_pow (x := 2.051669 / 1.55) (n := 2) (by norm_num)
    (exp_upper (x := 2.051669 / 1.55 / (2 : ℕ)) (by norm_num) (by norm_num))
  norm_num at hE ⊢
  linarith

/-- Lower sector: `ϱ̄₁(r) < 0.906 < 1` for `r ≥ 1.55`. -/
theorem rhoJ_one_lt {r : ℝ} (hr : 1.55 ≤ r) : rhoJ 2.051669 0.585353 r < 0.906 :=
  lt_of_le_of_lt (rhoJ_antitone (by norm_num) (by norm_num) (by norm_num) hr) rhoJ_one_155

/-- `1 + ϱ̄₂(1.98) < exp(1.989 β)` for `β ≥ 1.0760667`. -/
theorem right_threshold {β : ℝ} (hβ : 1.0760667 ≤ β) :
    1 + rhoJ 5.790105 0.585342 1.98 < Real.exp (1.989 * β) := by
  unfold rhoJ
  have hE := exp_le_pow (x := 5.790105 / 1.98) (n := 4) (by norm_num)
    (exp_upper (x := 5.790105 / 1.98 / (4 : ℕ)) (by norm_num) (by norm_num))
  have hL := pow_le_exp (x := 1.989 * 1.0760667) (n := 4) (by norm_num) (by positivity)
    (exp_lower (x := 1.989 * 1.0760667 / (4 : ℕ)) (by norm_num))
  have hm : Real.exp (1.989 * 1.0760667) ≤ Real.exp (1.989 * β) :=
    Real.exp_le_exp.mpr (by linarith)
  norm_num at hE hL ⊢
  linarith

/-- `cos(0.001π) ≥ 0.99999`. -/
theorem cos_eps_ge : 0.99999 ≤ Real.cos (0.001 * π) := by
  have h := Real.one_sub_sq_div_two_le_cos (x := 0.001 * π)
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  nlinarith

/-- Right sector: if `r = |v| > 0`, `Re v ≥ 0.99999 r` and `β Re v ≤ log(1 + ϱ̄₂(r))`, with
`β ≥ 1.0760667`, then `r < 1.99`. -/
theorem right_sector {β r x : ℝ} (hβ : 1.0760667 ≤ β) (hr : 0 < r)
    (hx : 0.99999 * r ≤ x) (hz : β * x ≤ Real.log (1 + rhoJ 5.790105 0.585342 r)) :
    r < 1.99 := by
  by_contra hc
  replace hc : 1.99 ≤ r := not_lt.mp hc
  have hm := rhoJ_antitone (V := 5.790105) (I := 0.585342) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1.98) (by linarith : (1.98 : ℝ) ≤ r)
  have ht := right_threshold hβ
  have hpos : 0 < 1 + rhoJ 5.790105 0.585342 r := by
    have := Real.exp_pos (1.989 * β)
    unfold rhoJ
    have h1 := Real.add_one_le_exp (5.790105 / r)
    have h2 : 0 ≤ 0.585342 / (2 * r) := by positivity
    linarith
  have hlog : Real.log (1 + rhoJ 5.790105 0.585342 r) < 1.989 * β := by
    rw [Real.log_lt_iff_lt_exp hpos]; linarith
  nlinarith

/-- `1 + ϱ̄₁(1.1) < exp(1.04 β)` for `β ≥ 1.0760667`. -/
theorem left_threshold {β : ℝ} (hβ : 1.0760667 ≤ β) :
    1 + rhoJ 2.051669 0.585353 1.1 < Real.exp (1.04 * β) := by
  unfold rhoJ
  have hE := exp_le_pow (x := 2.051669 / 1.1) (n := 2) (by norm_num)
    (exp_upper (x := 2.051669 / 1.1 / (2 : ℕ)) (by norm_num) (by norm_num))
  have hL := exp_lower (x := 1.04 * 1.0760667) (by norm_num)
  have hm : Real.exp (1.04 * 1.0760667) ≤ Real.exp (1.04 * β) :=
    Real.exp_le_exp.mpr (by linarith)
  norm_num at hE hL ⊢
  linarith

/-- Left sector: `r ≥ 1.1` and `β y ≤ log(1 + ϱ̄₁(r))` (`y = −Re v`) give `y < 1.04`. -/
theorem left_sector {β r y : ℝ} (hβ : 1.0760667 ≤ β) (hr : 1.1 ≤ r)
    (hz : β * y ≤ Real.log (1 + rhoJ 2.051669 0.585353 r)) : y < 1.04 := by
  have hm := rhoJ_antitone (V := 2.051669) (I := 0.585353) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1.1) hr
  have ht := left_threshold hβ
  have hpos : 0 < 1 + rhoJ 2.051669 0.585353 r := by
    unfold rhoJ
    have h1 := Real.add_one_le_exp (2.051669 / r)
    have h2 : 0 ≤ 0.585353 / (2 * r) := by
      have : 0 < r := by linarith
      positivity
    linarith
  have hlog : Real.log (1 + rhoJ 2.051669 0.585353 r) < 1.04 * β := by
    rw [Real.log_lt_iff_lt_exp hpos]; linarith
  nlinarith

/-- On the Stokes rays: `e^{−1.99β}(1 + ϱ̄₁(1.99)) < 0.181` for `β ≥ 1.0760667`. -/
theorem eX_bound_199 {β : ℝ} (hβ : 1.0760667 ≤ β) :
    Real.exp (-(β * 1.99)) * (1 + rhoJ 2.051669 0.585353 1.99) < 0.181 := by
  unfold rhoJ
  have hE := exp_le_pow (x := 2.051669 / 1.99) (n := 2) (by norm_num)
    (exp_upper (x := 2.051669 / 1.99 / (2 : ℕ)) (by norm_num) (by norm_num))
  have hL := pow_le_exp (x := 1.0760667 * 1.99) (n := 3) (by norm_num) (by positivity)
    (exp_lower (x := 1.0760667 * 1.99 / (3 : ℕ)) (by norm_num))
  have hm : Real.exp (1.0760667 * 1.99) ≤ Real.exp (β * 1.99) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.exp_neg, ← div_eq_inv_mul, div_lt_iff₀ (Real.exp_pos _)]
  norm_num at hE hL ⊢
  nlinarith

/-- On the Stokes rays at `|ħ| = 1/4`: `e^{−4β}(1 + ϱ̄₁(4)) < 0.0156` for `β ≥ 1.0760667`. -/
theorem eX_bound_4 {β : ℝ} (hβ : 1.0760667 ≤ β) :
    Real.exp (-(β * 4)) * (1 + rhoJ 2.051669 0.585353 4) < 0.0156 := by
  unfold rhoJ
  have hE := exp_upper (x := 2.051669 / 4) (by norm_num) (by norm_num)
  have hL := pow_le_exp (x := 1.0760667 * 4) (n := 5) (by norm_num) (by positivity)
    (exp_lower (x := 1.0760667 * 4 / (5 : ℕ)) (by norm_num))
  have hm : Real.exp (1.0760667 * 4) ≤ Real.exp (β * 4) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.exp_neg, ← div_eq_inv_mul, div_lt_iff₀ (Real.exp_pos _)]
  norm_num at hE hL ⊢
  nlinarith

/-- Slice, principal-log threshold: `e^{−2.2β}(1 + h(1/2.2)) < 0.38` for `β ≥ 0.9585`, where
`ϱ̄(2.2^{4/5}) = h(1/2.2)`. -/
theorem slice_principal_log {β : ℝ} (hβ : 0.9585 ≤ β) :
    Real.exp (-(2.2 * β)) * (1 + DetCensusEta.hbar (1 / 2.2)) < 0.38 := by
  unfold DetCensusEta.hbar
  have hE := exp_le_pow (x := 4.23408 * (1 / 2.2)) (n := 2) (by norm_num)
    (exp_upper (x := 4.23408 * (1 / 2.2) / (2 : ℕ)) (by norm_num) (by norm_num))
  have hL := pow_le_exp (x := 2.2 * 0.9585) (n := 3) (by norm_num) (by positivity)
    (exp_lower (x := 2.2 * 0.9585 / (3 : ℕ)) (by norm_num))
  have hm : Real.exp (2.2 * 0.9585) ≤ Real.exp (2.2 * β) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, ← div_eq_inv_mul, div_lt_iff₀ (Real.exp_pos _)]
  norm_num at hE hL ⊢
  nlinarith

/-- `ϱ̄(2.2^{4/5}) = h(1/2.2)`. -/
theorem rhoBar_22 :
    DetCensusEta.rhoBar ((2.2 : ℝ) ^ (4 / 5 : ℝ)) = DetCensusEta.hbar (1 / 2.2) := by
  unfold DetCensusEta.rhoBar
  rw [← Real.rpow_mul (by norm_num)]
  norm_num

end K3Atoms.DetTau0
