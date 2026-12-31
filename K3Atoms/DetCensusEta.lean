module

public import Mathlib

/-!
# The effective constants `ϱ̄`, `η_n` of the census

Supports, in arXiv:2608.12191 (v3), Lemma `lem:det-lg-eff` and
Prop. `prop:det-zeros-eff`: the remainder bound
`ϱ̄(r) = K̄₂ r^{−5/4} + ½(e^{V̄ r^{−5/4}} − 1 − V̄ r^{−5/4})` with `K̄₂ = 0.32788`,
`V̄ = 4.23408`, and the disc radii `η_n = 2ϱ̄((((2n+1)π − 1)/β)^{4/5})`.

With `s = r^{−5/4}`, `ϱ̄(r) = h(s)` for `h(s) = K̄₂ s + ½(e^{V̄s} − 1 − V̄s)` (`hbar`), which is
monotone on `s ≥ 0`; `η_n = 2h(β/((2n+1)π − 1))` (`eta_eq`) is therefore antitone in `n`
(`eta_antitone`). With the enclosure `0 < β ≤ 0.959` of `β = B(3/4, 3/2) ≈ 0.958512` (proved in `K3Atoms.DetBetaBound`) as a
hypothesis:

* `eta_one_lt`, `eta_lt`: `η_n < 0.212` for all `n ≥ 1`;
* `rhoBar_rho0_lt`: `ϱ̄(ρ₀) < 0.2` at `ρ₀ = (2π/β)^{4/5}`;
* `rhoBar_antitone`: `ϱ̄` is antitone on `r > 0`.
-/

@[expose] public section

open Real Set

namespace K3Atoms.DetCensusEta

/-- `h(s) = K̄₂ s + ½(e^{V̄s} − 1 − V̄s)`, so that `ϱ̄(r) = h(r^{−5/4})`.

v3: beyond (cf. lem:det-lg-eff, l. 9169) -/
noncomputable def hbar (s : ℝ) : ℝ :=
  0.32788 * s + (Real.exp (4.23408 * s) - 1 - 4.23408 * s) / 2

/-- The certified remainder bound `ϱ̄(r)` of eq. `eq:lg-eff`.

v3: beyond (cf. lem:det-lg-eff, l. 9169) -/
noncomputable def rhoBar (r : ℝ) : ℝ := hbar (r ^ (-(5 / 4) : ℝ))

/-- The Rouché radius `η_n = 2ϱ̄((((2n+1)π − 1)/β)^{4/5})` of Prop. `prop:det-zeros-eff`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
noncomputable def eta (β : ℝ) (n : ℕ) : ℝ :=
  2 * rhoBar ((((2 * n + 1) * π - 1) / β) ^ (4 / 5 : ℝ))

/-- `h` is monotone on `s ≥ 0`.

v3: beyond (cf. lem:det-lg-eff, l. 9169) -/
theorem hbar_mono {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') : hbar s ≤ hbar s' := by
  unfold hbar
  have h1 : Real.exp (4.23408 * s) * (1 + 4.23408 * (s' - s)) ≤ Real.exp (4.23408 * s') := by
    have := Real.add_one_le_exp (4.23408 * (s' - s))
    calc _ ≤ Real.exp (4.23408 * s) * Real.exp (4.23408 * (s' - s)) := by gcongr; linarith
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have h2 : 1 ≤ Real.exp (4.23408 * s) := Real.one_le_exp (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h)]

theorem hbar_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbar s := by
  have := hbar_mono le_rfl hs
  simpa [hbar] using this

theorem hbar_pos {s : ℝ} (hs : 0 < s) : 0 < hbar s := by
  unfold hbar
  have := Real.add_one_le_exp (4.23408 * s)
  nlinarith

theorem rhoBar_pos {r : ℝ} (hr : 0 < r) : 0 < rhoBar r :=
  hbar_pos (Real.rpow_pos_of_pos hr _)

/-- `((x/β)^{4/5})^{−5/4} = β/x`. -/
theorem rpow_four_fifths_neg {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    ((x / β) ^ (4 / 5 : ℝ)) ^ (-(5 / 4) : ℝ) = β / x := by
  rw [← Real.rpow_mul (by positivity)]
  norm_num
  rw [Real.rpow_neg_one, inv_div]

theorem odd_pi_sub_one_pos (n : ℕ) : 0 < (2 * n + 1) * π - 1 := by
  have : (1 : ℝ) ≤ 2 * n + 1 := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  nlinarith [Real.pi_gt_three]

/-- `η_n = 2h(β/((2n+1)π − 1))`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem eta_eq {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    eta β n = 2 * hbar (β / ((2 * n + 1) * π - 1)) := by
  rw [eta, rhoBar, rpow_four_fifths_neg (odd_pi_sub_one_pos n) hβ]

/-- **`η_n` is antitone in `n`.**

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem eta_antitone {β : ℝ} (hβ : 0 < β) {n m : ℕ} (h : n ≤ m) : eta β m ≤ eta β n := by
  rw [eta_eq hβ, eta_eq hβ]
  have hn := odd_pi_sub_one_pos n
  have hm := odd_pi_sub_one_pos m
  have hnm : (2 * n + 1) * π - 1 ≤ (2 * m + 1) * π - 1 := by
    have : (n : ℝ) ≤ m := by exact_mod_cast h
    nlinarith [Real.pi_pos]
  have := hbar_mono (div_nonneg hβ.le hm.le) (div_le_div_of_nonneg_left hβ.le hn hnm)
  linarith

/-- **`η₁ < 0.212`** for `0 < β ≤ 0.959`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem eta_one_lt {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 0.959) : eta β 1 < 0.212 := by
  rw [eta_eq hβ0]
  have hx := odd_pi_sub_one_pos 1
  have hs : β / ((2 * (1 : ℕ) + 1) * π - 1) ≤ 0.11384 := by
    rw [div_le_iff₀ hx]; push_cast; nlinarith [Real.pi_gt_d4]
  have hm := hbar_mono (div_nonneg hβ0.le hx.le) hs
  have he := Real.exp_bound' (x := 4.23408 * 0.11384) (by norm_num) (by norm_num) (n := 7)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he
  norm_num at he
  have : 2 * hbar 0.11384 < 0.212 := by unfold hbar; norm_num; linarith
  linarith

/-- **`η_n < 0.212` for all `n ≥ 1`** (Prop. `prop:det-zeros-eff`: `η_n ≤ η₁ < 0.212`).

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem eta_lt {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 0.959) {n : ℕ} (hn : 1 ≤ n) :
    eta β n < 0.212 :=
  lt_of_le_of_lt (eta_antitone hβ0 hn) (eta_one_lt hβ0 hβ)

theorem eta_pos {β : ℝ} (hβ0 : 0 < β) (n : ℕ) : 0 < eta β n := by
  rw [eta_eq hβ0]
  have hx := odd_pi_sub_one_pos n
  have hs : 0 < β / ((2 * n + 1) * π - 1) := div_pos hβ0 hx
  unfold hbar
  have : 0 < 0.32788 * (β / ((2 * n + 1) * π - 1)) := by positivity
  have := Real.add_one_le_exp (4.23408 * (β / ((2 * n + 1) * π - 1)))
  linarith

/-- **`ϱ̄` is antitone** on `r > 0`.

v3: beyond (cf. lem:det-lg-eff, l. 9169) -/
theorem rhoBar_antitone {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') : rhoBar r' ≤ rhoBar r :=
  hbar_mono (Real.rpow_nonneg (hr.le.trans h) _)
    (Real.rpow_le_rpow_of_nonpos hr h (by norm_num))

/-- **`ϱ̄(ρ₀) < 0.2`** at `ρ₀ = (2π/β)^{4/5}`, for `0 < β ≤ 0.959`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem rhoBar_rho0_lt {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 0.959) :
    rhoBar ((2 * π / β) ^ (4 / 5 : ℝ)) < 0.2 := by
  rw [rhoBar, rpow_four_fifths_neg (by positivity) hβ0]
  have hs : β / (2 * π) ≤ 0.1527 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_d4]
  have hm := hbar_mono (by positivity) hs
  have he := Real.exp_bound' (x := 4.23408 * 0.1527) (by norm_num) (by norm_num) (n := 7)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he
  norm_num at he
  have : hbar 0.1527 < 0.2 := by unfold hbar; norm_num; linarith
  linarith

end K3Atoms.DetCensusEta
