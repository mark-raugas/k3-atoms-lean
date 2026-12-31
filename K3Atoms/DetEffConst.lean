module

public import Mathlib
public import K3Atoms.DetTau0

/-!
# Explicit constants beyond leading order: exact and rational parts

Supports arXiv:2608.12191v4 (`v3:` tags below) and the companion paper on the cubic oscillator
(in preparation): the explicit constants of Theorem `thm:det-lg`(ii) at `N = 2, 3`, the explicit
form of Corollary `cor:det-bs` at the zeros near the wall, and two exact steps of the least-term
ray theorem.  The analytic inputs (the Volterra representation on `ℓ_c` and its integration by parts,
Dunster's error bound, the Stieltjes representation of `log D`) and the certified quadratures
enter as hypotheses.  Throughout `U = |a|^{5/4}` and `t = U⁻¹`.

* `logTaylor_three`, `norm_L3_le`: `‖log(1+z) − z + z²/2‖ ≤ ‖z‖³/(3(1 − ‖z‖))`;
* `picard_identity`: with `ϱ = J/(2u) + δ` and `δ = (J²/2 − Q)/(4u²) + ϱ_c`, the remainder
  `log(1+ϱ) − J/(2u)` equals `−Q/(4u²) + ϱ_c − ϱ₁δ − δ²/2 + L₃`;
* `exp_sub_two_le`, `exp_sub_three_le`: `eˣ − 1 − x ≤ 3x²/4` and
  `eˣ − 1 − x − x²/2 ≤ 2x³/9` on `[0, 1]`;
* `Ct2`, `PicardTwo.bound`: the second-order remainder bound `‖r₂‖ ≤ C̃₂(t) t³` from the
  inputs of `PicardTwo`;
* `Ct2_mono`, `Ct2_slice`, `Ct2_eight`: `C̃₂` is monotone in its arguments, `C̃₂ < 24.5` at the
  certified constants for `U ≥ 6.55` (every `|a| ≥ ρ₀`), and `C̃₂ < 21.9` for `U ≥ 13.45`
  (`|a| ≥ 8`), with `x_le_one` for `V/U ≤ 1`;
* `dunster_log_bound`, `C3_twenty`: from `‖ϱ‖ ≤ κ < 1`, `‖log(1+ϱ)‖ ≤ κ + κ²/(2(1 − κ))`;
  Dunster's `κ` at order `5` with the certified integrals gives `C₃ ≤ 23120` for `U ≥ 42.29`
  (`|a| ≥ 20`); here `‖ϱ‖ ≤ κ`, not `2κ`, because `δ₂ + δ₂′/(2u) = δ₂/2 + e^{−uζ}ε′/(2u)` and
  both terms are at most `κ/2` by Dunster's (1.19);
* `maslov_chain`, `maslov_mu`: at a zero, `|sin ψ| ≤ E/(B − c)` and
  `|B + c − (2n+1)π| ≤ E + (B + c)(E/(B − c))²`, hence the explicit Maslov correction;
* `le_goldenRatio_of_sq_le`: `y ≥ 0`, `y² ≤ 1 + y` give `y ≤ φ` (the bound `Y ≤ φ`);
* `ratio_lt_one`: the term-ratio inequality behind `k* ≥ Λ/3`.
-/

@[expose] public section

namespace K3Atoms.DetEffConst

open Complex

/-! ### The second-order Picard bound -/

/-- `logTaylor 3 z = z − z²/2`. -/
theorem logTaylor_three (z : ℂ) : logTaylor 3 z = z - z ^ 2 / 2 := by
  simp [logTaylor_succ, logTaylor_zero]
  ring

/-- `‖log(1+z) − z + z²/2‖ ≤ ‖z‖³/(3(1 − ‖z‖))` for `‖z‖ < 1`. -/
theorem norm_L3_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖log (1 + z) - z + z ^ 2 / 2‖ ≤ ‖z‖ ^ 3 / (3 * (1 - ‖z‖)) := by
  have h := norm_log_sub_logTaylor_le 2 hz
  rw [logTaylor_three] at h
  have e : log (1 + z) - (z - z ^ 2 / 2) = log (1 + z) - z + z ^ 2 / 2 := by ring
  rw [e] at h
  have h1 : 0 < 1 - ‖z‖ := by linarith
  calc _ ≤ _ := h
    _ = ‖z‖ ^ 3 / (3 * (1 - ‖z‖)) := by
      push_cast
      field_simp
      ring

/-- The algebraic identity behind the second-order bound. -/
theorem picard_identity (u J Q ϱc ϱ L : ℂ) (hu : u ≠ 0)
    (hϱ : ϱ = J / (2 * u) + ((J ^ 2 / 2 - Q) / (4 * u ^ 2) + ϱc)) :
    L - J / (2 * u) =
      -Q / (4 * u ^ 2) + ϱc - J / (2 * u) * (ϱ - J / (2 * u)) - (ϱ - J / (2 * u)) ^ 2 / 2
        + (L - ϱ + ϱ ^ 2 / 2) := by
  subst hϱ
  field_simp
  ring

/-- `eˣ − 1 − x ≤ 3x²/4` on `[0, 1]` (`Real.exp_bound'` with `n = 2`). -/
theorem exp_sub_two_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x - 1 - x ≤ 3 * x ^ 2 / 4 := by
  have he := Real.exp_bound' h0 h1 (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he
  norm_num at he
  linarith

/-- `eˣ − 1 − x − x²/2 ≤ 2x³/9` on `[0, 1]` (`Real.exp_bound'` with `n = 3`). -/
theorem exp_sub_three_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x - 1 - x - x ^ 2 / 2 ≤ 2 * x ^ 3 / 9 := by
  have he := Real.exp_bound' h0 h1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he
  norm_num at he
  linarith

/-- The polynomial majorant `C̃₂(t)`, `t = U⁻¹`:
`(S+P)/8 + V³/9 + 3aV²/8 + 9V⁴t/128 + (a + 3V²t/8)³/(3(1 − at − 3V²t²/8))`. -/
noncomputable def Ct2 (V a SP t : ℝ) : ℝ :=
  SP / 8 + V ^ 3 / 9 + 3 * a * V ^ 2 / 8 + 9 * V ^ 4 * t / 128
    + (a + 3 * V ^ 2 * t / 8) ^ 3 / (3 * (1 - a * t - 3 * V ^ 2 * t ^ 2 / 8))

/-- Inputs of the second-order bound: the representation `ϱ = J/(2u) + δ`,
`δ = (J²/2 − Q)/(4u²) + ϱ_c`, and bounds on `J`, `Q`, `ϱ_c` and `δ` in terms of `V`, `a`
and `S + P`; `U = ‖u‖`. -/
structure PicardTwo where
  u : ℂ
  J : ℂ
  Q : ℂ
  ϱc : ℂ
  ϱ : ℂ
  V : ℝ
  a : ℝ
  SP : ℝ
  hu : 0 < ‖u‖
  hV : 0 ≤ V
  hx : V / ‖u‖ ≤ 1
  hϱ : ϱ = J / (2 * u) + ((J ^ 2 / 2 - Q) / (4 * u ^ 2) + ϱc)
  hJ : ‖J‖ ≤ 2 * a
  hQ : ‖Q‖ ≤ SP / (2 * ‖u‖)
  hc : ‖ϱc‖ ≤ (Real.exp (V / ‖u‖) - 1 - V / ‖u‖ - (V / ‖u‖) ^ 2 / 2) / 2
  hδ : ‖ϱ - J / (2 * u)‖ ≤ (Real.exp (V / ‖u‖) - 1 - V / ‖u‖) / 2

/-- **Second-order bound.** `‖log(1+ϱ) − J/(2u)‖ ≤ C̃₂(t) t³`, `t = ‖u‖⁻¹`, provided
`at + 3V²t²/8 < 1`. -/
theorem PicardTwo.bound (P : PicardTwo)
    (hρ : P.a * ‖P.u‖⁻¹ + 3 * P.V ^ 2 * (‖P.u‖⁻¹) ^ 2 / 8 < 1) :
    ‖log (1 + P.ϱ) - P.J / (2 * P.u)‖ ≤ Ct2 P.V P.a P.SP ‖P.u‖⁻¹ * (‖P.u‖⁻¹) ^ 3 := by
  obtain ⟨u, J, Q, ϱc, ϱ, V, a, SP, hu, hV, hx, hϱ, hJ, hQ, hc, hδ⟩ := P
  simp only at hρ ⊢
  have hu0 : u ≠ 0 := norm_pos_iff.mp hu
  set U := ‖u‖ with hUdef
  set t := U⁻¹ with htdef
  have ht0 : 0 < t := inv_pos.mpr hu
  have hxt : V / U = V * t := by rw [htdef, div_eq_mul_inv]
  have hx0 : 0 ≤ V * t := by positivity
  rw [hxt] at hx hc hδ
  have ha : 0 ≤ a := by
    have := norm_nonneg J; linarith
  have hSP : 0 ≤ SP := by
    have h1 := norm_nonneg Q
    have h2 : 0 ≤ SP / (2 * U) := le_trans h1 hQ
    have h3 : 0 < 2 * U := by positivity
    exact (div_nonneg_iff.mp h2).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr h3))
  -- the pieces
  set ϱ₁ := J / (2 * u) with hϱ₁
  set δ := ϱ - ϱ₁ with hδdef
  have hϱ₁n : ‖ϱ₁‖ ≤ a * t := by
    calc ‖ϱ₁‖ = ‖J‖ / (2 * U) := by rw [hϱ₁, norm_div, norm_mul, Complex.norm_ofNat]
      _ ≤ 2 * a / (2 * U) := by gcongr
      _ = a * t := by rw [htdef]; field_simp
  have hδn : ‖δ‖ ≤ 3 * V ^ 2 * t ^ 2 / 8 := by
    have := exp_sub_two_le hx0 hx
    calc ‖δ‖ ≤ _ := hδ
      _ ≤ 3 * (V * t) ^ 2 / 4 / 2 := by linarith
      _ = _ := by ring
  have hcn : ‖ϱc‖ ≤ V ^ 3 * t ^ 3 / 9 := by
    have := exp_sub_three_le hx0 hx
    calc ‖ϱc‖ ≤ _ := hc
      _ ≤ 2 * (V * t) ^ 3 / 9 / 2 := by linarith
      _ = _ := by ring
  have hQn : ‖-Q / (4 * u ^ 2)‖ ≤ SP * t ^ 3 / 8 := by
    rw [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_ofNat]
    rw [div_le_iff₀ (by positivity)]
    calc ‖Q‖ ≤ SP / (2 * U) := hQ
      _ = SP * t ^ 3 / 8 * (4 * U ^ 2) := by
        rw [htdef]; field_simp; ring
  set ρt := a * t + 3 * V ^ 2 * t ^ 2 / 8 with hρt
  have hϱn : ‖ϱ‖ ≤ ρt := by
    have : ϱ = ϱ₁ + δ := by rw [hδdef]; ring
    rw [this]
    calc ‖ϱ₁ + δ‖ ≤ ‖ϱ₁‖ + ‖δ‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hϱ₁n hδn
  have hϱ1 : ‖ϱ‖ < 1 := lt_of_le_of_lt hϱn hρ
  have hL3 := norm_L3_le hϱ1
  have hL3' : ‖ϱ‖ ^ 3 / (3 * (1 - ‖ϱ‖)) ≤ ρt ^ 3 / (3 * (1 - ρt)) := by
    have h1 : 0 < 1 - ρt := by linarith
    gcongr
  -- assemble
  have hid := picard_identity u J Q ϱc ϱ (log (1 + ϱ)) hu0 hϱ
  rw [hid]
  have tri : ‖-Q / (4 * u ^ 2) + ϱc - ϱ₁ * δ - δ ^ 2 / 2 + (log (1 + ϱ) - ϱ + ϱ ^ 2 / 2)‖
      ≤ ‖-Q / (4 * u ^ 2)‖ + ‖ϱc‖ + ‖ϱ₁‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2
        + ‖log (1 + ϱ) - ϱ + ϱ ^ 2 / 2‖ := by
    have e1 := norm_add_le (-Q / (4 * u ^ 2) + ϱc - ϱ₁ * δ - δ ^ 2 / 2)
      (log (1 + ϱ) - ϱ + ϱ ^ 2 / 2)
    have e2 := norm_sub_le (-Q / (4 * u ^ 2) + ϱc - ϱ₁ * δ) (δ ^ 2 / 2)
    have e3 := norm_sub_le (-Q / (4 * u ^ 2) + ϱc) (ϱ₁ * δ)
    have e4 := norm_add_le (-Q / (4 * u ^ 2)) ϱc
    have e5 : ‖ϱ₁ * δ‖ = ‖ϱ₁‖ * ‖δ‖ := norm_mul _ _
    have e6 : ‖δ ^ 2 / 2‖ = ‖δ‖ ^ 2 / 2 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]
    linarith
  have hprod : ‖ϱ₁‖ * ‖δ‖ ≤ a * t * (3 * V ^ 2 * t ^ 2 / 8) :=
    mul_le_mul hϱ₁n hδn (norm_nonneg _) (by positivity)
  have hsq : ‖δ‖ ^ 2 / 2 ≤ (3 * V ^ 2 * t ^ 2 / 8) ^ 2 / 2 := by
    have := pow_le_pow_left₀ (norm_nonneg δ) hδn 2
    linarith
  have hfin : Ct2 V a SP t * t ^ 3 = SP * t ^ 3 / 8 + V ^ 3 * t ^ 3 / 9
      + a * t * (3 * V ^ 2 * t ^ 2 / 8) + (3 * V ^ 2 * t ^ 2 / 8) ^ 2 / 2
      + ρt ^ 3 / (3 * (1 - ρt)) := by
    have h1 : (1 - a * t - 3 * V ^ 2 * t ^ 2 / 8) = 1 - ρt := by rw [hρt]; ring
    have h2 : 0 < 1 - ρt := by linarith
    unfold Ct2
    rw [h1]
    have h3 : ρt = t * (a + 3 * V ^ 2 * t / 8) := by rw [hρt]; ring
    rw [h3]
    field_simp
    ring
  rw [hfin]
  linarith

/-- `C̃₂` is monotone in `V, a, S+P, t ≥ 0` while the denominator stays positive. -/
theorem Ct2_mono {V a SP t V' a' SP' t' : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hVV : V ≤ V') (haa : a ≤ a') (hSS : SP ≤ SP') (htt : t ≤ t')
    (hden : a' * t' + 3 * V' ^ 2 * t' ^ 2 / 8 < 1) :
    Ct2 V a SP t ≤ Ct2 V' a' SP' t' := by
  have hV' : 0 ≤ V' := le_trans hV hVV
  have ha' : 0 ≤ a' := le_trans ha haa
  have ht' : 0 ≤ t' := le_trans ht htt
  have h1 : a * t ≤ a' * t' := mul_le_mul haa htt ht ha'
  have h2 : V ^ 2 * t ^ 2 ≤ V' ^ 2 * t' ^ 2 := by
    have := pow_le_pow_left₀ hV hVV 2
    have := pow_le_pow_left₀ ht htt 2
    exact mul_le_mul (by assumption) (by assumption) (by positivity) (by positivity)
  have hd' : 0 < 3 * (1 - a' * t' - 3 * V' ^ 2 * t' ^ 2 / 8) := by linarith
  have hd : 3 * (1 - a' * t' - 3 * V' ^ 2 * t' ^ 2 / 8)
      ≤ 3 * (1 - a * t - 3 * V ^ 2 * t ^ 2 / 8) := by linarith
  have hn : (a + 3 * V ^ 2 * t / 8) ^ 3 ≤ (a' + 3 * V' ^ 2 * t' / 8) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity)
    have : V ^ 2 * t ≤ V' ^ 2 * t' :=
      mul_le_mul (pow_le_pow_left₀ hV hVV 2) htt ht (by positivity)
    linarith
  unfold Ct2
  have hq : (a + 3 * V ^ 2 * t / 8) ^ 3 / (3 * (1 - a * t - 3 * V ^ 2 * t ^ 2 / 8))
      ≤ (a' + 3 * V' ^ 2 * t' / 8) ^ 3 / (3 * (1 - a' * t' - 3 * V' ^ 2 * t' ^ 2 / 8)) :=
    div_le_div₀ (by positivity) hn hd' hd
  have h3 : V ^ 3 ≤ V' ^ 3 := pow_le_pow_left₀ hV hVV 3
  have h4 : a * V ^ 2 ≤ a' * V' ^ 2 :=
    mul_le_mul haa (pow_le_pow_left₀ hV hVV 2) (by positivity) ha'
  have h5 : V ^ 4 * t ≤ V' ^ 4 * t' :=
    mul_le_mul (pow_le_pow_left₀ hV hVV 4) htt ht (by positivity)
  linarith

/-- At the certified constants `V ≤ 4.234081`, `a₁ ≤ 0.32776`, `S + P ≤ 74.2914`, for
`U ≥ 6.55` (which holds for `|a| ≥ ρ₀`, `U ≥ 2π/β`, `β ≤ 0.959`): `C̃₂ < 24.5`. -/
theorem Ct2_slice {V a SP t : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hV' : V ≤ 4.234081) (ha' : a ≤ 0.32776) (hSP : SP ≤ 74.2914) (ht' : t ≤ 100 / 655) :
    Ct2 V a SP t < 24.5 := by
  have := Ct2_mono hV ha ht hV' ha' hSP ht' (by norm_num)
  refine lt_of_le_of_lt this ?_
  unfold Ct2
  norm_num

/-- For `U ≥ 13.45` (`|a| ≥ 8`): `C̃₂ < 21.9`. -/
theorem Ct2_eight {V a SP t : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hV' : V ≤ 4.234081) (ha' : a ≤ 0.32776) (hSP : SP ≤ 74.2914) (ht' : t ≤ 100 / 1345) :
    Ct2 V a SP t < 21.9 := by
  have := Ct2_mono hV ha ht hV' ha' hSP ht' (by norm_num)
  refine lt_of_le_of_lt this ?_
  unfold Ct2
  norm_num

/-- `x/U ≤ 1` at the certified `V` for `U ≥ 6.55`. -/
theorem x_le_one {V U : ℝ} (hV : V ≤ 4.234081) (hU : 6.55 ≤ U) : V / U ≤ 1 := by
  rw [div_le_one (by linarith)]; linarith

/-! ### Dunster's bound at higher order -/

/-- From `‖ϱ‖ ≤ κ < 1`: `‖log(1+ϱ)‖ ≤ κ + κ²/(2(1 − κ))`. -/
theorem dunster_log_bound {ϱ : ℂ} {κ : ℝ} (h : ‖ϱ‖ ≤ κ) (hκ : κ < 1) :
    ‖log (1 + ϱ)‖ ≤ κ + κ ^ 2 / (2 * (1 - κ)) := by
  have h1 : ‖ϱ‖ < 1 := lt_of_le_of_lt h hκ
  have hb := norm_log_one_add_le h1
  have h2 : 0 < 1 - κ := by linarith
  have h3 : ‖ϱ‖ ^ 2 * (1 - ‖ϱ‖)⁻¹ / 2 ≤ κ ^ 2 / (2 * (1 - κ)) := by
    have h4 : 0 < 1 - ‖ϱ‖ := by linarith
    have e : ‖ϱ‖ ^ 2 * (1 - ‖ϱ‖)⁻¹ / 2 = ‖ϱ‖ ^ 2 / (2 * (1 - ‖ϱ‖)) := by
      field_simp
    rw [e]
    gcongr
  linarith

/-- Dunster's bound at order `5` with the certified integrals (`∫|F₁|, …, ∫|F₄|` in `Ȳ`,
`2∫|F₅|` and `∫|G_{5,s}|` in `X̄`), for `t ≤ 1/42.29` (`|a| ≥ 20`): with
`κ = X t⁵ exp(4Yt + Xt⁵)`, `κ < 1` and `κ + κ²/(2(1 − κ)) ≤ 23120 t⁵`, i.e. `C₃ ≤ 23120`. -/
theorem C3_twenty {t X Y : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 100 / 4229) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hX : X ≤ 2 * 9190.6548 + 4203.3489 * t + 21279.331 * t ^ 2 + 126834.13 * t ^ 3
      + 730515.06 * t ^ 4)
    (hY : Y ≤ 2.1170403 + 8.1252539 * t + 64.818019 * t ^ 2 + 666.41737 * t ^ 3) :
    X * t ^ 5 * Real.exp (4 * Y * t + X * t ^ 5) < 1 ∧
      X * t ^ 5 * Real.exp (4 * Y * t + X * t ^ 5)
        + (X * t ^ 5 * Real.exp (4 * Y * t + X * t ^ 5)) ^ 2
          / (2 * (1 - X * t ^ 5 * Real.exp (4 * Y * t + X * t ^ 5))) ≤ 23120 * t ^ 5 := by
  set t0 : ℝ := 100 / 4229 with ht0def
  have p2 : t ^ 2 ≤ t0 ^ 2 := pow_le_pow_left₀ ht0 ht 2
  have p3 : t ^ 3 ≤ t0 ^ 3 := pow_le_pow_left₀ ht0 ht 3
  have p4 : t ^ 4 ≤ t0 ^ 4 := pow_le_pow_left₀ ht0 ht 4
  have p5 : t ^ 5 ≤ t0 ^ 5 := pow_le_pow_left₀ ht0 ht 5
  have hXb : X ≤ 18494.52 := by
    have : 2 * 9190.6548 + 4203.3489 * t0 + 21279.331 * t0 ^ 2 + 126834.13 * t0 ^ 3
      + 730515.06 * t0 ^ 4 ≤ (18494.52 : ℝ) := by rw [ht0def]; norm_num
    have q1 := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 4203.3489)
    have q2 := mul_le_mul_of_nonneg_left p2 (by norm_num : (0 : ℝ) ≤ 21279.331)
    have q3 := mul_le_mul_of_nonneg_left p3 (by norm_num : (0 : ℝ) ≤ 126834.13)
    have q4 := mul_le_mul_of_nonneg_left p4 (by norm_num : (0 : ℝ) ≤ 730515.06)
    linarith
  have hYb : Y ≤ 2.35424 := by
    have : 2.1170403 + 8.1252539 * t0 + 64.818019 * t0 ^ 2 + 666.41737 * t0 ^ 3
      ≤ (2.35424 : ℝ) := by rw [ht0def]; norm_num
    have q1 := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 8.1252539)
    have q2 := mul_le_mul_of_nonneg_left p2 (by norm_num : (0 : ℝ) ≤ 64.818019)
    have q3 := mul_le_mul_of_nonneg_left p3 (by norm_num : (0 : ℝ) ≤ 666.41737)
    linarith
  have hE0 : 0 ≤ 4 * Y * t + X * t ^ 5 := by positivity
  have hE : 4 * Y * t + X * t ^ 5 ≤ 0.22282 := by
    have h1 : Y * t ≤ 2.35424 * t0 := mul_le_mul hYb ht ht0 (by norm_num)
    have h2 : X * t ^ 5 ≤ 18494.52 * t0 ^ 5 := mul_le_mul hXb p5 (by positivity) (by norm_num)
    have h3 : 4 * (2.35424 * t0) + 18494.52 * t0 ^ 5 ≤ (0.22282 : ℝ) := by rw [ht0def]; norm_num
    nlinarith
  have hexp : Real.exp (4 * Y * t + X * t ^ 5) ≤ 1.24962 := by
    calc Real.exp (4 * Y * t + X * t ^ 5) ≤ Real.exp 0.22282 := Real.exp_le_exp.mpr hE
      _ ≤ 1.24962 := by
        have := K3Atoms.DetTau0.exp_upper (x := 0.22282) (by norm_num) (by norm_num)
        refine le_trans this ?_
        norm_num
  set x := X * t ^ 5 * Real.exp (4 * Y * t + X * t ^ 5) with hxdef
  have hex0 : 0 ≤ Real.exp (4 * Y * t + X * t ^ 5) := (Real.exp_pos _).le
  have hx0 : 0 ≤ x := by positivity
  have hxK : x ≤ 18494.52 * 1.24962 * t ^ 5 := by
    have h1 : X * t ^ 5 ≤ 18494.52 * t ^ 5 := mul_le_mul_of_nonneg_right hXb (by positivity)
    have h2 : X * t ^ 5 * Real.exp (4 * Y * t + X * t ^ 5) ≤ 18494.52 * t ^ 5 * 1.24962 :=
      mul_le_mul h1 hexp hex0 (by positivity)
    rw [hxdef]; nlinarith
  have hx1 : x ≤ 0.000171 := by
    have : 18494.52 * 1.24962 * t0 ^ 5 ≤ (0.000171 : ℝ) := by rw [ht0def]; norm_num
    have q := mul_le_mul_of_nonneg_left p5 (by norm_num : (0 : ℝ) ≤ 18494.52 * 1.24962)
    linarith
  refine ⟨by linarith, ?_⟩
  have hq : x ^ 2 / (2 * (1 - x)) ≤ x * (0.000171 / (2 * (1 - 0.000171))) := by
    rw [div_le_iff₀ (by linarith)]
    have : x * (0.000171 / (2 * (1 - 0.000171))) * (2 * (1 - x))
        ≥ x * (0.000171 / (2 * (1 - 0.000171))) * (2 * (1 - 0.000171)) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : x * (0.000171 / (2 * (1 - 0.000171))) * (2 * (1 - 0.000171)) = x * 0.000171 := by
      field_simp
    nlinarith
  have hfac : (18494.52 * 1.24962 : ℝ) * (1 + 0.000171 / (2 * (1 - 0.000171))) ≤ 23120 := by
    norm_num
  have ht5 : 0 ≤ t ^ 5 := by positivity
  calc x + x ^ 2 / (2 * (1 - x)) ≤ x * (1 + 0.000171 / (2 * (1 - 0.000171))) := by nlinarith
    _ ≤ 18494.52 * 1.24962 * t ^ 5 * (1 + 0.000171 / (2 * (1 - 0.000171))) :=
        mul_le_mul_of_nonneg_right hxK (by norm_num)
    _ ≤ 23120 * t ^ 5 := by nlinarith

/-! ### The zeros near the wall: the Maslov chain -/

/-- **Maslov chain.** At a solution of `𝒵₊ = −(2n+1)πi`, written as
`−i(B e^{iψ} + c e^{−iψ}) + r = −(2n+1)πi` with `B = βR`, `c = a₁/R`, `R = |a|^{5/4}`, `ψ` the
angle to the wall in the `u`-variable and `r` the remainder, `‖r‖ ≤ E`, `0 ≤ c < B` and
`cos ψ ≥ 0`: `|sin ψ| ≤ E/(B − c)` and `|B + c − (2n+1)π| ≤ E + (B + c)(E/(B − c))²`. -/
theorem maslov_chain {B c ψ E : ℝ} {r : ℂ} {n : ℤ} (hc : 0 ≤ c) (hBc : c < B) (hcos : 0 ≤ Real.cos ψ)
    (hr : ‖r‖ ≤ E)
    (hz : -I * (B * exp (ψ * I) + c * exp (-(ψ * I))) + r = -((2 * n + 1) * Real.pi) * I) :
    |Real.sin ψ| ≤ E / (B - c) ∧
      |B + c - (2 * n + 1) * Real.pi| ≤ E + (B + c) * (E / (B - c)) ^ 2 := by
  have e1 : exp (ψ * I) = (Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have e2 : exp (-(ψ * I)) = (Real.cos ψ : ℂ) - (Real.sin ψ : ℂ) * I := by
    rw [← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast; ring
  rw [e1, e2] at hz
  have hcos' := hcos
  generalize hC : Real.cos ψ = C at hz hcos'
  generalize hS : Real.sin ψ = S at hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp at hre him
  subst hC hS
  have hBc' : 0 < B - c := by linarith
  have hsr : (B - c) * Real.sin ψ = -r.re := by linarith
  have hrre : |r.re| ≤ E := le_trans (Complex.abs_re_le_norm r) hr
  have hrim : |r.im| ≤ E := le_trans (Complex.abs_im_le_norm r) hr
  have hs : |Real.sin ψ| ≤ E / (B - c) := by
    rw [le_div_iff₀ hBc']
    have : |(B - c) * Real.sin ψ| = (B - c) * |Real.sin ψ| := by
      rw [abs_mul, abs_of_pos hBc']
    rw [hsr, abs_neg] at this
    linarith
  refine ⟨hs, ?_⟩
  have hcs : 1 - Real.cos ψ ≤ Real.sin ψ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq ψ, Real.cos_le_one ψ]
  have hs2 : Real.sin ψ ^ 2 ≤ (E / (B - c)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hkey : B + c - (2 * n + 1) * Real.pi = (B + c) * (1 - Real.cos ψ) + r.im := by
    linarith
  have hBc0 : 0 ≤ B + c := by linarith
  rw [hkey]
  have h1 : 0 ≤ (B + c) * (1 - Real.cos ψ) :=
    mul_nonneg hBc0 (by linarith [Real.cos_le_one ψ])
  have h2 : (B + c) * (1 - Real.cos ψ) ≤ (B + c) * (E / (B - c)) ^ 2 :=
    mul_le_mul_of_nonneg_left (le_trans hcs hs2) hBc0
  rw [abs_le] at hrim ⊢
  constructor <;> linarith

/-- The Maslov constant from the chain: if `B = 2π(n + μ)`, then
`|μ − 1/2 + c/(2π)| ≤ (E + (B + c)(E/(B − c))²)/(2π)`. -/
theorem maslov_mu {B c μ E' : ℝ} {n : ℤ} (hB : B = 2 * Real.pi * (n + μ))
    (h : |B + c - (2 * n + 1) * Real.pi| ≤ E') :
    |μ - 1 / 2 + c / (2 * Real.pi)| ≤ E' / (2 * Real.pi) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have e : μ - 1 / 2 + c / (2 * Real.pi) = (B + c - (2 * n + 1) * Real.pi) / (2 * Real.pi) := by
    rw [hB]; field_simp; ring
  rw [e, abs_div, abs_of_pos hpi]
  exact div_le_div_of_nonneg_right h hpi.le

/-! ### Two exact steps for the least-term ray theorem -/

/-- `y ≥ 0` and `y² ≤ 1 + y` give `y ≤ φ = (1 + √5)/2` (applied to `y = e^{W/2}`,
`W = sup w`, this is `Y ≤ φ`). -/
theorem le_goldenRatio_of_sq_le {y : ℝ} (hy : 0 ≤ y) (h : y ^ 2 ≤ 1 + y) :
    y ≤ Real.goldenRatio := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have h52 : 2 < Real.sqrt 5 := by nlinarith
  unfold Real.goldenRatio
  by_contra hc
  have hc' := not_le.mp hc
  nlinarith

/-- **Term ratio below `Λ/3`.** If `A₀ ≥ F(1 − q)`, `q ≤ 1/4`, `A₁ ≤ φF(2k)(2k − 1)/β²`,
`k ≥ 1` and `3k < Λ`, then `A₁ < A₀ (Λ/β)²`.  With `A₀ = a_k`, `A₁ = a_{k+1}`,
`F = (2k−2)!/(πβ^{2k−1})`, `q = 4^{−k}` and `v = Λ/β` this is `a_{k+1} < a_k v²`. -/
theorem ratio_lt_one {k Λ β F A0 A1 q : ℝ} (hk : 1 ≤ k) (hβ : 0 < β) (hF : 0 < F)
    (hq : q ≤ 1 / 4) (hA0 : F * (1 - q) ≤ A0)
    (hA1 : A1 ≤ Real.goldenRatio * F * (2 * k) * (2 * k - 1) / β ^ 2) (hkΛ : 3 * k < Λ) :
    A1 < A0 * (Λ / β) ^ 2 := by
  have hφ : Real.goldenRatio ≤ 27 / 16 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h50 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
    unfold Real.goldenRatio
    nlinarith
  have hφ0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hβ2 : 0 < β ^ 2 := by positivity
  have hk2 : (2 * k) * (2 * k - 1) < 4 / 9 * Λ ^ 2 := by nlinarith
  have hstep : Real.goldenRatio * F * (2 * k) * (2 * k - 1) < F * (1 - q) * Λ ^ 2 := by
    have : Real.goldenRatio * F * ((2 * k) * (2 * k - 1)) ≤ Real.goldenRatio * F * (4 / 9 * Λ ^ 2) :=
      mul_le_mul_of_nonneg_left hk2.le (by positivity)
    have h' : Real.goldenRatio * F * (4 / 9 * Λ ^ 2) ≤ F * (3 / 4) * Λ ^ 2 := by
      have : 0 ≤ F * Λ ^ 2 := by positivity
      nlinarith
    have h'' : F * (3 / 4) * Λ ^ 2 ≤ F * (1 - q) * Λ ^ 2 := by
      have : 0 ≤ F * Λ ^ 2 := by positivity
      nlinarith
    have hstrict : Real.goldenRatio * F * ((2 * k) * (2 * k - 1))
        < Real.goldenRatio * F * (4 / 9 * Λ ^ 2) :=
      mul_lt_mul_of_pos_left hk2 (by positivity)
    nlinarith
  calc A1 ≤ Real.goldenRatio * F * (2 * k) * (2 * k - 1) / β ^ 2 := hA1
    _ < F * (1 - q) * Λ ^ 2 / β ^ 2 := by
        exact div_lt_div_of_pos_right hstep hβ2
    _ ≤ A0 * Λ ^ 2 / β ^ 2 := by
        gcongr
    _ = A0 * (Λ / β) ^ 2 := by rw [div_pow]; ring

end K3Atoms.DetEffConst
