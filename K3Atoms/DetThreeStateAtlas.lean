module

public import Mathlib
public import K3Atoms.DetThreeState

/-!
# The chamber atlas, the node, the singular points `n t₀` and the sectorial gluing lemma

Supports the companion paper on the cubic oscillator (in preparation): the exact parts of its
chamber atlas (the Picard–Fuchs lemma, the lemma on the local form at the node, the chamber
atlas), of the residues at the singular points `n t_j` and of its sectorial gluing lemma, whose
analytic inputs enter as hypotheses.

## Main results

* A1 (Picard–Fuchs): `pf_identity`: `2P₀′Q − P₀Q′ = 15Q² − Δ` in `R[x]` with `Q = x³ + ax + b`,
  `P₀ = 3x⁴ + 9ax² − 6bx + 4a²`, `Δ = 4a³ + 27b²` (`P = (2/15)P₀`).
* A2 (the variable at the node): `rc` (`r_c = 2/√27`), `rc_sq`, `rc_sq_lt`, `k0_pos`; `wvar`
  with `disc_eq_wvar` (`4 + 27ς² = 16w(1 − w)`), `varsigma_eq`, `hasDerivAt_wvar`, `dw_sq`
  (`(dw/dς)² = −27/16`), `disc_eq_zero_iff` (the nodes `±2i/√27`), `wvar_node`, `wvar_neg_node`,
  `im_wvar`; `pf_hypergeometric` (the chain rule: `(4 + 27ς²)f″ + (15/4)f = 0` for `f = g ∘ w`
  iff `w(1 − w)g″ = (5/36)g`); `z2_wvar` (`Z₂` in the variable `w`); `legendre` (the Wronskian
  identity `f₊Z₂(f₋) − f₋Z₂(f₊) = W/8`, `legendre_value`).
* A2′ (the Frobenius series at the node): `frobC` (the coefficients `cₙ` of `Φ`), `frobC_ode`
  (`w(1 − w)Φ″ = (5/36)Φ` coefficientwise), `frobC_pos`, `frobC_succ_le`
  (`c_{m+1} ≤ (m/(m+1))²c_m`), `frobC_tail` (`n²cₙ ≤ N²c_N`), `frobC_le_one`.
* A3 (Wronskian and constants at the node): `wronskian_zero` (`z₀z̄₁ − z₁z̄₀ = 8πi/5`),
  `alphaM_sq`, `betaP_div_alphaM` (`β₊/α₋ = −i/(2π)`), `wronskian_node`, `re_s_cut`,
  `chi_deriv_node`; `half_disc` (for `w = (1 + e^{iω})/2`: `|w| = cos(ω/2)`,
  `|1 − w| = sin(ω/2)`, `arg w = ω/2`, `arg(1 − w) = (ω − π)/2`).
* A4 (the circular triangle): `vertex_minus_I`, `vertex_e`, `circle_inter_line`,
  `circle_inter_imag`, `angle_minus_I`, `angle_e`, `arc_real_iff` (`J ∩ ℝ = {−1}`),
  `four_parts` (the images of `𝖳₋` under `s ↦ 1/s̄, −1/s, −s̄`); the periods at `(0, 1)`:
  `exp_third`, `exp_sixth_add` (`e^{iπ/6} + e^{5iπ/6} = i`), `swap_periods`, `basis_iff`,
  `im_half_period`, `im_half_period_ne`.
* A5 (the singular points `n t_j`, B14): `log_series` (the coefficients `ε(−1)^{n+1}/n` of
  `ε Log(1 + 𝔈)`), `residue_eq` (`−ε(−1)^{n+1}/(2πin) = (−1)ⁿε/(2πin)`), `residue_jump`,
  `residue_one`, `residue_slice`, `log_trunc` (`|Log(1 + x) − Σ_{n≤N}| ≤ 2|x|^{N+1}` for `|x| ≤ 1/2`),
  `binomial_minor` (`(1 + 𝔐)ⁿ − 1 = Σ binom(n, i)𝔐ⁱ`), `pole_pair_coef`.
* A6 (the sectorial gluing lemma): `GlueRays` (singular directions with gaps `≤ π`, period `2π`, sectors
  `GlueRays.sector`, half-planes `GlueRays.halfPlane`),
  `GlueRays.sector_inter` (`Σ_{j−1} ∩ Σ_j = P_{ϑ_j}`), `sector_opening`, `gaps_sum`,
  `rhoStar_bound`; the instances `threeStateRays` (via `glueIdx`) (`N = 4`, the rays `ψ_{m+1}, ψ_{m+2}, ψ_{m+4},
  ψ_{m+5}`) and `wallRays` (`N = 2`); `log_branch` (`exp D = (1 + E)^ε` with small `D`, `E` gives
  `D = ε Log(1 + E)`); `SectorialGlueHyp` (the analytic conclusions (b), (c) of
  the lemma as hypotheses) with `SectorialGlueHyp.jump` (`S₊ − S₋ = ε Log(1 + 𝔈)`) and
  `SectorialGlueHyp.jump_coeff` (its coefficients).

## What is assumed or not formalized

The analytic continuation and the boundary behaviour of `s = f₊/f₋` (the covering argument of
the chamber atlas), the identification of the periods with the loop integrals, the certified
level-set computation, the Borel–Laplace analysis of the sectorial gluing lemma (its conclusions (a)–(e)
appear in `SectorialGlueHyp` only through the lateral sums on the rays) and the local form of
the Borel transform at `n t_j`.
-/

@[expose] public section

open Complex Finset
open scoped Real ComplexConjugate

namespace K3Atoms.DetThreeStateAtlas

open K3Atoms.DetTSystem.StokesB

/-! ### A1. The Picard–Fuchs identity -/

open Polynomial in
/-- **The exact form behind the Picard–Fuchs equation**: with `Q = x³ + ax + b`,
`P₀ = 3x⁴ + 9ax² − 6bx + 4a²` and `Δ = 4a³ + 27b²`, `2P₀′Q − P₀Q′ = 15Q² − Δ`; that is,
`P′Q − (1/2)PQ′ = Q² − Δ/15` for `P = (2/15)P₀`, so `d(P Q^{−1/2})/dx = (Q² − Δ/15)Q^{−3/2}`.

Companion paper on the cubic oscillator: the Picard–Fuchs equation (a) -/
theorem pf_identity {R : Type*} [CommRing R] (a b : R) :
    2 * derivative (3 * X ^ 4 + 9 * C a * X ^ 2 - 6 * C b * X + 4 * C a ^ 2 : R[X]) *
        (X ^ 3 + C a * X + C b) -
      (3 * X ^ 4 + 9 * C a * X ^ 2 - 6 * C b * X + 4 * C a ^ 2) *
        derivative (X ^ 3 + C a * X + C b) =
      15 * (X ^ 3 + C a * X + C b) ^ 2 - C (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
    derivative_ofNat, derivative_pow]
  simp only [map_add, map_mul, map_pow, map_ofNat, Nat.cast_ofNat]
  ring

/-! ### A2. The variable at the node -/

/-- `r_c = 2/√27`, the modulus of the nodes `±ς_d = ±i r_c`. -/
noncomputable def rc : ℝ := 2 / √27

theorem rc_pos : 0 < rc := by unfold rc; positivity

theorem rc_sq : rc ^ 2 = 4 / 27 := by
  unfold rc; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `r_c² = 4/27 < 16/45`.

Companion paper on the cubic oscillator: level sets on the two-state chamber, proof -/
theorem rc_sq_lt : rc ^ 2 < 16 / 45 := by rw [rc_sq]; norm_num

/-- `k₀ = 1/(16 r_c) − (45/256) r_c > 0`.

Companion paper on the cubic oscillator: level sets on the two-state chamber, proof -/
theorem k0_pos : 0 < 1 / (16 * rc) - 45 / 256 * rc := by
  have h := rc_pos
  have h2 := rc_sq
  rw [sub_pos, lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * rc)]
  nlinarith

/-- The hypergeometric variable `w = 1/2 + iς/(2r_c)`.

Companion paper on the cubic oscillator: the chamber atlas, before the local form at the node -/
noncomputable def wvar (ς : ℂ) : ℂ := 1 / 2 + I * ς / (2 * (rc : ℂ))

theorem rc_ne : (rc : ℂ) ≠ 0 := ofReal_ne_zero.mpr rc_pos.ne'

theorem rc_sq' : (rc : ℂ) ^ 2 = 4 / 27 := by
  rw [← ofReal_pow, rc_sq]; push_cast; ring

/-- `4 + 27ς² = 16w(1 − w)`.

Companion paper on the cubic oscillator: the chamber atlas -/
theorem disc_eq_wvar (ς : ℂ) : 4 + 27 * ς ^ 2 = 16 * wvar ς * (1 - wvar ς) := by
  have h := rc_ne
  have hinv : ((rc : ℂ) ^ 2)⁻¹ = 27 / 4 := by rw [rc_sq']; norm_num
  have e : 16 * wvar ς * (1 - wvar ς) = 4 - 4 * I ^ 2 * ς ^ 2 * ((rc : ℂ) ^ 2)⁻¹ := by
    simp only [wvar]; field_simp; ring
  rw [e, hinv, I_sq]; ring

/-- `ς = −i r_c(2w − 1)`.

Companion paper on the cubic oscillator: the chamber atlas -/
theorem varsigma_eq (ς : ℂ) : ς = -I * rc * (2 * wvar ς - 1) := by
  have h := rc_ne
  simp only [wvar]
  field_simp
  ring_nf
  rw [I_sq]; ring

theorem hasDerivAt_wvar (ς : ℂ) : HasDerivAt wvar (I / (2 * rc)) ς := by
  have := ((hasDerivAt_id ς).const_mul I).div_const (2 * (rc : ℂ))
  have h2 := this.const_add (1 / 2)
  simp only [mul_one, id] at h2
  have e : wvar = fun x => 1 / 2 + I * x / (2 * (rc : ℂ)) := rfl
  rw [e]; exact h2

/-- `(dw/dς)² = −27/16`.

Companion paper on the cubic oscillator: the chamber atlas -/
theorem dw_sq : (I / (2 * (rc : ℂ))) ^ 2 = -27 / 16 := by
  have h := rc_ne
  rw [div_pow, mul_pow, I_sq, rc_sq']; norm_num

/-- The zeros of `4 + 27ς²` are the nodes `±2i/√27 = ±i r_c`.

Companion paper on the cubic oscillator: the chamber atlas -/
theorem disc_eq_zero_iff (ς : ℂ) :
    4 + 27 * ς ^ 2 = 0 ↔ ς = I * rc ∨ ς = -(I * rc) := by
  have h2 := rc_sq'
  have e : 4 + 27 * ς ^ 2 = 27 * ((ς - I * rc) * (ς + I * rc)) := by
    ring_nf; rw [I_sq, h2]; ring
  rw [e, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  norm_num

theorem wvar_node : wvar (I * rc) = 0 := by
  have h := rc_ne
  simp only [wvar]; field_simp; rw [I_sq]; ring

theorem wvar_neg_node : wvar (-(I * rc)) = 1 := by
  have h := rc_ne
  simp only [wvar]; field_simp; rw [I_sq]; ring

/-- `Im w = Re ς/(2r_c)`: `Re ς > 0` if and only if `Im w > 0`.

Companion paper on the cubic oscillator: the chamber atlas -/
theorem im_wvar (ς : ℂ) : (wvar ς).im = ς.re / (2 * rc) := by
  simp only [wvar]
  rw [show I * ς / (2 * (rc : ℂ)) = I * ς * ((2 * rc : ℝ) : ℂ)⁻¹ by push_cast; ring,
    ← ofReal_inv]
  simp [mul_comm]
  ring

theorem re_pos_iff (ς : ℂ) : 0 < ς.re ↔ 0 < (wvar ς).im := by
  rw [im_wvar]; exact (div_pos_iff_of_pos_right (by have := rc_pos; positivity)).symm

/-- **The Picard–Fuchs equation in the variable `w`**: for `f = g ∘ w` (with first and second
derivatives `g₁, g₂` of `g`), `f′ = (dw/dς) g₁(w)`, `f″ = −(27/16) g₂(w)`, and
`(4 + 27ς²)f″ + (15/4)f = 0` if and only if `w(1 − w)g₂(w) = (5/36)g(w)`.

Companion paper on the cubic oscillator: the chamber atlas -/
theorem pf_hypergeometric {g g₁ g₂ : ℂ → ℂ} (hg : ∀ z, HasDerivAt g (g₁ z) z)
    (hg₁ : ∀ z, HasDerivAt g₁ (g₂ z) z) (ς : ℂ) :
    HasDerivAt (fun x => g (wvar x)) (I / (2 * rc) * g₁ (wvar ς)) ς ∧
      HasDerivAt (fun x => I / (2 * rc) * g₁ (wvar x)) (-27 / 16 * g₂ (wvar ς)) ς ∧
      ((4 + 27 * ς ^ 2) * (-27 / 16 * g₂ (wvar ς)) + 15 / 4 * g (wvar ς) = 0 ↔
        wvar ς * (1 - wvar ς) * g₂ (wvar ς) = 5 / 36 * g (wvar ς)) := by
  refine ⟨?_, ?_, ?_⟩
  · have := (hg (wvar ς)).comp ς (hasDerivAt_wvar ς)
    rw [mul_comm]; exact this
  · have := ((hg₁ (wvar ς)).comp ς (hasDerivAt_wvar ς)).const_mul (I / (2 * (rc : ℂ)))
    simp only [Function.comp_def] at this
    convert this using 1
    rw [← dw_sq]; ring
  · rw [disc_eq_wvar]
    constructor
    · intro h; linear_combination (-1 / 27 : ℂ) * h
    · intro h; linear_combination (-27 : ℂ) * h

/-- **`Z₂` in the variable `w`**: if `(4 + 27ς²)f″ = −(15/4)f`, then
`Z₂ = f′/8 + (3/4)ς f″ = f′/8 − (45/256)ς f/(w(1 − w))`.

Companion paper on the cubic oscillator: level sets on the two-state chamber, proof -/
theorem z2_wvar {ς f f₁ f₂ : ℂ} (hw : wvar ς * (1 - wvar ς) ≠ 0)
    (hpf : (4 + 27 * ς ^ 2) * f₂ = -(15 / 4) * f) :
    f₁ / 8 + 3 / 4 * ς * f₂ = f₁ / 8 - 45 / 256 * ς * f / (wvar ς * (1 - wvar ς)) := by
  rw [disc_eq_wvar] at hpf
  have e : f₂ = -(15 / 4) * f / (16 * (wvar ς * (1 - wvar ς))) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hw)]; linear_combination hpf
  rw [e]; field_simp; ring

/-- **The Legendre-type identity**: for `Z₂(f) = f′/8 − κ f` (any `κ`) and two solutions with
Wronskian `W = f₊f₋′ − f₊′f₋`, `f₊Z₂(f₋) − f₋Z₂(f₊) = W/8`; with `W = 8πi/5` this is `πi/5`.

Companion paper on the cubic oscillator: the Picard–Fuchs equation, level sets on the two-state chamber -/
theorem legendre (fp fm fp' fm' κ : ℂ) :
    fp * (fm' / 8 - κ * fm) - fm * (fp' / 8 - κ * fp) = (fp * fm' - fp' * fm) / 8 := by ring

theorem legendre_value : (8 * π * I / 5 : ℂ) / 8 = π * I / 5 := by ring

/-! ### A2′. The Frobenius series `Φ` at the node -/

/-- The coefficients of `Φ(w) = Σ_{n ≥ 1} cₙwⁿ`: `c₀ = 0`, `c₁ = 1`,
`c_{m+1} = c_m(m − 1/6)(m − 5/6)/(m(m + 1))`.

Companion paper on the cubic oscillator: the Frobenius expansion at the node -/
def frobC : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 => frobC (n + 1) * ((n + 1 : ℚ) - 1 / 6) * ((n + 1 : ℚ) - 5 / 6) / ((n + 1) * (n + 2))

theorem frobC_succ {m : ℕ} (hm : 1 ≤ m) :
    frobC (m + 1) = frobC m * ((m : ℚ) - 1 / 6) * ((m : ℚ) - 5 / 6) / (m * (m + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [frobC]; push_cast; ring

/-- **`Φ` solves `w(1 − w)Φ″ = (5/36)Φ`** coefficientwise: the coefficient of `wᵐ` is
`(m + 1)m c_{m+1} − m(m − 1)c_m − (5/36)c_m = 0`.

Companion paper on the cubic oscillator: the Frobenius expansion at the node -/
theorem frobC_ode (m : ℕ) :
    (m + 1 : ℚ) * m * frobC (m + 1) - m * (m - 1) * frobC m - 5 / 36 * frobC m = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [frobC]
  · rw [frobC_succ hm]
    have : (m : ℚ) ≠ 0 := by positivity
    field_simp; ring

theorem frobC_pos {m : ℕ} (hm : 1 ≤ m) : 0 < frobC m := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [frobC]
    · rw [frobC_succ (by omega)]
      have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
      have := ih hn
      apply div_pos
      · apply mul_pos (mul_pos this (by linarith)) (by linarith)
      · positivity

/-- **`0 < c_{m+1} ≤ (m/(m + 1))² c_m`**, from `(m − 1/6)(m − 5/6)(m + 1) = m³ − (31/36)m + 5/36
≤ m³` for `m ≥ 1`.

Companion paper on the cubic oscillator: the tail of the Frobenius expansion at the node -/
theorem frobC_succ_le {m : ℕ} (hm : 1 ≤ m) :
    frobC (m + 1) ≤ ((m : ℚ) / (m + 1)) ^ 2 * frobC m := by
  rw [frobC_succ hm]
  have h1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hc := frobC_pos hm
  rw [div_pow, div_le_iff₀ (by positivity)]
  have key : ((m : ℚ) - 1 / 6) * ((m : ℚ) - 5 / 6) * (m + 1) ≤ (m : ℚ) ^ 3 := by nlinarith
  rw [show (m : ℚ) ^ 2 / (m + 1) ^ 2 * frobC m * (m * (m + 1)) =
    frobC m * (m ^ 3 / (m + 1)) by field_simp]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- `m² c_m` is non-increasing for `m ≥ 1`; so `c_n ≤ c_N N²/n²` for `n ≥ N ≥ 1` and
`c_n ≤ 1`.

Companion paper on the cubic oscillator: the tail of the Frobenius expansion at the node -/
theorem frobC_tail {N n : ℕ} (hN : 1 ≤ N) (hn : N ≤ n) :
    (n : ℚ) ^ 2 * frobC n ≤ (N : ℚ) ^ 2 * frobC N := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have h := frobC_succ_le (show 1 ≤ k by omega)
    have hk1 : (0 : ℚ) < k + 1 := by positivity
    calc ((k + 1 : ℕ) : ℚ) ^ 2 * frobC (k + 1) ≤ ((k + 1 : ℕ) : ℚ) ^ 2 *
          (((k : ℚ) / (k + 1)) ^ 2 * frobC k) := by
          apply mul_le_mul_of_nonneg_left h (by positivity)
      _ = (k : ℚ) ^ 2 * frobC k := by push_cast; field_simp
      _ ≤ _ := ih

theorem frobC_le_one {n : ℕ} (hn : 1 ≤ n) : frobC n ≤ 1 := by
  have h := frobC_tail le_rfl hn
  simp only [Nat.cast_one, one_pow, one_mul] at h
  have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have : frobC 1 = 1 := rfl
  rw [this] at h
  have : frobC n ≤ (n : ℚ) ^ 2 * frobC n :=
    le_mul_of_one_le_left (frobC_pos hn).le (by nlinarith)
  linarith

/-! ### A3. The Wronskian and the constants at the node -/

/-- **The Wronskian at `ς = 0`**: `z₀z̄₁ − z₁z̄₀ = 8πi/5`.

Companion paper on the cubic oscillator: the Picard–Fuchs equation (b) -/
theorem wronskian_zero : z0 * conj z1 - z1 * conj z0 = 8 * π * I / 5 := by
  have hB := beta_mul_B1
  have e1 := exp_three_quarter_mul_neg_quarter
  have e2 : exp (π / 4 * I) * conj (exp (3 * π / 4 * I)) = -I := by
    have := congrArg conj e1
    rw [map_mul, conj_exp_neg_quarter, conj_I] at this
    rw [mul_comm]; exact this
  simp only [z0, z1, map_mul, conj_ofReal, map_div₀, map_one, map_ofNat, conj_exp_quarter]
  have hB' : ((DetBetaBound.betaConst : ℝ) : ℂ) * (Bq (1 / 4) (1 / 2) : ℂ) = 8 * π / 5 := by
    rw [← ofReal_mul, hB]; push_cast; ring
  linear_combination I * hB'
    + ((DetBetaBound.betaConst : ℂ) * (Bq (1 / 4) (1 / 2) : ℂ) / 2) * e1
    - ((DetBetaBound.betaConst : ℂ) * (Bq (1 / 4) (1 / 2) : ℂ) / 2) * e2

/-- `α₋ = 2π r_c 3^{−1/4} e^{−3πi/4}`.

Companion paper on the cubic oscillator: the local form at the node -/
noncomputable def alphaM : ℂ := 2 * π * rc * ((3 : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) * exp (-(3 * π / 4) * I)

theorem rpow_quarter_sq : ((3 : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 = 1 / √3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow, one_div,
    ← Real.rpow_neg (by norm_num)]
  norm_num

theorem exp_neg_three_quarter_sq : exp (-(3 * π / 4) * I) ^ 2 = I := by
  rw [← exp_natCast_mul]
  have : ((2 : ℕ) : ℂ) * (-(3 * π / 4) * I) = (π / 2 * I) - 2 * π * I := by push_cast; ring
  rw [this, exp_sub, exp_two_pi_mul_I, div_one, exp_half_pi]

/-- `α₋² = i · 4π²r_c²/√3`.

Companion paper on the cubic oscillator: the local form at the node, proof -/
theorem alphaM_sq : alphaM ^ 2 = I * (4 * π ^ 2 * rc ^ 2 / √3 : ℝ) := by
  simp only [alphaM, mul_pow, exp_neg_three_quarter_sq, ← ofReal_pow, rpow_quarter_sq]
  push_cast; ring

theorem alphaM_ne : alphaM ≠ 0 := by
  intro h
  have := alphaM_sq
  rw [h, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at this
  rcases this with h | h
  · exact I_ne_zero h
  · rw [ofReal_eq_zero] at h
    have : 0 < 4 * π ^ 2 * rc ^ 2 / √3 := by have := rc_pos; have := Real.pi_pos; positivity
    linarith

/-- `β₊ = (4πr_c/9)/α₋` (from `β₊α₋ = 4πr_c/9`). -/
noncomputable def betaP : ℂ := (4 * π * rc / 9 : ℝ) / alphaM

/-- **`β₊/α₋ = −i/(2π)`**.

Companion paper on the cubic oscillator: the local form at the node -/
theorem betaP_div_alphaM : betaP / alphaM = -I / (2 * π) := by
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  have hrc : rc = 2 / (3 * √3) := by
    unfold rc; rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : rc * √3 = 2 / 3 := by rw [hrc]; field_simp
  have h2 : rc / √3 = 2 / 9 := by
    rw [div_eq_iff h3]; linear_combination (1 / 3 : ℝ) * (-rc * hs + √3 * h1)
  have hpos : 0 < rc := rc_pos
  have hr : (4 * π * rc / 9) / (4 * π ^ 2 * rc ^ 2 / √3) = 1 / (2 * π) := by
    rw [show 4 * π ^ 2 * rc ^ 2 / √3 = 4 * π ^ 2 * rc * (rc / √3) by ring, h2]
    have := Real.pi_pos
    field_simp
  rw [betaP, div_div, ← sq, alphaM_sq, div_mul_eq_div_div_swap, ← ofReal_div, hr]
  push_cast
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  rw [I_sq]; ring

/-- **The Wronskian relation at the node**: `(i/(2r_c)) · (36/5) · (4πr_c/9) = 8πi/5`.

Companion paper on the cubic oscillator: the local form at the node, proof -/
theorem wronskian_node : I / (2 * rc) * (36 / 5) * (4 * π * rc / 9) = 8 * π * I / 5 := by
  have h := rc_ne
  field_simp; ring

/-- **`Re s = 1/2` on the cut**: `(−i/(2π)) · (iπ) = 1/2`.

Companion paper on the cubic oscillator: the local form at the node -/
theorem re_s_cut : -I / (2 * π) * (I * π) = 1 / 2 := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp; rw [I_sq]; ring

/-- `dχ/dw` at the node: `(−2ir_c)(8πi/5) = 16πr_c/5`.

Companion paper on the cubic oscillator: the chamber atlas, proof, Step 4 -/
theorem chi_deriv_node : -2 * I * rc * (8 * π * I / 5) = 16 * π * rc / 5 := by
  ring_nf; rw [I_sq]; ring

/-- **The half-disc dictionary**: for `w = (1 + e^{iω})/2`, `0 < ω < π`,
`w = cos(ω/2)e^{iω/2}` and `1 − w = sin(ω/2)e^{i(ω−π)/2}`; hence `|w| = cos(ω/2)`,
`|1 − w| = sin(ω/2)`, `|w|² + |1 − w|² = 1`, `arg w = ω/2`, `arg(1 − w) = (ω − π)/2`.

Companion paper on the cubic oscillator: level sets on the two-state chamber, proof -/
theorem half_disc {ω : ℝ} (h0 : 0 < ω) (hπ : ω < π) :
    let w : ℂ := (1 + exp (ω * I)) / 2
    w = (Real.cos (ω / 2) : ℂ) * exp ((ω / 2 : ℝ) * I) ∧
      1 - w = (Real.sin (ω / 2) : ℂ) * exp (((ω - π) / 2 : ℝ) * I) ∧
      ‖w‖ = Real.cos (ω / 2) ∧ ‖1 - w‖ = Real.sin (ω / 2) ∧ ‖w‖ ^ 2 + ‖1 - w‖ ^ 2 = 1 ∧
      arg w = ω / 2 ∧ arg (1 - w) = (ω - π) / 2 := by
  intro w
  have hc : 0 < Real.cos (ω / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin (ω / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set θ : ℝ := ω / 2 with hθ
  have hE : exp (ω * I) = exp (θ * I) ^ 2 := by
    rw [← exp_natCast_mul, hθ]; push_cast; ring_nf
  have hsc := sin_sq_add_cos_sq (θ : ℂ)
  have e1 : w = (Real.cos θ : ℂ) * exp (θ * I) := by
    simp only [w]
    rw [hE, exp_mul_I, ofReal_cos]
    linear_combination (-1 / 2 : ℂ) * hsc + (sin (θ : ℂ) ^ 2 / 2) * I_sq
  have e2 : 1 - w = (Real.sin θ : ℂ) * exp (((ω - π) / 2 : ℝ) * I) := by
    have hm : exp (((ω - π) / 2 : ℝ) * I) = exp (θ * I) * -I := by
      rw [show (((ω - π) / 2 : ℝ) : ℂ) * I = θ * I + -(π / 2 * I) by rw [hθ]; push_cast; ring,
        exp_add, exp_neg, exp_half_pi, inv_I]
    simp only [w]
    rw [hm, hE, exp_mul_I, ofReal_sin]
    linear_combination (-1 / 2 : ℂ) * hsc + (sin (θ : ℂ) ^ 2 / 2) * I_sq
  have n1 : ‖w‖ = Real.cos θ := by
    rw [e1, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hc.le]
  have n2 : ‖1 - w‖ = Real.sin θ := by
    rw [e2, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hs.le]
  refine ⟨e1, e2, n1, n2, by rw [n1, n2, add_comm]; exact Real.sin_sq_add_cos_sq _, ?_, ?_⟩
  · rw [e1, arg_ofReal_mul hc, arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith
  · rw [e2, arg_ofReal_mul hs, arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith

/-! ### A4. The circular triangle and the periods at `(0, 1)` -/

theorem exp_third : exp (π / 3 * I) = 1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I := by
  rw [show (π : ℂ) / 3 * I = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

theorem norm_eq_one_iff (s : ℂ) : ‖s‖ = 1 ↔ s.re ^ 2 + s.im ^ 2 = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg s) two_ne_zero, ← normSq_eq_norm_sq,
    normSq_apply]
  constructor <;> intro h <;> nlinarith [h]

/-- The vertex `s(0) = −i`: on the unit circle and on `iℝ`.

Companion paper on the cubic oscillator: the chamber atlas (a) -/
theorem vertex_minus_I : ‖(-I : ℂ)‖ = 1 ∧ (-I : ℂ).re = 0 := by simp

/-- The vertex `s(∞) = e^{iπ/3}`: on the unit circle and on `Re s = 1/2`.

Companion paper on the cubic oscillator: the chamber atlas (a) -/
theorem vertex_e : ‖exp (π / 3 * I)‖ = 1 ∧ (exp (π / 3 * I)).re = 1 / 2 := by
  refine ⟨?_, by rw [exp_third]; simp⟩
  rw [show (π : ℂ) / 3 * I = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

/-- The unit circle meets the line `Re s = 1/2` exactly at `e^{±iπ/3}`.

Companion paper on the cubic oscillator: the chamber atlas -/
theorem circle_inter_line (s : ℂ) :
    (‖s‖ = 1 ∧ s.re = 1 / 2) ↔ s = exp (π / 3 * I) ∨ s = conj (exp (π / 3 * I)) := by
  have hc : conj (1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I) = 1 / 2 - ((√3 / 2 : ℝ) : ℂ) * I := by
    rw [map_add, map_mul, conj_ofReal, conj_I, map_div₀, map_one, map_ofNat]; ring
  rw [exp_third, hc, norm_eq_one_iff]
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, r = √3 / 2 ∧ r ^ 2 = 3 / 4 :=
    ⟨_, rfl, by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩
  rw [← hr]
  constructor
  · rintro ⟨h1, h2⟩
    have him : (s.im - r) * (s.im + r) = 0 := by rw [h2] at h1; nlinarith [h1, hr2]
    rcases mul_eq_zero.mp him with h | h
    · left; exact Complex.ext (by simp [h2]) (by simp; linarith)
    · right; exact Complex.ext (by simp [h2]) (by simp; linarith)
  · rintro (h | h) <;> subst h <;> simp <;> nlinarith [hr2]

/-- The unit circle meets `iℝ` exactly at `±i`.

Companion paper on the cubic oscillator: the chamber atlas -/
theorem circle_inter_imag (s : ℂ) : (‖s‖ = 1 ∧ s.re = 0) ↔ s = I ∨ s = -I := by
  rw [norm_eq_one_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have him : (s.im - 1) * (s.im + 1) = 0 := by rw [h2] at h1; nlinarith [h1]
    rcases mul_eq_zero.mp him with h | h
    · left; exact Complex.ext (by simp [h2]) (by simp; linarith)
    · right; exact Complex.ext (by simp [h2]) (by simp; linarith)
  · rintro (h | h) <;> subst h <;> simp

/-- The angle `π/2` at `−i` between `iℝ` (direction `i`) and the unit circle (tangent
`i · (−i) = 1`).

Companion paper on the cubic oscillator: the chamber atlas, the triangle -/
theorem angle_minus_I : arg (I / (I * -I)) = π / 2 := by
  rw [show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg], div_one, arg_I]

/-- The angle `π/3` at `e^{iπ/3}` between `Re s = 1/2` (direction `i`) and the unit circle
(tangent `i e^{iπ/3}`).

Companion paper on the cubic oscillator: the chamber atlas, the triangle -/
theorem angle_e : arg ((I * exp (π / 3 * I)) / I) = π / 3 := by
  rw [mul_div_cancel_left₀ _ I_ne_zero,
    show (π : ℂ) / 3 * I = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, arg_exp_mul_I,
    toIocMod_eq_self]
  constructor <;> linarith [Real.pi_pos]

/-- **The arc of `J` meets `ℝ` only at `−1`**: for `π/3 ≤ ϑ ≤ 3π/2`, `e^{iϑ}` is real iff
`ϑ = π`.

Companion paper on the cubic oscillator: the chamber atlas, proof, Step 6 -/
theorem arc_real_iff {ϑ : ℝ} (h1 : π / 3 ≤ ϑ) (h2 : ϑ ≤ 3 * π / 2) :
    (exp (ϑ * I)).im = 0 ↔ ϑ = π := by
  rw [exp_ofReal_mul_I_im]
  have e : Real.sin ϑ = -Real.sin (ϑ - π) := by rw [Real.sin_sub_pi, neg_neg]
  rw [e, neg_eq_zero, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]), sub_eq_zero]

/-- **The four parts of the lower half-plane**: if `Re s < 0`, `Im s < 0`, `|s| > 1` (the part
`𝖳₋`), then `1/s̄`, `−1/s`, `−s̄` lie in the other three parts cut out by the unit circle and
`iℝ`, all in the lower half-plane.

Companion paper on the cubic oscillator: the chamber atlas, proof, Step 6 -/
theorem four_parts {s : ℂ} (hre : s.re < 0) (him : s.im < 0) (hn : 1 < ‖s‖) :
    ((conj s)⁻¹.re < 0 ∧ (conj s)⁻¹.im < 0 ∧ ‖(conj s)⁻¹‖ < 1) ∧
      (0 < (-s⁻¹).re ∧ (-s⁻¹).im < 0 ∧ ‖-s⁻¹‖ < 1) ∧
      (0 < (-conj s).re ∧ (-conj s).im < 0 ∧ 1 < ‖-conj s‖) := by
  have hq : 0 < normSq s := by rw [normSq_pos]; rintro rfl; simp at hre
  have hninv : ‖s‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [inv_re, normSq_conj, conj_re]; exact div_neg_of_neg_of_pos hre hq
  · rw [inv_im, normSq_conj, conj_im, neg_neg]; exact div_neg_of_neg_of_pos him hq
  · rw [norm_inv, RCLike.norm_conj]; exact hninv
  · rw [neg_re, inv_re]; exact neg_pos.mpr (div_neg_of_neg_of_pos hre hq)
  · rw [neg_im, inv_im, neg_div, neg_neg]; exact div_neg_of_neg_of_pos him hq
  · rw [norm_neg, norm_inv]; exact hninv
  · rw [neg_re, conj_re]; linarith
  · rw [neg_im, conj_im, neg_neg]; exact him
  · rw [norm_neg, RCLike.norm_conj]; exact hn

/-- **The periods at `(0, 1)` add up**: `e^{iπ/6} + e^{5iπ/6} = i`, so
`Z₀(c₁) + Z₀(c₃) = 𝖯 i = Z₀(c₂)` for `Z₀(c_j) = 𝖯 e^{iπ(2j−1)/6}`.

Companion paper on the cubic oscillator: the three-state chamber, the classes -/
theorem exp_sixth_add : exp (π / 6 * I) + exp (5 * π / 6 * I) = I := by
  rw [show (π : ℂ) / 6 * I = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring,
    show 5 * (π : ℂ) / 6 * I = ((π - π / 6 : ℝ) : ℂ) * I by push_cast; ring,
    exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast; ring

/-- `Im(½𝖯e^{iπ/6}) = 𝖯/4`.

Companion paper on the cubic oscillator: triangulations and windows in the three-state chamber, proof (the base point) -/
theorem im_half_period (P : ℝ) : (((P / 2 : ℝ) : ℂ) * exp (π / 6 * I)).im = P / 4 := by
  rw [show (π : ℂ) / 6 * I = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring, im_ofReal_mul,
    exp_ofReal_mul_I_im, Real.sin_pi_div_six]
  ring

/-- `Im(±½𝖯e^{±iπ/6}) + (𝖯/2)ℤ ∌ 0`: the phase `0` is saddle-free at `(0, 1)`.

Companion paper on the cubic oscillator: triangulations and windows in the three-state chamber, proof (the base point) -/
theorem im_half_period_ne {P : ℝ} (hP : 0 < P) (k : ℤ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    σ * (P / 4) + k * (P / 2) ≠ 0 := by
  intro h
  have : P * (σ + 2 * k) = 0 := by linear_combination 4 * h
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · have : (σ + 2 * k : ℤ) = 0 := by exact_mod_cast h'
    omega

/-- The symmetry `Z ↦ −Z̄` with `Z₀(c₃) = −conj Z₀(c₁)` sends `mc₁ + nc₃` to `nc₁ + mc₃`.

Companion paper on the cubic oscillator: triangulations and windows in the three-state chamber, proof -/
theorem swap_periods (Z₁ Z₃ : ℂ) (h : Z₃ = -conj Z₁) (m n : ℤ) :
    -conj ((m : ℂ) * Z₁ + n * Z₃) = n * Z₁ + m * Z₃ := by
  subst h
  simp only [map_add, map_mul, map_intCast, map_neg, conj_conj]
  ring

/-- `mc₁ + nc₃` and `nc₁ + mc₃` form a basis of `ℤ²` (determinant `m² − n² = ±1`) only for
`(m, n) ∈ {(±1, 0), (0, ±1)}`.

Companion paper on the cubic oscillator: triangulations and windows in the three-state chamber, proof -/
theorem basis_iff (m n : ℤ) :
    (m ^ 2 - n ^ 2 = 1 ∨ m ^ 2 - n ^ 2 = -1) ↔
      (m = 1 ∧ n = 0) ∨ (m = -1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨ (m = 0 ∧ n = -1) := by
  constructor
  · rintro (h | h)
    · have h' : (m - n) * (m + n) = 1 := by linear_combination h
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · have h' : (m - n) * (m + n) = -1 := by linear_combination h
      rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ### A5. The singular points `n t_j` -/

/-- **The coefficients of the jump**: `ε Log(1 + 𝔈) = Σ_{n ≥ 1} ε(−1)^{n+1}𝔈ⁿ/n` for
`|𝔈| < 1`; the term `𝔈ⁿ ∼ e^{−n t_j v}` produces the singular point `n t_j`.

Companion paper on the cubic oscillator: sectorial gluing (e), the singular points n t₀ -/
theorem log_series (ε : ℂ) {E : ℂ} (hE : ‖E‖ < 1) :
    HasSum (fun n : ℕ => ε * ((-1) ^ (n + 1) / n) * E ^ n) (ε * log (1 + E)) := by
  have := (hasSum_taylorSeries_log hE).mul_left ε
  convert this using 1; funext n; ring

/-- The residue at `n t_j` attached to the coefficient `ε(−1)^{n+1}/n`: the pole term
`−ε(−1)^{n+1}/(2πin) · 1/(s − n t_j)` of the local form of the gluing lemma. -/
noncomputable def residue (ε : ℂ) (n : ℕ) : ℂ := -ε * ((-1) ^ (n + 1) / n) / (2 * π * I)

/-- **The residue at `n t_j` is `(−1)ⁿε/(2πin)`**.

Companion paper on the cubic oscillator: sectorial gluing (e), the singular points n t₀ (b) -/
theorem residue_eq (ε : ℂ) {n : ℕ} (hn : n ≠ 0) :
    residue ε n = (-1) ^ n * ε / (2 * π * I * n) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [residue, pow_succ]
  field_simp

/-- The pole term and the jump: `−2πi` times the residue is the coefficient `ε(−1)^{n+1}/n` of
`𝔈ⁿ` in the jump (the contour around `n t_j` between the two lateral sums).

Companion paper on the cubic oscillator: sectorial gluing (e) -/
theorem residue_jump (ε : ℂ) (n : ℕ) :
    -(2 * π * I) * residue ε n = ε * ((-1) ^ (n + 1) / n) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [residue]
  field_simp

/-- For `n = 1` the residue is `−ε/(2πi)`: the Stokes constant is `ε`.

Companion paper on the cubic oscillator: sectorial gluing (e) -/
theorem residue_one (ε : ℂ) : residue ε 1 = -ε / (2 * π * I) := by
  simp only [residue]; norm_num

/-- On the slice: `((−1)^{n+1}/n) · (1/(2πi)) · (−1) = (−1)ⁿ/(2πin)`, the residue of
`(−1)^{n+1}/n · p_n(s)` at `s = nβ` (`p_n ∋ (1/(2πi))(nβ − s)^{−1}`).

Companion paper on the cubic oscillator: the singular points n t₀ (a) -/
theorem residue_slice {n : ℕ} (hn : n ≠ 0) :
    (-1) ^ (n + 1) / n * (1 / (2 * π * I)) * (-1) = ((-1) ^ n / (2 * π * I * n) : ℂ) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [pow_succ]; field_simp

/-- **The truncated logarithm**: `|Log(1 + x) − Σ_{n ≤ N}(−1)^{n+1}xⁿ/n| ≤ 2|x|^{N+1}` for
`|x| ≤ 1/2`.

Companion paper on the cubic oscillator: sectorial gluing, proof -/
theorem log_trunc (N : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) :
    ‖log (1 + x) - logTaylor (N + 1) x‖ ≤ 2 * ‖x‖ ^ (N + 1) := by
  have hx1 : ‖x‖ < 1 := by linarith
  refine (norm_log_sub_logTaylor_le N hx1).trans ?_
  have h2 : (1 - ‖x‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hp : 0 ≤ ‖x‖ ^ (N + 1) := by positivity
  have hN : (1 : ℝ) ≤ N + 1 := by have := N.cast_nonneg (α := ℝ); linarith
  calc ‖x‖ ^ (N + 1) * (1 - ‖x‖)⁻¹ / (N + 1) ≤ ‖x‖ ^ (N + 1) * (1 - ‖x‖)⁻¹ := by
        apply div_le_self (by have : 0 < 1 - ‖x‖ := by linarith
                              positivity) hN
    _ ≤ ‖x‖ ^ (N + 1) * 2 := mul_le_mul_of_nonneg_left h2 hp
    _ = 2 * ‖x‖ ^ (N + 1) := by ring

/-- **The minors at `n t_j`**: `(1 + 𝔐)ⁿ − 1 = Σ_{i=1}^n binom(n, i)𝔐ⁱ` in any commutative
ring (in the convolution algebra this is `m_n = Σ binom(n, i) m^{*i}`).

Companion paper on the cubic oscillator: sectorial gluing (e) -/
theorem binomial_minor {R : Type*} [CommRing R] (M : R) (n : ℕ) :
    (1 + M) ^ n - 1 = ∑ i ∈ Finset.range n, (n.choose (i + 1) : R) * M ^ (i + 1) := by
  rw [add_comm, add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **A pair of singular points `±t` with opposite Stokes constants**: the pole terms combine to
`(ε/(2πi))(1/(t − s) + 1/(t + s))`, whose `s^{2k}` coefficient is `ε/(πi t^{2k+1})`
(`DetTSystem.StokesB.poleCoef_even`).

Companion paper on the cubic oscillator: the Stokes jumps in the three-state chamber (v), proof -/
theorem pole_pair_coef (ε t s : ℂ) (k : ℕ) :
    ε / (2 * π * I) * (1 / (t - s)) + (-ε) / (2 * π * I) * (1 / (-t - s)) =
        ε / (2 * π * I) * (1 / (t - s) + 1 / (t + s)) ∧
      ε * poleCoef t (2 * k) = ε / (π * I * t ^ (2 * k + 1)) := by
  refine ⟨?_, by rw [poleCoef_even]; ring⟩
  rw [show -t - s = -(t + s) by ring, div_neg]; ring

/-! ### A6. The sectorial gluing lemma the sectorial gluing lemma -/

/-- **The singular directions of the sectorial gluing lemma**: `ϑ_j` strictly increasing with
`ϑ_{j+N} = ϑ_j + 2π` and gaps `ϑ_{j+1} − ϑ_j ≤ π`.

Companion paper on the cubic oscillator: sectorial gluing -/
structure GlueRays where
  /-- The number of singular directions in a period. -/
  N : ℕ
  two_le : 2 ≤ N
  /-- The singular directions. -/
  ϑ : ℤ → ℝ
  mono : StrictMono ϑ
  period : ∀ j, ϑ (j + N) = ϑ j + 2 * π
  gap_le : ∀ j, ϑ (j + 1) - ϑ j ≤ π

namespace GlueRays

variable (R : GlueRays)

/-- The sector `Σ_j = {−ϑ_{j+1} − π/2 < arg v < −ϑ_j + π/2}` (as an interval of `arg v`). -/
noncomputable def sector (j : ℤ) : Set ℝ := Set.Ioo (-R.ϑ (j + 1) - π / 2) (-R.ϑ j + π / 2)

/-- The half-plane `P_{ϑ_j}(0) = {|arg v + ϑ_j| < π/2}`. -/
noncomputable def halfPlane (j : ℤ) : Set ℝ := Set.Ioo (-R.ϑ j - π / 2) (-R.ϑ j + π / 2)

/-- **`Σ_{j−1} ∩ Σ_j = P_{ϑ_j}(0)`**.

Companion paper on the cubic oscillator: sectorial gluing -/
theorem sector_inter (j : ℤ) : R.sector (j - 1) ∩ R.sector j = R.halfPlane j := by
  have a := R.mono (show j - 1 < j by omega)
  have b := R.mono (show j < j + 1 by omega)
  ext x
  simp only [sector, halfPlane, sub_add_cancel, Set.mem_inter_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h4⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith, h2⟩

/-- The sector `Σ_j` has opening `π + g_j ≤ 2π`.

Companion paper on the cubic oscillator: sectorial gluing -/
theorem sector_opening (j : ℤ) :
    (-R.ϑ j + π / 2) - (-R.ϑ (j + 1) - π / 2) = π + (R.ϑ (j + 1) - R.ϑ j) ∧
      π + (R.ϑ (j + 1) - R.ϑ j) ≤ 2 * π :=
  ⟨by ring, by linarith [R.gap_le j]⟩

/-- The gaps over a period sum to `2π`.

Companion paper on the cubic oscillator: sectorial gluing -/
theorem gaps_sum (j : ℤ) :
    ∑ i ∈ Finset.range R.N, (R.ϑ (j + (i + 1 : ℕ)) - R.ϑ (j + i)) = 2 * π := by
  rw [Finset.sum_range_sub (fun i : ℕ => R.ϑ (j + i)) R.N]
  simp [R.period]

end GlueRays

/-- **The radius `ρ_*`**: for `C ≥ 1`, `κ > 0` and `ρ ≥ log(2C)/κ`, `C e^{−κρ} ≤ 1/2`
(Step G1: `|𝔈_j| ≤ 1/2` where `Re(e^{iϑ_j}v) ≥ ρ_*`).

Companion paper on the cubic oscillator: sectorial gluing, proof, Step G1 -/
theorem rhoStar_bound {C κ ρ : ℝ} (hC : 1 ≤ C) (hκ : 0 < κ) (hρ : Real.log (2 * C) / κ ≤ ρ) :
    C * Real.exp (-κ * ρ) ≤ 1 / 2 := by
  have h1 : Real.log (2 * C) ≤ κ * ρ := by have := (div_le_iff₀ hκ).mp hρ; linarith
  have h2 : Real.exp (-κ * ρ) ≤ (2 * C)⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * C), ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  calc C * Real.exp (-κ * ρ) ≤ C * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = 1 / 2 := by field_simp

/-- The index pattern `1, 2, 4, 5, 7, 8, 10, 11, …` of the singular directions of the series of
`c_m` (relative to `m`). -/
def glueIdx (j : ℤ) : ℤ := 6 * (j / 4) + j % 4 + 1 + (j % 4) / 2

theorem glueIdx_values : glueIdx 0 = 1 ∧ glueIdx 1 = 2 ∧ glueIdx 2 = 4 ∧ glueIdx 3 = 5 := by
  decide

/-- **The rays of the three-state Stokes theorem** as an instance of the sectorial gluing lemma with `N = 4`:
`(ϑ₀, ϑ₁, ϑ₂, ϑ₃) = (ψ_{m+1}, ψ_{m+2}, ψ_{m+4}, ψ_{m+5})`, `ϑ₄ = ψ_{m+7} = ϑ₀ + 2π`.

Companion paper on the cubic oscillator: the Stokes jumps in the three-state chamber, proof -/
noncomputable def threeStateRays (D : K3Atoms.DetThreeState.ThreeStateData) (m : ℤ) :
    GlueRays where
  N := 4
  two_le := by norm_num
  ϑ j := D.ψ (m + glueIdx j)
  mono := strictMono_int_of_lt_succ fun j =>
    D.ψ_strictMono (show m + glueIdx j < m + glueIdx (j + 1) by simp only [glueIdx]; omega)
  period j := by
    have e : m + glueIdx (j + (4 : ℕ)) = m + glueIdx j + 3 * 2 := by
      simp only [glueIdx]; push_cast; omega
    rw [e, D.ψ_add_mul_three]; push_cast; ring
  gap_le j := by
    have h1 : glueIdx (j + 1) - glueIdx j ≤ 2 := by simp only [glueIdx]; omega
    have h2 : m + glueIdx j < m + glueIdx (j + 1) := by simp only [glueIdx]; omega
    have h3 := D.ψ_add_three (m + glueIdx j)
    have h4 := D.ψ_strictMono.monotone (show m + glueIdx (j + 1) ≤ m + glueIdx j + 3 by omega)
    linarith

/-- **The rays on the wall** (the wall theorem): `N = 2`, `ϑ₀ = A − π`, `ϑ₁ = A`, gaps `π`.

Companion paper on the cubic oscillator: the Stokes data on a wall, proof -/
noncomputable def wallRays (A : ℝ) : GlueRays where
  N := 2
  two_le := le_rfl
  ϑ j := A - π + j * π
  mono a b h := by
    have : (a : ℝ) < b := by exact_mod_cast h
    nlinarith [Real.pi_pos]
  period j := by push_cast; ring
  gap_le j := by push_cast; linarith

/-- **The logarithm in the gluing lemma**: if `exp D = (1 + E)^ε` with `|E| ≤ 1/2` and
`|D| + (3/4)|ε| < 2π`, then `D = ε Log(1 + E)` (principal branch).

Companion paper on the cubic oscillator: sectorial gluing, proof -/
theorem log_branch {D E : ℂ} {ε : ℤ} (hE : ‖E‖ ≤ 1 / 2) (hD : ‖D‖ + |(ε : ℝ)| * (3 / 4) < 2 * π)
    (h : exp D = (1 + E) ^ ε) : D = ε * log (1 + E) := by
  have hE1 : 1 + E ≠ 0 := by
    intro h0
    have : E = -1 := by linear_combination h0
    rw [this] at hE; norm_num at hE
  have hL : ‖log (1 + E)‖ ≤ 3 / 4 := by
    have := norm_log_one_add_half_le_self hE; linarith
  have e : (1 + E) ^ ε = exp (ε * log (1 + E)) := by
    rw [exp_intCast_mul, exp_log hE1]
  rw [e, exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hk0 : k = 0 := by
    have hn : ‖(k : ℂ) * (2 * π * I)‖ = |(k : ℝ)| * (2 * π) := by
      rw [norm_mul, norm_intCast]
      simp [abs_of_pos Real.pi_pos]
    have hb : ‖(k : ℂ) * (2 * π * I)‖ ≤ ‖D‖ + |(ε : ℝ)| * (3 / 4) := by
      have : (k : ℂ) * (2 * π * I) = D - ε * log (1 + E) := by rw [hk]; ring
      rw [this]
      calc ‖D - ε * log (1 + E)‖ ≤ ‖D‖ + ‖(ε : ℂ) * log (1 + E)‖ := norm_sub_le _ _
        _ ≤ ‖D‖ + |(ε : ℝ)| * (3 / 4) := by
          rw [norm_mul, norm_intCast]
          gcongr
    have : |(k : ℝ)| < 1 := by
      have := hb.trans_lt hD
      rw [hn] at this
      have hp := Real.pi_pos
      nlinarith
    have : |k| < 1 := by exact_mod_cast this
    rw [abs_lt] at this; omega
  rw [hk, hk0]; simp

/-- **The analytic conclusions of the sectorial gluing lemma as hypotheses**: sectorial functions `G_j`
related across the rays by `exp(G_j − G_{j−1}) = (1 + 𝔈_j)^{ε_j}` (hypothesis (G2)), with the
smallness on the rays that holds for `|v|` large, and lateral Borel sums `S_{ϑ_j ± 0}` equal to
`G_j`, `G_{j−1}` on the ray (conclusions (b), (c) of the lemma, from the Borel–Laplace analysis).

Companion paper on the cubic oscillator: sectorial gluing -/
structure SectorialGlueHyp (R : GlueRays) where
  /-- The Stokes constants `ε_j`. -/
  ε : ℤ → ℤ
  ε_period : ∀ j, ε (j + R.N) = ε j
  /-- The sectorial functions `G_j`. -/
  G : ℤ → ℂ → ℂ
  /-- The exponentially small functions `𝔈_j`. -/
  E : ℤ → ℂ → ℂ
  /-- The lateral sums `S_{ϑ_j + 0}`. -/
  Splus : ℤ → ℂ → ℂ
  /-- The lateral sums `S_{ϑ_j − 0}`. -/
  Sminus : ℤ → ℂ → ℂ
  /-- The points `v` of the ray `arg v = −ϑ_j` with `|v|` large. -/
  ray : ℤ → Set ℂ
  lateral_plus : ∀ j, ∀ v ∈ ray j, Splus j v = G j v
  lateral_minus : ∀ j, ∀ v ∈ ray j, Sminus j v = G (j - 1) v
  exp_diff : ∀ j, ∀ v ∈ ray j, exp (G j v - G (j - 1) v) = (1 + E j v) ^ ε j
  small_E : ∀ j, ∀ v ∈ ray j, ‖E j v‖ ≤ 1 / 2
  small_G : ∀ j, ∀ v ∈ ray j, ‖G j v - G (j - 1) v‖ + |(ε j : ℝ)| * (3 / 4) < 2 * π

namespace SectorialGlueHyp

variable {R : GlueRays} (H : SectorialGlueHyp R)

/-- **The jump** (the sectorial gluing lemma (c)): `S_{ϑ_j+0} − S_{ϑ_j−0} = ε_j Log(1 + 𝔈_j)` on the ray.

Companion paper on the cubic oscillator: sectorial gluing (c) -/
theorem jump (j : ℤ) {v : ℂ} (hv : v ∈ H.ray j) :
    H.Splus j v - H.Sminus j v = H.ε j * log (1 + H.E j v) := by
  rw [H.lateral_plus j v hv, H.lateral_minus j v hv]
  exact log_branch (H.small_E j v hv) (H.small_G j v hv) (H.exp_diff j v hv)

/-- **The coefficients of the jump and the residues at `n t_j`**: the jump is
`Σ_n ε_j(−1)^{n+1}𝔈_jⁿ/n`, and each coefficient is `−2πi` times `residue ε_j n`
`= (−1)ⁿε_j/(2πin)`.

Companion paper on the cubic oscillator: sectorial gluing (c), (e) -/
theorem jump_coeff (j : ℤ) {v : ℂ} (hv : v ∈ H.ray j) :
    HasSum (fun n : ℕ => -(2 * π * I) * residue (H.ε j) n * H.E j v ^ n)
      (H.Splus j v - H.Sminus j v) := by
  rw [H.jump j hv]
  have hE : ‖H.E j v‖ < 1 := by linarith [H.small_E j v hv]
  have := log_series (H.ε j : ℂ) hE
  convert this using 1
  funext n
  rw [residue_jump]

end SectorialGlueHyp

end K3Atoms.DetThreeStateAtlas
