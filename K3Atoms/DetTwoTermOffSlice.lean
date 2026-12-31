module

public import Mathlib
public import K3Atoms.DetOffSlice
public import K3Atoms.DetTwoTerm

/-!
# The two-term formula off the symmetric slice: the exact, finite parts

Supports the companion paper on the cubic oscillator (in preparation), on the spectral
determinant `D(a, b; ħ)` of the
deformed cubic oscillator off the slice `b = 0`, a case v3 leaves open (v3: beyond (cf.
thm:det-twoterm, l. 7622; rem:det-b-scope, l. 9130)). The analytic inputs (the single-strip
asymptotics of Theorem `thm:det-lg-b` at the rotated points, the window membership, Rouché) are
hypotheses; everything below is exact algebra, phase bookkeeping, or real inequalities.

The statements of the companion paper referred to are its lemma on rotated diagonals, its window
lemma, its two-term theorem and its corollary on the three chambers near the slice, its
proposition on the edges of the chambers and its corollary on zeros at fixed `b`.

## Main definitions

* `dB D p = e^{−κ₀} D(p)` on `ℂ²`; `SibuyaCauchyB.d j p = dB D (ρ^j p)` with
  `ρ = sig : (a,b) ↦ (ω⁻²a, ω⁻³b)`, and `SibuyaCauchyB.dz p : ZMod 5 → ℂ`;
* `brk q σ y v j k p`: the Wronskian `[jk] = W[y_j, y_k]` from Cauchy data at `x = 0`;
* `LGRot S p`: the single-strip inputs `d_j = exp(Z_j + r_j)` at some of the rotated points;
* `Qcub x a b = x³ + a x + b`.

## Main results

* C1: `SibuyaCauchyB.dn_tsystem` (`d_j d_{j+1} = 1 + d_{j+3}`, the rotated `T`-system of the companion paper),
  `d_add_five`, `dz_tsystem` (on `ZMod 5`), `chamber_reindex` (`e_n e_{n+2} = 1 + e_{n+1}` for
  `e_n = d_{3n}`);
* C2: `chamber_F3`, `chamber_F4`, `chamber_F1`, `chamber_zero_F3`, `chamber_zero_F1`;
  the Wronskians: `brk_plucker`, `brk_adj`, `brk_diag` (the lemma on rotated diagonals (a), first
  identity), `brk_zero_three`, `SibuyaCauchyB.crossRatio` (`[01][23]/([03][12]) = e^{κ₀}/D(ρ³p)`),
  `neg_omega_sq_mul_w`;
* C3: `SibuyaCauchyB.twoterm_F3`, `twoterm_F4`, `threeterm_F1`, `twoterm_lead`,
  `rho_lt_one`, `eq_zero_iff_F3`, `eq_zero_iff_F3_log`, and `LGRot.F3`, `LGRot.F4`, `LGRot.F1`;
* C4: `exp_rot_nu_int`, `exp_two_pi_nu`, `sign_odd_rep`, `exp_two_pi_nu_one`, `exp_hbar_rot`,
  `circuit`;
* C5: `sig_iterate`, `Qcub_pullback`, `Qcub_neg`;
* C6: `window_F3`, `window_F4`, `window_F1`, `F3_Ahat_lt`, `inside_F3`, `edge_A`, `edge_B`,
  `cover`, `slice_F3`, `slice_F4`, `slice_F1`, `slice_single`, `offset_even`, `offset_odd`;
* C7: `count_half`, `count_half_eq_round`;
* C8: `not_tendsto_one_add_of_norm`, `edge_failure`.

## What is assumed

The single-strip asymptotics (Theorem `thm:det-lg-b`(i)/(ii) at the rotated points) enter as
the equations `d_j = exp(Z_j + r_j)` or `d_j = e^{Z_j}(1 + ϱ_j)`; the window membership
`ρ^j(a,b) ∈ 𝓡` and the identification of the periods (the window lemma near the slice) are not
formalized, only their real-inequality and phase parts. In C8 the convergence statements along
the edge rays are hypotheses.
-/

@[expose] public section

open Complex Finset Filter Topology K3Atoms.SpecialValues
open scoped Real

namespace K3Atoms.DetTSystem

/-! ### C1. The rotated `T`-system in `d`-form -/

/-- `d(p) = e^{−κ₀} D(p)` on `ℂ²`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
noncomputable def dB (D : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ := exp (-kappa0) * D p

theorem D_eq_exp_kappa0_mul_dB (D : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : D p = exp kappa0 * dB D p := by
  rw [dB, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- The normalisation of the `T`-system at one point:
`D(x)D(ρx) = 4e₁₀² + 2e₁₀ D(ρ³x)` gives `d(x)d(ρx) = 1 + d(ρ³x)`.

v3: beyond (cf. rem:det-b-scope, l. 9130; lem:det-tsystem, l. 7579) -/
theorem dB_tsystem_of {D : ℂ × ℂ → ℂ} {x : ℂ × ℂ}
    (h : D x * D (sig x) = 4 * e10 ^ 2 + 2 * e10 * D (sig (sig (sig x)))) :
    dB D x * dB D (sig x) = 1 + dB D (sig (sig (sig x))) := by
  simp only [dB, exp_neg_kappa0]
  linear_combination (e10 ^ 38 / 4) * h
    + (e10 ^ 20 + 1 + e10 ^ 19 * D (sig (sig (sig x))) / 2) * e10_pow_twenty

theorem sig_iterate_five (p : ℂ × ℂ) : sig^[5] p = p := sig_five p

/-- `ρ^j(a, b) = (ω^{−2j}a, ω^{−3j}b)`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
theorem sig_iterate (j : ℕ) (p : ℂ × ℂ) :
    sig^[j] p = ((ω⁻¹ ^ 2) ^ j * p.1, (ω⁻¹ ^ 3) ^ j * p.2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [sig, pow_succ']
    ext <;> simp only <;> ring

namespace SibuyaCauchyB

variable (S : SibuyaCauchyB)

/-- The `T`-system of Remark `rem:det-b-scope`(a) in terms of `ρ = sig`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
theorem tsystem_sig (x : ℂ × ℂ) :
    S.D x * S.D (sig x) = 4 * e10 ^ 2 + 2 * e10 * S.D (sig (sig (sig x))) := by
  rw [sig_three]; exact S.tsystem x

/-- `d_j(p) = e^{−κ₀} D(ρ^j p)`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
noncomputable def d (j : ℕ) (p : ℂ × ℂ) : ℂ := dB S.D (sig^[j] p)

theorem d_zero (p : ℂ × ℂ) : S.d 0 p = dB S.D p := rfl

theorem D_eq_d_zero (p : ℂ × ℂ) : S.D p = exp kappa0 * S.d 0 p :=
  D_eq_exp_kappa0_mul_dB _ _

/-- **C1, the rotated `T`-system** (the companion paper's rotated `T`-system): `d_j d_{j+1} = 1 + d_{j+3}`.

v3: beyond (cf. rem:det-b-scope, l. 9130; thm:det-twoterm, l. 7622) -/
theorem dn_tsystem (j : ℕ) (p : ℂ × ℂ) : S.d j p * S.d (j + 1) p = 1 + S.d (j + 3) p := by
  have h := dB_tsystem_of (S.tsystem_sig (sig^[j] p))
  simp only [d]
  rw [Function.iterate_succ_apply', show j + 3 = ((j + 1) + 1) + 1 from rfl,
    Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact h

/-- `ρ⁵ = id`: `d_{j+5} = d_j`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
theorem d_add_five (j : ℕ) (p : ℂ × ℂ) : S.d (j + 5) p = S.d j p := by
  simp only [d]
  rw [Function.iterate_add_apply, sig_iterate_five]

theorem d_mod (j : ℕ) (p : ℂ × ℂ) : S.d j p = S.d (j % 5) p := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases lt_or_ge j 5 with hj | hj
    · rw [Nat.mod_eq_of_lt hj]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [S.d_add_five, ih i (by omega), Nat.add_mod_right]

/-- `d` indexed by `ℤ/5`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
noncomputable def dz (p : ℂ × ℂ) (j : ZMod 5) : ℂ := S.d j.val p

/-- **C1 on `ℤ/5`**: `d_j d_{j+1} = 1 + d_{j+3}` for `j ∈ ℤ/5`.

v3: beyond (cf. rem:det-b-scope, l. 9130; thm:det-twoterm, l. 7622) -/
theorem dz_tsystem (p : ℂ × ℂ) (j : ZMod 5) :
    S.dz p j * S.dz p (j + 1) = 1 + S.dz p (j + 3) := by
  fin_cases j
  · exact S.dn_tsystem 0 p
  · exact S.dn_tsystem 1 p
  · have := S.dn_tsystem 2 p
    rw [S.d_mod 5] at this; exact this
  · have := S.dn_tsystem 3 p
    rw [S.d_mod 6] at this; exact this
  · have := S.dn_tsystem 4 p
    rw [S.d_mod 5, S.d_mod 7] at this; exact this

end SibuyaCauchyB

/-! ### C2. Chamber algebra on `ℤ/5` -/

section Chamber

variable {K : Type*} [Field K] {d : ZMod 5 → K}

/-- **C1, reindexing**: `e_n = d_{3n}` satisfies the standard `A₂` recurrence
`e_n e_{n+2} = 1 + e_{n+1}` (as `3·2 ≡ 1 mod 5`).

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
theorem chamber_reindex (hd : ∀ j, d j * d (j + 1) = 1 + d (j + 3)) (n : ZMod 5) :
    d (3 * n) * d (3 * (n + 2)) = 1 + d (3 * (n + 1)) := by
  have h6 : (6 : ZMod 5) = 1 := by decide
  rw [show 3 * (n + 2) = 3 * n + 1 by linear_combination h6,
    show 3 * (n + 1) = 3 * n + 3 by ring]
  exact hd _

/-- **Chamber `{e₀₃, e₁₃}`** (`F₃`): `d₀ = (1 + d₃)/d₁`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem chamber_F3 (hd : ∀ j, d j * d (j + 1) = 1 + d (j + 3)) (h1 : d 1 ≠ 0) :
    d 0 = (1 + d 3) / d 1 := by
  have := hd 0
  rw [zero_add, zero_add] at this
  rw [eq_div_iff h1, this]

/-- **Chamber `{e₁₄, e₂₄}`** (`F₄`): `d₀ = (1 + d₂)/d₄`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem chamber_F4 (hd : ∀ j, d j * d (j + 1) = 1 + d (j + 3)) (h4 : d 4 ≠ 0) :
    d 0 = (1 + d 2) / d 4 := by
  have := hd 4
  rw [show (4 + 1 : ZMod 5) = 0 by decide, show (4 + 3 : ZMod 5) = 2 by decide] at this
  rw [eq_div_iff h4, mul_comm, this]

/-- **Chamber `{e₁₃, e₁₄}`** (`F₁`): `d₀ = (1 + d₁ + d₄)/(d₁d₄)`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem chamber_F1 (hd : ∀ j, d j * d (j + 1) = 1 + d (j + 3)) (h1 : d 1 ≠ 0) (h4 : d 4 ≠ 0) :
    d 0 = (1 + d 1 + d 4) / (d 1 * d 4) := by
  have h12 := hd 1
  rw [show (1 + 1 : ZMod 5) = 2 by decide, show (1 + 3 : ZMod 5) = 4 by decide] at h12
  rw [chamber_F4 hd h4, div_eq_div_iff h4 (mul_ne_zero h1 h4)]
  linear_combination d 4 * h12

/-- Zeros in `F₃`: `d₀ = 0 ⟺ d₃ = −1` when `d₁ ≠ 0`.

v3: beyond (cf. thm:det-twoterm, l. 7622; cor:det-bs, l. 7785) -/
theorem chamber_zero_F3 (hd : ∀ j, d j * d (j + 1) = 1 + d (j + 3)) (h1 : d 1 ≠ 0) :
    d 0 = 0 ↔ d 3 = -1 := by
  rw [chamber_F3 hd h1, div_eq_zero_iff, or_iff_left h1]
  constructor <;> intro h <;> linear_combination h

/-- Zeros in `F₁`: `d₀ = 0 ⟺ 1 + d₁ + d₄ = 0` when `d₁, d₄ ≠ 0`.

v3: beyond (cf. thm:det-twoterm, l. 7622; cor:det-bs, l. 7785) -/
theorem chamber_zero_F1 (hd : ∀ j, d j * d (j + 1) = 1 + d (j + 3)) (h1 : d 1 ≠ 0)
    (h4 : d 4 ≠ 0) : d 0 = 0 ↔ 1 + d 1 + d 4 = 0 := by
  rw [chamber_F1 hd h1 h4, div_eq_zero_iff, or_iff_left (mul_ne_zero h1 h4)]

end Chamber

/-! ### C2. Wronskians of the rotated solutions -/

section Brackets

variable {P : Type*} (q : ℂ) (σ : P → P) (y v : P → ℂ)

/-- The Wronskian `[jk] = W[y_j, y_k]` at `x = 0`, with `y_j(x; p) = y₀(q^j x; σ^j p)`:
`y_j(0) = y(σ^j p)`, `y_j′(0) = q^j v(σ^j p)`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
def brk (j k : ℕ) (p : P) : ℂ :=
  y (σ^[j] p) * (q ^ k * v (σ^[k] p)) - q ^ j * v (σ^[j] p) * y (σ^[k] p)

/-- **The Plücker relation** `[02][13] = [01][23] + [03][12]`.

v3: beyond (cf. rem:det-b-scope, l. 9130; lem:det-tsystem, l. 7579) -/
theorem brk_plucker (p : P) :
    brk q σ y v 0 2 p * brk q σ y v 1 3 p =
      brk q σ y v 0 1 p * brk q σ y v 2 3 p + brk q σ y v 0 3 p * brk q σ y v 1 2 p := by
  simp only [brk]; ring

/-- `[j, j+1] = q^j [01](σ^j p)`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
theorem brk_adj (j : ℕ) (p : P) : brk q σ y v j (j + 1) p = q ^ j * adjWs q σ y v (σ^[j] p) := by
  simp only [brk, adjWs, Function.iterate_succ_apply', pow_succ]; ring

/-- **The lemma on rotated diagonals (a), first identity**: `[j, j+2] = q^j D(σ^j p)`, i.e.
`W[y_j, y_{j+2}](a,b) = ω^{−j} D(ρ^j(a,b))`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
theorem brk_diag (j : ℕ) (p : P) :
    brk q σ y v j (j + 2) p = q ^ j * detWs q σ y v (σ^[j] p) := by
  simp only [brk, detWs, Function.iterate_succ_apply', pow_succ]; ring

variable {q σ}

/-- `[03] = −q³ D(σ³p)` (as `y₅ = y₀` when `q⁵ = 1`, `σ⁵ = id`).

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
theorem brk_zero_three (h5 : q ^ 5 = 1) (hσ : ∀ p, σ (σ (σ (σ (σ p)))) = p) (p : P) :
    brk q σ y v 0 3 p = -q ^ 3 * detWs q σ y v (σ^[3] p) := by
  simp only [brk, detWs, Function.iterate_succ_apply', Function.iterate_zero_apply, hσ]
  linear_combination (y (σ (σ (σ p))) * v p) * h5

end Brackets

/-- The constant check `−ω² w = 2e₁₀ = e^{κ₀}` for `w = 2e₁₀³`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
theorem neg_omega_sq_mul_w : -ω ^ 2 * (2 * e10 ^ 3) = exp kappa0 := by
  rw [exp_kappa0, omega_eq]
  linear_combination (-2 * e10) * e10_pow_ten

namespace SibuyaCauchyB

variable (S : SibuyaCauchyB)

/-- **The cross-ratio** `X = [01][23]/([03][12]) = −ω²w/D(ρ³p) = e^{κ₀}/D(ρ³p)`, for
Sibuya's Cauchy data off the slice.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
theorem crossRatio (p : ℂ × ℂ) (hD : S.D (sig^[3] p) ≠ 0) :
    brk ω⁻¹ sig S.y S.v 0 1 p * brk ω⁻¹ sig S.y S.v 2 3 p /
        (brk ω⁻¹ sig S.y S.v 0 3 p * brk ω⁻¹ sig S.y S.v 1 2 p) =
      exp kappa0 / S.D (sig^[3] p) := by
  have h01 := brk_adj ω⁻¹ sig S.y S.v 0 p
  have h12 := brk_adj ω⁻¹ sig S.y S.v 1 p
  have h23 := brk_adj ω⁻¹ sig S.y S.v 2 p
  have h03 : brk ω⁻¹ sig S.y S.v 0 3 p = -ω⁻¹ ^ 3 * S.D (sig^[3] p) :=
    brk_zero_three S.y S.v SibuyaCauchy.omega_inv_pow_five sig_five p
  simp only [S.adjacent] at h01 h12 h23
  rw [h01, h23, h03, h12, exp_kappa0]
  generalize S.D (sig^[3] p) = X at hD ⊢
  rw [omega_inv_eq_e10]
  have he := e10_ne_zero
  rw [div_eq_div_iff (by simp [he, hD]) hD]
  linear_combination (4 * X * e10 ^ 38 * (e10 ^ 20 - e10 ^ 10 + 1)) * e10_pow_ten

/-! ### C3. The two-term formula off the slice, conditional on the single-strip inputs -/

variable {S} {p : ℂ × ℂ}

theorem dz_zero (p : ℂ × ℂ) : S.dz p 0 = S.d 0 p := rfl
theorem dz_one (p : ℂ × ℂ) : S.dz p 1 = S.d 1 p := rfl
theorem dz_two (p : ℂ × ℂ) : S.dz p 2 = S.d 2 p := rfl
theorem dz_three (p : ℂ × ℂ) : S.dz p 3 = S.d 3 p := rfl
theorem dz_four (p : ℂ × ℂ) : S.dz p 4 = S.d 4 p := rfl

theorem exp_neg_add_eq_inv (Z r : ℂ) : exp (-Z + -r) = (exp (Z + r))⁻¹ := by
  rw [← Complex.exp_neg]; ring_nf

/-- **The two-term theorem off the slice (ii) / the corollary on the three chambers near the slice (a)** (chamber `F₃`): if
`d₁ = exp(Z₁ + r₁)` and `d₃ = exp(Z₃ + r₃)` (Theorem `thm:det-lg-b` at `ρ(a,b)`, `ρ³(a,b)`),
then `D(p) = e^{κ₀} e^{−Z₁ − r₁}(1 + e^{Z₃ + r₃})`.

v3: beyond (cf. thm:det-twoterm, l. 7622; thm:det-lg-b, l. 9033)

v3-note: the single-strip asymptotics at the two rotated points are hypotheses. -/
theorem twoterm_F3 {Z1 Z3 r1 r3 : ℂ} (h1 : S.d 1 p = exp (Z1 + r1))
    (h3 : S.d 3 p = exp (Z3 + r3)) :
    S.D p = exp kappa0 * exp (-Z1 + -r1) * (1 + exp (Z3 + r3)) := by
  have hF := chamber_F3 (S.dz_tsystem p) (by rw [S.dz_one, h1]; exact exp_ne_zero _)
  rw [S.dz_zero, S.dz_one, S.dz_three] at hF
  rw [S.D_eq_d_zero, hF, h1, h3, exp_neg_add_eq_inv]; ring

/-- **Chamber `F₄`** (the corollary on the three chambers near the slice (b)): if `d₄ = exp(Z₄ + r₄)` and
`d₂ = exp(Z₂ + r₂)`, then `D(p) = e^{κ₀} e^{−Z₄ − r₄}(1 + e^{Z₂ + r₂})`.

v3: beyond (cf. thm:det-twoterm, l. 7622; thm:det-lg-b, l. 9033)

v3-note: the single-strip asymptotics at the two rotated points are hypotheses. -/
theorem twoterm_F4 {Z2 Z4 r2 r4 : ℂ} (h4 : S.d 4 p = exp (Z4 + r4))
    (h2 : S.d 2 p = exp (Z2 + r2)) :
    S.D p = exp kappa0 * exp (-Z4 + -r4) * (1 + exp (Z2 + r2)) := by
  have hF := chamber_F4 (S.dz_tsystem p) (by rw [S.dz_four, h4]; exact exp_ne_zero _)
  rw [S.dz_zero, S.dz_two, S.dz_four] at hF
  rw [S.D_eq_d_zero, hF, h4, h2, exp_neg_add_eq_inv]; ring

/-- **Chamber `F₁`, three terms** (the corollary on the three chambers near the slice (c)): if `d₁ = exp(Z₁ + r₁)`
and `d₄ = exp(Z₄ + r₄)`, then
`e^{−κ₀}D = e^{−Z₁ − Z₄ + δ₂} + e^{−Z₁ + δ₁} + e^{−Z₄ + δ₃}` with `δ₁ = −r₁`, `δ₃ = −r₄`,
`δ₂ = δ₁ + δ₃`.

v3: beyond (cf. thm:det-twoterm, l. 7622; thm:det-lg-b, l. 9033)

v3-note: the single-strip asymptotics at the two rotated points are hypotheses. -/
theorem threeterm_F1 {Z1 Z4 r1 r4 : ℂ} (h1 : S.d 1 p = exp (Z1 + r1))
    (h4 : S.d 4 p = exp (Z4 + r4)) :
    S.d 0 p = exp (-Z1 + -Z4 + (-r1 + -r4)) + exp (-Z1 + -r1) + exp (-Z4 + -r4) := by
  have hF := chamber_F1 (S.dz_tsystem p)
    (by rw [S.dz_one, h1]; exact exp_ne_zero _)
    (by rw [S.dz_four, h4]; exact exp_ne_zero _)
  rw [S.dz_zero, S.dz_one, S.dz_four] at hF
  have m14 : exp (-Z1 + -Z4 + (-r1 + -r4)) = (exp (Z1 + r1))⁻¹ * (exp (Z4 + r4))⁻¹ := by
    rw [← exp_neg_add_eq_inv, ← exp_neg_add_eq_inv, ← Complex.exp_add]; ring_nf
  rw [hF, h1, h4, m14, exp_neg_add_eq_inv, exp_neg_add_eq_inv]
  have e1 := exp_ne_zero (Z1 + r1)
  have e4 := exp_ne_zero (Z4 + r4)
  generalize exp (Z1 + r1) = E1 at *
  generalize exp (Z4 + r4) = E4 at *
  field_simp
  ring

/-- **The leading-order form** (the companion paper's leading-order two-term formula): if `d₁ = e^{Z₁}(1 + ϱ₁)` with
`|ϱ₁| < 1` and `d₃ = e^{Z₃}(1 + ϱ₃)`, then `D = e^{κ₀} e^{−Z₁}/(1 + ϱ₁) · (1 + e^{Z₃}(1 + ϱ₃))`.

v3: beyond (cf. thm:det-twoterm, l. 7622; thm:det-lg-b, l. 9033)

v3-note: the leading-order asymptotics at the two rotated points are hypotheses. -/
theorem twoterm_lead {Z1 Z3 ϱ1 ϱ3 : ℂ} (h1 : S.d 1 p = exp Z1 * (1 + ϱ1)) (hϱ : ‖ϱ1‖ < 1)
    (h3 : S.d 3 p = exp Z3 * (1 + ϱ3)) :
    S.D p = exp kappa0 * (exp (-Z1) / (1 + ϱ1)) * (1 + exp Z3 * (1 + ϱ3)) := by
  have hϱ0 : 1 + ϱ1 ≠ 0 := by
    intro h
    rw [show ϱ1 = -1 by linear_combination h, norm_neg, norm_one] at hϱ
    exact lt_irrefl _ hϱ
  have hF := chamber_F3 (S.dz_tsystem p) (by rw [S.dz_one, h1]; exact mul_ne_zero (exp_ne_zero _) hϱ0)
  rw [S.dz_zero, S.dz_one, S.dz_three] at hF
  rw [S.D_eq_d_zero, hF, h1, h3, Complex.exp_neg]
  have := exp_ne_zero Z1
  field_simp

/-- `|ϱ| ≤ 2(e^{V|ħ|} − 1)` and `V|ħ| < log(3/2)` give `|ϱ| < 1`.

v3: beyond (cf. thm:det-twoterm, l. 7622; thm:det-lg-b, l. 9033) -/
theorem rho_lt_one {ϱ : ℂ} {x : ℝ} (hb : ‖ϱ‖ ≤ 2 * (Real.exp x - 1))
    (hx : x < Real.log (3 / 2)) : ‖ϱ‖ < 1 := by
  have := Real.exp_lt_exp.mpr hx
  rw [Real.exp_log (by norm_num)] at this
  linarith

/-- **Zeros in `F₃`** (the two-term theorem off the slice (iii)): if `d₁ ≠ 0`,
`D(a,b) = 0 ⟺ D(ω⁻¹a, ωb) = −e^{κ₀}`.

v3: beyond (cf. thm:det-twoterm, l. 7622; cor:det-bs, l. 7785) -/
theorem eq_zero_iff_F3 (h1 : S.d 1 p ≠ 0) :
    S.D p = 0 ↔ S.D (ω⁻¹ * p.1, ω * p.2) = -exp kappa0 := by
  have hZ := chamber_zero_F3 (S.dz_tsystem p) (by rwa [S.dz_one])
  rw [S.dz_zero, S.dz_three] at hZ
  rw [S.D_eq_d_zero, mul_eq_zero, or_iff_right (exp_ne_zero _), hZ]
  simp only [d, dB]
  rw [show sig^[3] p = sig (sig (sig p)) from rfl, sig_three]
  have hk := exp_ne_zero kappa0
  rw [Complex.exp_neg, inv_mul_eq_iff_eq_mul₀ hk, mul_neg_one]

/-- **Zeros in `F₃`, quantised**: with `d₁ = exp(Z₁ + r₁)` and `d₃ = exp(Z₃ + r₃)`,
`D(a,b) = 0 ⟺ Z₃ + r₃ ∈ (2ℤ + 1)πi`.

v3: beyond (cf. thm:det-twoterm, l. 7622; cor:det-bs, l. 7785)

v3-note: the single-strip asymptotics at the two rotated points are hypotheses. -/
theorem eq_zero_iff_F3_log {Z1 Z3 r1 r3 : ℂ} (h1 : S.d 1 p = exp (Z1 + r1))
    (h3 : S.d 3 p = exp (Z3 + r3)) :
    S.D p = 0 ↔ ∃ m : ℤ, Z3 + r3 = (2 * m + 1) * π * I := by
  rw [twoterm_F3 h1 h3, mul_eq_zero, mul_eq_zero, or_iff_right (exp_ne_zero _),
    or_iff_right (exp_ne_zero _), ← exp_eq_neg_one_iff]
  constructor <;> intro h <;> linear_combination h

end SibuyaCauchyB

/-- **The single-strip inputs at the rotated points**: `d_j = exp(Z_j + r_j)` whenever
`holds j` (Theorem `thm:det-lg-b` at `ρ^j(a,b)` when that point is admissible).

v3: beyond (cf. thm:det-lg-b, l. 9033; thm:det-twoterm, l. 7622) -/
structure LGRot (S : SibuyaCauchyB) (p : ℂ × ℂ) where
  /-- The (signed, rotated) truncated periods. -/
  Z : ℕ → ℂ
  /-- The remainders. -/
  r : ℕ → ℂ
  /-- The rotated points where the single-strip form holds. -/
  holds : ℕ → Prop
  eq : ∀ j, holds j → S.d j p = exp (Z j + r j)

namespace LGRot

variable {S : SibuyaCauchyB} {p : ℂ × ℂ} (L : LGRot S p)

/-- Chamber `F₃`: `D = e^{κ₀} e^{−Z₁ − r₁}(1 + e^{Z₃ + r₃})`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem F3 (h1 : L.holds 1) (h3 : L.holds 3) :
    S.D p = exp kappa0 * exp (-L.Z 1 + -L.r 1) * (1 + exp (L.Z 3 + L.r 3)) :=
  SibuyaCauchyB.twoterm_F3 (L.eq 1 h1) (L.eq 3 h3)

/-- Chamber `F₄`: `D = e^{κ₀} e^{−Z₄ − r₄}(1 + e^{Z₂ + r₂})`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem F4 (h4 : L.holds 4) (h2 : L.holds 2) :
    S.D p = exp kappa0 * exp (-L.Z 4 + -L.r 4) * (1 + exp (L.Z 2 + L.r 2)) :=
  SibuyaCauchyB.twoterm_F4 (L.eq 4 h4) (L.eq 2 h2)

/-- Chamber `F₁`: the three-term form.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem F1 (h1 : L.holds 1) (h4 : L.holds 4) :
    S.d 0 p = exp (-L.Z 1 + -L.Z 4 + (-L.r 1 + -L.r 4)) + exp (-L.Z 1 + -L.r 1) +
      exp (-L.Z 4 + -L.r 4) :=
  SibuyaCauchyB.threeterm_F1 (L.eq 1 h1) (L.eq 4 h4)

end LGRot

/-! ### C4. Phase and sign identities (`ν_k = 5/4 − 5k/2`) -/

theorem exp_pi_div_two_mul_I' : exp (π * I / 2) = I := by
  rw [show (π : ℂ) * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem exp_neg_pi_mul_I' : exp (-(π * I)) = -1 := by
  rw [Complex.exp_neg, exp_pi_mul_I]; norm_num

/-- `e^{−4πijν_k/5} = (−1)^j`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem exp_rot_nu_int (j : ℤ) (k : ℕ) :
    exp (-(4 * π * I * j * (nu k : ℂ)) / 5) = (-1) ^ j := by
  have harg : -(4 * π * I * j * (nu k : ℂ)) / 5 =
      (j : ℂ) * (-(π * I)) + ((j * k : ℤ) : ℂ) * (2 * π * I) := by
    simp only [nu]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_intCast_mul, exp_neg_pi_mul_I',
    Complex.exp_two_pi_mul_I, one_zpow, mul_one]

/-- `e^{2πimν_k} = i^m (−1)^{km}`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem exp_two_pi_nu (m : ℤ) (k : ℕ) :
    exp (2 * π * I * m * (nu k : ℂ)) = I ^ m * (-1) ^ ((k : ℤ) * m) := by
  have harg : 2 * π * I * m * (nu k : ℂ) =
      (m : ℂ) * (π * I / 2) + (m : ℂ) * (2 * π * I) + (((k : ℤ) * m : ℤ) : ℂ) * (-(π * I)) +
        ((-(2 * k * m) : ℤ) : ℂ) * (2 * π * I) := by
    simp only [nu]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_intCast_mul,
    Complex.exp_intCast_mul, Complex.exp_intCast_mul, Complex.exp_intCast_mul, exp_pi_div_two_mul_I',
    exp_neg_pi_mul_I', Complex.exp_two_pi_mul_I, one_zpow, one_zpow]
  ring

/-- The sign for odd representations: `(−1)^j i^{2n−1} (−1)^k · i(−1)^k = (−1)^{j+n}`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem sign_odd_rep (j n k : ℤ) :
    (-1 : ℂ) ^ j * I ^ (2 * n - 1) * (-1) ^ k * (I * (-1) ^ k) = (-1) ^ (j + n) := by
  have hI : I ^ (2 * n - 1) * I = (-1) ^ n := by
    rw [← zpow_add_one₀ I_ne_zero, sub_add_cancel, zpow_mul]
    norm_num
  have hk : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
    rw [← mul_zpow]; norm_num
  rw [zpow_add₀ (by norm_num), ← hI]
  linear_combination ((-1 : ℂ) ^ j * (I ^ (2 * n - 1) * I)) * hk

/-- `e^{2πiν_k} = i(−1)^k` (the circuit at fixed `b`).

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem exp_two_pi_nu_one (k : ℕ) : exp (2 * π * I * (nu k : ℂ)) = I * (-1) ^ k := by
  have := exp_two_pi_nu 1 k
  simp only [Int.cast_one, mul_one, zpow_one] at this
  rw [this]; norm_cast

/-- Rotating `ħ` by `e^{iφ}` is rotating `(a, b)` by `(e^{−4iφ/5}, e^{−6iφ/5})` for the period
exponents: `e^{iφ(−4/5)ν_k} = e^{iφ(2k − 1)}`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem exp_hbar_rot (φ : ℝ) (k : ℕ) :
    exp (I * φ * (-(4 : ℂ) / 5) * (nu k : ℂ)) = exp (I * φ * (2 * k - 1)) := by
  congr 1; simp only [nu]; push_cast; ring

/-- **The circuit identity**: given the symmetry of the companion paper,
`Z₋(−ς) = i(−1)^k Z₊(ς)` for all `ς`, one has `e^{iν_k(α + 2π)} Z₊(−ς) = e^{iν_kα} Z₋(ς)`.

v3: beyond (cf. thm:det-twoterm, l. 7622)

v3-note: the symmetry of the companion paper (contour geometry) is a hypothesis. -/
theorem circuit {Zp Zm : ℂ → ℂ} (k : ℕ) (hsym : ∀ ς, Zm (-ς) = I * (-1) ^ k * Zp ς) (α : ℝ)
    (ς : ℂ) :
    exp (I * (nu k : ℂ) * (α + 2 * π)) * Zp (-ς) = exp (I * (nu k : ℂ) * α) * Zm ς := by
  have h := hsym (-ς)
  rw [neg_neg] at h
  rw [h, show I * (nu k : ℂ) * (α + 2 * π) = I * (nu k : ℂ) * α + 2 * π * I * (nu k : ℂ) by ring,
    Complex.exp_add, exp_two_pi_nu_one]
  ring

/-! ### C5. Polynomial identities -/

/-- `Q₀(x; a, b) = x³ + ax + b`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
def Qcub (x a b : ℂ) : ℂ := x ^ 3 + a * x + b

/-- **The pull-back of the lemma on rotated diagonals (b)**:
`Q₀(ω^{−j}x; ρ^j(a,b)) · ω^{−2j} = Q₀(x; a, b)`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
theorem Qcub_pullback (j : ℕ) (x : ℂ) (p : ℂ × ℂ) :
    Qcub (ω⁻¹ ^ j * x) (sig^[j] p).1 (sig^[j] p).2 * (ω⁻¹ ^ 2) ^ j = Qcub x p.1 p.2 := by
  have h5 : (ω⁻¹ ^ j) ^ 5 = 1 := by
    rw [pow_right_comm, SibuyaCauchy.omega_inv_pow_five, one_pow]
  rw [sig_iterate, pow_right_comm, pow_right_comm (ω⁻¹) 3 j]
  simp only [Qcub]
  linear_combination (x ^ 3 + p.1 * x + p.2) * h5

/-- `Q₀(−x; a, −b) = −Q₀(x; a, b)` (for the symmetry of the companion paper).

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
theorem Qcub_neg (x a b : ℂ) : Qcub (-x) a (-b) = -Qcub x a b := by
  simp only [Qcub]; ring

/-! ### C6. Window and chamber inequalities -/

section Windows

variable {Ah Bh Δ : ℝ}

/-- `F₃`: `B̂ < π/2 < Â` (with `Â = B̂ + Δ`, `π < Δ < 2π`) gives both windows
`Â < 5π/2`, `B̂ > −3π/2`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem window_F3 (hΔ : Δ < 2 * π) (hAB : Ah = Bh + Δ) (hB : Bh < π / 2) (hA : π / 2 < Ah) :
    Ah < 5 * π / 2 ∧ -(3 * π / 2) < Bh := by
  constructor <;> linarith

/-- `F₄`: `3π/2 < Â`, `B̂ < 3π/2` give `Â < 7π/2`, `B̂ > −π/2`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem window_F4 (hΔ : Δ < 2 * π) (hAB : Ah = Bh + Δ) (hA : 3 * π / 2 < Ah)
    (hB : Bh < 3 * π / 2) : Ah < 7 * π / 2 ∧ -(π / 2) < Bh := by
  constructor <;> linarith

/-- `F₁`: `Â < 5π/2`, `B̂ > −π/2` give `Â > π/2`, `B̂ < 3π/2`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem window_F1 (hΔ1 : π < Δ) (hAB : Ah = Bh + Δ) (hA : Ah < 5 * π / 2)
    (hB : -(π / 2) < Bh) : π / 2 < Ah ∧ Bh < 3 * π / 2 := by
  constructor <;> linarith

/-- In `F₃`, `π/2 < Â < π/2 + Δ`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem F3_Ahat_lt (hAB : Ah = Bh + Δ) (hB : Bh < π / 2) : Ah < π / 2 + Δ := by linarith

/-- The anti-Stokes ray `3π/2` and the Stokes ray `π` lie inside `(π/2, π/2 + Δ)`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem inside_F3 (hΔ1 : π < Δ) :
    (π / 2 < 3 * π / 2 ∧ 3 * π / 2 < π / 2 + Δ) ∧ (π / 2 < π ∧ π < π / 2 + Δ) := by
  have := Real.pi_pos
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- On the edge `Â = π/2`: the single-cycle window `−π/2 < Â < 3π/2` holds.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem edge_A (hA : Ah = π / 2) : -(π / 2) < Ah ∧ Ah < 3 * π / 2 := by
  have := Real.pi_pos
  constructor <;> linarith

/-- On the edge `B̂ = π/2`: the `F₁` window `−π/2 < B̂`, `Â < 5π/2` holds.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem edge_B (hΔ : Δ < 2 * π) (hAB : Ah = Bh + Δ) (hB : Bh = π / 2) :
    -(π / 2) < Bh ∧ Ah < 5 * π / 2 := by
  have := Real.pi_pos
  constructor <;> linarith

/-- **Cover**: the single-cycle, `F₃` and `F₁` windows for `Â` cover `(−π/2, 5π/2)`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem cover (hΔ : Δ < 2 * π) {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 5 * π / 2) :
    (-(π / 2) < x ∧ x < 3 * π / 2) ∨ (π / 2 < x ∧ x < π / 2 + Δ) ∨
      (Δ - π / 2 < x ∧ x < 5 * π / 2) := by
  rcases lt_or_ge x (3 * π / 2) with h | h
  · exact Or.inl ⟨h1, h⟩
  · exact Or.inr (Or.inr ⟨by linarith, h2⟩)

/-- `5π/2 < 3π`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem five_pi_div_two_lt : 5 * π / 2 < 3 * π := by linarith [Real.pi_pos]

end Windows

section Slice

variable {α : ℝ}

/-- On the slice (`A = 5α/4 + 3π/4`, `B = A − 3π/2`): `F₃ ⟺ −π/5 < α < π`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem slice_F3 :
    (5 * α / 4 + 3 * π / 4 - 3 * π / 2 < π / 2 ∧ π / 2 < 5 * α / 4 + 3 * π / 4) ↔
      (-(π / 5) < α ∧ α < π) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- On the slice: `F₄ ⟺ 3π/5 < α < 9π/5`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem slice_F4 :
    (3 * π / 2 < 5 * α / 4 + 3 * π / 4 ∧ 5 * α / 4 + 3 * π / 4 - 3 * π / 2 < 3 * π / 2) ↔
      (3 * π / 5 < α ∧ α < 9 * π / 5) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- On the slice: `F₁ ⟺ π/5 < α < 7π/5`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem slice_F1 :
    (5 * α / 4 + 3 * π / 4 < 5 * π / 2 ∧ -(π / 2) < 5 * α / 4 + 3 * π / 4 - 3 * π / 2) ↔
      (π / 5 < α ∧ α < 7 * π / 5) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- On the slice: the single strip `−π/2 < A < 3π/2 ⟺ −π < α < 3π/5`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem slice_single :
    (-(π / 2) < 5 * α / 4 + 3 * π / 4 ∧ 5 * α / 4 + 3 * π / 4 < 3 * π / 2) ↔
      (-π < α ∧ α < 3 * π / 5) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end Slice

/-- **Window rule, even representations** (`m = 2n`): `X_{2n} = A − πj + 5πn` for
`α_m = α − 4πj/5 + 2πm`.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem offset_even (Ap : ℂ → ℝ) (α : ℝ) (ς : ℂ) (j n : ℤ) :
    5 / 4 * (α - 4 * π * j / 5 + 2 * π * (2 * n)) + Ap ς =
      (5 / 4 * α + Ap ς) - π * j + 5 * π * n := by ring

/-- **Window rule, odd representations** (`m = 2n − 1`, `ς_m = −ς`): given
`A₊(−ς) = A₋(ς) + 3π/2`, `X_{2n−1} = B − πj + 5πn − π`.

v3: beyond (cf. thm:det-twoterm, l. 7622)

v3-note: the identity `A₊(−ς) = A₋(ς) + 3π/2` (from the symmetry of the companion paper) is a hypothesis. -/
theorem offset_odd {Ap Am : ℂ → ℝ} (hA : ∀ ς, Ap (-ς) = Am ς + 3 * π / 2) (α : ℝ) (ς : ℂ)
    (j n : ℤ) :
    5 / 4 * (α - 4 * π * j / 5 + 2 * π * (2 * n - 1)) + Ap (-ς) =
      (5 / 4 * α + Am ς) - π * j + 5 * π * n - π := by
  rw [hA]; ring

/-! ### C7. The counting identity -/

/-- **C7**: for `x ≥ 0` not in `ℤ + 1/2`, `#{m ∈ ℕ : 2π(m + 1/2) < 2πx} = ⌊x + 1/2⌋₊`.

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem count_half {x : ℝ} (hx : 0 ≤ x) (hh : ∀ m : ℕ, x ≠ m + 1 / 2) :
    {m : ℕ | 2 * π * (m + 1 / 2) < 2 * π * x}.ncard = ⌊x + 1 / 2⌋₊ := by
  have hπ : 0 < 2 * π := by positivity
  have hset : {m : ℕ | 2 * π * (m + 1 / 2) < 2 * π * x} = Set.Iio ⌊x + 1 / 2⌋₊ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_Iio, mul_lt_mul_iff_right₀ hπ]
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff (by linarith)]
    push_cast
    constructor
    · intro h; linarith
    · intro h
      rcases (show (m : ℝ) + 1 / 2 ≤ x by linarith).lt_or_eq with h' | h'
      · exact h'
      · exact absurd h'.symm (hh m)
  rw [hset, Set.ncard_Iio_nat]

/-- The count is the nearest integer: `⌊x + 1/2⌋₊ = round(x)` for `x ≥ 0`.

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem count_half_eq_round (x : ℝ) : ⌊x + 1 / 2⌋₊ = (round x).toNat := by
  rw [round_eq, Int.floor_toNat]

/-! ### C8. Failure of the two-term form on the edges -/

/-- **C8, abstract core**: `1 + u_n → 1` and `|u_n| → 1` are incompatible.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem not_tendsto_one_add_of_norm {u : ℕ → ℂ}
    (h1 : Tendsto (fun n ↦ 1 + u n) atTop (𝓝 1)) (h2 : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 1)) :
    False := by
  have hu : Tendsto u atTop (𝓝 0) := by
    have := h1.sub_const 1
    simpa using this
  have := hu.norm
  rw [norm_zero] at this
  exact zero_ne_one (tendsto_nhds_unique this h2)

/-- **C8, the edge statement**: if `e^{ε⁻_n}(1 + e^{z_n + ε⁺_n}) → 1`, `ε^±_n → 0` and
`|e^{z_n}| → 1`, contradiction. (On the edge `Â = π/2`, the single-cycle form gives
`d₀e^{−Z₋} → 1` while `|e^{Z₊}| → 1`; on `B̂ = π/2` the `F₁` form gives the same with
`u_n = e^{−Z₋} + o(1)`, so the core lemma applies directly.)

v3: beyond (cf. thm:det-twoterm, l. 7622)

v3-note: the convergence statements along the edge ray are hypotheses. -/
theorem edge_failure {z εm εp : ℕ → ℂ}
    (hw : Tendsto (fun n ↦ exp (εm n) * (1 + exp (z n + εp n))) atTop (𝓝 1))
    (hm : Tendsto εm atTop (𝓝 0)) (hp : Tendsto εp atTop (𝓝 0))
    (hz : Tendsto (fun n ↦ ‖exp (z n)‖) atTop (𝓝 1)) : False := by
  have hem : Tendsto (fun n ↦ exp (-εm n)) atTop (𝓝 1) := by
    have := (Complex.continuous_exp.tendsto 0).comp
      (by simpa using hm.neg : Tendsto (fun n ↦ -εm n) atTop (𝓝 0))
    simpa [Function.comp_def] using this
  have h1 : Tendsto (fun n ↦ 1 + exp (z n + εp n)) atTop (𝓝 1) := by
    have := hem.mul hw
    rw [one_mul] at this
    refine this.congr fun n ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hep : Tendsto (fun n ↦ ‖exp (εp n)‖) atTop (𝓝 1) := by
    have := ((Complex.continuous_exp.tendsto 0).comp hp).norm
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun n ↦ ‖exp (z n + εp n)‖) atTop (𝓝 1) := by
    have := hz.mul hep
    rw [one_mul] at this
    refine this.congr fun n ↦ ?_
    rw [Complex.exp_add, norm_mul]
  exact not_tendsto_one_add_of_norm h1 h2

end K3Atoms.DetTSystem
