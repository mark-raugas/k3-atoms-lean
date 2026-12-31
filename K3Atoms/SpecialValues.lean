module

public import Mathlib

/-!
# Special values at `a = b = 0` and the golden-ratio algebra

Supports, in arXiv:2608.12191 (v3), eq. `eq:det-D0`, Lemma `lem:det-reflection`,
eq. `eq:det-zeta-real`, Cor. `cor:det-golden` and Prop. `prop:det-elem`.

## Main definitions

* `ω`, `e10`: the roots of unity `e^{2πi/5}` and `e^{iπ/10}`;
* `D00`: the value `4 cos(π/5) e^{iπ/10}` of `D(0)`;
* `omegaPow`: the branch `ω^s := e^{2πis/5}`.

## Main results

* eq. `eq:det-D0`: `D(0) = (1 − ω⁻²)/sin(π/5) = 4 cos(π/5) e^{iπ/10}`, `|D(0)| = 1 + √5`,
  `Im D(0) = 1`, `arg D(0) = π/10`, obtained as the algebraic identity
  `D(0,0) = C₀(0,0) · W[y₁, y₂] = (1 + ω) · 2e^{−iπ/10}` from Sibuya's connection
  coefficient `C₀(0,0) = 1 + ω` and the adjacent Wronskian `W[y₁,y₂] = 2e^{−iπ/10}`,
  both taken as inputs (`D00_of_sibuya`);
* Lemma `lem:det-reflection`, statements at `a = 0`: from
  `D(ω⁻¹ ā) = −ω³ conj (D a)` follow `arg D(0) ≡ π/10 (mod π)` and
  `D′(0)/D(0) ∈ e^{iπ/5} ℝ` (`reflection_at_zero`, `reflection_logDeriv_at_zero`);
* eq. `eq:det-zeta-real`: from `ζ_D(s) = ω^s conj ζ_D(s̄)` (eq. `eq:det-zeta-refl`) follow
  `ζ_D(0) ∈ ℝ`, `Im ζ_D′(0) = (π/5) ζ_D(0)` (so `ζ_D′(0) ∈ ℝ` iff eq. `eq:det-zeta0` holds),
  and `ζ_D(1) ∈ e^{iπ/5} ℝ` (`zeta_refl_consequences`);
* Cor. `cor:det-golden`, the algebra: `|D(0)|/2 = φ = 2 cos(π/5)`, and if
  `D(0) = e^{κ₀} e^{−z}` with `z ∈ ℝ` and `|e^{κ₀}| = 2`, then `z = −log φ`,
  `e^{κ₀} = 2e^{iπ/10}` and `κ₀ ≡ log 2 + iπ/10 (mod 2πi)` (`golden_algebra`);
* the `μ₅` sums `∑_{k<5} ω^{4k} = ∑_{k<5} ω^{−2k} = 0` used in Prop. `prop:det-elem`'s
  assembly step (`sum_omega_pow`).

## Implementation notes

Nothing analytic about `D` (Sibuya solutions, Bessel functions) is formalised; the
module proves exactly the algebra that turns the cited inputs into the stated values.

## References

* arXiv:2608.12191 (v3), eq. `eq:det-D0`, Lemma `lem:det-reflection`, eqs. `eq:det-zeta-refl`,
  `eq:det-zeta-real`, Cor. `cor:det-golden`, Prop. `prop:det-elem`
* Sibuya, the connection coefficient `C₀(0,0)`
-/

@[expose] public section

namespace K3Atoms.SpecialValues

open Complex Real ComplexConjugate

open scoped goldenRatio

/-- `ω = e^{2πi/5}`. -/
noncomputable def ω : ℂ := exp (2 * π * I / 5)

/-- `e₁₀ = e^{iπ/10}`; every value below is a Laurent monomial in it. -/
noncomputable def e10 : ℂ := exp (π * I / 10)

theorem e10_ne_zero : e10 ≠ 0 := exp_ne_zero _

theorem e10_pow (n : ℕ) : e10 ^ n = exp (n * (π * I / 10)) := by
  rw [e10, ← Complex.exp_natCast_mul]

theorem omega_eq : ω = e10 ^ 4 := by
  rw [e10_pow, ω]; congr 1; push_cast; ring

theorem e10_pow_five : e10 ^ 5 = I := by
  rw [e10_pow]
  have : ((5 : ℕ) : ℂ) * (π * I / 10) = ((π / 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem e10_pow_ten : e10 ^ 10 = -1 := by
  rw [show (10 : ℕ) = 5 * 2 by rfl, pow_mul, e10_pow_five, I_sq]

theorem exp_two_e10 : exp (((π / 5 : ℝ) : ℂ) * I) = e10 ^ 2 := by
  rw [e10_pow]; congr 1; push_cast; ring

theorem exp_neg_two_e10 : exp (-((π / 5 : ℝ) : ℂ) * I) = (e10 ^ 2)⁻¹ := by
  rw [neg_mul, Complex.exp_neg, exp_two_e10]

/-- `cos(π/5)` (as a complex number) in terms of `e₁₀`. -/
theorem cos_pi_div_five_e10 : ((Real.cos (π / 5) : ℝ) : ℂ) = (e10 ^ 2 + (e10 ^ 2)⁻¹) / 2 := by
  rw [ofReal_cos, Complex.cos, exp_two_e10, exp_neg_two_e10, add_comm]

theorem sin_pi_div_five_e10 :
    ((Real.sin (π / 5) : ℝ) : ℂ) = (e10 ^ 2 - (e10 ^ 2)⁻¹) / (2 * I) := by
  rw [ofReal_sin, Complex.sin, exp_two_e10, exp_neg_two_e10]
  field_simp
  rw [I_sq]
  ring

/-- The value `4 cos(π/5) e^{iπ/10}` of eq. `eq:det-D0`.

v3: eq:det-D0, l. 5658 -/
noncomputable def D00 : ℂ := 4 * (Real.cos (π / 5) : ℂ) * e10

theorem D00_eq_e10 : D00 = 2 * (e10 ^ 3 + e10⁻¹) := by
  rw [D00, cos_pi_div_five_e10]
  have := e10_ne_zero
  field_simp
  ring

/-- **Sibuya's value as algebra.** `(1 + ω) · 2e^{−iπ/10} = 4 cos(π/5) e^{iπ/10}`.

v3: l. 5670–5672 -/
theorem one_add_omega_mul_wronskian : (1 + ω) * (2 * exp (-(π * I / 10))) = D00 := by
  rw [D00_eq_e10, omega_eq, Complex.exp_neg, ← e10]
  have := e10_ne_zero
  field_simp
  ring

/-- **eq. `eq:det-D0` from the cited inputs.** If `D(0,0) = C₀ · W₁₂` with Sibuya's
`C₀ = 1 + ω` and the adjacent Wronskian `W₁₂ = 2e^{−iπ/10}`, then
`D(0,0) = 4 cos(π/5) e^{iπ/10}`.

v3: eq:det-D0, l. 5658; l. 5670–5672 -/
theorem D00_of_sibuya {D C₀ W₁₂ : ℂ} (hC : C₀ = 1 + ω) (hW : W₁₂ = 2 * exp (-(π * I / 10)))
    (hD : D = C₀ * W₁₂) : D = D00 := by
  rw [hD, hC, hW, one_add_omega_mul_wronskian]

/-- The Bessel form of eq. `eq:det-D0`: `(1 − ω⁻²)/sin(π/5) = 4 cos(π/5) e^{iπ/10}`.

v3: eq:det-D0, l. 5658 -/
theorem bessel_form : (1 - ω ^ (-2 : ℤ)) / (Real.sin (π / 5) : ℂ) = D00 := by
  have hsin : ((Real.sin (π / 5) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sin (π / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    exact_mod_cast this.ne'
  rw [div_eq_iff hsin, sin_pi_div_five_e10, D00_eq_e10, omega_eq, ← e10_pow_five]
  have h0 := e10_ne_zero
  simp only [zpow_neg, zpow_ofNat, ← pow_mul]
  field_simp
  ring

/-- `φ = 2 cos(π/5)`. -/
theorem goldenRatio_eq_two_cos : φ = 2 * Real.cos (π / 5) := by
  rw [Real.cos_pi_div_five]; ring

theorem norm_e10 : ‖e10‖ = 1 := by
  rw [e10, show (π : ℂ) * I / 10 = ((π / 10 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

theorem cos_pi_div_five_pos : 0 < Real.cos (π / 5) := by
  rw [Real.cos_pi_div_five]; positivity

/-- `|D(0)| = 1 + √5 = 2φ`.

v3: eq:det-D0, l. 5658 -/
theorem norm_D00 : ‖D00‖ = 1 + √5 := by
  rw [D00, norm_mul, norm_e10, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos cos_pi_div_five_pos, Real.cos_pi_div_five]
  simp; ring

theorem norm_D00_eq_two_goldenRatio : ‖D00‖ = 2 * φ := by
  rw [norm_D00]; ring

/-- `sin(π/10) = (√5 − 1)/4` (not in Mathlib). -/
theorem sin_pi_div_ten : Real.sin (π / 10) = (√5 - 1) / 4 := by
  have h : Real.sin (π / 10) = Real.cos (2 * (π / 5)) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination h5 / 8

/-- `Im D(0) = 1` (the identity `4 cos(π/5) sin(π/10) = 1`).

v3: l. 5665–5666 -/
theorem im_D00 : D00.im = 1 := by
  have he : e10 = exp (((π / 10 : ℝ) : ℂ) * I) := by rw [e10]; congr 1; push_cast; ring
  rw [D00, he, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [mul_im, mul_re, add_im, add_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  rw [sin_pi_div_ten, Real.cos_pi_div_five]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination h5 / 4

/-- `arg D(0) = π/10`.

v3: eq:det-D0, l. 5658 -/
theorem arg_D00 : arg D00 = π / 10 := by
  have he : e10 = Real.cos (π / 10) + Real.sin (π / 10) * I := by
    rw [e10, show (π : ℂ) * I / 10 = ((π / 10 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin]
  rw [D00, he, show (4 : ℂ) * (Real.cos (π / 5) : ℂ) =
      ((4 * Real.cos (π / 5) : ℝ) : ℂ) by push_cast; ring,
    
    arg_ofReal_mul (by linarith [cos_pi_div_five_pos]) _]
  rw [ofReal_cos, ofReal_sin]
  exact arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-! ### Lines `e^{iα} ℝ` -/

/-- For `‖u‖ = 1`: `z = u² z̄` iff `z ∈ u ℝ`. -/
theorem eq_sq_mul_conj_iff {u z : ℂ} (hu : ‖u‖ = 1) :
    z = u ^ 2 * conj z ↔ ∃ r : ℝ, z = r * u := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hcu : conj u = u⁻¹ := by
    have : normSq u = 1 := by rw [normSq_eq_norm_sq, hu]; norm_num
    rw [inv_def, this]; simp
  constructor
  · intro h
    refine ⟨(u⁻¹ * z).re, ?_⟩
    have hw : conj (u⁻¹ * z) = u⁻¹ * z := by
      rw [map_mul, map_inv₀, hcu, inv_inv]
      conv_rhs => rw [h]
      field_simp
    obtain ⟨r, hr⟩ := conj_eq_iff_real.mp hw
    rw [hr, ofReal_re, ← hr]; field_simp
  · rintro ⟨r, rfl⟩
    rw [map_mul, conj_ofReal, hcu]; field_simp

theorem norm_e10_pow (n : ℕ) : ‖e10 ^ n‖ = 1 := by rw [norm_pow, norm_e10, one_pow]

theorem neg_omega_cube : -ω ^ 3 = e10 ^ 2 := by
  rw [omega_eq, ← pow_mul]
  linear_combination (-e10 ^ 2) * e10_pow_ten

/-! ### Lemma `lem:det-reflection` at `a = 0` -/

/-- **Reflection at `a = 0`, value.** If `D(ω⁻¹ ā) = −ω³ conj (D a)` for all `a`, then
`D(0) = e^{iπ/5} conj D(0)`, i.e. `D(0) ∈ e^{iπ/10} ℝ` (`arg D(0) ≡ π/10 mod π`).

v3: lem:det-reflection, l. 5432 -/
theorem reflection_at_zero (D : ℂ → ℂ) (h : ∀ a, D (ω⁻¹ * conj a) = -ω ^ 3 * conj (D a)) :
    D 0 = e10 ^ 2 * conj (D 0) ∧ ∃ r : ℝ, D 0 = r * e10 := by
  have h0 := h 0
  simp only [map_zero, mul_zero] at h0
  rw [neg_omega_cube] at h0
  exact ⟨h0, (eq_sq_mul_conj_iff norm_e10).mp h0⟩

/-- The exact value satisfies the reflection constraint at `0`.

v3: lem:det-reflection, l. 5432 -/
theorem D00_on_line : D00 = e10 ^ 2 * conj D00 :=
  (eq_sq_mul_conj_iff norm_e10).mpr ⟨4 * Real.cos (π / 5), by rw [D00]; push_cast; ring⟩

/-- **Reflection at `a = 0`, derivative.** If moreover `D` has complex derivative `d` at `0`
and `D(0) ≠ 0`, then `D′(0)/D(0) = ω conj (D′(0)/D(0))`, i.e. `D′(0)/D(0) ∈ e^{iπ/5} ℝ`.

v3: lem:det-reflection, l. 5432 -/
theorem reflection_logDeriv_at_zero (D : ℂ → ℂ) {d : ℂ} (hd : HasDerivAt D d 0)
    (h : ∀ a, D (ω⁻¹ * conj a) = -ω ^ 3 * conj (D a)) (hD0 : D 0 ≠ 0) :
    d / D 0 = ω * conj (d / D 0) ∧ ∃ r : ℝ, d / D 0 = r * e10 ^ 2 := by
  have hω0 : ω ≠ 0 := exp_ne_zero _
  -- both sides of the reflection, as functions of `b = ā`
  have hF : HasDerivAt (fun b ↦ D (ω⁻¹ * b)) (d * ω⁻¹) 0 := by
    have := (hasDerivAt_id (0 : ℂ)).const_mul ω⁻¹
    simp only [mul_one] at this
    have hd' : HasDerivAt D d (ω⁻¹ * 0) := by simpa using hd
    exact hd'.comp (0 : ℂ) (by simpa using this)
  have hG : HasDerivAt (fun b ↦ -ω ^ 3 * conj (D (conj b))) (-ω ^ 3 * conj d) 0 := by
    have := (hd.conj_conj).const_mul (-ω ^ 3)
    simpa using this
  have hFG : (fun b ↦ D (ω⁻¹ * b)) = fun b ↦ -ω ^ 3 * conj (D (conj b)) := by
    funext b; rw [← h (conj b), conj_conj]
  rw [hFG] at hF
  have hdd : d * ω⁻¹ = -ω ^ 3 * conj d := hF.unique hG
  obtain ⟨hv, -⟩ := reflection_at_zero D h
  rw [← neg_omega_cube] at hv
  have hc : conj (D 0) ≠ 0 := by simpa using hD0
  have key : d / D 0 = ω * conj (d / D 0) := by
    rw [map_div₀]
    have hcd : conj d = d * ω⁻¹ / (-ω ^ 3) := by
      rw [hdd]; field_simp
    have hcD : conj (D 0) = D 0 / (-ω ^ 3) := by
      conv_rhs => rw [hv]
      field_simp
    rw [hcd, hcD]
    field_simp
  refine ⟨key, (eq_sq_mul_conj_iff (norm_e10_pow 2)).mp ?_⟩
  rw [← pow_mul, show 2 * 2 = 4 by rfl, ← omega_eq]
  exact key

/-! ### eq. `eq:det-zeta-real` from the reflection `ζ_D(s) = ω^s conj ζ_D(s̄)` -/

/-- `ω^s := e^{2πis/5}` (the branch used in eq. `eq:det-zeta-refl`).

v3: eq:det-zeta-refl, l. 5687 -/
noncomputable def omegaPow (s : ℂ) : ℂ := exp (2 * π * I * s / 5)

theorem omegaPow_zero : omegaPow 0 = 1 := by simp [omegaPow]
theorem omegaPow_one : omegaPow 1 = ω := by simp [omegaPow, ω]

theorem hasDerivAt_omegaPow (s : ℂ) :
    HasDerivAt omegaPow (2 * π * I / 5 * omegaPow s) s := by
  have h := ((hasDerivAt_id s).const_mul (2 * π * I / 5)).cexp
  convert h using 1
  · funext x; simp [omegaPow]; ring_nf
  · simp [omegaPow]; ring_nf

/-- **Consequences of the reflection of `ζ_D`.** Suppose `ζ` has complex derivative `ζ'₀`
at `0` and satisfies `ζ(s) = ω^s conj ζ(s̄)` near `0` and at `s = 1`. Then
`ζ(0) ∈ ℝ`, `Im ζ'₀ = (π/5) ζ(0)` (so `ζ'₀ ∈ ℝ` iff `ζ(0) = 0`, eq. `eq:det-zeta0`), and
`ζ(1) ∈ e^{iπ/5} ℝ`.

v3: eq:det-zeta-refl, l. 5687; eq:det-zeta-real, l. 5708 -/
theorem zeta_refl_consequences (ζ : ℂ → ℂ) {ζ'₀ : ℂ} (hd : HasDerivAt ζ ζ'₀ 0)
    (h0 : ∀ᶠ s in nhds 0, ζ s = omegaPow s * conj (ζ (conj s)))
    (h1 : ζ 1 = omegaPow 1 * conj (ζ 1)) :
    (ζ 0).im = 0 ∧ ζ'₀.im = π / 5 * (ζ 0).re ∧ (ζ 0 = 0 → ζ'₀.im = 0) ∧
      ∃ r : ℝ, ζ 1 = r * e10 ^ 2 := by
  have hz0 : ζ 0 = conj (ζ 0) := by
    have := h0.self_of_nhds; simpa [omegaPow_zero] using this
  have hreal : (ζ 0).im = 0 := by
    have := congrArg Complex.im hz0; simp at this; linarith
  -- derivative of the right-hand side
  have hR : HasDerivAt (fun s ↦ omegaPow s * conj (ζ (conj s)))
      (2 * π * I / 5 * omegaPow 0 * conj (ζ (conj 0)) + omegaPow 0 * conj ζ'₀) 0 := by
    have hc : HasDerivAt (fun s ↦ conj (ζ (conj s))) (conj ζ'₀) 0 := by
      have := hd.conj_conj; rw [map_zero] at this; exact this
    exact (hasDerivAt_omegaPow 0).mul hc
  have hL : HasDerivAt (fun s ↦ omegaPow s * conj (ζ (conj s))) ζ'₀ 0 :=
    hd.congr_of_eventuallyEq (by filter_upwards [h0] with s hs; exact hs.symm)
  have heq := hL.unique hR
  simp only [omegaPow_zero, map_zero, mul_one, one_mul] at heq
  have him : ζ'₀.im = π / 5 * (ζ 0).re := by
    have := congrArg Complex.im heq
    simp [mul_im, mul_re, hreal] at this
    linarith
  refine ⟨hreal, him, fun hz ↦ by rw [him, hz]; simp, ?_⟩
  refine (eq_sq_mul_conj_iff (norm_e10_pow 2)).mp ?_
  rw [← pow_mul, show 2 * 2 = 4 by rfl, ← omega_eq, ← omegaPow_one]
  exact h1

/-! ### Cor. `cor:det-golden`: the algebra -/

/-- `|D(0)|/2 = φ`.

v3: cor:det-golden, l. 5824; l. 5859–5862 -/
theorem norm_D00_div_two : ‖D00‖ / 2 = φ := by rw [norm_D00_eq_two_goldenRatio]; ring

/-- **Golden-ratio algebra.** If `D(0) = e^{κ₀} e^{−z}` with `z ∈ ℝ` and `|e^{κ₀}| = 2`, then
`z = −log φ`, `e^{κ₀} = 2e^{iπ/10}`, and `κ₀ = log 2 + iπ/10 + 2πik` for some `k ∈ ℤ`.

v3: cor:det-golden, l. 5824; eq:det-golden, l. 5832 -/
theorem golden_algebra {κ₀ : ℂ} {z : ℝ} (hκ : ‖exp κ₀‖ = 2)
    (hD : D00 = exp κ₀ * (Real.exp (-z) : ℂ)) :
    z = -Real.log φ ∧ exp κ₀ = 2 * e10 ∧
      ∃ k : ℤ, κ₀ = Real.log 2 + π * I / 10 + k * (2 * π * I) := by
  have hn := congrArg norm hD
  rw [norm_mul, hκ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    norm_D00_eq_two_goldenRatio] at hn
  have hφ : Real.exp (-z) = φ := by linarith
  have hz : z = -Real.log φ := by
    rw [← hφ, Real.log_exp]; ring
  have hφ0 : (φ : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_pos.ne'
  have hexp : exp κ₀ = 2 * e10 := by
    rw [hφ, D00, show (4 : ℂ) * (Real.cos (π / 5) : ℂ) = 2 * (φ : ℂ) by
      rw [goldenRatio_eq_two_cos]; push_cast; ring] at hD
    field_simp at hD
    exact hD.symm
  refine ⟨hz, hexp, ?_⟩
  have : exp κ₀ = exp (Real.log 2 + π * I / 10) := by
    rw [hexp, Complex.exp_add, ← ofReal_exp, Real.exp_log (by norm_num), e10]; push_cast; ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp this
  exact ⟨k, hk⟩

/-- `D(0) = 2φ e^{iπ/10}`.

v3: eq:det-D0, l. 5658 -/
theorem D00_eq_two_goldenRatio_mul : D00 = 2 * φ * e10 := by
  rw [D00, goldenRatio_eq_two_cos]; push_cast; ring

/-- **Golden-ratio algebra, unconditional part.** If `D(0) = e^{κ₀} e^{−z}` with `z ∈ ℂ` and
`|e^{κ₀}| = 2`, then `Re z = −log φ`, `e^{κ₀ − z} = D(0) = 2φ e^{iπ/10}`, and
`κ₀ − z = log 2 + log φ + iπ/10 + 2πik` for some `k ∈ ℤ`. No reality of `z` is assumed.

v3-note: v3 splits Cor. `cor:det-golden` into an unconditional part (this
algebra) and a part needing the zero sectors (`golden_algebra_of_im`).

v3: cor:det-golden, l. 5824 -/
theorem golden_algebra_re {κ₀ z : ℂ} (hκ : ‖exp κ₀‖ = 2) (hD : D00 = exp κ₀ * exp (-z)) :
    z.re = -Real.log φ ∧ exp (κ₀ - z) = 2 * φ * e10 ∧
      ∃ k : ℤ, κ₀ - z = Real.log 2 + Real.log φ + π * I / 10 + k * (2 * π * I) := by
  have hn := congrArg norm hD
  rw [norm_mul, hκ, Complex.norm_exp, neg_re, norm_D00_eq_two_goldenRatio] at hn
  have hφ : Real.exp (-z.re) = φ := by linarith
  have hz : z.re = -Real.log φ := by
    rw [← hφ, Real.log_exp]; ring
  have hexp : exp (κ₀ - z) = 2 * φ * e10 := by
    rw [sub_eq_add_neg, Complex.exp_add, ← hD, D00_eq_two_goldenRatio_mul]
  refine ⟨hz, hexp, ?_⟩
  have : exp (κ₀ - z) = exp (Real.log 2 + Real.log φ + π * I / 10) := by
    rw [hexp, Complex.exp_add, Complex.exp_add, ← ofReal_exp, ← ofReal_exp,
      Real.exp_log (by norm_num), Real.exp_log Real.goldenRatio_pos, e10]
    push_cast; ring
  exact Complex.exp_eq_exp_iff_exists_int.mp this

/-- **Golden-ratio algebra, the part needing `z ∈ ℝ`.** If `Re z = −log φ`, `Im z = 0` and
`κ₀ − z ≡ log 2 + log φ + iπ/10 (mod 2πi)` (the conclusions of `golden_algebra_re`), then
`z = −log φ`, `e^{κ₀} = 2e^{iπ/10}`, and `κ₀ = log 2 + iπ/10 + 2πik` for some `k ∈ ℤ`.

v3-note: v3 splits Cor. `cor:det-golden`; this is the step from the
unconditional part (`golden_algebra_re`) to the full statement, given `Im z = 0` (from the zero
sectors).

v3: cor:det-golden, l. 5824; eq:det-golden, l. 5832 -/
theorem golden_algebra_of_im {κ₀ z : ℂ} (hre : z.re = -Real.log φ) (him : z.im = 0)
    (hk : ∃ k : ℤ, κ₀ - z = Real.log 2 + Real.log φ + π * I / 10 + k * (2 * π * I)) :
    z = -(Real.log φ : ℂ) ∧ exp κ₀ = 2 * e10 ∧
      ∃ k : ℤ, κ₀ = Real.log 2 + π * I / 10 + k * (2 * π * I) := by
  have hz : z = -(Real.log φ : ℂ) := Complex.ext (by simp [hre]) (by simp [him])
  obtain ⟨k, hk⟩ := hk
  have hκ : κ₀ = Real.log 2 + π * I / 10 + k * (2 * π * I) := by
    rw [hz] at hk; linear_combination hk
  refine ⟨hz, ?_, k, hκ⟩
  rw [hκ, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add,
    ← ofReal_exp, Real.exp_log (by norm_num), e10]
  push_cast; ring

/-! ### The `μ₅` sums -/

theorem omega_isPrimitiveRoot : IsPrimitiveRoot ω 5 := by
  rw [ω, show (2 * π * I / 5 : ℂ) = 2 * π * I / (5 : ℕ) by norm_num]
  exact Complex.isPrimitiveRoot_exp 5 (by norm_num)

/-- `∑_{k<5} ω^{4k} = 0` and `∑_{k<5} ω^{−2k} = 0` (`ω^{−2} = ω³`).

v3: prop:det-elem, l. 5088; l. 5933–5939 -/
theorem sum_omega_pow :
    ∑ k ∈ Finset.range 5, (ω ^ 4) ^ k = 0 ∧ ∑ k ∈ Finset.range 5, (ω ^ (-2 : ℤ)) ^ k = 0 := by
  have hp := omega_isPrimitiveRoot
  have h4 : IsPrimitiveRoot (ω ^ 4) 5 := hp.pow_of_coprime 4 (by norm_num)
  have h3 : ω ^ (-2 : ℤ) = ω ^ 3 := by
    have h5 : ω ^ 5 = 1 := hp.pow_eq_one
    have hω : ω ≠ 0 := exp_ne_zero _
    rw [zpow_neg, zpow_ofNat, inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv]
    field_simp
    linear_combination h5
  have h3' : IsPrimitiveRoot (ω ^ 3) 5 := hp.pow_of_coprime 3 (by norm_num)
  exact ⟨h4.geom_sum_eq_zero (by norm_num), by rw [h3]; exact h3'.geom_sum_eq_zero (by norm_num)⟩

/-! ### Adjacent Wronskians (§`subsec:det-divisor`) -/

/-- The adjacent Wronskian `W[y_k, y_{k+1}] = 2i ω^{−k} e^{−iπ/5}` at `k = 1` is the input
`W₁₂ = 2e^{−iπ/10}` of `D00_of_sibuya`.

v3: l. 5974–5975 -/
theorem adjacent_wronskian_one :
    2 * I * ω⁻¹ * exp (-(π * I / 5)) = 2 * exp (-(π * I / 10)) := by
  have h0 := e10_ne_zero
  have h5 : exp (π * I / 5) = e10 ^ 2 := by rw [e10_pow]; congr 1; push_cast; ring
  rw [Complex.exp_neg, Complex.exp_neg, h5, ← e10, omega_eq, ← e10_pow_five]
  field_simp

/-- All adjacent Wronskians have modulus `2`: `‖2i ω^{−k} e^{−iπ/5}‖ = 2`.

v3: l. 5255; l. 5974–5975 -/
theorem norm_adjacent_wronskian (k : ℤ) : ‖2 * I * ω ^ (-k) * exp (-(π * I / 5))‖ = 2 := by
  have hω : ‖ω‖ = 1 := by rw [omega_eq, norm_e10_pow]
  have he : ‖exp (-(π * I / 5))‖ = 1 := by
    rw [show -((π : ℂ) * I / 5) = ((-(π / 5) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, norm_mul, norm_zpow, hω, one_zpow, he]
  simp

end K3Atoms.SpecialValues
