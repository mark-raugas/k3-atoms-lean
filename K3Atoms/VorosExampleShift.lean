module

public import Mathlib
public import TauCeti.NumberTheory.LSeries.RiemannZeta.Bounds
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
public import TauCeti.Analysis.MellinTransform.HandelsmanLew
public import K3Atoms.VorosExample
public import K3Atoms.VorosContinuation

/-!
# The large-`a` expansion for the example by a line shift (the converse dictionary)

For the infinite two-ray family `λ = (n + 1/2)^{4/5}`, `ω⁻¹ (n + 1/2)^{4/5}` of
`K3Atoms.VorosExample`, the large-`a` expansion of the logarithm of the canonical product,
`logCanonProd(a) = b a^{5/4} − ζ_D(1) a − (4/5) log 2 + o(a^{−1/2})`, is proved from the zeta
function: this is the converse of the Voros–Mellin dictionary of arXiv:2608.12191 (v3) (the
sentence before eq. `eq:det-zeta0`) on this family. The Mellin transform
`𝓜[logCanonProd](z) = ζ_D(−z) π / (z sin πz)` (Mathlib's convention) continues to
`exMellin z = exZeta(−z) π / (z sin πz)`. In the strip `−3/2 ≤ Re z ≤ 1/2` the growth
`e^{2π|t|/5}` of `1 + ω^{−z}` and of `ζ(−4z/5)` (the latter by Tau Ceti's Euler–Maclaurin bound
and, for `Re ≤ 1/4`, the functional equation) is beaten by the decay `e^{−π|t|}` of
`1/(z sin πz)`, so Mellin inversion on `Re z = −3/2` and the line shift to `Re z = 1/2` apply.
The poles passed are simple: `−5/4` (the pole of `ζ`), `−1` (a zero of `sin πz`) and `0`
(the double zero of `z sin πz` against `ζ_D(0) = 0`); their residues give the three terms. The
coefficients agree with the dictionary (`voros_dictionary_exZero`), and the remainder is a power,
so Theorem C applies (`exists_zetaContinuation_exZero`).

## Main definitions

* `exMellin z = exZeta(−z) π / (z sin πz)`; `exPoles = {−5/4, −1, 0}`; `exReg` (the regular
  factor at `−5/4`); `exB = (5/4) exReg(−5/4)`, the leading coefficient.

## Main results

* `exists_norm_riemannZeta_le`: `‖ζ(u)‖ ≤ C (1 + |Im u|) e^{π|Im u|/2}` on
  `−2/5 ≤ Re u ≤ 6/5`, `|Im u| ≥ 1`.
* `exists_norm_exMellin_le`: `‖exMellin z‖ ≤ K e^{−(π/5 − 1/2)|Im z|}` on the strip, `|Im z| ≥ 2`;
  `integrable_exMellin_line`, `tendsto_exMellin_cocompact`.
* `residue_cpow_mul_eq`: `Res_{z₀} x^{−w} G(w) = x^{−z₀} lim (w − z₀) G(w)` at a simple pole;
  `tendsto_exMellin_neg_five_fourths`, `tendsto_exMellin_neg_one'`, `tendsto_exMellin_zero'`;
  `sum_residue_exMellin`.
* `logCanonProd_exZero_eq_mellinInv` (Mellin inversion), `isLittleO_logCanonProd_exZero` (the
  expansion), `voros_dictionary_exZero` (Theorem A on the example),
  `exists_zetaContinuation_exZero` (Theorem C on the example).

## What is assumed

Nothing. Tau Ceti supplies the line shift with the residue expansion
(`TauCeti.isLittleO_add_sum_residue_of_eventuallyEq_mellinInv`), the bound
`TauCeti.norm_riemannZeta_le_of_re_pos` and `Complex.norm_Gamma_le_Gamma_re`; Mathlib supplies
Mellin inversion (`mellinInv_mellin_eq`) and the functional equation of `ζ`. A Tau Ceti module.

## References

* arXiv:2608.12191 (v3), the Mellin dictionary before eq:det-zeta0
* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.5(iii)
* P. Flajolet, X. Gourdon, P. Dumas, *Mellin transforms and asymptotics: harmonic sums*,
  Theoret. Comput. Sci. **144** (1995)
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology Asymptotics
open Complex (I)
open K3Atoms.SpecialValues K3Atoms.ZetaReflection K3Atoms.VorosSum K3Atoms.HWKB

namespace K3Atoms.VorosExample

/-! ### Growth of `ζ` in a vertical strip -/

/-- `‖cos z‖ ≤ exp |Im z|`. -/
theorem norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_two]
  have h1 : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; gcongr; simp; exact neg_le_abs _
  have h2 : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; gcongr; simp; exact le_abs_self _
  linarith [norm_add_le (Complex.exp (z * I)) (Complex.exp (-z * I))]

/-- A bound for `ζ` on `Re s > 0` away from the pole: `‖ζ(s)‖ ≤ 2 + ‖s‖/Re s` for
`|Im s| ≥ 1` (from Tau Ceti's Euler–Maclaurin bound). -/
theorem norm_riemannZeta_le_of_im {s : ℂ} (hs : 0 < s.re) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 2 + ‖s‖ / s.re := by
  have h := TauCeti.norm_riemannZeta_le_of_re_pos hs
  have h1 : 1 ≤ ‖s - 1‖ := ht.trans (by
    have := Complex.abs_im_le_norm (s - 1); simpa using this)
  have : ‖s - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  linarith

/-- `‖s‖ ≤ |Re s| + |Im s|`. -/
theorem norm_le_abs_re_add_abs_im (s : ℂ) : ‖s‖ ≤ |s.re| + |s.im| := by
  have := Complex.norm_le_abs_re_add_abs_im s; exact this

/-- **Growth of `ζ` in the strip `−2/5 ≤ Re u ≤ 6/5`**: `‖ζ(u)‖ ≤ C (1 + |Im u|) e^{π|Im u|/2}`
for `|Im u| ≥ 1` (the bound for `Re u ≥ 1/4` from the Euler–Maclaurin estimate, for `Re u ≤ 1/4`
through the functional equation). -/
theorem exists_norm_riemannZeta_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, -2 / 5 ≤ u.re → u.re ≤ 6 / 5 → 1 ≤ |u.im| →
      ‖riemannZeta u‖ ≤ C * (1 + |u.im|) * Real.exp (π * |u.im| / 2) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (3 / 4 : ℝ)) (b := 7 / 5)).exists_bound_of_continuousOn
    (f := Real.Gamma) (fun x hx ↦ (Real.differentiableAt_Gamma (fun m hm ↦ by
      have := hx.1; have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)).continuousAt.continuousWithinAt)
  refine ⟨max 12 (2 * |M| * 12), by positivity, fun u h1 h2 ht ↦ ?_⟩
  set t := |u.im|
  have hexp : 1 ≤ Real.exp (π * t / 2) := Real.one_le_exp (by positivity)
  have ht0 : 0 ≤ t := abs_nonneg _
  rcases le_or_gt (1 / 4) u.re with hre | hre
  · -- direct bound
    have h := norm_riemannZeta_le_of_im (by linarith) ht
    have hn : ‖u‖ ≤ 2 + t := (norm_le_abs_re_add_abs_im u).trans (by
      have : |u.re| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith)
    have hd : ‖u‖ / u.re ≤ 4 * (2 + t) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg u]
    calc ‖riemannZeta u‖ ≤ 2 + 4 * (2 + t) := by linarith
      _ ≤ 12 * (1 + t) * 1 := by nlinarith
      _ ≤ max 12 (2 * |M| * 12) * (1 + t) * Real.exp (π * t / 2) := by
        gcongr; exact le_max_left _ _
  · -- functional equation at `s = 1 - u`
    set s := 1 - u with hs
    have hsre : s.re = 1 - u.re := by simp [hs]
    have hsim : |s.im| = t := by simp [hs, t, abs_neg]
    have hs1 : 3 / 4 ≤ s.re := by rw [hsre]; linarith
    have hs2 : s.re ≤ 7 / 5 := by rw [hsre]; linarith
    have hsn : ∀ n : ℕ, s ≠ -n := fun n h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [n.cast_nonneg (α := ℝ)]
    have hs1' : s ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; rw [hsim.symm, this] at ht; norm_num at ht
    have hfe := riemannZeta_one_sub hsn hs1'
    rw [show 1 - s = u by ring] at hfe
    rw [hfe]
    have hpow : ‖(2 * (π : ℂ)) ^ (-s)‖ ≤ 1 := by
      rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
        (by linarith)
    have hΓ : ‖Complex.Gamma s‖ ≤ |M| := by
      refine (Complex.norm_Gamma_le_Gamma_re (by linarith)).trans ?_
      exact (le_abs_self _).trans ((hM _ ⟨hs1, hs2⟩).trans (le_abs_self _))
    have hcos : ‖Complex.cos (π * s / 2)‖ ≤ Real.exp (π * t / 2) := by
      refine (norm_cos_le_exp_abs_im _).trans (le_of_eq ?_)
      congr 1
      rw [show (π * s / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) * s by push_cast; ring, Complex.im_ofReal_mul,
        abs_mul, abs_of_pos (by positivity), hsim]
      ring
    have hζ : ‖riemannZeta s‖ ≤ 12 * (1 + t) := by
      have h := norm_riemannZeta_le_of_im (by linarith) (hsim ▸ ht)
      have hn : ‖s‖ ≤ 2 + t := (norm_le_abs_re_add_abs_im s).trans (by
        have : |s.re| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
        linarith)
      have hd : ‖s‖ / s.re ≤ 2 * (2 + t) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg s]
      linarith
    calc ‖2 * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2) * riemannZeta s‖
        = 2 * ‖(2 * (π : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ * ‖Complex.cos (π * s / 2)‖ *
          ‖riemannZeta s‖ := by simp
      _ ≤ 2 * 1 * |M| * Real.exp (π * t / 2) * (12 * (1 + t)) := by gcongr
      _ = (2 * |M| * 12) * (1 + t) * Real.exp (π * t / 2) := by ring
      _ ≤ max 12 (2 * |M| * 12) * (1 + t) * Real.exp (π * t / 2) := by
        gcongr; exact le_max_right _ _

/-! ### The continued Mellin transform and its decay -/

/-- The Mellin transform of `logCanonProd` for the example, continued: `ζ_D(−z) π / (z sin πz)`. -/
noncomputable def exMellin (z : ℂ) : ℂ := exZeta (-z) * (π / (z * Complex.sin (π * z)))

/-- `exMellin` is holomorphic off `−5/4` and the zeros of `z sin πz`. -/
theorem differentiableAt_exMellin {z : ℂ} (h54 : z ≠ -5 / 4)
    (hz : z * Complex.sin (π * z) ≠ 0) : DifferentiableAt ℂ exMellin z := by
  have h54' : -z ≠ 5 / 4 := fun h ↦ h54 (by rw [← neg_neg z, h]; norm_num)
  have hζ : DifferentiableAt ℂ (fun z : ℂ ↦ exZeta (-z)) z :=
    (differentiableAt_exZeta h54').comp z differentiableAt_id.neg
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ w * Complex.sin (π * w)) z :=
    differentiableAt_id.mul (Complex.differentiable_sin.differentiableAt.comp z
      ((differentiableAt_const _).mul differentiableAt_id))
  have hq : DifferentiableAt ℂ (fun w : ℂ ↦ (π : ℂ) / (w * Complex.sin (π * w))) z :=
    (differentiableAt_const (π : ℂ)).div (c := fun _ ↦ (π : ℂ)) hd hz
  exact hζ.mul hq

/-- In the strip `−3/2 ≤ Re z ≤ 1/2`, `z sin πz` vanishes only at `−1` and `0`. -/
theorem mul_sin_ne_zero {z : ℂ} (h1 : -3 / 2 ≤ z.re) (h2 : z.re ≤ 1 / 2) (hm1 : z ≠ -1)
    (h0 : z ≠ 0) : z * Complex.sin (π * z) ≠ 0 := by
  refine mul_ne_zero h0 ?_
  rw [Ne, Complex.sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  have hz : z = k := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
    exact mul_left_cancel₀ hπ (by rw [hk]; ring)
  rw [hz, Complex.intCast_re] at h1 h2
  have h1' : (-2 : ℤ) < k := by
    have : (-2 : ℝ) < k := by linarith
    exact_mod_cast this
  have h2' : k < (1 : ℤ) := by
    have : (k : ℝ) < 1 := by linarith
    exact_mod_cast this
  interval_cases k
  · exact hm1 (by rw [hz]; push_cast; ring)
  · exact h0 (by rw [hz]; push_cast; ring)

/-- `‖1 + ω^{−z}‖ ≤ 2 e^{2π|Im z|/5}`. -/
theorem norm_one_add_omegaPow_neg_le (z : ℂ) :
    ‖1 + omegaPow (-z)‖ ≤ 2 * Real.exp (2 * π * |z.im| / 5) := by
  have h : ‖omegaPow (-z)‖ ≤ Real.exp (2 * π * |z.im| / 5) := by
    rw [omegaPow, Complex.norm_exp]
    gcongr
    have : (2 * (π : ℂ) * I * -z / 5).re = 2 * π * z.im / 5 := by
      simp [Complex.mul_re]
    rw [this]
    have := le_abs_self z.im
    nlinarith [Real.pi_pos]
  have h1 : (1 : ℝ) ≤ Real.exp (2 * π * |z.im| / 5) := Real.one_le_exp (by positivity)
  calc ‖1 + omegaPow (-z)‖ ≤ 1 + ‖omegaPow (-z)‖ := by
        simpa using norm_add_le (1 : ℂ) (omegaPow (-z))
    _ ≤ _ := by linarith

/-- `‖2^{−4z/5} − 1‖ ≤ 5` for `Re z ≥ −3/2`. -/
theorem norm_two_cpow_sub_one_le {z : ℂ} (h1 : -3 / 2 ≤ z.re) :
    ‖(2 : ℂ) ^ (4 * -z / 5) - 1‖ ≤ 5 := by
  have h : ‖(2 : ℂ) ^ (4 * -z / 5)‖ ≤ 4 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    have hre : (4 * -z / 5).re ≤ 2 := by
      simp; linarith
    calc (2 : ℝ) ^ (4 * -z / 5).re ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hre
      _ = 4 := by norm_num
  calc ‖(2 : ℂ) ^ (4 * -z / 5) - 1‖ ≤ ‖(2 : ℂ) ^ (4 * -z / 5)‖ + 1 := by
        simpa using norm_sub_le ((2 : ℂ) ^ (4 * -z / 5)) 1
    _ ≤ 5 := by linarith

/-- `‖sin w‖ ≥ (e^{|Im w|} − 1)/2`. -/
theorem norm_sin_ge (w : ℂ) : (Real.exp |w.im| - 1) / 2 ≤ ‖Complex.sin w‖ := by
  have hdef : Complex.sin w = (Complex.exp (-w * I) - Complex.exp (w * I)) * I / 2 := rfl
  rw [hdef, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  gcongr
  have e1 : ‖Complex.exp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖Complex.exp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have h := abs_norm_sub_norm_le (Complex.exp (-w * I)) (Complex.exp (w * I))
  rw [e1, e2] at h
  rcases le_total 0 w.im with hw | hw
  · rw [abs_of_nonneg hw]
    have : Real.exp (-w.im) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith [le_abs_self (Real.exp w.im - Real.exp (-w.im))]
  · rw [abs_of_nonpos hw]
    have : Real.exp w.im ≤ 1 := Real.exp_le_one_iff.2 hw
    linarith [neg_abs_le (Real.exp w.im - Real.exp (-w.im))]

/-- `‖π/(z sin πz)‖ ≤ 2π e^{−π|Im z|}` for `|Im z| ≥ 2`. -/
theorem norm_pi_div_mul_sin_le {z : ℂ} (ht : 2 ≤ |z.im|) :
    ‖(π : ℂ) / (z * Complex.sin (π * z))‖ ≤ 2 * π * Real.exp (-(π * |z.im|)) := by
  set t := |z.im|
  have hπ := Real.pi_pos
  have hsin := norm_sin_ge (π * z)
  have him : |((π : ℂ) * z).im| = π * t := by
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hπ]
  rw [him] at hsin
  have hE : 2 ≤ Real.exp (π * t) := by
    have : (1 : ℝ) + π * t ≤ Real.exp (π * t) := by
      have := Real.add_one_le_exp (π * t); linarith
    nlinarith [Real.pi_gt_three]
  have hsin' : Real.exp (π * t) / 4 ≤ ‖Complex.sin (π * z)‖ := by linarith
  have hz : 2 ≤ ‖z‖ := ht.trans (Complex.abs_im_le_norm z)
  have hpos : 0 < Real.exp (π * t) / 4 := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hπ.le, norm_mul,
    div_le_iff₀ (mul_pos (by linarith) (hpos.trans_le hsin'))]
  calc π = 2 * π * (Real.exp (-(π * t)) * Real.exp (π * t)) / 2 := by
        rw [← Real.exp_add]; simp
    _ ≤ 2 * π * Real.exp (-(π * t)) * (‖z‖ * ‖Complex.sin (π * z)‖) := by
        have : Real.exp (π * t) / 2 ≤ ‖z‖ * ‖Complex.sin (π * z)‖ := by
          nlinarith [hsin', hz]
        have h0 : 0 ≤ 2 * π * Real.exp (-(π * t)) := by positivity
        nlinarith

/-- The decay rate `π/5 − 1/2 > 0` of `exMellin` on vertical lines. -/
theorem decay_pos : 0 < π / 5 - 1 / 2 := by linarith [Real.pi_gt_three]

/-- **Decay of `exMellin` in the strip `−3/2 ≤ Re z ≤ 1/2`**:
`‖exMellin z‖ ≤ K e^{−(π/5 − 1/2)|Im z|}` for `|Im z| ≥ 2`: the growth `e^{2π|t|/5}` of
`1 + ω^{−z}` and of `ζ(−4z/5)` against the decay `e^{−π|t|}` of `π/(z sin πz)` (the factor
`1 + |t|` of the bound on `ζ` is absorbed into `e^{|t|/2}`). -/
theorem exists_norm_exMellin_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, -3 / 2 ≤ z.re → z.re ≤ 1 / 2 → 2 ≤ |z.im| →
      ‖exMellin z‖ ≤ K * Real.exp (-(π / 5 - 1 / 2) * |z.im|) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_riemannZeta_le
  refine ⟨40 * π * C, by positivity, fun z h1 h2 ht ↦ ?_⟩
  set t := |z.im| with htdef
  have hπ := Real.pi_pos
  have hu_im : |(4 * -z / 5).im| = 4 / 5 * t := by
    simp [htdef, abs_div, abs_mul, abs_neg]; ring
  have hu_re : (4 * -z / 5).re = -(4 / 5 * z.re) := by simp; ring
  have hζ := hC (4 * -z / 5) (by rw [hu_re]; linarith) (by rw [hu_re]; linarith)
    (by rw [hu_im]; linarith)
  rw [hu_im] at hζ
  have hA := norm_one_add_omegaPow_neg_le z
  have hB := norm_two_cpow_sub_one_le h1
  have hS := norm_pi_div_mul_sin_le ht
  have hE1 : Real.exp (π * (4 / 5 * t) / 2) = Real.exp (2 * π * t / 5) := by ring_nf
  rw [hE1] at hζ
  have hlin : 1 + 4 / 5 * t ≤ 2 * Real.exp (t / 2) := by
    have := Real.add_one_le_exp (t / 2); linarith
  have hnorm : ‖exMellin z‖ = ‖1 + omegaPow (-z)‖ * ‖(2 : ℂ) ^ (4 * -z / 5) - 1‖ *
      ‖riemannZeta (4 * -z / 5)‖ * ‖(π : ℂ) / (z * Complex.sin (π * z))‖ := by
    simp only [exMellin, exZeta, norm_mul]
  rw [hnorm]
  calc _ ≤ (2 * Real.exp (2 * π * t / 5)) * 5 *
        (C * (1 + 4 / 5 * t) * Real.exp (2 * π * t / 5)) * (2 * π * Real.exp (-(π * t))) := by
        gcongr
    _ = 20 * π * C * (1 + 4 / 5 * t) *
        (Real.exp (2 * π * t / 5) * Real.exp (2 * π * t / 5) * Real.exp (-(π * t))) := by ring
    _ ≤ 20 * π * C * (2 * Real.exp (t / 2)) *
        (Real.exp (2 * π * t / 5) * Real.exp (2 * π * t / 5) * Real.exp (-(π * t))) := by
        gcongr
    _ = 40 * π * C * Real.exp (-(π / 5 - 1 / 2) * t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        have : Real.exp (t / 2) * Real.exp (2 * π * t / 5 + 2 * π * t / 5 + -(π * t)) =
            Real.exp (-(π / 5 - 1 / 2) * t) := by rw [← Real.exp_add]; ring_nf
        rw [← this]; ring

/-- `y ↦ e^{−a|y|}` is integrable on `ℝ` for `a > 0`. -/
theorem integrable_exp_neg_mul_abs' {a : ℝ} (ha : 0 < a) :
    Integrable fun y : ℝ ↦ Real.exp (-a * |y|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic ha 0).congr_fun (fun y hy ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos hy]; ring_nf
  · refine (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).congr_fun (fun y hy ↦ ?_)
      measurableSet_Ioi
    rw [abs_of_pos (mem_Ioi.1 hy)]

/-- A continuous function on `ℝ` with `‖g y‖ ≤ K e^{−a|y|}` for `|y| ≥ 2` is integrable. -/
theorem integrable_of_norm_le_exp {g : ℝ → ℂ} (hg : Continuous g) {K a : ℝ} (ha : 0 < a)
    (hb : ∀ y : ℝ, 2 ≤ |y| → ‖g y‖ ≤ K * Real.exp (-a * |y|)) : Integrable g := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ((integrable_exp_neg_mul_abs' ha).const_mul (|M| * Real.exp (2 * a) + |K|)).mono'
    hg.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hE : 0 < Real.exp (-a * |y|) := Real.exp_pos _
  rcases le_or_gt 2 |y| with hy | hy
  · calc ‖g y‖ ≤ K * Real.exp (-a * |y|) := hb y hy
      _ ≤ |K| * Real.exp (-a * |y|) := by gcongr; exact le_abs_self K
      _ ≤ _ := by
        have : 0 ≤ |M| * Real.exp (2 * a) := by positivity
        nlinarith
  · have hy' : y ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    have h1 : 1 ≤ Real.exp (2 * a) * Real.exp (-a * |y|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc ‖g y‖ ≤ M := hM y hy'
      _ ≤ |M| * (Real.exp (2 * a) * Real.exp (-a * |y|)) := by
          nlinarith [le_abs_self M, abs_nonneg M]
      _ ≤ _ := by nlinarith [abs_nonneg K]

/-- The poles of `exMellin` in the strip `−3/2 < Re z < 1/2`. -/
noncomputable def exPoles : Finset ℂ := {-5 / 4, -1, 0}

/-- `exMellin` is holomorphic on the closed strip `−3/2 ≤ Re z ≤ 1/2` off `exPoles`. -/
theorem differentiableAt_exMellin_of_strip {z : ℂ} (h1 : -3 / 2 ≤ z.re) (h2 : z.re ≤ 1 / 2)
    (hz : z ∉ (exPoles : Set ℂ)) : DifferentiableAt ℂ exMellin z := by
  simp only [exPoles, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
    not_or] at hz
  exact differentiableAt_exMellin hz.1 (mul_sin_ne_zero h1 h2 hz.2.1 hz.2.2)

/-- `exMellin` is continuous on a vertical line `Re z = c` of the strip avoiding the poles. -/
theorem continuous_exMellin_line {c : ℝ} (h1 : -3 / 2 ≤ c) (h2 : c ≤ 1 / 2) (h54 : c ≠ -5 / 4)
    (hm1 : c ≠ -1) (h0 : c ≠ 0) : Continuous fun y : ℝ ↦ exMellin (c + y * I) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  have hre : ((c : ℂ) + y * I).re = c := by simp
  have hnot : (c : ℂ) + y * I ∉ (exPoles : Set ℂ) := by
    simp only [exPoles, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff, not_or]
    refine ⟨fun h ↦ h54 ?_, fun h ↦ hm1 ?_, fun h ↦ h0 ?_⟩ <;>
      · have := congrArg Complex.re h; simp at this; linarith
  exact ContinuousAt.comp (f := fun y : ℝ ↦ (c : ℂ) + y * I) (g := exMellin)
    (differentiableAt_exMellin_of_strip (by rw [hre]; exact h1) (by rw [hre]; exact h2)
      hnot).continuousAt (by fun_prop)

/-- `exMellin` is integrable on such a line (the decay `exists_norm_exMellin_le`). -/
theorem integrable_exMellin_line {c : ℝ} (h1 : -3 / 2 ≤ c) (h2 : c ≤ 1 / 2) (h54 : c ≠ -5 / 4)
    (hm1 : c ≠ -1) (h0 : c ≠ 0) : Integrable fun y : ℝ ↦ exMellin (c + y * I) := by
  obtain ⟨K, -, hK⟩ := exists_norm_exMellin_le
  refine integrable_of_norm_le_exp (K := K) (continuous_exMellin_line h1 h2 h54 hm1 h0) decay_pos
    fun y hy ↦ ?_
  have := hK (c + y * I) (by simpa using h1) (by simpa using h2) (by simpa using hy)
  simpa using this

/-- **Uniform decay**: `exMellin(σ + iT) → 0` as `|T| → ∞`, uniformly for
`σ ∈ [−3/2, 1/2]` (the hypothesis DLMF 2.5.34 of the line shift). -/
theorem tendsto_exMellin_cocompact :
    Tendsto (fun w : ℝ × ℝ ↦ exMellin (w.2 + w.1 * I))
      (cocompact ℝ ×ˢ 𝓟 (Icc (-3 / 2) (1 / 2))) (𝓝 0) := by
  obtain ⟨K, -, hK⟩ := exists_norm_exMellin_le
  have h1 : Tendsto (fun t : ℝ ↦ |t|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  have hb : Tendsto (fun t : ℝ ↦ K * Real.exp (-(π / 5 - 1 / 2) * |t|)) (cocompact ℝ) (𝓝 0) := by
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id.const_mul_atTop decay_pos).comp h1)).const_mul K
    rw [mul_zero] at h2
    refine h2.congr fun t ↦ ?_
    simp only [Function.comp_def, id, neg_mul]
  refine squeeze_zero_norm' ?_ (hb.comp tendsto_fst)
  have hev : ∀ᶠ t : ℝ in cocompact ℝ, 2 ≤ |t| := h1.eventually_ge_atTop 2
  filter_upwards [hev.prod_mk (mem_principal_self (Icc (-3 / 2 : ℝ) (1 / 2)))] with w hw
  have := hK (w.2 + w.1 * I) (by simpa using hw.2.1) (by simpa using hw.2.2) (by simpa using hw.1)
  simpa using this

/-! ### Residues -/

/-- **Residue at a simple pole**: if `G` is holomorphic on a punctured neighbourhood of `z₀` and
`(w − z₀) G(w) → L`, then `Res_{z₀} x^{−w} G(w) = x^{−z₀} L` for `x > 0`. -/
theorem residue_cpow_mul_eq {G : ℂ → ℂ} {z₀ L : ℂ} {x : ℝ} (hx : 0 < x)
    (hG : ∀ᶠ w in 𝓝[≠] z₀, DifferentiableAt ℂ G w)
    (hL : Tendsto (fun w ↦ (w - z₀) * G w) (𝓝[≠] z₀) (𝓝 L)) :
    TauCeti.Contour.residue (fun w ↦ (x : ℂ) ^ (-w) * G w) z₀ = (x : ℂ) ^ (-z₀) * L := by
  set Ψ : ℂ → ℂ := Function.update (fun w ↦ (w - z₀) * G w) z₀ L with hΨ
  have hΨc : ContinuousAt Ψ z₀ := continuousAt_update_same.2 hL
  have hΨd : ∀ᶠ w in 𝓝[≠] z₀, DifferentiableAt ℂ Ψ w := by
    filter_upwards [hG, self_mem_nhdsWithin] with w hw hne
    have heq : (fun w ↦ (w - z₀) * G w) =ᶠ[𝓝 w] Ψ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hne] with v hv
      rw [hΨ, Function.update_of_ne hv]
    exact ((differentiableAt_id.sub (differentiableAt_const _)).mul hw).congr_of_eventuallyEq
      heq.symm
  have hΨa : AnalyticAt ℂ Ψ z₀ :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hΨd hΨc
  have hφ : AnalyticAt ℂ (fun w ↦ (x : ℂ) ^ (-w) * Ψ w) z₀ :=
    (analyticAt_const.cpow analyticAt_id.neg (Complex.ofReal_mem_slitPlane.mpr hx)).mul hΨa
  have heq : (fun w ↦ (x : ℂ) ^ (-w) * G w) =ᶠ[𝓝[≠] z₀]
      fun w ↦ (x : ℂ) ^ (-w) * Ψ w / (w - z₀) ^ (0 + 1) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w - z₀ ≠ 0 := sub_ne_zero.2 hw
    rw [hΨ, Function.update_of_ne hw, zero_add, pow_one]
    field_simp
  rw [TauCeti.Contour.residue_congr_nhdsNE heq,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hφ 0]
  simp [hΨ]

/-- `(w − z₀)/B(w) → 1/b` at a simple zero `z₀` of `B` with `B′(z₀) = b ≠ 0`. -/
theorem tendsto_sub_div_of_hasDerivAt {B : ℂ → ℂ} {b z₀ : ℂ} (hB : HasDerivAt B b z₀)
    (h0 : B z₀ = 0) (hb : b ≠ 0) :
    Tendsto (fun w ↦ (w - z₀) / B w) (𝓝[≠] z₀) (𝓝 b⁻¹) := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hB).inv₀ hb
  refine h.congr fun w ↦ ?_
  simp [slope_def_field, h0]

/-- `π z ↦ sin(πz)` has derivative `π cos(πz₀)` at `z₀`. -/
theorem hasDerivAt_sin_pi_mul (z₀ : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.sin (π * w)) (Complex.cos (π * z₀) * π) z₀ := by
  have h := (Complex.hasDerivAt_sin (π * z₀)).comp z₀ ((hasDerivAt_id z₀).const_mul (π : ℂ))
  simp only [mul_one] at h
  exact h

/-- Near each of its poles, `exMellin` is holomorphic on a punctured neighbourhood. -/
theorem eventually_differentiableAt_exMellin {z₀ : ℂ} (hz₀ : z₀ ∈ exPoles) :
    ∀ᶠ w in 𝓝[≠] z₀, DifferentiableAt ℂ exMellin w := by
  have hopen : IsOpen {w : ℂ | -3 / 2 < w.re ∧ w.re < 1 / 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).and
      (isOpen_lt Complex.continuous_re continuous_const)
  have hmem : z₀ ∈ {w : ℂ | -3 / 2 < w.re ∧ w.re < 1 / 2} := by
    simp only [exPoles, Finset.mem_insert, Finset.mem_singleton] at hz₀
    rcases hz₀ with rfl | rfl | rfl <;> norm_num
  -- the other poles are at positive distance
  have hfin : ∀ᶠ w in 𝓝[≠] z₀, w ∉ (exPoles : Set ℂ) := by
    have : ((exPoles : Set ℂ) \ {z₀}).Finite := (Finset.finite_toSet _).sdiff
    have hcl : IsClosed ((exPoles : Set ℂ) \ {z₀}) := this.isClosed
    have hnot : z₀ ∉ (exPoles : Set ℂ) \ {z₀} := fun h ↦ h.2 rfl
    filter_upwards [nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hnot), self_mem_nhdsWithin]
      with w hw hne hmemP
    exact hw ⟨hmemP, hne⟩
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), hfin] with w hw hwP
  exact differentiableAt_exMellin_of_strip hw.1.le hw.2.le hwP

/-- `z ↦ π/(z sin πz)` is continuous where `z sin πz ≠ 0`. -/
theorem continuousAt_pi_div_mul_sin {z : ℂ} (hz : z * Complex.sin (π * z) ≠ 0) :
    ContinuousAt (fun w : ℂ ↦ (π : ℂ) / (w * Complex.sin (π * w))) z := by
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ w * Complex.sin (π * w)) z :=
    differentiableAt_id.mul (Complex.differentiable_sin.differentiableAt.comp z
      ((differentiableAt_const _).mul differentiableAt_id))
  exact ((differentiableAt_const (π : ℂ)).div (c := fun _ ↦ (π : ℂ)) hd hz).continuousAt

/-- The simple pole of `exMellin` at `z = −1` (the zero of `sin πz`). -/
theorem tendsto_exMellin_neg_one :
    Tendsto (fun w ↦ (w - (-1)) * exMellin w) (𝓝[≠] (-1))
      (𝓝 (exZeta 1 * π / (-1) * (Complex.cos (π * (-1)) * π)⁻¹)) := by
  have hA : ContinuousAt (fun w : ℂ ↦ exZeta (-w) * π / w) (-1) := by
    have h1 : ContinuousAt (fun w : ℂ ↦ exZeta (-w)) (-1) :=
      ((differentiableAt_exZeta (by norm_num : -(-1 : ℂ) ≠ 5 / 4)).continuousAt).comp
        (f := fun w : ℂ ↦ -w) (g := exZeta) continuous_neg.continuousAt
    exact (h1.mul continuousAt_const).div continuousAt_id (by norm_num)
  have hB := tendsto_sub_div_of_hasDerivAt (hasDerivAt_sin_pi_mul (-1))
    (by simp [Complex.sin_neg]) (by
      rw [show (π : ℂ) * -1 = -π by ring, Complex.cos_neg, Complex.cos_pi]
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_pos.ne'))
  have h := (hA.tendsto.mono_left nhdsWithin_le_nhds).mul hB
  simp only [neg_neg] at h
  refine h.congr fun w ↦ ?_
  simp only [exMellin]
  ring

/-- The simple pole of `exMellin` at `z = 0`: the double zero of `z sin πz` against the zero
`ζ_D(0) = 0`. -/
theorem tendsto_exMellin_zero :
    Tendsto (fun w ↦ (w - 0) * exMellin w) (𝓝[≠] 0)
      (𝓝 ((4 / 5 * Real.log 2 : ℂ) * π * (Complex.cos (π * 0) * π)⁻¹)) := by
  have hd : HasDerivAt (fun w : ℂ ↦ exZeta (-w)) (4 / 5 * Real.log 2 : ℂ) 0 := by
    have h := (neg_zero (G := ℂ)) ▸ hasDerivAt_exZeta_zero
    have h2 := h.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    simpa [Function.comp_def] using h2
  have hA : Tendsto (fun w : ℂ ↦ exZeta (-w) / w * π) (𝓝[≠] 0)
      (𝓝 ((4 / 5 * Real.log 2 : ℂ) * π)) := by
    have h := (hasDerivAt_iff_tendsto_slope.1 hd).mul_const (π : ℂ)
    refine h.congr fun w ↦ ?_
    simp [slope_def_field, exZeta_zero]
  have hB := tendsto_sub_div_of_hasDerivAt (hasDerivAt_sin_pi_mul 0) (by simp) (by
    simp)
  refine (hA.mul hB).congr fun w ↦ ?_
  simp only [exMellin, sub_zero]
  ring

/-- The regular factor of `exMellin` at `z = −5/4`: `exMellin z = ζ(−4z/5) · exReg z`. -/
noncomputable def exReg (w : ℂ) : ℂ :=
  (1 + omegaPow (-w)) * ((2 : ℂ) ^ (4 * -w / 5) - 1) * ((π : ℂ) / (w * Complex.sin (π * w)))

/-- The simple pole of `exMellin` at `z = −5/4` (the pole of `ζ(−4z/5)`). -/
theorem tendsto_exMellin_neg_five_fourths :
    Tendsto (fun w ↦ (w - (-5 / 4)) * exMellin w) (𝓝[≠] (-5 / 4))
      (𝓝 (-(5 / 4) * exReg (-5 / 4))) := by
  have hRc : ContinuousAt exReg (-5 / 4) := by
    have hω : Continuous fun w : ℂ ↦ omegaPow (-w) := by unfold omegaPow; fun_prop
    have h2 : Continuous fun w : ℂ ↦ (2 : ℂ) ^ (4 * -w / 5) :=
      continuous_const.cpow (by fun_prop) (fun _ ↦ Or.inl (by norm_num))
    have hs := continuousAt_pi_div_mul_sin (z := -5 / 4)
      (mul_sin_ne_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    exact ((continuous_const.add hω).mul (h2.sub continuous_const)).continuousAt.mul hs
  set u : ℂ → ℂ := fun w ↦ 4 * -w / 5 with hu
  have hut : Tendsto u (𝓝[≠] (-5 / 4)) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw h ↦
      hw (mem_singleton_iff.2 ?_)⟩
    · have : Tendsto u (𝓝 (-5 / 4)) (𝓝 (u (-5 / 4))) := (by fun_prop : Continuous u).tendsto _
      rw [show u (-5 / 4) = 1 by simp only [hu]; norm_num] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have h' : 4 * -w / 5 = 1 := h
      linear_combination -5 / 4 * h'
  have hζ : Tendsto (fun w ↦ (w - (-5 / 4)) * riemannZeta (u w)) (𝓝[≠] (-5 / 4))
      (𝓝 (-(5 / 4))) := by
    have h := (riemannZeta_residue_one.comp hut).const_mul (-(5 / 4) : ℂ)
    rw [mul_one] at h
    refine h.congr fun w ↦ ?_
    simp only [Function.comp_def, hu]
    ring
  have h := hζ.mul (hRc.tendsto.mono_left nhdsWithin_le_nhds)
  refine h.congr fun w ↦ ?_
  simp only [exMellin, exZeta, exReg, hu]
  ring

/-! ### Mellin inversion, the line shift and the expansion -/

/-- The leading coefficient `b = (5/4) · exReg(−5/4)` (minus the residue at `−5/4`). -/
noncomputable def exB : ℂ := 5 / 4 * exReg (-5 / 4)

/-- The line `Re z = −3/2` lies in the Mellin strip of the example. -/
theorem exZero_mem_mellinStrip {y : ℝ} : ((-3 / 2 : ℝ) : ℂ) + y * I ∈ mellinStrip exZero.σ₀ := by
  rw [mem_mellinStrip, exZero_σ₀]; norm_num

/-- On the line `Re z = −3/2`, the Mellin transform of `logCanonProd` is `exMellin`. -/
theorem mellin_logCanonProd_exZero_line (y : ℝ) :
    mellin (logCanonProd exZero.lam) (((-3 / 2 : ℝ) : ℂ) + y * I) =
      exMellin (((-3 / 2 : ℝ) : ℂ) + y * I) :=
  mellin_logCanonProd_exZero exZero_mem_mellinStrip

/-- **Mellin inversion for the example** on the line `Re z = −3/2`. -/
theorem logCanonProd_exZero_eq_mellinInv {x : ℝ} (hx : 0 < x) :
    logCanonProd exZero.lam x = mellinInv (-3 / 2) exMellin x := by
  have hconv := mellinConvergent_logCanonProd exZero exZero_σ₀_lt_two three_pi_div_five_pos
    abs_arg_exZero_le (z := ((-3 / 2 : ℝ) : ℂ)) (by rw [mem_mellinStrip, exZero_σ₀]; norm_num)
  have hint : Complex.VerticalIntegrable (mellin (logCanonProd exZero.lam)) (-3 / 2) := by
    have h := integrable_exMellin_line (c := -3 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    exact (mellin_logCanonProd_exZero_line y).symm
  have hcont : ContinuousAt (logCanonProd exZero.lam) x :=
    (continuousOn_logCanonProd exZero exZero_σ₀_lt_two three_pi_div_five_pos
      abs_arg_exZero_le).continuousAt (Ici_mem_nhds hx)
  rw [← mellinInv_mellin_eq (-3 / 2) _ hx hconv hint hcont]
  simp only [mellinInv]
  congr 2
  funext y
  rw [mellin_logCanonProd_exZero_line]

/-- The residue of `exMellin` at `−1` is `ζ_D(1)`. -/
theorem tendsto_exMellin_neg_one' :
    Tendsto (fun w ↦ (w - (-1)) * exMellin w) (𝓝[≠] (-1)) (𝓝 (exZeta 1)) := by
  convert tendsto_exMellin_neg_one using 2
  rw [show (π : ℂ) * -1 = -π by ring, Complex.cos_neg, Complex.cos_pi]
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  field_simp

/-- The residue of `exMellin` at `0` is `(4/5) log 2 = −ζ_D′(0)`. -/
theorem tendsto_exMellin_zero' :
    Tendsto (fun w ↦ (w - 0) * exMellin w) (𝓝[≠] 0) (𝓝 (4 / 5 * Real.log 2 : ℂ)) := by
  convert tendsto_exMellin_zero using 2
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  simp only [mul_zero, Complex.cos_zero, one_mul]
  field_simp

/-- The sum of the residues of `x^{−z} exMellin(z)` at `−5/4`, `−1`, `0`. -/
theorem sum_residue_exMellin {x : ℝ} (hx : 0 < x) :
    ∑ z ∈ exPoles, TauCeti.Contour.residue (fun w ↦ (x : ℂ) ^ (-w) * exMellin w) z =
      -(exB * ((x ^ (5 / 4 : ℝ) : ℝ) : ℂ)) + exZeta 1 * x + (4 / 5 * Real.log 2 : ℂ) := by
  have hm : (-5 / 4 : ℂ) ∉ ({-1, 0} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; constructor <;> norm_num
  have hm' : (-1 : ℂ) ∉ ({0} : Finset ℂ) := by simp
  rw [exPoles, Finset.sum_insert hm, Finset.sum_insert hm', Finset.sum_singleton,
    residue_cpow_mul_eq hx (eventually_differentiableAt_exMellin (by simp [exPoles]))
      tendsto_exMellin_neg_five_fourths,
    residue_cpow_mul_eq hx (eventually_differentiableAt_exMellin (by simp [exPoles]))
      tendsto_exMellin_neg_one',
    residue_cpow_mul_eq hx (eventually_differentiableAt_exMellin (by simp [exPoles]))
      tendsto_exMellin_zero']
  have e1 : -(-5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, ← Complex.ofReal_cpow hx.le, neg_neg, Complex.cpow_one, neg_zero, Complex.cpow_zero, exB]
  ring

/-- **The large-`a` expansion of `log` of the canonical product for the example** (the converse
direction of the Voros–Mellin dictionary): with `b = (5/4) exReg(−5/4)`,
`logCanonProd(a) = b a^{5/4} − ζ_D(1) a − (4/5) log 2 + o(a^{−1/2})` as `a → +∞`. Mellin
inversion on `Re z = −3/2` (`logCanonProd_exZero_eq_mellinInv`) and the shift of the line to
`Re z = 1/2` past the simple poles `−5/4`, `−1`, `0` (Tau Ceti's
`TauCeti.isLittleO_add_sum_residue_of_eventuallyEq_mellinInv`); no `a log a` and no `log a`
term, since all three poles are simple (`ζ_D(0) = 0` cancels the double zero of `z sin πz`).

v3: beyond (cf. l. 4988–4999) -/
theorem isLittleO_logCanonProd_exZero :
    (fun a : ℝ ↦ logCanonProd exZero.lam a -
      canonTerms exB 0 (-exZeta 1) 0 (-(4 / 5 * Real.log 2 : ℂ)) a) =o[atTop]
      fun a : ℝ ↦ a ^ (-(1 / 2 : ℝ)) := by
  have hJ : ∀ᶠ x in atTop, logCanonProd exZero.lam x = mellinInv (-3 / 2) exMellin x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact logCanonProd_exZero_eq_mellinInv hx
  have hP : ∀ z ∈ exPoles, -3 / 2 < z.re ∧ z.re < 1 / 2 := by
    intro z hz
    simp only [exPoles, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> norm_num
  have hGc : ContinuousOn exMellin ({z : ℂ | -3 / 2 ≤ z.re ∧ z.re ≤ 1 / 2} \ (exPoles : Set ℂ)) :=
    fun z hz ↦
      (differentiableAt_exMellin_of_strip hz.1.1 hz.1.2 hz.2).continuousAt.continuousWithinAt
  have hGd : DifferentiableOn ℂ exMellin
      ({z : ℂ | -3 / 2 < z.re ∧ z.re < 1 / 2} \ (exPoles : Set ℂ)) :=
    fun z hz ↦ (differentiableAt_exMellin_of_strip hz.1.1.le hz.1.2.le hz.2).differentiableWithinAt
  have hp := integrable_exMellin_line (c := -3 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hq := integrable_exMellin_line (c := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h := TauCeti.isLittleO_add_sum_residue_of_eventuallyEq_mellinInv (p := -3 / 2) (q := 1 / 2)
    hJ exPoles (by exact_mod_cast hP) (by exact_mod_cast hGc) (by exact_mod_cast hGd)
    (by exact_mod_cast hp) (by exact_mod_cast hq) (by exact_mod_cast tendsto_exMellin_cocompact)
  refine h.congr' ?_ (by norm_num)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [sum_residue_exMellin hx, canonTerms]
  ring

/-- The expansion with remainder `o(1)`, as `K3Atoms.VorosDictionary.voros_dictionary` needs
it. -/
theorem tendsto_logCanonProd_exZero :
    Tendsto (fun a : ℝ ↦ logCanonProd exZero.lam a -
      canonTerms exB 0 (-exZeta 1) 0 (-(4 / 5 * Real.log 2 : ℂ)) a) atTop (𝓝 0) := by
  refine isLittleO_logCanonProd_exZero.trans_tendsto ?_
  have := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  exact this

/-- **Theorem C on the example**: the expansion has a power remainder, so
`VorosContinuation.exists_zetaContinuation_of_logCanonProd` applies (`η = 1/2`): its hypotheses
hold for an infinite family.

v3: beyond (cf. l. 4988–4999) -/
theorem exists_zetaContinuation_exZero :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation exZero ζc),
      ∀ s : ℂ, -(1 / 2 : ℝ) < s.re → s ≠ 5 / 4 → s ∈ C.U :=
  VorosContinuation.exists_zetaContinuation_of_logCanonProd exZero exZero_σ₀_lt_two
    three_pi_div_five_pos abs_arg_exZero_le (by norm_num) isLittleO_logCanonProd_exZero.isBigO

/-- `ζ_D′(0) = −(4/5) log 2` as a `deriv`. -/
theorem deriv_exZeta_zero : deriv exZeta 0 = -(4 / 5 * Real.log 2 : ℂ) :=
  hasDerivAt_exZeta_zero.deriv

/-- The domain `ℂ \ {5/4}` of the continuation contains `voroStrip`. -/
theorem voroStrip_subset_exContinuation : VorosMellin.voroStrip ⊆ exContinuation.U :=
  fun _ hs h ↦ hs.2 (Or.inr h)

/-- **The dictionary on the example**: Theorem A (`voros_dictionary`) applied to the expansion of
`isLittleO_logCanonProd_exZero` returns `ζ_D(1) = −c₁`, `ζ_D(0) = 0` and
`ζ_D′(0) = −(4/5) log 2`, in agreement with the residues and the closed form (`exZeta_zero`,
`hasDerivAt_exZeta_zero`): the hypotheses of Theorem A hold for an infinite family.

v3: beyond (cf. l. 4988–4999) -/
theorem voros_dictionary_exZero :
    exZeta 1 = -(-exZeta 1) ∧ exZeta 0 = 0 ∧ deriv exZeta 0 = -(4 / 5 * Real.log 2 : ℂ) :=
  (VorosDictionary.voros_dictionary exZero exZero_σ₀_lt_two three_pi_div_five_pos
    abs_arg_exZero_le exContinuation voroStrip_subset_exContinuation
    tendsto_logCanonProd_exZero).2

end K3Atoms.VorosExample
