/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The resonance zeta function at `s = 0`

Supports arXiv:2608.12191v4, subsection "Consequences for the zeta normalisation": as the two families of zeros exhaust the divisor, `ζ_D(s) = ζ_res(s) + ω^s conj ζ_res(s̄)` with `ω^s = e^{2πis/5}`. If `ζ_res`
continues to a neighbourhood of `0`, then `Re ζ_res(0) = 0` by `eq:det-zeta0`
(`ζ_D(0) = 0`), and `ζ_D′(0) = 2 Re ζ_res′(0) + (2π/5) Im ζ_res(0)`, so `eq:det-golden` reads
`2 Re ζ_res′(0) + (2π/5) Im ζ_res(0) = −log((1 + √5)/2)`.

## Main results

* `zetaRes_zero`: `Re ζ_res(0) = 0` and `ζ_D` has derivative
  `2 Re ζ_res′(0) + (2π/5) Im ζ_res(0)` at `0`;
* `zetaRes_golden`: with `ζ_D′(0) = −log φ`, the identity of the text.

The decomposition of `ζ_D` (from the zero census) and the continuation of `ζ_res` are
hypotheses.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real ComplexConjugate

namespace K3Atoms.DetZetaRes

/-- **`ζ_res` at `0`**: if `ζ_D(s) = ζ_res(s) + e^{2πis/5} conj ζ_res(s̄)` near `0`, `ζ_res` is
differentiable at `0` and `ζ_D(0) = 0`, then `Re ζ_res(0) = 0` and
`ζ_D′(0) = 2 Re ζ_res′(0) + (2π/5) Im ζ_res(0)`.

v3: beyond (cf. eq:det-zeta0, l. 4994; prop:det-log2, l. 5791)

v3-note: the decomposition of `ζ_D` and the continuation of `ζ_res` are hypotheses. -/
theorem zetaRes_zero {ζD ζr : ℂ → ℂ} {ζr' : ℂ} (hr : HasDerivAt ζr ζr' 0)
    (hD : ∀ᶠ s in 𝓝 (0 : ℂ), ζD s = ζr s + cexp (2 * π * I * s / 5) * conj (ζr (conj s)))
    (h0 : ζD 0 = 0) :
    (ζr 0).re = 0 ∧ HasDerivAt ζD ((2 * ζr'.re + 2 * π / 5 * (ζr 0).im : ℝ) : ℂ) 0 := by
  have hD0 : ζD 0 = ζr 0 + cexp (2 * π * I * 0 / 5) * conj (ζr (conj 0)) := hD.self_of_nhds
  simp only [mul_zero, zero_div, Complex.exp_zero, one_mul, map_zero] at hD0
  have hre : (ζr 0).re = 0 := by
    have h := congrArg Complex.re (h0 ▸ hD0)
    simp only [add_re, conj_re, zero_re] at h
    linarith
  refine ⟨hre, ?_⟩
  -- the derivative of `s ↦ conj (ζ_res (conj s))`
  have hc : HasDerivAt (fun s ↦ conj (ζr (conj s))) (conj ζr') 0 := by
    have := hr.conj_conj
    simpa [Function.comp_def] using this
  have he : HasDerivAt (fun s : ℂ ↦ cexp (2 * π * I * s / 5)) (2 * π * I / 5) 0 := by
    have h1 : HasDerivAt (fun s : ℂ ↦ 2 * π * I * s / 5) (2 * π * I / 5) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * I / 5)).congr_deriv (by ring)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp; ring)
    simpa using h1.cexp
  have hsum := hr.add (he.mul hc)
  have hval : ζr' + (2 * π * I / 5 * conj (ζr (conj 0)) + cexp (2 * π * I * 0 / 5) * conj ζr')
      = ((2 * ζr'.re + 2 * π / 5 * (ζr 0).im : ℝ) : ℂ) := by
    simp only [mul_zero, zero_div, Complex.exp_zero, one_mul, map_zero]
    apply Complex.ext
    · simp [hre]; ring
    · simp [hre]
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq hD

/-- **The golden-ratio identity for `ζ_res`**: under the hypotheses of `zetaRes_zero`, if
`ζ_D′(0) = −log((1 + √5)/2)` (`eq:det-golden`) then
`2 Re ζ_res′(0) + (2π/5) Im ζ_res(0) = −log((1 + √5)/2)`.

v3: beyond (cf. eq:det-zeta0, l. 4994; prop:det-log2, l. 5791)

v3-note: the decomposition of `ζ_D` and the continuation of `ζ_res` are hypotheses. -/
theorem zetaRes_golden {ζD ζr : ℂ → ℂ} {ζr' : ℂ} (hr : HasDerivAt ζr ζr' 0)
    (hD : ∀ᶠ s in 𝓝 (0 : ℂ), ζD s = ζr s + cexp (2 * π * I * s / 5) * conj (ζr (conj s)))
    (h0 : ζD 0 = 0) (hg : deriv ζD 0 = -Real.log ((1 + √5) / 2)) :
    2 * ζr'.re + 2 * π / 5 * (ζr 0).im = -Real.log ((1 + √5) / 2) := by
  have h := ((zetaRes_zero hr hD h0).2).deriv
  rw [hg] at h
  exact_mod_cast h.symm

end K3Atoms.DetZetaRes
