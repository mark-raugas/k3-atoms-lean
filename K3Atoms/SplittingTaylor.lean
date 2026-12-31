module

public import Mathlib

/-!
# The middle splitting of App. A.6: the `ε³` coefficient

Supports, in arXiv:2608.12191 (v3), App. `app:eps` (v3: app:eps, l. 6640): with `q₁ = q e^{iε}`,
the middle splitting is
```
  Δu_B = 4m (e^{iε/2} − 1) = 2imε − ½ mε² − (i/12) mε³ + O(ε⁴)
```
The main-text eq. `splitting` (v3: eq:splitting, l. 2172) stops at
`O(ε³)` and nothing downstream uses the cubic term.

## Main definitions

* `splitting`: `4m(e^{iε/2} − 1)`; `taylor3`, `taylor3v2`: the two cubic candidates.

## Main results

* `splitting_taylor_poly`: the degree-3 Taylor polynomial of `4m(e^{iε/2} − 1)` is
  `2imε − mε²/2 − imε³/12` (exact).
* `splitting_bound`: an explicit remainder bound, `|·| ≤ (5/384) |m| ε⁴` for `|ε| ≤ 2`.
* `splitting_isBigO`: the remainder is `O(ε⁴)` as `ε → 0`.
* `splitting_wrong_cubic`: with `i/24` in place of `i/12` the remainder is `O(ε⁴)` only if
  `m = 0` (via `eq_zero_of_isBigO_pow_succ`, uniqueness of Taylor coefficients).

## References

* arXiv:2608.12191 (v3), App. `app:eps`, eq. `splitting`.
-/

@[expose] public section

open Complex Asymptotics Filter Topology

namespace K3Atoms.SplittingTaylor

/-- `Δu_B(ε) = 4m (e^{iε/2} − 1)` for real `ε`.

v3-note: The definition; its derivation from `u = 2m(s₁e^{iε/2} + s₂)` with the matching of
`O(0,1)`, `O(1,0)` is not checked (only the Taylor part is).

v3: eq:splitting, l. 2172 -/
noncomputable def splitting (m : ℂ) (ε : ℝ) : ℂ := 4 * m * (exp (I * ε / 2) - 1)

/-- The cubic Taylor polynomial `2imε − mε²/2 − (i/12) mε³`.

v3: l. 6645–6650 -/
noncomputable def taylor3 (m : ℂ) (ε : ℝ) : ℂ :=
  2 * I * m * ε - m * (ε : ℂ) ^ 2 / 2 - I * m * (ε : ℂ) ^ 3 / 12

/-- The variant cubic polynomial with `i/24` in place of `i/12` (for comparison).

v3: beyond (cf. l. 6645–6650) -/
noncomputable def taylor3v2 (m : ℂ) (ε : ℝ) : ℂ :=
  2 * I * m * ε - m * (ε : ℂ) ^ 2 / 2 - I * m * (ε : ℂ) ^ 3 / 24

/-- The Taylor polynomial of `exp` through degree 3, at `x = iε/2`, times `4m`, minus `4m`.

v3: l. 6651–6653 -/
theorem splitting_taylor_poly (m : ℂ) (ε : ℝ) :
    4 * m * ((∑ k ∈ Finset.range 4, (I * ε / 2) ^ k / k.factorial) - 1) = taylor3 m ε := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, taylor3]
  push_cast
  ring_nf
  rw [I_sq, I_pow_three]
  ring

/-- Explicit remainder: `|4m(e^{iε/2} − 1) − taylor3| ≤ (5/384) |m| ε⁴` for `|ε| ≤ 2`.

v3: l. 6651–6653 -/
theorem splitting_bound (m : ℂ) (ε : ℝ) (hε : |ε| ≤ 2) :
    ‖splitting m ε - taylor3 m ε‖ ≤ 5 / 384 * ‖m‖ * |ε| ^ 4 := by
  have hx : ‖I * (ε : ℂ) / 2‖ = |ε| / 2 := by
    simp [Complex.norm_real]
  have hx1 : ‖I * (ε : ℂ) / 2‖ ≤ 1 := by rw [hx]; linarith
  have hb := Complex.exp_bound hx1 (n := 4) (by norm_num)
  rw [hx] at hb
  have hb' : ‖exp (I * ε / 2) - ∑ k ∈ Finset.range 4, (I * ε / 2) ^ k / k.factorial‖
      ≤ (|ε| / 2) ^ 4 * (5 / 96) := hb.trans_eq (by norm_num [Nat.factorial])
  have heq : splitting m ε - taylor3 m ε
      = 4 * m * (exp (I * ε / 2) - ∑ k ∈ Finset.range 4, (I * ε / 2) ^ k / k.factorial) := by
    rw [← splitting_taylor_poly, splitting]; ring
  rw [heq, norm_mul, norm_mul]
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4]
  calc 4 * ‖m‖ * ‖exp (I * ε / 2) - ∑ k ∈ Finset.range 4, (I * ε / 2) ^ k / k.factorial‖
      ≤ 4 * ‖m‖ * ((|ε| / 2) ^ 4 * (5 / 96)) := by gcongr
    _ = 5 / 384 * ‖m‖ * |ε| ^ 4 := by ring

/-- The remainder after the cubic Taylor polynomial is `O(ε⁴)`.

v3: l. 6645–6650; eq:splitting, l. 2172 -/
theorem splitting_isBigO (m : ℂ) :
    (fun ε : ℝ ↦ splitting m ε - taylor3 m ε) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 4) := by
  refine IsBigO.of_bound (5 / 384 * ‖m‖) ?_
  have : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 2)] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    exact hε.le
  filter_upwards [this] with ε hε
  rw [Real.norm_eq_abs, abs_pow]
  exact splitting_bound m ε hε

/-- Uniqueness of Taylor coefficients at a real point: `c εⁿ = O(εⁿ⁺¹)` as `ε → 0` forces
`c = 0`. -/
theorem eq_zero_of_isBigO_pow_succ (c : ℂ) (n : ℕ)
    (h : (fun ε : ℝ ↦ c * (ε : ℂ) ^ n) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ (n + 1))) : c = 0 := by
  by_contra hc
  have h4 : (fun ε : ℝ ↦ ε ^ (n + 1)) =o[𝓝 0] (fun ε : ℝ ↦ ε ^ n) :=
    isLittleO_pow_pow (by omega)
  have h5 : (fun ε : ℝ ↦ ((ε : ℂ)) ^ n) =o[𝓝 0] (fun ε : ℝ ↦ ε ^ n) :=
    (isLittleO_const_mul_left_iff hc).mp (h.trans_isLittleO h4)
  have h6 : (fun ε : ℝ ↦ ε ^ n) =o[𝓝 0] (fun ε : ℝ ↦ ε ^ n) := by
    refine isLittleO_norm_left.mp (h5.norm_left.congr_left fun ε ↦ ?_)
    simp [norm_pow, Complex.norm_real]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h6.def (by norm_num : (0 : ℝ) < 1 / 2))
  have hy := hball (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  rw [Real.norm_eq_abs, abs_pow, abs_of_pos (by linarith : 0 < δ / 2)] at hy
  have : 0 < (δ / 2) ^ n := by positivity
  linarith

/-- With the coefficient `i/24` the remainder is `O(ε⁴)` only when `m = 0`.

v3: beyond (cf. l. 6645–6650) -/
theorem splitting_wrong_cubic (m : ℂ)
    (h : (fun ε : ℝ ↦ splitting m ε - taylor3v2 m ε) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 4)) :
    m = 0 := by
  -- the difference of the two remainders is `(i m / 24) ε³`
  have h3 : (fun ε : ℝ ↦ (I * m / 24) * ((ε : ℂ)) ^ 3) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ (3 + 1)) := by
    refine ((splitting_isBigO m).sub h).congr_left fun ε ↦ ?_
    simp only [taylor3, taylor3v2]
    ring
  have := eq_zero_of_isBigO_pow_succ _ 3 h3
  simpa [I_ne_zero] using this

end K3Atoms.SplittingTaylor
