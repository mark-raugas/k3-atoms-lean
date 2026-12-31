module

public import Mathlib
public import K3Atoms.P1Classes
public import K3Atoms.BesselK0Gap

/-!
# The quantum central charge of `ℙ¹` under `θ ↦ −θ`; the gap on the degenerate rays

Supports Remark `rem:stokes-rays` of arXiv:2608.12191v4 (the gap on the degenerate rays); the
duality `θ ↦ −θ` proved here is not stated there.

On `K₀(ℙ¹) ≅ ℤ²` (coordinates `(rank, degree)`, as in `K3Atoms.P1Classes`) the central charge
of Convention `conv:P1` is `Z_w(r, d) = 2r K₀(w) + 2πi d I₀(w)`: `Z(𝒪) = 2K₀(w)`,
`Z(𝒪_x) = 2πi I₀(w)`, and `Z(𝒪(1)) = 2K₀(we^{−iπ})` on the upper half-plane. Written this way
it is defined on the whole slit plane, so also along rays with `sin θ > 0`, where
`w = 2mt e^{−iθ}` lies in the lower half-plane.

## Main definitions

* `charge`: `Z_w` on `ℤ²`;
* `dual`: the class of the derived dual, `(r, d) ↦ (r, −d)`.

## Main results

* `charge_chO_zero`, `charge_chPt`, `charge_chO_one_of_im_pos`: agreement with `eq:P1Z`;
* **`charge_conj`**: `Z_{w̄}(v) = conj Z_w(v^∨)` on the slit plane, the exact identity behind
  `θ ↦ −θ` (the path along `−θ` is the derived dual of the path along `θ`);
* `dual_chO`, `dual_chPt`: `𝒪(n)^∨ = 𝒪(−n)`, `[𝒪_x^∨] = −[𝒪_x]`;
* `chO_neg_one`: `[𝒪(−1)] = 2[𝒪] − [𝒪(1)]`, the class of `L_𝒪 𝒪(1) = 𝒪(−1)[1]` up to sign;
* **`gap_axis_mem`**: on the positive axis `0 < (1/π) arg ρ(x) < 1/2`, so along the rays with
  `sin θ = 0` the gap stays in `(0, 1/2)` and the wall `g = 1` is never met.

## References

* arXiv:2608.12191v4, Convention `conv:P1`, Lemma `lem:gap-monotone`, Remark `rem:stokes-rays`.
-/

@[expose] public section

namespace K3Atoms.P1Duality

open Complex K3Atoms.P1Classes K3Atoms.BesselK0Gap
open scoped Real ComplexConjugate

/-- The central charge `Z_w(r, d) = 2r K₀(w) + 2πi d I₀(w)` on `K₀(ℙ¹) ≅ ℤ²`. -/
noncomputable def charge (w : ℂ) (c : ℤ × ℤ) : ℂ :=
  2 * (c.1 : ℂ) * besselK₀ w + 2 * π * I * (c.2 : ℂ) * besselI 0 w

/-- The class of the derived dual: rank kept, degree negated. -/
def dual (c : ℤ × ℤ) : ℤ × ℤ := (c.1, -c.2)

theorem charge_chO_zero (w : ℂ) : charge w (chO 0) = 2 * besselK₀ w := by
  simp [charge, chO]

theorem charge_chPt (w : ℂ) : charge w chPt = 2 * π * I * besselI 0 w := by
  simp [charge, chPt]

/-- On the upper half-plane `Z(𝒪(1)) = 2K₀(we^{−iπ}) = 2K₀(−w)`, as in `eq:P1Z`. -/
theorem charge_chO_one_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    charge w (chO 1) = 2 * besselK₀ (-w) := by
  rw [besselK₀_neg_of_im_pos hw]
  simp [charge, chO]
  ring

theorem dual_chO (n : ℤ) : dual (chO n) = chO (-n) := by
  simp [dual, chO]

theorem dual_chPt : dual chPt = -chPt := by
  simp [dual, chPt]

theorem dual_dual (c : ℤ × ℤ) : dual (dual c) = c := by
  simp [dual]

/-- **Conjugation and duality.** For `w` in the slit plane, `Z_{w̄}(v) = conj Z_w(v^∨)`. -/
theorem charge_conj {w : ℂ} (hw : w ∈ slitPlane) (c : ℤ × ℤ) :
    charge (conj w) c = conj (charge w (dual c)) := by
  simp only [charge, dual, besselK₀_conj hw, besselI_zero_conj, map_add, map_mul, map_ofNat,
    conj_ofReal, conj_I, Int.cast_neg, map_neg, map_intCast]
  ring

/-- `[𝒪(−1)] = 2[𝒪] − [𝒪(1)]` (Euler sequence): `L_𝒪 𝒪(1) = 𝒪(−1)[1]` has class
`[𝒪(1)] − 2[𝒪]`. -/
theorem chO_neg_one : chO (-1) = (2 : ℤ) • chO 0 - chO 1 := by
  simp [chO]

/-- On the positive axis `Im ρ = π I₀(x)/K₀(x) > 0`. -/
theorem gapRho_ofReal_im_pos {x : ℝ} (hx : 0 < x) : 0 < (gapRho x).im := by
  have hK := besselK₀_ofReal_pos hx
  have hI := one_le_besselI_zero_ofReal_re x
  rw [gapRho, besselK₀_ofReal_eq hx, besselI_zero_ofReal_eq x,
    show (1 : ℂ) + π * I * ((besselI 0 x).re : ℂ) / ((besselK₀ x).re : ℂ) =
      1 + ((π * (besselI 0 x).re / (besselK₀ x).re : ℝ) : ℂ) * I by push_cast; ring]
  simp only [add_im, one_im, mul_I_im, ofReal_re, zero_add]
  have : 0 < π * (besselI 0 x).re := mul_pos Real.pi_pos (by linarith)
  simpa using div_pos this hK

/-- **The gap on the degenerate rays.** For `x > 0`, `0 < (1/π) arg ρ(x) < 1/2`. -/
theorem gap_axis_mem {x : ℝ} (hx : 0 < x) :
    0 < arg (gapRho x) / π ∧ arg (gapRho x) / π < 1 / 2 := by
  have hre : 0 < (gapRho x).re := by rw [gapRho_ofReal_re hx]; norm_num
  have him := gapRho_ofReal_im_pos hx
  have hpos : 0 < arg (gapRho x) := by
    refine lt_of_le_of_ne (arg_nonneg_iff.2 him.le) (Ne.symm ?_)
    intro h0
    exact him.ne' (arg_eq_zero_iff.1 h0).2
  have hlt : arg (gapRho x) < π / 2 := (arg_lt_pi_div_two_iff).2 (Or.inl hre)
  refine ⟨div_pos hpos Real.pi_pos, ?_⟩
  rw [div_lt_iff₀ Real.pi_pos]
  linarith

end K3Atoms.P1Duality
