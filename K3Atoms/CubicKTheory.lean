module

public import Mathlib
public import K3Atoms.KrzSelection

/-!
# The K-theory tables of §`sec:cubic` (cubic fourfold and threefold)

Supports, in arXiv:2608.12191 (v3), the algebraic inputs of Lemma `lem:zero-sector`,
Prop. `prop:natural-sod`(2) and Prop. `prop:fourfold-obstruction`,
by exact `ℚ`-arithmetic with Hirzebruch–Riemann–Roch on ambient classes, extending the threefold
machinery of `KrzSelection` (`tmul`, `dual`, `chi`, `chO`, `cls`).

## Main definitions

* `chi4`, `chO4`, `todd4`: Hirzebruch–Riemann–Roch data on the fourfold;
* `lam1`, `lam2`, `Psi4`: the classes `λ₁`, `λ₂` and the action of `Ψ` on the fourfold;
* `xi1`, `xi2`, `Psi3`, `iotaO`: the classes `ξ₁`, `ξ₂`, the action of `Ψ` and `[ι^!O]` on the
  threefold.

## Main results

**Fourfold** `X ⊂ ℙ⁵` (classes `c₀ + c₁h + ⋯ + c₄h⁴`, `∫_X h⁴ = 3`; the line class is `h³/3`, the
point class `h⁴/3`):

* `todd4_spec`: `td_X = (h/(1 − e^{−h}))⁶ / (3h/(1 − e^{−3h})) = 1 + 3h/2 + 5h²/4 + 3h³/4 + h⁴/3`;
* `chi4_O_table`: `χ(O, O(k)) = 1, 0, 0, 1, 6, 21, 55` for `k = −3, …, 3` (the paper uses
  `χ(O(−1)) = χ(O(−2)) = 0`) (v3: l. 2717–2718);
* `chOL_spec`: `ch(O_L(k)) = h³/3 + ((2k − 1)/6) h⁴` is forced by `χ(O, O_L(k)) = k + 1`;
* `lam1_eq`, `lam2_eq`: `λ₁ = [pr O_L(1)]`, `λ₂ = [pr O_L(2)]` (projection to
  `Ku(X) = ⟨O, O(1), O(2)⟩^⊥` by left mutation), with `ch λ₁ = 3 − h − h²/2 + h³/6 + h⁴/8`,
  `ch λ₂ = −3 + 2h − h³/3` (the classes of [BLMS, Prop. and Def. 9.5]); `lam_mem`: they lie in
  `Ku(X)`;
* `chi_A2`: `χ` on `A₂ = ⟨λ₁, λ₂⟩` is `[[−2, 1], [1, −2]]`, minus the Mukai (A₂) form
  (v3: l. 2875–2877);
* `Psi4_lam1`, `Psi4_lam2`: `Ψλ₁ = λ₂`, `Ψλ₂ = −λ₁ − λ₂` for `[ΨE] = [E(1)] − χ(O, E(1))[O]`
  (v3: l. 2881–2882; l. 2892);
* `FL_eq`, `PL_eq`, `chi_FL_O`: `[F_L] = 4[O] − [I_L(1)] = λ₁`, `[P_L] = [I_L] − [O(−1)] = λ₁ + λ₂`,
  `χ(F_L, O) = 3` (v3: prop:fourfold-obstruction, l. 4076), consistent with
  `RHom(F_L, O) = ℂ⁴ ⊕ ℂ[−1]`;
* `charge_PL`, `orient_A2`: with the BLMS values `Z_α(λ₁) = 3 − i(2α² + 7/8)`,
  `Z_α(λ₂) = i(4α² + 7/4)` (v3: l. 2902–2903), `Z_α(λ₁ + λ₂) = 3 + i(2α² + 7/8)`, the LPZ charge of
  `P_L` (v3: l. 4110–4112), and `Im(conj Z_α(λ₁) Z_α(λ₂)) = 12α² + 21/4 > 0`
  (v3: l. 2898–2901);
* `triangular`: the functionals `χ(O, −)`, `χ(O(1), −)`, `χ(−, O(−1))` on `O, O(1), O(−1)` form the
  unit upper-triangular matrix `[[1, 6, 0], [0, 1, 0], [0, 0, 1]]` (v3: l. 2714–2718);
  `serre4`: `χ(E, O(−1)) = χ(O(2), E)` on ambient classes (v3: l. 2720–2721).

**Threefold** `Y ⊂ ℙ⁴` (`KrzSelection.chi`):

* `xi1_eq`, `xi2_eq`, `xi_mem`: `ξ₁ = 10[O] − 5[O(1)] + [O(2)]`, `ξ₂ = 41[O] − 15[O(1)] + [O(3)]`
  lie in `Ku(Y)` (v3: l. 2792–2795); `xi_span`: they span its ambient part over `ℚ`;
* `gram_xi`, `gram_xi_det`: Gram matrix `[[−9, −36], [−45, −189]]`, determinant `81`
  (v3: l. 2877–2878);
* `Psi3_xi1`, `Psi3_xi2`: `Ψξ₁ = −5ξ₁ + ξ₂`, `Ψξ₂ = −21ξ₁ + 4ξ₂` (v3: l. 2892–2894);
* `iotaO_eq`, `iotaO_mem`: `[ι^!O] = [O] − [T_{ℙ⁴}(−2)|_Y] = −5ξ₁ + ξ₂ ∈ Ku(Y)` (v3: l. 4065–4068),
  by the Euler sequence `[T(−2)] = 5[O(−1)] − [O(−2)]`; `chi_xi_O1`: `χ(ξᵢ, O(1)) = 45, 189 ≠ 0`.

## Implementation notes

Not formalised: that the classes `[O_L(k)]`, `[F_L]`, `[P_L]`, `[ι^!O]` are the classes of the
objects (they enter through `χ(O, O_L(k)) = k + 1` and the defining triangles), and the BLMS values
of `Z_α`, which are quoted.

## References

* arXiv:2608.12191 (v3), §`sec:cubic`: Lemma `lem:zero-sector`, Props. `prop:natural-sod`(2) and
  `prop:fourfold-obstruction`
* [BLMS, Prop. and Def. 9.5]
* LPZ (the charge of `P_L`)
-/

@[expose] public section

namespace K3Atoms.CubicKTheory

open Finset KrzSelection

/-! ### The cubic fourfold -/

/-- A class `c₀ + c₁h + c₂h² + c₃h³ + c₄h⁴` on the fourfold (`h⁵ = 0`). -/
def cls5 (c₀ c₁ c₂ c₃ c₄ : ℚ) : ℕ → ℚ
  | 0 => c₀
  | 1 => c₁
  | 2 => c₂
  | 3 => c₃
  | 4 => c₄
  | _ => 0

/-- The Todd class of the cubic fourfold: `(h/(1 − e^{−h}))⁶ / (3h/(1 − e^{−3h}))` mod `h⁵`.

v3: beyond -/
def todd4 : ℕ → ℚ := cls5 1 (3 / 2) (5 / 4) (3 / 4) (1 / 3)

/-- `tmul f g m` only uses `g j` for `j ≤ m`. -/
theorem tmul_congr_right {f g g' : ℕ → ℚ} {m : ℕ} (h : ∀ j ≤ m, g j = g' j) :
    tmul f g m = tmul f g' m := by
  unfold tmul
  refine sum_congr rfl fun j hj ↦ ?_
  rw [h (m - j) (Nat.sub_le m j)]

/-- The coefficients of `(x/(1 − e^{−x}))^k`, `k = 2, …, 6`, through `x⁴`. -/
def toddPow : ℕ → ℕ → ℚ
  | 2 => cls5 1 1 (5 / 12) (1 / 12) (1 / 240)
  | 3 => cls5 1 (3 / 2) 1 (3 / 8) (19 / 240)
  | 4 => cls5 1 2 (11 / 6) 1 (251 / 720)
  | 5 => cls5 1 (5 / 2) (35 / 12) (25 / 12) 1
  | 6 => cls5 1 3 (17 / 4) (15 / 4) (137 / 60)
  | _ => 0

theorem toddPow_two : ∀ m ≤ 4, tmul toddSeries toddSeries m = toddPow 2 m := by
  intro m hm
  interval_cases m <;> simp [tmul, sum_range_succ, toddSeries, toddPow, cls5] <;> norm_num

theorem toddPow_succ (k : ℕ) (hk : k ∈ ({2, 3, 4, 5} : Finset ℕ)) :
    ∀ m ≤ 4, tmul toddSeries (toddPow k) m = toddPow (k + 1) m := by
  intro m hm
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> interval_cases m <;>
    simp [tmul, sum_range_succ, toddSeries, toddPow, cls5] <;> norm_num

/-- **The Todd class is right:** `td_X · (3h/(1 − e^{−3h})) = (h/(1 − e^{−h}))⁶` mod `h⁵`.

v3: beyond -/
theorem todd4_spec : ∀ m ≤ 4,
    tmul todd4 (scale3 toddSeries) m =
      tmul toddSeries (tmul toddSeries (tmul toddSeries
        (tmul toddSeries (tmul toddSeries toddSeries)))) m := by
  intro m hm
  have e2 : ∀ j ≤ m, tmul toddSeries toddSeries j = toddPow 2 j :=
    fun j hj ↦ toddPow_two j (by omega)
  have e3 : ∀ j ≤ m, tmul toddSeries (tmul toddSeries toddSeries) j = toddPow 3 j := fun j hj ↦ by
    rw [tmul_congr_right fun i hi ↦ e2 i (by omega)]
    exact toddPow_succ 2 (by simp) j (by omega)
  have e4 : ∀ j ≤ m, tmul toddSeries (tmul toddSeries (tmul toddSeries toddSeries)) j =
      toddPow 4 j := fun j hj ↦ by
    rw [tmul_congr_right fun i hi ↦ e3 i (by omega)]
    exact toddPow_succ 3 (by simp) j (by omega)
  have e5 : ∀ j ≤ m, tmul toddSeries (tmul toddSeries (tmul toddSeries
      (tmul toddSeries toddSeries))) j = toddPow 5 j := fun j hj ↦ by
    rw [tmul_congr_right fun i hi ↦ e4 i (by omega)]
    exact toddPow_succ 4 (by simp) j (by omega)
  rw [tmul_congr_right fun i hi ↦ e5 i hi, toddPow_succ 5 (by simp) m hm]
  interval_cases m <;>
    simp [tmul, sum_range_succ, todd4, cls5, scale3, toddSeries, toddPow] <;> norm_num

/-- HRR on `X`: `χ(E, F) = ∫_X ch(E)^∨ ch(F) td_X`, `∫_X h⁴ = 3`. -/
def chi4 (a b : ℕ → ℚ) : ℚ := 3 * tmul (tmul (dual a) b) todd4 4

theorem chi4_cls (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℚ) :
    chi4 (cls5 a₀ a₁ a₂ a₃ a₄) (cls5 b₀ b₁ b₂ b₃ b₄)
      = a₀ * (b₀ + 9 * b₁ / 4 + 15 * b₂ / 4 + 9 * b₃ / 2 + 3 * b₄)
        + a₁ * (-9 * b₀ / 4 - 15 * b₁ / 4 - 9 * b₂ / 2 - 3 * b₃)
        + a₂ * (15 * b₀ / 4 + 9 * b₁ / 2 + 3 * b₂) + a₃ * (-9 * b₀ / 2 - 3 * b₁)
        + 3 * a₄ * b₀ := by
  simp only [chi4, tmul, sum_range_succ, sum_range_zero, dual, todd4]
  norm_num [cls5]
  ring

/-- `ch O(m) = e^{mh}` on the fourfold. -/
def chO4 (m : ℚ) : ℕ → ℚ := cls5 1 m (m ^ 2 / 2) (m ^ 3 / 6) (m ^ 4 / 24)

/-- **`χ(O, O(k))` on `X`, `k = −3, …, 3`:** `1, 0, 0, 1, 6, 21, 55`.

v3: l. 2717–2718 -/
theorem chi4_O_table :
    chi4 (chO4 0) (chO4 (-3)) = 1 ∧ chi4 (chO4 0) (chO4 (-2)) = 0 ∧
      chi4 (chO4 0) (chO4 (-1)) = 0 ∧ chi4 (chO4 0) (chO4 0) = 1 ∧
      chi4 (chO4 0) (chO4 1) = 6 ∧ chi4 (chO4 0) (chO4 2) = 21 ∧ chi4 (chO4 0) (chO4 3) = 55 := by
  simp only [chO4, chi4_cls]; norm_num

/-- `ch O_L(k) = l + ((2k − 1)/6) pt` with `l = h³/3`, `pt = h⁴/3`. -/
def chOL (k : ℚ) : ℕ → ℚ := cls5 0 0 0 (1 / 3) ((2 * k - 1) / 6)

/-- The `pt`-coefficient of `ch O_L(k)` (with `ch₃ = [L] = h³/3`) is forced by
`χ(O, O_L(k)) = χ(ℙ¹, O(k)) = k + 1`.

v3: beyond -/
theorem chOL_spec (k c : ℚ) :
    chi4 (chO4 0) (cls5 0 0 0 (1 / 3) c) = k + 1 ↔ c = (2 * k - 1) / 6 := by
  simp only [chO4, chi4_cls]
  constructor <;> intro h <;> linarith

theorem chi4_O_OL (k : ℚ) : chi4 (chO4 0) (chOL k) = k + 1 := (chOL_spec k _).mpr rfl

/-- `λ₁ = [pr O_L(1)] = [O_L(1)] − [O(1)] + 4[O]` (left mutation through `O(2)`, `O(1)`, `O`).

v3: beyond (cf. l. 2789–2791) -/
def lam1 : ℕ → ℚ := fun m ↦ chOL 1 m - chO4 1 m + 4 * chO4 0 m

/-- `λ₂ = [pr O_L(2)] = [O_L(2)] − [O(2)] + 4[O(1)] − 6[O]`.

v3: beyond (cf. l. 2789–2791) -/
def lam2 : ℕ → ℚ := fun m ↦ chOL 2 m - chO4 2 m + 4 * chO4 1 m - 6 * chO4 0 m

/-- The mutation coefficients: `χ(O(2), O_L(1)) = 0`, `χ(O(1), O_L(1)) = 1`,
`χ(O, O_L(1) − O(1)) = −4`; `χ(O(2), O_L(2)) = 1`, `χ(O(1), O_L(2) − O(2)) = −4`,
`χ(O, O_L(2) − O(2) + 4O(1)) = 6`. -/
theorem mutation_coeffs :
    chi4 (chO4 2) (chOL 1) = 0 ∧ chi4 (chO4 1) (chOL 1) = 1 ∧
      chi4 (chO4 0) (chOL 1) - chi4 (chO4 0) (chO4 1) = -4 ∧
      chi4 (chO4 2) (chOL 2) = 1 ∧ chi4 (chO4 1) (chOL 2) - chi4 (chO4 1) (chO4 2) = -4 ∧
      chi4 (chO4 0) (chOL 2) - chi4 (chO4 0) (chO4 2) + 4 * chi4 (chO4 0) (chO4 1) = 6 := by
  simp only [chO4, chOL, chi4_cls]; norm_num

/-- `ch λ₁ = 3 − h − h²/2 + h³/6 + h⁴/8`.

v3: beyond (cf. l. 2789–2791) -/
theorem lam1_eq : lam1 = cls5 3 (-1) (-1 / 2) (1 / 6) (1 / 8) := by
  funext m; rcases m with _ | _ | _ | _ | _ | m <;> simp [lam1, chOL, chO4, cls5] <;> norm_num

/-- `ch λ₂ = −3 + 2h − h³/3`.

v3: beyond (cf. l. 2789–2791) -/
theorem lam2_eq : lam2 = cls5 (-3) 2 0 (-1 / 3) 0 := by
  funext m; rcases m with _ | _ | _ | _ | _ | m <;> simp [lam2, chOL, chO4, cls5] <;> norm_num

/-- **`λ₁, λ₂ ∈ Ku(X) = ⟨O, O(1), O(2)⟩^⊥`.**

v3: beyond (cf. l. 2789–2791) -/
theorem lam_mem : ∀ i ∈ ({0, 1, 2} : Finset ℚ),
    chi4 (chO4 i) lam1 = 0 ∧ chi4 (chO4 i) lam2 = 0 := by
  intro i hi
  rw [lam1_eq, lam2_eq]
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> simp only [chO4, chi4_cls] <;> norm_num

/-- **`χ` on `A₂` is minus the Mukai form:** `χ(λᵢ, λⱼ) = [[−2, 1], [1, −2]]`.

v3: l. 2875–2877 -/
theorem chi_A2 :
    chi4 lam1 lam1 = -2 ∧ chi4 lam1 lam2 = 1 ∧ chi4 lam2 lam1 = 1 ∧ chi4 lam2 lam2 = -2 := by
  rw [lam1_eq, lam2_eq]; simp only [chi4_cls]; norm_num

/-- Twist by `O(1)`: `ch(E(1)) = ch(E) e^h`, truncated at `h⁴`. -/
def tw4 (v : ℕ → ℚ) : ℕ → ℚ :=
  cls5 (tmul v (chO4 1) 0) (tmul v (chO4 1) 1) (tmul v (chO4 1) 2) (tmul v (chO4 1) 3)
    (tmul v (chO4 1) 4)

/-- `[ΨE] = [E(1)] − χ(O, E(1))[O]`, `Ψ = L_O ∘ (− ⊗ O(1))`.

v3: l. 2881–2882 -/
def Psi4 (v : ℕ → ℚ) : ℕ → ℚ := fun m ↦ tw4 v m - chi4 (chO4 0) (tw4 v) * chO4 0 m

/-- **`Ψλ₁ = λ₂`.**

v3: l. 2892–2893 -/
theorem Psi4_lam1 : Psi4 lam1 = lam2 := by
  rw [lam1_eq, lam2_eq]
  funext m
  rcases m with _ | _ | _ | _ | _ | m <;>
    simp [Psi4, tw4, chi4_cls, tmul, sum_range_succ, chO4, cls5] <;> norm_num

/-- **`Ψλ₂ = −λ₁ − λ₂`.**

v3: l. 2892–2893 -/
theorem Psi4_lam2 : Psi4 lam2 = fun m ↦ -lam1 m - lam2 m := by
  rw [lam1_eq, lam2_eq]
  funext m
  rcases m with _ | _ | _ | _ | _ | m <;>
    simp [Psi4, tw4, chi4_cls, tmul, sum_range_succ, chO4, cls5] <;> norm_num

/-- `[I_L] = [O] − [O_L]`, the class of the ideal sheaf of a line. -/
def IL : ℕ → ℚ := fun m ↦ chO4 0 m - chOL 0 m
/-- `[F_L] = 4[O] − [I_L(1)]`. -/
def FL : ℕ → ℚ := fun m ↦ 4 * chO4 0 m - (chO4 1 m - chOL 1 m)
/-- `[P_L] = [I_L] − [O(−1)]`. -/
def PL : ℕ → ℚ := fun m ↦ IL m - chO4 (-1) m

/-- **`[F_L] = λ₁`.**

v3: beyond (cf. l. 4082–4083) -/
theorem FL_eq : FL = lam1 := by
  funext m; simp only [FL, lam1]; ring

/-- **`[P_L] = λ₁ + λ₂`** (`= −Φ_*λ₁`).

v3: beyond (cf. l. 4108–4110) -/
theorem PL_eq : PL = fun m ↦ lam1 m + lam2 m := by
  rw [lam1_eq, lam2_eq]
  funext m; rcases m with _ | _ | _ | _ | _ | m <;> simp [PL, IL, chOL, chO4, cls5] <;> norm_num

/-- **`χ(F_L, O) = 3`**, consistent with `RHom(F_L, O) = ℂ⁴ ⊕ ℂ[−1]`.

v3: l. 4108 -/
theorem chi_FL_O : chi4 FL (chO4 0) = 3 := by
  rw [FL_eq, lam1_eq]; simp only [chO4, chi4_cls]; norm_num

/-- **The charge of `P_L`.** With the BLMS values `Z_α(λ₁) = 3 − i(2α² + 7/8)` and
`Z_α(λ₂) = i(4α² + 7/4)`, `Z_α(P_L) = Z_α(λ₁) + Z_α(λ₂) = 3 + i(2α² + 7/8)`, the LPZ charge.

v3: l. 4110–4112; l. 2902–2903 -/
theorem charge_PL (α : ℝ) :
    (⟨3, -(2 * α ^ 2 + 7 / 8)⟩ : ℂ) + ⟨0, 4 * α ^ 2 + 7 / 4⟩ = ⟨3, 2 * α ^ 2 + 7 / 8⟩ := by
  apply Complex.ext <;> simp; ring

/-- **The orientation of `A₂`:** `Im(conj Z_α(λ₁) · Z_α(λ₂)) = 12α² + 21/4 > 0`.

v3: l. 2898–2904 -/
theorem orient_A2 (α : ℝ) :
    ((starRingEnd ℂ) (⟨3, -(2 * α ^ 2 + 7 / 8)⟩ : ℂ) * ⟨0, 4 * α ^ 2 + 7 / 4⟩).im
        = 12 * α ^ 2 + 21 / 4 ∧ 0 < 12 * α ^ 2 + 21 / 4 := by
  refine ⟨?_, by positivity⟩
  simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **The unit-triangular matrix of Prop. `prop:natural-sod`(2):** the functionals
`χ(O, −)`, `χ(O(1), −)`, `χ(−, O(−1))` evaluated on `O, O(1), O(−1)`.

v3: l. 2714–2718 -/
theorem triangular :
    (chi4 (chO4 0) (chO4 0), chi4 (chO4 0) (chO4 1), chi4 (chO4 0) (chO4 (-1))) = (1, 6, 0) ∧
    (chi4 (chO4 1) (chO4 0), chi4 (chO4 1) (chO4 1), chi4 (chO4 1) (chO4 (-1))) = (0, 1, 0) ∧
    (chi4 (chO4 0) (chO4 (-1)), chi4 (chO4 1) (chO4 (-1)), chi4 (chO4 (-1)) (chO4 (-1)))
      = (0, 0, 1) := by
  simp only [chO4, chi4_cls]; norm_num

/-- **Serre duality on ambient classes:** `χ(E, O(−1)) = χ(O(2), E)` (`ω_X = O(−3)`).

v3: l. 2720–2721 -/
theorem serre4 (a₀ a₁ a₂ a₃ a₄ : ℚ) :
    chi4 (cls5 a₀ a₁ a₂ a₃ a₄) (chO4 (-1)) = chi4 (chO4 2) (cls5 a₀ a₁ a₂ a₃ a₄) := by
  simp only [chO4, chi4_cls]; ring

/-! ### The cubic threefold -/

/-- `ξ₁ = 10[O] − 5[O(1)] + [O(2)]`.

v3: lem:zero-sector, l. 2765; l. 2792–2795 -/
def xi1 : ℕ → ℚ := fun m ↦ 10 * chO 0 m - 5 * chO 1 m + chO 2 m

/-- `ξ₂ = 41[O] − 15[O(1)] + [O(3)]`.

v3: lem:zero-sector, l. 2765; l. 2792–2795 -/
def xi2 : ℕ → ℚ := fun m ↦ 41 * chO 0 m - 15 * chO 1 m + chO 3 m

/-- `ch ξ₁ = 6 − 3h − h²/2 + h³/2`. -/
theorem xi1_eq : xi1 = cls 6 (-3) (-1 / 2) (1 / 2) := by
  funext m; rcases m with _ | _ | _ | _ | m <;> simp [xi1, chO, cls] <;> norm_num

/-- `ch ξ₂ = 27 − 12h − 3h² + 2h³`. -/
theorem xi2_eq : xi2 = cls 27 (-12) (-3) 2 := by
  funext m; rcases m with _ | _ | _ | _ | m <;> simp [xi2, chO, cls] <;> norm_num

/-- **`ξ₁, ξ₂ ∈ Ku(Y) = ⟨O, O(1)⟩^⊥`.**

v3: lem:zero-sector, l. 2765; l. 2792–2795 -/
theorem xi_mem : chi (chO 0) xi1 = 0 ∧ chi (chO 1) xi1 = 0 ∧ chi (chO 0) xi2 = 0 ∧
    chi (chO 1) xi2 = 0 := by
  rw [xi1_eq, xi2_eq]; simp only [chO, chi_cls]; norm_num

/-- **`ξ₁, ξ₂` span the ambient part of `K(Ku(Y)) ⊗ ℚ`:** an ambient class orthogonal to `O`,
`O(1)` is `(4a₂ + 6a₃) ξ₁ − (a₂ + a₃) ξ₂`.

v3: lem:zero-sector, l. 2765; l. 2792–2795 -/
theorem xi_span (a₀ a₁ a₂ a₃ : ℚ) (h0 : chi (chO 0) (cls a₀ a₁ a₂ a₃) = 0)
    (h1 : chi (chO 1) (cls a₀ a₁ a₂ a₃) = 0) :
    cls a₀ a₁ a₂ a₃ = lc (4 * a₂ + 6 * a₃) (-(a₂ + a₃)) xi1 xi2 := by
  obtain ⟨ha₀, ha₁⟩ := ku_amb_eq a₀ a₁ a₂ a₃ h0 h1
  rw [xi1_eq, xi2_eq]
  funext m; rcases m with _ | _ | _ | _ | m <;> simp [lc, cls, ha₀, ha₁] <;> ring

/-- **The Gram matrix of `χ` on `ξ₁, ξ₂`:** `[[−9, −36], [−45, −189]]`.

v3: l. 2877–2878 -/
theorem gram_xi : chi xi1 xi1 = -9 ∧ chi xi1 xi2 = -36 ∧ chi xi2 xi1 = -45 ∧
    chi xi2 xi2 = -189 := by
  rw [xi1_eq, xi2_eq]; simp only [chi_cls]; norm_num

/-- **Gram determinant `81`**: `χ` is nondegenerate on `K_num(Ku(Y))`.

v3: l. 2877–2878 -/
theorem gram_xi_det : chi xi1 xi1 * chi xi2 xi2 - chi xi1 xi2 * chi xi2 xi1 = 81 := by
  obtain ⟨h1, h2, h3, h4⟩ := gram_xi
  rw [h1, h2, h3, h4]; norm_num

/-- Twist by `O(1)` on `Y`, truncated at `h³`. -/
def tw3 (v : ℕ → ℚ) : ℕ → ℚ :=
  cls (tmul v (chO 1) 0) (tmul v (chO 1) 1) (tmul v (chO 1) 2) (tmul v (chO 1) 3)

/-- `[ΨE] = [E(1)] − χ(O, E(1))[O]` on `Y`.

v3: l. 2881–2882 -/
def Psi3 (v : ℕ → ℚ) : ℕ → ℚ := fun m ↦ tw3 v m - chi (chO 0) (tw3 v) * chO 0 m

/-- **`Ψξ₁ = −5ξ₁ + ξ₂`.**

v3: l. 2892–2894 -/
theorem Psi3_xi1 : Psi3 xi1 = lc (-5) 1 xi1 xi2 := by
  rw [xi1_eq, xi2_eq]
  funext m
  rcases m with _ | _ | _ | _ | m <;>
    simp [Psi3, tw3, chi_cls, tmul, sum_range_succ, chO, cls, lc] <;> norm_num

/-- **`Ψξ₂ = −21ξ₁ + 4ξ₂`.**

v3: l. 2892–2894 -/
theorem Psi3_xi2 : Psi3 xi2 = lc (-21) 4 xi1 xi2 := by
  rw [xi1_eq, xi2_eq]
  funext m
  rcases m with _ | _ | _ | _ | m <;>
    simp [Psi3, tw3, chi_cls, tmul, sum_range_succ, chO, cls, lc] <;> norm_num

/-- `[ι^!O] = [O] − [T_{ℙ⁴}(−2)|_Y]`, with `[T(−2)] = 5[O(−1)] − [O(−2)]` (Euler sequence).

v3: l. 4065–4068 -/
def iotaO : ℕ → ℚ := fun m ↦ chO 0 m - (5 * chO (-1) m - chO (-2) m)

/-- **`[ι^!O] ∈ Ku(Y)`.**

v3: beyond (cf. l. 4065–4068) -/
theorem iotaO_mem : chi (chO 0) iotaO = 0 ∧ chi (chO 1) iotaO = 0 := by
  have : iotaO = cls (-3) 3 (-1 / 2) (-1 / 2) := by
    funext m; rcases m with _ | _ | _ | _ | m <;> simp [iotaO, chO, cls] <;> norm_num
  rw [this]; simp only [chO, chi_cls]; norm_num

/-- **`[ι^!O] = −5ξ₁ + ξ₂`.**

v3: beyond (cf. l. 4065–4068) -/
theorem iotaO_eq : iotaO = lc (-5) 1 xi1 xi2 := by
  rw [xi1_eq, xi2_eq]
  funext m; rcases m with _ | _ | _ | _ | m <;> simp [iotaO, chO, cls, lc] <;> norm_num

/-- `χ(ξ₁, O(1)) = 45`, `χ(ξ₂, O(1)) = 189`; nonzero, so `ι^!O(1) ≠ 0`.

v3: beyond (cf. l. 4055–4058) -/
theorem chi_xi_O1 : chi xi1 (chO 1) = 45 ∧ chi xi2 (chO 1) = 189 := by
  rw [xi1_eq, xi2_eq]; simp only [chO, chi_cls]; norm_num

end K3Atoms.CubicKTheory
