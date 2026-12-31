/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import K3Atoms.CubicKTheory

/-!
# Terminality for the cubic threefold: the lattice `K_num(Ku(Y))`

Supports arXiv:2608.12191v4: Proposition `prop:threefold-terminality`, with the integral
numerical lattice of
`Ku(Y)`, `Y ⊂ ℙ⁴` a smooth cubic threefold, and the numerical shape of a hypothetical
nontrivial semiorthogonal decomposition `Ku(Y) = ⟨𝒜, ℬ⟩`.

## Main results

* `gram_basis`, `gram_basis_det`: the classes `[O], [O_H], [O_ℓ], [O_p]` have Euler matrix of
  determinant `1`, so they form a basis of `K_num(Y)` (an integral lattice containing a
  unimodular sublattice of full rank equals it);
* `vKu`, `wKu`, `vw_mem`, `Ku_span`: `v = [I_ℓ] = [O] − [O_ℓ]` and `w = [O_H] − [O_p]` lie in
  `Ku(Y) = ⟨O, O(1)⟩^⊥`, and an integral combination of the basis is in `Ku(Y)` iff it is
  `c v + d w`: so `K_num(Ku(Y)) = ℤv ⊕ ℤw`;
* `gram_vw`: `χ` on `(v, w)` is `[[−1, −1], [−2, −3]]`, determinant `1`; `xi_vw`: `ξ₁ = 6v − 3w`,
  `ξ₂ = 27v − 12w` (index `9`, consistent with `CubicKTheory.gram_xi_det = 81`);
* `chiKu_neg`: `χ(x, x) = −(x₁² + 3x₁x₂ + 3x₂²) ≤ −1` for `x ≠ 0`;
* `sod_numerics`: if `(a, b)` is a basis with `χ(b, a) = 0`, then `χ(a, a) = χ(b, b) = −1`;
  `rank_two_forces_zero`: a class `χ`-left-orthogonal to two independent classes is `0`.

## References

* arXiv:2608.12191v4, Proposition `prop:threefold-terminality`
* L. Pertusi, P. Stellari, *Categorical Torelli theorems: results and open problems*,
  arXiv:2201.03899, Question 2.13
-/

@[expose] public section

namespace K3Atoms.CubicThreefoldTerminality

open K3Atoms.KrzSelection

/-- `ch O_H = 1 − e^{−h}`. -/
def chOH : ℕ → ℚ := cls 0 1 (-1 / 2) (1 / 6)
/-- `ch O_ℓ = ℓ = h²/3` (the `pt`-coefficient `0` is forced by `χ(O_ℓ) = 1`, `χ(O_ℓ(−1)) = 0`). -/
def chOl : ℕ → ℚ := cls 0 0 (1 / 3) 0

theorem chOH_eq : chOH = fun m ↦ chO 0 m - chO (-1) m := by
  funext m; rcases m with _ | _ | _ | _ | m <;> simp [chOH, chO, cls] <;> norm_num

theorem chOl_spec : chi (chO 0) chOl = 1 ∧ chi (chO 1) chOl = 0 := by
  simp only [chOl, chO, chi_cls]; norm_num

/-- The basis `[O], [O_H], [O_ℓ], [O_p]`. -/
def basis4 : Fin 4 → ℕ → ℚ := ![chO 0, chOH, chOl, pt]

/-- **The Euler matrix of the basis.** -/
theorem gram_basis :
    Matrix.of (fun i j ↦ chi (basis4 i) (basis4 j)) =
      !![1, 1, 1, 1; -4, -3, -1, 0; 1, 1, 0, 0; -1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basis4, chOH, chOl, pt, chO, chi_cls] <;> norm_num

theorem gram_basis_det :
    (!![1, 1, 1, 1; -4, -3, -1, 0; 1, 1, 0, 0; -1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ).det = 1 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

/-- `v = [I_ℓ] = [O] − [O_ℓ]`. -/
def vKu : ℕ → ℚ := fun m ↦ chO 0 m - chOl m
/-- `w = [O_H] − [O_p]`. -/
def wKu : ℕ → ℚ := fun m ↦ chOH m - pt m

theorem vw_mem : chi (chO 0) vKu = 0 ∧ chi (chO 1) vKu = 0 ∧ chi (chO 0) wKu = 0 ∧
    chi (chO 1) wKu = 0 := by
  have hv : vKu = cls 1 0 (-1 / 3) 0 := by
    funext m; rcases m with _ | _ | _ | _ | m <;> norm_num [vKu, chO, chOl, cls]
  have hw : wKu = cls 0 1 (-1 / 2) (-1 / 6) := by
    funext m; rcases m with _ | _ | _ | _ | m <;> norm_num [wKu, chOH, pt, cls]
  rw [hv, hw]; simp only [chO, chi_cls]; norm_num

/-- **`K_num(Ku(Y)) = ℤv ⊕ ℤw`:** `c₀[O] + c₁[O_H] + c₂[O_ℓ] + c₃[O_p]` is orthogonal to `O`,
`O(1)` iff `c₂ = −c₀` and `c₃ = −c₁`, i.e. iff it is `c₀v + c₁w`. -/
theorem Ku_span (c₀ c₁ c₂ c₃ : ℚ) :
    (chi (chO 0) (fun m ↦ c₀ * chO 0 m + c₁ * chOH m + c₂ * chOl m + c₃ * pt m) = 0 ∧
      chi (chO 1) (fun m ↦ c₀ * chO 0 m + c₁ * chOH m + c₂ * chOl m + c₃ * pt m) = 0) ↔
      (c₂ = -c₀ ∧ c₃ = -c₁) := by
  have e : (fun m ↦ c₀ * chO 0 m + c₁ * chOH m + c₂ * chOl m + c₃ * pt m) =
      cls c₀ c₁ (-c₁ / 2 + c₂ / 3) (c₁ / 6 + c₃ / 3) := by
    funext m; rcases m with _ | _ | _ | _ | m <;> simp [chO, chOH, chOl, pt, cls] <;> ring
  rw [e]; simp only [chO, chi_cls]
  constructor
  · rintro ⟨h0, h1⟩; constructor <;> linarith
  · rintro ⟨h2, h3⟩; subst h2; subst h3; constructor <;> ring

/-- **The Euler form on `(v, w)`:** `[[−1, −1], [−2, −3]]`. -/
theorem gram_vw : chi vKu vKu = -1 ∧ chi vKu wKu = -1 ∧ chi wKu vKu = -2 ∧ chi wKu wKu = -3 := by
  have hv : vKu = cls 1 0 (-1 / 3) 0 := by
    funext m; rcases m with _ | _ | _ | _ | m <;> norm_num [vKu, chO, chOl, cls]
  have hw : wKu = cls 0 1 (-1 / 2) (-1 / 6) := by
    funext m; rcases m with _ | _ | _ | _ | m <;> norm_num [wKu, chOH, pt, cls]
  rw [hv, hw]; simp only [chi_cls]; norm_num

/-- **`ξ₁ = 6v − 3w`, `ξ₂ = 27v − 12w`.** -/
theorem xi_vw : K3Atoms.CubicKTheory.xi1 = lc 6 (-3) vKu wKu ∧
    K3Atoms.CubicKTheory.xi2 = lc 27 (-12) vKu wKu := by
  rw [K3Atoms.CubicKTheory.xi1_eq, K3Atoms.CubicKTheory.xi2_eq]
  constructor <;> funext m <;> rcases m with _ | _ | _ | _ | m <;>
    simp [lc, vKu, wKu, chO, chOH, chOl, pt, cls] <;> norm_num

/-! ### The numerical shape of a semiorthogonal decomposition -/

/-- `χ` on `K_num(Ku(Y)) = ℤ²` in the basis `(v, w)`. -/
def chiKu (x y : ℤ × ℤ) : ℤ := -x.1 * y.1 - x.1 * y.2 - 2 * x.2 * y.1 - 3 * x.2 * y.2

/-- **`χ(x, x) ≤ −1` for `x ≠ 0`** (`x₁² + 3x₁x₂ + 3x₂² = (x₁ + 3x₂/2)² + 3x₂²/4`). -/
theorem chiKu_neg (x : ℤ × ℤ) (hx : x ≠ 0) : chiKu x x ≤ -1 := by
  obtain ⟨x₁, x₂⟩ := x
  simp only [chiKu]
  have : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
    by_contra h; push Not at h; exact hx (by simp [h.1, h.2])
  rcases this with h | h
  · have : 0 < x₁ ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * x₁ + 3 * x₂), sq_nonneg x₂]
  · have : 0 < x₂ ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * x₁ + 3 * x₂), sq_nonneg x₂]

/-- `χ(a, a)χ(b, b) − χ(a, b)χ(b, a) = det(a, b)²` (the Gram determinant is `1`). -/
theorem gram_change (a b : ℤ × ℤ) :
    chiKu a a * chiKu b b - chiKu a b * chiKu b a = (a.1 * b.2 - a.2 * b.1) ^ 2 := by
  simp only [chiKu]; ring

/-- **Numerical shape of `Ku(Y) = ⟨𝒜, ℬ⟩` with factors of rank one:** if `K_num(𝒜) = ℤa`,
`K_num(ℬ) = ℤb` span `K_num(Ku(Y))` and `χ(b, a) = 0` (`Hom(ℬ, 𝒜) = 0`), then
`χ(a, a) = χ(b, b) = −1`. -/
theorem sod_numerics (a b : ℤ × ℤ) (hdet : (a.1 * b.2 - a.2 * b.1) ^ 2 = 1)
    (hba : chiKu b a = 0) : chiKu a a = -1 ∧ chiKu b b = -1 := by
  have hg := gram_change a b
  rw [hba, mul_zero, sub_zero, hdet] at hg
  have ha0 : a ≠ 0 := by rintro rfl; simp at hdet
  have hb0 : b ≠ 0 := by rintro rfl; simp at hdet
  have h1 := chiKu_neg a ha0
  have h2 := chiKu_neg b hb0
  constructor <;> nlinarith

/-- **A class `χ`-left-orthogonal to two independent classes is zero:** if `K_num(𝒜)` had rank
two, `ℬ` would be numerically trivial. -/
theorem rank_two_forces_zero (b a a' : ℤ × ℤ) (hdet : a.1 * a'.2 - a.2 * a'.1 ≠ 0)
    (h : chiKu b a = 0) (h' : chiKu b a' = 0) : b = 0 := by
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨c₁, c₂⟩ := a'
  simp only [chiKu] at h h' hdet
  -- `(b₁ + 2b₂, b₁ + 3b₂)` is orthogonal to the independent vectors `a`, `a'`
  have e1 : (b₁ + 2 * b₂) * (a₁ * c₂ - a₂ * c₁) = 0 := by linear_combination (-c₂) * h + a₂ * h'
  have e2 : (b₁ + 3 * b₂) * (a₁ * c₂ - a₂ * c₁) = 0 := by linear_combination c₁ * h - a₁ * h'
  have f1 := (mul_eq_zero.mp e1).resolve_right hdet
  have f2 := (mul_eq_zero.mp e2).resolve_right hdet
  have : b₂ = 0 := by linarith
  have : b₁ = 0 := by linarith
  simp [*]

end K3Atoms.CubicThreefoldTerminality
