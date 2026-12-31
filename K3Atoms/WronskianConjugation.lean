module

public import Mathlib

/-!
# Linear-algebra core of the conjugation argument

Supports, in arXiv:2608.12191 (v3), the statement that `D` has no zero at real `(a, b)`
(v3: l. 5426–5428). For real `(a, b)`, `y₃(x) = conj y₂(x̄)` and
`W[y₀, y₂] = conj W[y₀, y₃]`; both vanishing would make `y₂`, `y₃` proportional to `y₀`,
hence `W[y₂, y₃] = 0`, contradicting `|W[y_k, y_{k+1}]| = 2` (Sibuya).

## Main definitions

* `wr`: the Wronskian of two solutions, evaluated through their Cauchy data `(y, y')`.

## Main results

* `wr_eq_zero_of_dep`: two vanishing Wronskians with a nonzero `y₀` force `W[y₂, y₃] = 0`;
* `not_both_zero`: if `W[y₂, y₃] ≠ 0`, then `W[y₀, y₂]` and `W[y₀, y₃]` do not both vanish;
* `conj_pair_ne_zero`: over `ℂ`, with conjugate-symmetric data, neither vanishes.

## Implementation notes

The analytic inputs (Sibuya's solutions, the conjugation symmetry, `|W| = 2`) are not formalized;
this module proves the algebraic step, over any field, through Cauchy data at a point.

## References

* arXiv:2608.12191 (v3)
* Sibuya (the solutions `y_k` and `|W[y_k, y_{k+1}]| = 2`)
-/

@[expose] public section

namespace K3Atoms.WronskianConjugation

/-- Wronskian of two solutions, evaluated through their Cauchy data `(y, y')`. -/
def wr {K : Type*} [CommRing K] (u v : K × K) : K := u.1 * v.2 - u.2 * v.1

/-- If `y₂` and `y₃` both have zero Wronskian with a nonzero `y₀`, then `W[y₂, y₃] = 0`. -/
theorem wr_eq_zero_of_dep {K : Type*} [Field K] (y₀ y₂ y₃ : K × K) (h₀ : y₀ ≠ 0)
    (h₂ : wr y₀ y₂ = 0) (h₃ : wr y₀ y₃ = 0) : wr y₂ y₃ = 0 := by
  obtain ⟨p, q⟩ := y₀
  obtain ⟨r, s⟩ := y₂
  obtain ⟨u, v⟩ := y₃
  simp only [wr] at *
  have kp : p * (r * v - s * u) = 0 := by linear_combination r * h₃ - u * h₂
  have kq : q * (r * v - s * u) = 0 := by linear_combination s * h₃ - v * h₂
  by_cases hp : p = 0
  · have hq : q ≠ 0 := fun hq ↦ h₀ (by simp [hp, hq])
    exact (mul_eq_zero.mp kq).resolve_left hq
  · exact (mul_eq_zero.mp kp).resolve_left hp

/-- Contrapositive form: if the adjacent Wronskian `W[y₂, y₃]` is nonzero, the two
skip-Wronskians `W[y₀, y₂]`, `W[y₀, y₃]` cannot both vanish.

v3: l. 5426–5428; l. 5448–5450 -/
theorem not_both_zero {K : Type*} [Field K] (y₀ y₂ y₃ : K × K) (h₀ : y₀ ≠ 0)
    (hadj : wr y₂ y₃ ≠ 0) : ¬ (wr y₀ y₂ = 0 ∧ wr y₀ y₃ = 0) :=
  fun h ↦ hadj (wr_eq_zero_of_dep y₀ y₂ y₃ h₀ h.1 h.2)

/-- Over `ℂ` with conjugate-symmetric data: if `W[y₀, y₃] = conj W[y₀, y₂]` then one vanishes
iff the other does, so with `W[y₂, y₃] ≠ 0` neither vanishes.

v3: l. 5426–5428; l. 5448–5450 -/
theorem conj_pair_ne_zero (y₀ y₂ y₃ : ℂ × ℂ) (h₀ : y₀ ≠ 0) (hadj : wr y₂ y₃ ≠ 0)
    (hconj : wr y₀ y₃ = (starRingEnd ℂ) (wr y₀ y₂)) : wr y₀ y₂ ≠ 0 := by
  intro h2
  have h3 : wr y₀ y₃ = 0 := by rw [hconj, h2, map_zero]
  exact not_both_zero y₀ y₂ y₃ h₀ hadj ⟨h2, h3⟩

end K3Atoms.WronskianConjugation
