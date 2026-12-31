module

public import Mathlib

/-!
# The pentagon identity on the twisted torus

Supports, in arXiv:2608.12191 (v3), eq. `eq:pentagon` (§`subsec:wkb`, the Kontsevich–Soibelman
pentagon across the wall of the `A₂` quiver) with `𝕌_γ` defined as in eq. `eq:jump`
(`Ω = 1`): the birational automorphism `x_β ↦ x_β (1 − x_γ)^{⟨γ,β⟩}` of the **twisted** torus
`x_α x_β = (−1)^{⟨α,β⟩} x_{α+β}`, with products composed as automorphisms.

## Main definitions

* `pair`: the pairing `⟨(m,n),(m',n')⟩ = mn' − m'n`;
* `xv`: the torus character `x_γ` at a point, twisted or untwisted;
* `U`: the point map of `𝕌_γ`.

## Main results

* `pentagon`: the pentagon identity on the twisted torus, over every field away from the poles;
* `pentagon_generic`: the identity at the generic point of `FractionRing ℚ[x₁, x₂]`;
* `pentagon_fails_untwisted`, `pentagon_fails_reversed`: it fails on the untwisted torus and with
  the opposite composition order.

## Implementation notes

On the twisted torus with generators `x₁ = x_{(1,0)}`, `x₂ = x_{(0,1)}` one has
`x_{(m,n)} = (−1)^{mn} x₁^m x₂^n`. An algebra endomorphism `φ` of the function field is
determined by the point map `P_φ : (x₁, x₂) ↦ (φ x₁, φ x₂)`, and `φ_A ∘ φ_B` corresponds to
`P_B ∘ P_A` (substitution reverses the order). So
`𝕌_{γ₁} 𝕌_{γ₂} = 𝕌_{γ₂} 𝕌_{γ₁+γ₂} 𝕌_{γ₁}` (as automorphisms) is the point identity
`P_{γ₂} ∘ P_{γ₁} = P_{γ₁} ∘ P_{γ₁+γ₂} ∘ P_{γ₂}`.

## References

* arXiv:2608.12191 (v3), eq. `eq:pentagon`, §`subsec:wkb`, eq. `eq:jump`
-/

@[expose] public section

namespace K3Atoms.Pentagon

variable {F : Type*} [Field F]

/-- The pairing `⟨(m,n),(m',n')⟩ = mn' − m'n`.

v3: l. 4231–4232 -/
def pair (γ β : ℤ × ℤ) : ℤ := γ.1 * β.2 - γ.2 * β.1

/-- The torus character `x_γ` at the point `p = (x₁, x₂)`; `twisted = true` gives
`(−1)^{mn} x₁^m x₂^n`, `false` gives `x₁^m x₂^n`.

v3: l. 4281–4286 -/
def xv (twisted : Bool) (p : F × F) (γ : ℤ × ℤ) : F :=
  (if twisted then (-1 : F) ^ (γ.1 * γ.2) else 1) * p.1 ^ γ.1 * p.2 ^ γ.2

/-- The point map of `𝕌_γ` (eq. `eq:jump`, `Ω = 1`): `x_β ↦ x_β (1 − x_γ)^{⟨γ,β⟩}` on the
generators `β = (1,0), (0,1)`.

v3: eq:jump, l. 4357 -/
def U (twisted : Bool) (γ : ℤ × ℤ) (p : F × F) : F × F :=
  (p.1 * (1 - xv twisted p γ) ^ pair γ (1, 0), p.2 * (1 - xv twisted p γ) ^ pair γ (0, 1))

theorem U_10 (t : Bool) (p : F × F) : U t (1, 0) p = (p.1, p.2 * (1 - p.1)) := by
  cases t <;> simp [U, xv, pair]

theorem U_01 (t : Bool) (p : F × F) : U t (0, 1) p = (p.1 * (1 - p.2)⁻¹, p.2) := by
  cases t <;> simp [U, xv, pair]

theorem U_11_twisted (p : F × F) : U true (1, 1) p = (p.1 * (1 + p.1 * p.2)⁻¹,
      p.2 * (1 + p.1 * p.2)) := by
  simp [U, xv, pair]

theorem U_11_untwisted (p : F × F) :
    U false (1, 1) p = (p.1 * (1 - p.1 * p.2)⁻¹, p.2 * (1 - p.1 * p.2)) := by
  simp [U, xv, pair]

/-- **Pentagon (eq. `eq:pentagon`) on the twisted torus**, over any field, away from the poles
`x₂ = 1` and `1 − x₂ + x₁x₂ = 0`:
`P_{(0,1)} ∘ P_{(1,0)} = P_{(1,0)} ∘ P_{(1,1)} ∘ P_{(0,1)}`, i.e.
`𝕌_{γ₁} 𝕌_{γ₂} = 𝕌_{γ₂} 𝕌_{γ₁+γ₂} 𝕌_{γ₁}` as automorphisms.

v3: eq:pentagon, l. 4287 -/
theorem pentagon (x y : F) (h1 : 1 - y ≠ 0) (h2 : 1 - y + x * y ≠ 0) :
    U true (0, 1) (U true (1, 0) (x, y)) =
      U true (1, 0) (U true (1, 1) (U true (0, 1) (x, y))) := by
  simp only [U_10, U_01, U_11_twisted]
  have h3 : 1 - y * (1 - x) ≠ 0 := by intro h; apply h2; linear_combination h
  have h4 : 1 + x * (1 - y)⁻¹ * y ≠ 0 := by
    rw [show 1 + x * (1 - y)⁻¹ * y = (1 - y + x * y) / (1 - y) by field_simp]
    exact div_ne_zero h2 h1
  have h2' : 1 - y + y * x ≠ 0 := by rwa [mul_comm]
  refine Prod.ext ?_ ?_
  · simp only
    field_simp
    ring
  · simp only
    field_simp
    ring

/-- The identity fails on the **untwisted** torus (at `x₁ = 2`, `x₂ = 3` over `ℚ`).

v3: beyond (cf. eq:pentagon, l. 4287) -/
theorem pentagon_fails_untwisted :
    U false (0, 1) (U false (1, 0) ((2 : ℚ), 3)) ≠
      U false (1, 0) (U false (1, 1) (U false (0, 1) ((2 : ℚ), 3))) := by
  simp only [U_10, U_01, U_11_untwisted]
  norm_num

/-- The identity fails on the twisted torus with the **opposite composition order** (i.e. read
as an identity of point maps rather than of automorphisms).

v3: beyond (cf. eq:pentagon, l. 4287) -/
theorem pentagon_fails_reversed :
    U true (1, 0) (U true (0, 1) ((2 : ℚ), 3)) ≠
      U true (0, 1) (U true (1, 1) (U true (1, 0) ((2 : ℚ), 3))) := by
  simp only [U_10, U_01, U_11_twisted]
  norm_num

/-- **Pentagon at the generic point.** In `K = FractionRing ℚ[x₁, x₂]` the identity holds at
`(x₁, x₂)` itself, i.e. as an identity of birational automorphisms of the twisted torus.

v3: eq:pentagon, l. 4287 -/
theorem pentagon_generic :
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    let x : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0)
    let y : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)
    U true (0, 1) (U true (1, 0) (x, y)) =
        U true (1, 0) (U true (1, 1) (U true (0, 1) (x, y))) := by
  intro K x y
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K
  -- nonvanishing of `1 − x₂` and `1 − x₂ + x₁x₂`, by evaluating at the origin
  have hne : ∀ q : MvPolynomial (Fin 2) ℚ, MvPolynomial.eval (fun _ ↦ (0 : ℚ)) q ≠ 0 →
      algebraMap (MvPolynomial (Fin 2) ℚ) K q ≠ 0 := by
    intro q hq h
    apply hq
    rw [← map_zero (algebraMap (MvPolynomial (Fin 2) ℚ) K)] at h
    rw [hinj h, map_zero]
  refine pentagon x y ?_ ?_
  · have := hne (1 - MvPolynomial.X 1) (by simp)
    simpa [y] using this
  · have := hne (1 - MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1) (by simp)
    simpa [x, y] using this

end K3Atoms.Pentagon
