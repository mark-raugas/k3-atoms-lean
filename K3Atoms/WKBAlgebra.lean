module

public import Mathlib

/-!
# WKB algebra: the Poisson form of `Z₂`, apparency, and the Painlevé I flow

Supports, in arXiv:2608.12191 (v3), the algebra behind the Poisson form of `Z₂`, apparency, and
the Painlevé I flow.

## Main results

* Remark `rem:det-poisson`, eq. `eq:det-Z2`: with `A = 2∂_b Z₀`, `B = 2∂_a Z₀`, the reduction
  eq. `eq:det-Z2red`, `Z₂ = (a²/4Δ) A − (9b/8Δ) B`, equals `(1/24){log Δ, Z₀}` for the bracket
  `{f,g} = ∂_a f ∂_b g − ∂_b f ∂_a g` (`poisson_form_algebra`, `poisson_form`);
* Lemma `lem:apparent`: the resonance obstruction at `k = 2` of the Frobenius recursion at
  `x = q` is exactly `Q₀(q) − p²`, all `ħ`- and `r`-dependent terms cancelling
  (`apparent_obstruction`, `apparent_iff`);
* eq. `eq:PIflow`: the flow `ȧ = 1, ḃ = −q, q̇ = −2p/ħ, ṗ = −(3q² + a)/ħ` preserves
  `p² − Q₀(q)` (`PIflow_conserved`) and gives `ħ² q̈ = 6q² + 2a` (`PIflow_second_order`).

## References

* arXiv:2608.12191 (v3), Remark `rem:det-poisson`, eq. `eq:det-Z2`, eq. `eq:det-Z2red`,
  Lemma `lem:apparent`, eq. `eq:PIflow`.
-/

@[expose] public section

namespace K3Atoms.WKBAlgebra

/-! ### The Poisson form of `Z₂` -/

/-- **eq. `eq:det-Z2`, the algebra.** With `∂_a log Δ = 12a²/Δ`, `∂_b log Δ = 54b/Δ`,
`A = 2Z_b`, `B = 2Z_a`: `(a²/4Δ)A − (9b/8Δ)B = (1/24)(∂_a log Δ · Z_b − ∂_b log Δ · Z_a)`.

v3: eq:det-Z2, l. 4756 -/
theorem poisson_form_algebra {K : Type*} [Field K] [CharZero K] (a b Za Zb : K)
    (_hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    a ^ 2 / (4 * (4 * a ^ 3 + 27 * b ^ 2)) * (2 * Zb)
      - 9 * b / (8 * (4 * a ^ 3 + 27 * b ^ 2)) * (2 * Za)
      = 1 / 24 * (12 * a ^ 2 / (4 * a ^ 3 + 27 * b ^ 2) * Zb
          - 54 * b / (4 * a ^ 3 + 27 * b ^ 2) * Za) := by
  field_simp
  ring

/-- `∂_a log Δ = 12a²/Δ` and `∂_b log Δ = 54b/Δ` (real variables, `Δ ≠ 0`). -/
theorem hasDerivAt_log_disc (a b : ℝ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    HasDerivAt (fun a' ↦ Real.log (4 * a' ^ 3 + 27 * b ^ 2))
      (12 * a ^ 2 / (4 * a ^ 3 + 27 * b ^ 2)) a ∧
      HasDerivAt (fun b' ↦ Real.log (4 * a ^ 3 + 27 * b' ^ 2))
        (54 * b / (4 * a ^ 3 + 27 * b ^ 2)) b := by
  constructor
  · have h : HasDerivAt (fun a' ↦ 4 * a' ^ 3 + 27 * b ^ 2) (12 * a ^ 2) a := by
      have := ((hasDerivAt_pow 3 a).const_mul 4).add_const (27 * b ^ 2)
      convert this using 1; push_cast; ring
    convert h.log hΔ using 1
  · have h : HasDerivAt (fun b' ↦ 4 * a ^ 3 + 27 * b' ^ 2) (54 * b) b := by
      have := ((hasDerivAt_pow 2 b).const_mul 27).const_add (4 * a ^ 3)
      convert this using 1; push_cast; ring
    convert h.log hΔ using 1

/-- **Remark `rem:det-poisson`.** For `Z₀` with partial derivatives `Z_a`, `Z_b` at `(a,b)`,
`A := 2Z_b`, `B := 2Z_a`, the right side of eq. `eq:det-Z2red` is
`(1/24){log Δ, Z₀} = (1/24)(∂_a log Δ ∂_b Z₀ − ∂_b log Δ ∂_a Z₀)`.

v3: rem:det-poisson, l. 4752; eq:det-Z2, l. 4756 -/
theorem poisson_form (Z₀ : ℝ → ℝ → ℝ) (a b Za Zb : ℝ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hZa : HasDerivAt (fun a' ↦ Z₀ a' b) Za a) (hZb : HasDerivAt (fun b' ↦ Z₀ a b') Zb b) :
    a ^ 2 / (4 * (4 * a ^ 3 + 27 * b ^ 2)) * (2 * deriv (fun b' ↦ Z₀ a b') b)
        - 9 * b / (8 * (4 * a ^ 3 + 27 * b ^ 2)) * (2 * deriv (fun a' ↦ Z₀ a' b) a)
      = 1 / 24 * (deriv (fun a' ↦ Real.log (4 * a' ^ 3 + 27 * b ^ 2)) a * deriv (fun b' ↦ Z₀ a b') b
          - deriv (fun b' ↦ Real.log (4 * a ^ 3 + 27 * b' ^ 2)) b
            * deriv (fun a' ↦ Z₀ a' b) a) := by
  obtain ⟨h1, h2⟩ := hasDerivAt_log_disc a b hΔ
  rw [hZa.deriv, hZb.deriv, h1.deriv, h2.deriv]
  exact poisson_form_algebra a b Za Zb hΔ

/-! ### Lemma `lem:apparent`: the resonance obstruction -/

/-- **Lemma `lem:apparent`, the computation.** With pole coefficient `A = ħp + ħ²r/(2p)` and
regular part `R₀ = Q₀(q) + ħr + ħ²r²/(4p²)`, the `k = 1` recursion gives `c₁ = −A/ħ² =
−(p/ħ + r/(2p))`, and the `k = 2` obstruction `A c₁ + R₀` equals `Q₀(q) − p²`.

v3: lem:apparent, l. 4391 -/
theorem apparent_obstruction {K : Type*} [Field K] [CharZero K] (ħ p r Q₀ : K) (hħ : ħ ≠ 0)
    (hp : p ≠ 0) :
    let A := ħ * p + ħ ^ 2 * r / (2 * p)
    let c₁ := -A / ħ ^ 2
    c₁ = -(p / ħ + r / (2 * p)) ∧
      A * c₁ + (Q₀ + ħ * r + ħ ^ 2 * r ^ 2 / (4 * p ^ 2)) = Q₀ - p ^ 2 := by
  intro A c₁
  constructor
  · simp only [c₁, A]; field_simp
  · simp only [c₁, A]; field_simp; ring

/-- The point `x = q` is apparent (no logarithm at the resonance `k = 2`) iff `p² = Q₀(q)`,
identically in `ħ` and `r`.

v3: lem:apparent, l. 4391 -/
theorem apparent_iff {K : Type*} [Field K] [CharZero K] (ħ p r Q₀ : K) (hħ : ħ ≠ 0) (hp : p ≠ 0) :
    (ħ * p + ħ ^ 2 * r / (2 * p)) * (-(ħ * p + ħ ^ 2 * r / (2 * p)) / ħ ^ 2)
        + (Q₀ + ħ * r + ħ ^ 2 * r ^ 2 / (4 * p ^ 2)) = 0 ↔ p ^ 2 = Q₀ := by
  rw [(apparent_obstruction ħ p r Q₀ hħ hp).2, sub_eq_zero, eq_comm]

/-! ### eq. `eq:PIflow` -/

/-- **eq. `eq:PIflow` preserves the apparency locus.** Along `ȧ = 1, ḃ = −q, q̇ = −2p/ħ,
ṗ = −(3q² + a)/ħ`, the function `p² − q³ − aq − b` is constant (its derivative vanishes).

v3: eq:PIflow, l. 4432; l. 4437–4438 -/
theorem PIflow_conserved {ħ : ℂ} (a b q p : ℝ → ℂ) (t : ℝ)
    (ha : HasDerivAt a 1 t) (hb : HasDerivAt b (-q t) t) (hq : HasDerivAt q (-2 * p t / ħ) t)
    (hp : HasDerivAt p (-(3 * q t ^ 2 + a t) / ħ) t) :
    HasDerivAt (fun s ↦ p s ^ 2 - q s ^ 3 - a s * q s - b s) 0 t := by
  have := (((hp.pow 2).sub (hq.pow 3)).sub (ha.mul hq)).sub hb
  convert this using 1
  push_cast
  ring

/-- **eq. `eq:PIflow` gives Painlevé I**: `ħ² q̈ = 6q² + 2a`.

v3: eq:PIflow, l. 4432; l. 4438–4440 -/
theorem PIflow_second_order {ħ : ℂ} (hħ : ħ ≠ 0) (a q p : ℝ → ℂ)
    (hq : ∀ s, HasDerivAt q (-2 * p s / ħ) s)
    (hp : ∀ s, HasDerivAt p (-(3 * q s ^ 2 + a s) / ħ) s) (t : ℝ) :
    HasDerivAt (deriv q) ((6 * q t ^ 2 + 2 * a t) / ħ ^ 2) t := by
  have hd : deriv q = fun s ↦ -2 * p s / ħ := funext fun s ↦ (hq s).deriv
  rw [hd]
  have := ((hp t).const_mul (-2)).div_const ħ
  convert this using 1
  field_simp
  ring

end K3Atoms.WKBAlgebra
