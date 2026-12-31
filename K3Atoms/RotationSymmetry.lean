module

public import Mathlib

/-!
# Rotation symmetry of the quantum central charge of a cubic

Formalizes Lemma `lem:z3-symmetry` (v3: lem:z3-symmetry, l. 2533) of arXiv:2608.12191 at the
level of its proof (v3: l. 2549–2568): a degree (grading) argument on the fundamental solution
`Φ_z = S(z) z^{−μ} z^{ρ}` of the quantum connection at `τ = 0`.

## Main definitions

* `GradedData`: the graded data of the quantum connection at `τ = 0`;
* `zmu`, `zrho`, `S`, `Phi`: `z^{−μ}`, `z^ρ`, the Givental operator and the fundamental solution;
* `Z`: the quantum central charge.

## Main results

* `S_rotate`: `S(ζz) = ι⁻¹ S(z) ι`.
* `zmu_rotate`: `(ζz)^{−μ} = ζ^{n/2} ι⁻¹ z^{−μ}`; `zrho_rotate`: `(ζz)^ρ = z^ρ e^{2πih}`.
* `Phi_rotate`, `Phi_rotate_apply`: `Φ_{ζz}(α) = ζ^{n/2} ι⁻¹ Φ_z(e^{2πih} α)`.
* `Z_rotate`: `Z_{ζz}(α) = Z_z(e^{2πih} α)`; `Z_rotate_twist`: `Z_{ζz}(E) = Z_z(E(1))` given
  `Γ̂ Ch E(1) = e^{2πih} Γ̂ Ch E`.
* `Z_eq_zero_of_perp`: `Z_z` vanishes on `H^•_amb(Y)^⊥`, from the hypotheses listed there.

Here `ζ^{n/2} := exp(πin/r)` on the stated branch. The printed formulas are confirmed as stated.

Not needed: convergence of `S(z)`. The identities hold termwise and hence for the `tsum`
(for the `tsum`'s junk value too, so no summability hypothesis appears). Analytic continuation
plays no role: `L` ranges over all of `ℂ`. The selection rule holds for every `r ≠ 0`; the
cubic case is `n ∈ {3, 4}`, `r = n − 1`.

## Implementation notes

* **Cohomology.** `H^•(Y; ℂ)` is `B → ℂ` for a finite homogeneous basis `B` with degree function
  `deg : B → ℕ`; operators are matrices `Matrix B B ℂ`. The whole cohomology is modelled,
  primitive classes included: nothing assumes that `B` is ambient.
* **The point `z` on the universal cover.** The paper fixes the branch
  `log(ζz) = log z + 2πi/r`; accordingly every `z`-dependent object is a function of a
  logarithm `L` of `z`, and `z ↦ ζz` is `L ↦ L + 2πi/r` (`rot`). Powers are `z^s := exp(s L)`.
* **`z^{−μ}`** (`zmu`) is diagonal, `exp(−((p − n)/2) L)` on `H^p`; **`z^ρ`** (`zrho`) is
  `exp(L · r h∪)` (matrix exponential), with `h∪` an arbitrary matrix `hcup` (`ρ = c₁ ∪ = r h ∪`).
* **The Givental operator** is the series `S(z) = ∑_{m ≥ 0} z^{−m} T_m`, entrywise as a `tsum`.
  The coefficient matrices `T_m` are data, subject to the **selection rule** `T_sel`: a nonzero
  entry from `H^p` to `H^{p'}` at order `z^{−m}` has `p' = p + 2m − 2rd` for an integer `d`
  (the degree of the curve class contributing). This is the grading of the small quantum product
  at `τ = 0` (dimension axiom: degree-`d` curves contribute in degree `−2rd`, `c₁ = r h`), the
  one geometric input of the first two identities; it is a hypothesis here.
* **Integration** `∫_Y` is a linear form `integ ⬝ᵥ ·` supported in degree `2n` (`integ_sel`).
* `Φ_z(α) = Phi L *ᵥ α`, `Z_z(α) = (2πz)^{n/2} ∫_Y Φ_z(α)` with
  `(2πz)^{n/2} = exp((n/2)(log 2π + L))`.

## References

* arXiv:2608.12191 (v3), Lemma `lem:z3-symmetry`
-/

@[expose] public section

namespace K3Atoms.RotationSymmetry

open Complex Matrix
open scoped Real

/-- **Graded data of the quantum connection at `τ = 0`**: a homogeneous basis with degrees, the
matrix of `h∪`, the coefficients `T_m` of the Givental operator `S(z) = ∑ z^{−m} T_m` subject to
the index-`r` selection rule, and integration as a top-degree linear form.

v3: lem:z3-symmetry, l. 2533; l. 2550–2555 -/
structure GradedData (B : Type*) [Fintype B] [DecidableEq B] where
  /-- complex dimension of `Y` -/
  n : ℕ
  /-- Fano index, `c₁(Y) = r h` -/
  r : ℕ
  r_ne_zero : r ≠ 0
  /-- cohomological degree of each basis element -/
  deg : B → ℕ
  /-- the matrix of `h ∪` -/
  hcup : Matrix B B ℂ
  /-- the coefficient of `z^{−m}` in the Givental operator `S(z)` -/
  T : ℕ → Matrix B B ℂ
  /-- selection rule: the `z^{−m}` term maps `H^p` to `H^{p + 2m − 2rd}`, `d` a curve degree -/
  T_sel : ∀ m b' b, T m b' b ≠ 0 → ∃ d : ℤ, (deg b' : ℤ) = deg b + 2 * m - 2 * r * d
  /-- `∫_Y x = integ ⬝ᵥ x` -/
  integ : B → ℂ
  /-- integration only sees `H^{2n}` -/
  integ_sel : ∀ b, integ b ≠ 0 → deg b = 2 * n

variable {B : Type*} [Fintype B] [DecidableEq B] (D : GradedData B)

namespace GradedData

/-- `log ζ = 2πi/r` (the branch of the lemma).

v3: l. 2535–2536 -/
noncomputable def rot : ℂ := 2 * π * I / D.r

/-- `ζ^{n/2} = exp(πin/r)` on the branch `log ζ = 2πi/r`.

v3: l. 2540 -/
noncomputable def zetaHalfN : ℂ := cexp (π * I * D.n / D.r)

/-- `ι`, multiplication by `e^{πip/r}` on `H^p`.

v3: l. 2536–2537 -/
noncomputable def iota : Matrix B B ℂ := diagonal fun b ↦ cexp (π * I * D.deg b / D.r)

/-- `ι⁻¹`, multiplication by `e^{−πip/r}` on `H^p`.

v3: l. 2536–2537 -/
noncomputable def iotaInv : Matrix B B ℂ := diagonal fun b ↦ cexp (-(π * I * D.deg b / D.r))

/-- `z^{−μ}`, `μ = (p − n)/2` on `H^p`, at `z = exp L`.

v3: l. 2550–2552 -/
noncomputable def zmu (L : ℂ) : Matrix B B ℂ :=
  diagonal fun b ↦ cexp (-(((D.deg b : ℂ) - D.n) / 2) * L)

/-- `z^ρ = exp(L ρ)`, `ρ = r h ∪`, at `z = exp L`.

v3: l. 2550–2552 -/
noncomputable def zrho (L : ℂ) : Matrix B B ℂ := NormedSpace.exp (L • ((D.r : ℂ) • D.hcup))

/-- The Givental operator `S(z) = ∑_m z^{−m} T_m` at `z = exp L` (entrywise `tsum`).

v3: l. 2550–2551 -/
noncomputable def S (L : ℂ) : Matrix B B ℂ :=
  Matrix.of fun b' b ↦ ∑' m : ℕ, cexp (-((m : ℂ) * L)) * D.T m b' b

/-- The fundamental solution `Φ_z = S(z) z^{−μ} z^ρ` at `z = exp L`.

v3: l. 2502–2504; l. 2550 -/
noncomputable def Phi (L : ℂ) : Matrix B B ℂ := D.S L * D.zmu L * D.zrho L

/-- The quantum central charge `Z_z(α) = (2πz)^{n/2} ∫_Y Φ_z(α)` at `z = exp L`, with
`(2πz)^{n/2} = exp((n/2)(log 2π + L))`.

v3: l. 2499–2504 -/
noncomputable def Z (L : ℂ) (α : B → ℂ) : ℂ :=
  cexp ((D.n : ℂ) / 2 * (Real.log (2 * π) + L)) * (D.integ ⬝ᵥ (D.Phi L *ᵥ α))

theorem r_cast_ne_zero : (D.r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr D.r_ne_zero

/-- `ι ι⁻¹ = 1`.

v3: beyond (cf. lem:z3-symmetry, l. 2533) -/
theorem iota_mul_iotaInv : D.iota * D.iotaInv = 1 := by
  rw [iota, iotaInv, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext b
  rw [← exp_add, add_neg_cancel, exp_zero]

/-- **`S(ζz) = ι⁻¹ S(z) ι`**, from the selection rule.

v3: l. 2553–2555 -/
theorem S_rotate (L : ℂ) : D.S (L + D.rot) = D.iotaInv * D.S L * D.iota := by
  ext b' b
  simp only [iotaInv, iota, diagonal_mul, mul_diagonal, S, of_apply]
  rw [show ∀ x y w : ℂ, x * y * w = (w * x) * y from fun x y w ↦ by ring, ← Complex.exp_add,
    ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  by_cases hT : D.T m b' b = 0
  · simp [hT]
  obtain ⟨d, hd⟩ := D.T_sel m b' b hT
  have hr := D.r_cast_ne_zero
  have hd' : (D.deg b' : ℂ) = D.deg b + 2 * m - 2 * D.r * d := by exact_mod_cast hd
  have key : -((m : ℂ) * (L + D.rot)) + d * (2 * π * I) =
      π * I * D.deg b / D.r + -(π * I * D.deg b' / D.r) + -(m * L) := by
    rw [rot, hd']
    field_simp
    ring
  have hexp : cexp (-((m : ℂ) * (L + D.rot))) =
      cexp (π * I * D.deg b / D.r + -(π * I * D.deg b' / D.r)) * cexp (-((m : ℂ) * L)) := by
    rw [← Complex.exp_add, ← key, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp, mul_assoc]

/-- **`(ζz)^{−μ} = ζ^{n/2} ι⁻¹ z^{−μ}`**.

v3: l. 2556 -/
theorem zmu_rotate (L : ℂ) : D.zmu (L + D.rot) = D.zetaHalfN • (D.iotaInv * D.zmu L) := by
  rw [zmu, zmu, iotaInv, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  funext b
  have hr := D.r_cast_ne_zero
  simp only [Pi.smul_apply, smul_eq_mul, zetaHalfN, rot, ← exp_add]
  congr 1
  field_simp
  ring

/-- **`(ζz)^ρ = z^ρ e^{2πih}`**.

v3: l. 2557 -/
theorem zrho_rotate (L : ℂ) :
    D.zrho (L + D.rot) = D.zrho L * NormedSpace.exp ((2 * π * I) • D.hcup) := by
  have hr := D.r_cast_ne_zero
  have e : (L + D.rot) • ((D.r : ℂ) • D.hcup) =
      L • ((D.r : ℂ) • D.hcup) + (2 * π * I) • D.hcup := by
    rw [add_smul, smul_smul D.rot, rot, div_mul_cancel₀ _ hr]
  rw [zrho, zrho, e, Matrix.exp_add_of_commute]
  exact ((Commute.refl D.hcup).smul_left _).smul_left _ |>.smul_right _

/-- **The first identity, as operators**: `Φ_{ζz} = ζ^{n/2} ι⁻¹ Φ_z e^{2πih}`.

v3: lem:z3-symmetry, l. 2533; l. 2540–2541; l. 2555–2558 -/
theorem Phi_rotate (L : ℂ) :
    D.Phi (L + D.rot) =
      D.zetaHalfN • (D.iotaInv * D.Phi L * NormedSpace.exp ((2 * π * I) • D.hcup)) := by
  rw [Phi, Phi, S_rotate, zmu_rotate, zrho_rotate]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D.iota D.iotaInv, iota_mul_iotaInv, Matrix.one_mul]

/-- **The first identity**: `Φ_{ζz}(α) = ζ^{n/2} ι⁻¹ Φ_z(e^{2πih} α)` for every
`α ∈ H^•(Y; ℂ)`.

v3-note: The grading of the small quantum product at `τ = 0` enters as the selection rule
`T_sel` of `GradedData` (a hypothesis); `S(z)` is the formal `tsum`, convergence is not used.

v3: lem:z3-symmetry, l. 2533; l. 2537–2541 -/
theorem Phi_rotate_apply (L : ℂ) (α : B → ℂ) :
    D.Phi (L + D.rot) *ᵥ α =
      D.zetaHalfN • (D.iotaInv *ᵥ (D.Phi L *ᵥ (NormedSpace.exp ((2 * π * I) • D.hcup) *ᵥ α))) := by
  rw [Phi_rotate, smul_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- `∫_Y ι⁻¹ x = ζ^{−n} ∫_Y x`.

v3: l. 2559–2560 -/
theorem integ_iotaInv (x : B → ℂ) :
    D.integ ⬝ᵥ (D.iotaInv *ᵥ x) = cexp (-(2 * π * I * D.n / D.r)) * (D.integ ⬝ᵥ x) := by
  simp only [iotaInv, mulVec_diagonal, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : D.integ b = 0
  · simp [hb]
  have hdeg := D.integ_sel b hb
  rw [hdeg]
  push_cast
  ring_nf

/-- **The second identity**: `Z_{ζz}(α) = Z_z(e^{2πih} α)`.

v3-note: The grading of the small quantum product at `τ = 0` enters as the selection rule
`T_sel` of `GradedData` (a hypothesis); `S(z)` is the formal `tsum`, convergence is not used.

v3: lem:z3-symmetry, l. 2533; l. 2543; l. 2558–2560 -/
theorem Z_rotate (L : ℂ) (α : B → ℂ) :
    D.Z (L + D.rot) α = D.Z L (NormedSpace.exp ((2 * π * I) • D.hcup) *ᵥ α) := by
  have hr := D.r_cast_ne_zero
  rw [Z, Z, Phi_rotate_apply, dotProduct_smul, integ_iotaInv, smul_eq_mul]
  have key : cexp ((D.n : ℂ) / 2 * (Real.log (2 * π) + (L + D.rot))) * D.zetaHalfN *
      cexp (-(2 * π * I * D.n / D.r)) = cexp ((D.n : ℂ) / 2 * (Real.log (2 * π) + L)) := by
    rw [zetaHalfN, rot, ← exp_add, ← exp_add]
    congr 1
    field_simp
    ring
  rw [← key]
  ring

/-- **`Z_{ζz}(E) = Z_z(E(1))`**: if the classes `v = Γ̂ Ch E` and `w = Γ̂ Ch E(1)` satisfy
`w = e^{2πih} v` (as `Ch O(1) = e^{2πih}` and `∪` is commutative), then `Z_{ζz}(v) = Z_z(w)`.

v3: lem:z3-symmetry, l. 2533; l. 2545; l. 2560–2561 -/
theorem Z_rotate_twist (L : ℂ) (v w : B → ℂ)
    (hw : w = NormedSpace.exp ((2 * π * I) • D.hcup) *ᵥ v) :
    D.Z (L + D.rot) v = D.Z L w := by
  rw [hw, Z_rotate]

/-- If `A x = 0` then `exp(A) x = x`.

v3: beyond (cf. lem:z3-symmetry, l. 2533) -/
theorem exp_mulVec_of_mulVec_eq_zero (A : Matrix B B ℂ) (x : B → ℂ) (h : A *ᵥ x = 0) :
    NormedSpace.exp A *ᵥ x = x := by
  let _ : NormedRing (Matrix B B ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix B B ℂ) := Matrix.linftyOpNormedAlgebra
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  let f : Matrix B B ℂ →+ (B → ℂ) :=
    { toFun := fun M ↦ M *ᵥ x
      map_zero' := Matrix.zero_mulVec x
      map_add' := fun M N ↦ Matrix.add_mulVec M N x }
  have hf : Continuous f := Continuous.matrix_mulVec continuous_id continuous_const
  have h1 := hs.map f hf
  have h2 : HasSum (fun k : ℕ ↦ f (((k.factorial : ℂ)⁻¹) • A ^ k)) x := by
    convert hasSum_single (f := fun k : ℕ ↦ f (((k.factorial : ℂ)⁻¹) • A ^ k)) 0 _ using 1
    · simp [f]
    · intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_mulVec, pow_succ,
        ← mulVec_mulVec, h, mulVec_zero, smul_zero]
  exact h1.unique h2

/-- **`Z_z` vanishes on `H^•_amb(Y)^⊥`.** Hypotheses, for the class `α`:
`hdeg`, `α ∈ H^n(Y)`; `hh`, `h ∪ α = 0`; `hperp`, `α` is orthogonal to the ambient part `amb`
for the Poincaré pairing `pair`; and, for the given `L`, the `J`-function input `hJ`:
`∫_Y S(z) x = ∫_Y J(−z) ∪ x` for every `x`, with `J(−z) ∈ amb`.

v3-note: `hdeg` and `hh` (`H^•_amb(Y)^⊥ = H^n_prim(Y)`, killed by `h ∪`, for a smooth cubic) and
`hJ` (`J(−z) = S(z)^* 1`, and `J = I ∈ H^•_amb(Y)` by Givental's mirror theorem since `r ≥ 2`)
are hypotheses; the reduction `z^{−μ} z^ρ α = α` and the vanishing are proved.

v3: lem:z3-symmetry, l. 2533; l. 2546; l. 2561–2567 -/
theorem Z_eq_zero_of_perp (L : ℂ) (amb : Submodule ℂ (B → ℂ))
    (pair : (B → ℂ) →ₗ[ℂ] (B → ℂ) →ₗ[ℂ] ℂ) (α : B → ℂ)
    (hdeg : ∀ b, α b ≠ 0 → D.deg b = D.n) (hh : D.hcup *ᵥ α = 0)
    (hperp : ∀ a ∈ amb, pair a α = 0)
    (hJ : ∃ j ∈ amb, ∀ x, D.integ ⬝ᵥ (D.S L *ᵥ x) = pair j x) :
    D.Z L α = 0 := by
  obtain ⟨j, hj, hJ⟩ := hJ
  have hrho : D.zrho L *ᵥ α = α := by
    apply exp_mulVec_of_mulVec_eq_zero
    rw [smul_mulVec, smul_mulVec, hh, smul_zero, smul_zero]
  have hmu : D.zmu L *ᵥ α = α := by
    funext b
    rw [zmu, mulVec_diagonal]
    by_cases hb : α b = 0
    · simp [hb]
    rw [hdeg b hb, sub_self, zero_div, neg_zero, zero_mul, exp_zero, one_mul]
  rw [Z, Phi, ← mulVec_mulVec, ← mulVec_mulVec, hrho, hmu, hJ, hperp j hj, mul_zero]

end GradedData

end K3Atoms.RotationSymmetry
