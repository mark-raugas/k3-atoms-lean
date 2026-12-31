module

public import Mathlib
public import K3Atoms.ConjJumps
public import K3Atoms.LegendreMonodromy
public import K3Atoms.SliceBetaPeriods

/-!
# One central charge: the `A₂` BPS structure realised by the periods of `y² = x³ + ax + b`

Supports, in arXiv:2608.12191 (v3), §`subsec:A2bps` (v3: l. 4225–4244): the `A₂` BPS structure
`(Γ, Z, Ω)` of [BrRH, §2] (lattice `Γ = ℤγ₁ ⊕ ℤγ₂`, skew pairing `⟨γ₁, γ₂⟩ = 1`, Ω of the two
chambers) with **the period central charge** eq. `eq:periods`, `Z(γ) = ∮_γ √Q₀ dx`, and App.
`app:det`, "The symplectic constant" (v3: l. 6844–6858): `dZ_i = ½(B_i da + A_i db)` and
eq. `eq:app-symp`, `dZ(γ₁) ∧ dZ(γ₂) = ¼(B₁A₂ − A₁B₂) da ∧ db = ±2πi da ∧ db`, "the sign being the
orientation of the symplectic basis `⟨γ₁, γ₂⟩ = 1`". On the positive symmetric slice it gives the
explicit instance of §`subsec:det-wallmap` and Conjecture `conj:jumps`
(v3: l. 5562–5567; l. 6331–6335): `Z(γ₊) = β e^{3iπ/4} a^{5/4}`, `Z(γ₋) = −β e^{iπ/4} a^{5/4}`,
`⟨γ₋, −γ₊⟩ = ⟨γ₁, γ₂⟩ = 1`.

The point is that the categorical side (a lattice with an integral skew form and an additive
central charge) and the analytic side (periods of the spectral curve) carry **one** central
charge at leading order: the central charge is the classical period `Z₀` on the cycles, and the
lattice pairing is, up to the explicit constant `8πi`, Legendre's bilinear form of the period
vectors `(A, B)`; equivalently `dZ(γ) ∧ dZ(δ) = 2πi ⟨γ, δ⟩ da ∧ db` for all `γ, δ ∈ Γ`.

## Main definitions

* `γ₁`, `γ₂`, `latNorm`: the generators of `Γ = ℤ²` (`DetJumps.Γ`, pairing `Pentagon.pair`) and the
  sup norm on `Γ ⊗ ℝ`;
* `BPSStructure`: a BPS structure on `(Γ, ⟨−,−⟩)` in the sense of [BrRH, §2]; `twoState`,
  `threeState`: the `A₂` structures of the two chambers (`DetJumps.omegaTwo`, `omegaThree`) for any
  central charge nonvanishing on the active classes;
* `linC`, `centralCharge`, `periodVec`: the additive extensions `γ ↦ Z(γ)`, `γ ↦ (A(γ), B(γ))` of
  the classical periods and period vectors of two cycles (with branches) assigned to `γ₁`, `γ₂`;
* `centralChargeFam`: `(a′, b′) ↦ Z(γ)(a′, b′)`, the linear extension of `PeriodLink.Z0`;
* `gammaPlus`, `branchPlus`: the cycle `γ₊` on `b = 0`, `a > 0` (around `[0, i√a]`), the partner of
  `SliceBetaPeriods.gammaMinus`, on the same sheet; `sliceBPS`: the slice BPS structure.

## Main results

* (a) `centralChargeFam_base`, `centralChargeFam_add`, `hasFDerivAt_centralChargeFam`: for every
  `γ ∈ Γ`, `Z(γ)` is the classical period at the base point, additive in `γ`, with total
  differential `dZ(γ) = ½(B(γ) da + A(γ) db)` (the linear extension of `PeriodLink.hasFDerivAt_Z0`).
* (b) `legendreForm_periodVec`: `legendreForm (P γ) (P δ) = ⟨γ, δ⟩ · legendreForm (P γ₁) (P γ₂)`;
  `wedge_centralChargeFam`: `dZ(γ) ∧ dZ(δ) = ¼ legendreForm (P γ) (P δ) da ∧ db`;
  `pair_eq_of_legendre`, `wedge_eq_pair`: if `legendreForm (P γ₁) (P γ₂) = 8πi` then
  `⟨γ, δ⟩ = legendreForm (P γ) (P δ)/8πi` and `dZ(γ) ∧ dZ(δ) = 2πi ⟨γ, δ⟩ da ∧ db`.
  **`central_charge_cubic`**: for every `(a, b) ∈ ℂ²` with `Δ = 4a³ + 27b² ≠ 0` there are two
  explicit cycles of `y² = x³ + ax + b` (circles around two pairs of roots, with branches) whose
  assignment to `γ₁`, `γ₂` satisfies these with the constant `8πi` (the `+` sign of
  eq. `eq:app-symp`).
* (c) `gammaPlus_Z0`: `Z₀(γ₊) = β e^{3iπ/4} a^{5/4}`, `β = B(3/4, 3/2)`;
  `slice_legendre`: `legendreForm (P γ₊) (P γ₋) = 8πi`;
  **`slice_central_charge`**: with `γ₁ ↦ γ₊`, `γ₂ ↦ γ₋` the central charge of the slice BPS
  structure is `Z(γ₁) = β e^{3iπ/4} a^{5/4}`, `Z(γ₂) = −β e^{iπ/4} a^{5/4}` (perpendicular,
  `Z(γ₁) = −i Z(γ₂)`), `⟨γ₋, −γ₊⟩ = 1`, and `⟨γ, δ⟩ = legendreForm (P γ) (P δ)/8πi` on all of `Γ`;
  `sliceBPS`: `(Γ, Z, Ω)` is a BPS structure (support property proved) in either chamber.

## Implementation notes

**Sign convention.** eq. `eq:app-symp` fixes the sign only up to `±`, by the orientation of the
basis. For positively oriented circles `γ_A` around `[e₁, e₂]` and `γ_B` around `[e₂, e₃]` the
Lean results give `B_A A_B − A_A B_B = −8πi` (`LegendreComplex.legendre_periods_complex`). We
assign `γ₁ ↦ γ_B`, `γ₂ ↦ γ_A`, so `legendreForm (P γ₁) (P γ₂) = +8πi` and
`dZ(γ₁) ∧ dZ(γ₂) = +2πi da ∧ db`. On the slice the sign is forced by the paper: the printed
phases of `Z(γ₊)`, `Z(γ₋)` fix both cycles with their signs (`Z₀(−γ) = −Z₀(γ)`); the cycles with
these phases are the rotations by `z = iw` of `γ_B`, `γ_A` on one sheet (`gammaPlus_Z0`,
`SliceBetaPeriods.gammaMinus_Z0`), whose Legendre form is `+8πi` (`slice_legendre`); and the
paper's identification `γ₊ ↦ γ₁`, `γ₋ ↦ γ₂` (v3: l. 6331–6335; used in
`DetJumps.slice_conjAt_iff` as `⟨γ₋, −γ₊⟩ = 1`) pairs them to `⟨γ₊, γ₋⟩ = 1`.
Reversing the orientation of one cycle flips the sign (`LegendreMonodromy.legendreForm_neg_left`).

**Additivity is by construction.** `Z` on `Γ` is defined as the linear extension of the periods
on `γ₁`, `γ₂`; the content of (a) is that this extension agrees with the classical period
`Z₀` and its differential on every class, (b) that the extension of the Legendre form is the
lattice pairing times one constant.

**Not formalised.** That the two circles form a basis of `H₁(E_{a,b})`, so that every class of
`Γ` is represented by a cycle and `Z(γ) = ∮_γ √Q₀ dx` for an actual cycle in the class `γ`
(periods over arbitrary loops need the fundamental group of the punctured plane); the
non-vanishing of `Z` on the active classes away from the slice (assumed, as an explicit
hypothesis, in `twoState`, `threeState`); the identification of the chamber of a given `(a, b)`.

## References

* [BrRH] T. Bridgeland, *Riemann–Hilbert problems from Donaldson–Thomas theory*, §2.
* arXiv:2608.12191 (v3), §`subsec:A2bps`, eq. `eq:periods`, App. `app:det`, eq. `eq:app-symp`,
  §`subsec:det-wallmap`, Conjecture `conj:jumps`
-/

@[expose] public section

namespace K3Atoms.CentralCharge

open Complex Polynomial Set
open K3Atoms.Periods K3Atoms.QuantumPeriods K3Atoms.PeriodLink K3Atoms.RealPeriods
  K3Atoms.LegendreComplex
  K3Atoms.LegendreMonodromy K3Atoms.SliceBetaPeriods K3Atoms.LemniscaticPeriods
open K3Atoms.Pentagon (pair)
open K3Atoms.DetJumps (Γ omegaTwo omegaThree omegaTwo_neg omegaThree_neg)
open scoped Real

/-! ### The lattice, the pairing and BPS structures -/

/-- `γ₁ = (1, 0)`, the class of `S₁`.

v3: l. 4225–4232 -/
def γ₁ : Γ := (1, 0)

/-- `γ₂ = (0, 1)`, the class of `S₂`.

v3: l. 4225–4232 -/
def γ₂ : Γ := (0, 1)

/-- `⟨γ₁, γ₂⟩ = 1`.

v3: l. 4231–4232 -/
theorem pair_γ₁_γ₂ : pair γ₁ γ₂ = 1 := by decide

theorem pair_mk (γ δ : Γ) : pair γ δ = γ.1 * δ.2 - γ.2 * δ.1 := rfl

/-- The sup norm of `γ` in `Γ ⊗ ℝ = ℝ²`. -/
noncomputable def latNorm (γ : Γ) : ℝ := ‖((γ.1 : ℝ), (γ.2 : ℝ))‖

theorem latNorm_nonneg (γ : Γ) : 0 ≤ latNorm γ := norm_nonneg _

/-- **A BPS structure** on the `A₂` lattice `(Γ, ⟨−,−⟩)` ([BrRH, §2]): a central charge
`Z : Γ →+ ℂ`, BPS invariants `Ω : Γ → ℚ` with `Ω(−γ) = Ω(γ)`, and the support property
`|Z(γ)| > C ‖γ‖` whenever `Ω(γ) ≠ 0`, for some `C > 0` (all norms on `Γ ⊗ ℝ` are equivalent; we
use the sup norm, `latNorm`). The lattice and its skew form `Pentagon.pair` are fixed.

v3: l. 4234–4248 -/
structure BPSStructure where
  /-- The central charge, a group homomorphism `Γ → ℂ`. -/
  Z : Γ →+ ℂ
  /-- The BPS invariants. -/
  Ω : Γ → ℚ
  Ω_neg : ∀ γ, Ω (-γ) = Ω γ
  support : ∃ C : ℝ, 0 < C ∧ ∀ γ, Ω γ ≠ 0 → C * latNorm γ < ‖Z γ‖

/-- On a finite set where `Z` does not vanish, `C ‖γ‖ < |Z(γ)|` for some `C > 0`. -/
theorem exists_support_const (Z : Γ →+ ℂ) (S : Finset Γ) (hZ : ∀ γ ∈ S, Z γ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ S, C * latNorm γ < ‖Z γ‖ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert x S _ ih =>
    obtain ⟨C, hC, h⟩ := ih fun γ hγ ↦ hZ γ (Finset.mem_insert_of_mem hγ)
    have hzx : 0 < ‖Z x‖ := norm_pos_iff.mpr (hZ x (Finset.mem_insert_self _ _))
    have hn := latNorm_nonneg x
    refine ⟨min C (‖Z x‖ / (latNorm x + 1)), lt_min hC (by positivity), fun γ hγ ↦ ?_⟩
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    · calc min C (‖Z γ‖ / (latNorm γ + 1)) * latNorm γ
          ≤ ‖Z γ‖ / (latNorm γ + 1) * latNorm γ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hn
        _ < ‖Z γ‖ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (latNorm_nonneg γ))
        (h γ hγ)

/-- The support property for invariants supported on a finite set where `Z ≠ 0`. -/
theorem support_of_finite (Z : Γ →+ ℂ) (Ω : Γ → ℚ) (S : Finset Γ)
    (hΩ : ∀ γ, Ω γ ≠ 0 → γ ∈ S) (hZ : ∀ γ ∈ S, Z γ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ, Ω γ ≠ 0 → C * latNorm γ < ‖Z γ‖ := by
  obtain ⟨C, hC, h⟩ := exists_support_const Z S hZ
  exact ⟨C, hC, fun γ hγ ↦ h γ (hΩ γ hγ)⟩

/-- **The `A₂` BPS structure of the two-state chamber** (`Ω(±γ₁) = Ω(±γ₂) = 1`), for a central
charge with `Z(γ₁), Z(γ₂) ≠ 0`.

v3: l. 4234–4248; l. 4274–4276 -/
noncomputable def twoState (Z : Γ →+ ℂ) (h₁ : Z γ₁ ≠ 0) (h₂ : Z γ₂ ≠ 0) : BPSStructure where
  Z := Z
  Ω γ := omegaTwo γ
  Ω_neg γ := by simp only [omegaTwo_neg]
  support := by
    refine support_of_finite Z _ {(1, 0), (-1, 0), (0, 1), (0, -1)} (fun γ hγ ↦ ?_) ?_
    · simp only [omegaTwo, ne_eq, Int.cast_eq_zero, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at hγ
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hγ
    · have h₁' : Z (-1, 0) ≠ 0 := by
        rw [show ((-1, 0) : Γ) = -γ₁ from rfl, map_neg]; exact neg_ne_zero.mpr h₁
      have h₂' : Z (0, -1) ≠ 0 := by
        rw [show ((0, -1) : Γ) = -γ₂ from rfl, map_neg]; exact neg_ne_zero.mpr h₂
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro γ (rfl | rfl | rfl | rfl)
      exacts [h₁, h₁', h₂, h₂']

/-- **The `A₂` BPS structure of the three-state chamber** (additionally
`Ω(±(γ₁ + γ₂)) = 1`), for a central charge with `Z(γ₁), Z(γ₂), Z(γ₁ + γ₂) ≠ 0`.

v3: l. 4234–4248; l. 4276–4278 -/
noncomputable def threeState (Z : Γ →+ ℂ) (h₁ : Z γ₁ ≠ 0) (h₂ : Z γ₂ ≠ 0)
    (h₁₂ : Z (γ₁ + γ₂) ≠ 0) : BPSStructure where
  Z := Z
  Ω γ := omegaThree γ
  Ω_neg γ := by simp only [omegaThree_neg]
  support := by
    refine support_of_finite Z _ {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}
      (fun γ hγ ↦ ?_) ?_
    · simp only [omegaThree, ne_eq, Int.cast_eq_zero, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at hγ
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hγ
    · have h₁' : Z (-1, 0) ≠ 0 := by
        rw [show ((-1, 0) : Γ) = -γ₁ from rfl, map_neg]; exact neg_ne_zero.mpr h₁
      have h₂' : Z (0, -1) ≠ 0 := by
        rw [show ((0, -1) : Γ) = -γ₂ from rfl, map_neg]; exact neg_ne_zero.mpr h₂
      have h₁₂' : Z (-1, -1) ≠ 0 := by
        rw [show ((-1, -1) : Γ) = -(γ₁ + γ₂) from rfl, map_neg]; exact neg_ne_zero.mpr h₁₂
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro γ (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [h₁, h₁', h₂, h₂', h₁₂, h₁₂']

/-! ### (a) The period central charge on the lattice -/

/-- The additive extension `γ = (m, n) ↦ m x₁ + n x₂` of values `x₁, x₂` on `γ₁, γ₂`. -/
def linC (x₁ x₂ : ℂ) : Γ →+ ℂ where
  toFun γ := (γ.1 : ℂ) * x₁ + (γ.2 : ℂ) * x₂
  map_zero' := by simp
  map_add' γ δ := by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

theorem linC_apply (x₁ x₂ : ℂ) (γ : Γ) : linC x₁ x₂ γ = (γ.1 : ℂ) * x₁ + (γ.2 : ℂ) * x₂ := rfl

theorem linC_γ₁ (x₁ x₂ : ℂ) : linC x₁ x₂ γ₁ = x₁ := by simp [linC_apply, γ₁]

theorem linC_γ₂ (x₁ x₂ : ℂ) : linC x₁ x₂ γ₂ = x₂ := by simp [linC_apply, γ₂]

section Periods

variable {Q : ℂ[X]} {U₁ U₂ : Set ℂ} (Y₁ : Branch Q U₁) (c₁ : ClosedPath U₁) (Y₂ : Branch Q U₂)
  (c₂ : ClosedPath U₂)

/-- **The period central charge** (eq. `eq:periods`): `Z(γ) = m Z₀(γ₁) + n Z₀(γ₂)` for
`γ = (m, n)`, where the cycle `c_i` with branch `Y_i` of `√Q` is assigned to `γ_i` and
`Z₀(c) = ∮_c y dz`.

v3: eq:periods, l. 4258 -/
noncomputable def centralCharge : Γ →+ ℂ := linC (pathIntegral c₁ Y₁.y) (pathIntegral c₂ Y₂.y)

/-- **The period vector** `P(γ) = (A(γ), B(γ))`, `A = ∮ dx/y`, `B = ∮ x dx/y`, extended
additively from the two cycles.

v3: l. 6844–6848 -/
noncomputable def periodVec : Γ →+ ℂ × ℂ :=
  (linC (perA Y₁ c₁) (perA Y₂ c₂)).prod (linC (perB Y₁ c₁) (perB Y₂ c₂))

/-- **The central charge as a function on the unfolding space**:
`Z(γ)(a′, b′) = m Z₀(c₁)(a′, b′) + n Z₀(c₂)(a′, b′)` (`PeriodLink.Z0`, the period of the deformed
branch of `√(x³ + a′x + b′)` along the fixed cycles, `(a, b)` the base point).

v3: eq:periods, l. 4258; l. 6844–6848 -/
noncomputable def centralChargeFam (a b : ℂ) (γ : Γ) (p : ℂ × ℂ) : ℂ :=
  (γ.1 : ℂ) * Z0 Y₁ c₁ a b p.1 p.2 + (γ.2 : ℂ) * Z0 Y₂ c₂ a b p.1 p.2

theorem centralCharge_γ₁ : centralCharge Y₁ c₁ Y₂ c₂ γ₁ = pathIntegral c₁ Y₁.y := linC_γ₁ _ _

theorem centralCharge_γ₂ : centralCharge Y₁ c₁ Y₂ c₂ γ₂ = pathIntegral c₂ Y₂.y := linC_γ₂ _ _

theorem periodVec_apply (γ : Γ) : periodVec Y₁ c₁ Y₂ c₂ γ =
    ((γ.1 : ℂ) * perA Y₁ c₁ + (γ.2 : ℂ) * perA Y₂ c₂,
      (γ.1 : ℂ) * perB Y₁ c₁ + (γ.2 : ℂ) * perB Y₂ c₂) := rfl

theorem periodVec_γ₁ : periodVec Y₁ c₁ Y₂ c₂ γ₁ = (perA Y₁ c₁, perB Y₁ c₁) := by
  simp [periodVec_apply, γ₁]

theorem periodVec_γ₂ : periodVec Y₁ c₁ Y₂ c₂ γ₂ = (perA Y₂ c₂, perB Y₂ c₂) := by
  simp [periodVec_apply, γ₂]

/-- **(a) At the base point the family is the central charge**: `Z(γ)(a, b) = Z(γ)`, the
classical period, for every `γ ∈ Γ`.

v3: eq:periods, l. 4258 -/
theorem centralChargeFam_base (a b : ℂ) (γ : Γ) :
    centralChargeFam Y₁ c₁ Y₂ c₂ a b γ (a, b) = centralCharge Y₁ c₁ Y₂ c₂ γ := by
  simp only [centralChargeFam, Z0_base, centralCharge, linC_apply]

/-- **(a) Additivity on the lattice**, at every point `(a′, b′)`: `Z(γ + δ) = Z(γ) + Z(δ)`.

v3: l. 4234–4239 -/
theorem centralChargeFam_add (a b : ℂ) (γ δ : Γ) (p : ℂ × ℂ) :
    centralChargeFam Y₁ c₁ Y₂ c₂ a b (γ + δ) p
      = centralChargeFam Y₁ c₁ Y₂ c₂ a b γ p + centralChargeFam Y₁ c₁ Y₂ c₂ a b δ p := by
  simp only [centralChargeFam, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

/-- **(a) `dZ(γ) = ½(B(γ) da + A(γ) db)` for every class** (before eq. `eq:app-symp`): the
family `Z(γ)(a′, b′)` is complex-differentiable at the base point with total differential
`½ B(γ) da + ½ A(γ) db`, `(A(γ), B(γ)) = periodVec γ`.

v3-note: At the base point (as `PeriodLink.hasFDerivAt_Z0`); `a, b` label the base point.

v3: l. 6846–6848 -/
theorem hasFDerivAt_centralChargeFam (a b : ℂ) (γ : Γ) :
    HasFDerivAt (centralChargeFam Y₁ c₁ Y₂ c₂ a b γ)
      (((periodVec Y₁ c₁ Y₂ c₂ γ).2 / 2) • ContinuousLinearMap.fst ℂ ℂ ℂ
        + ((periodVec Y₁ c₁ Y₂ c₂ γ).1 / 2) • ContinuousLinearMap.snd ℂ ℂ ℂ) (a, b) := by
  have h := ((hasFDerivAt_Z0 Y₁ c₁ a b).const_mul (γ.1 : ℂ)).add
    ((hasFDerivAt_Z0 Y₂ c₂ a b).const_mul (γ.2 : ℂ))
  convert h using 1
  · funext v; rfl
  · ext <;> simp [periodVec_apply] <;> ring

/-- `fderiv` form of `hasFDerivAt_centralChargeFam`, evaluated on a tangent vector. -/
theorem fderiv_centralChargeFam_apply (a b : ℂ) (γ : Γ) (v : ℂ × ℂ) :
    fderiv ℂ (centralChargeFam Y₁ c₁ Y₂ c₂ a b γ) (a, b) v
      = (periodVec Y₁ c₁ Y₂ c₂ γ).2 / 2 * v.1 + (periodVec Y₁ c₁ Y₂ c₂ γ).1 / 2 * v.2 := by
  rw [(hasFDerivAt_centralChargeFam Y₁ c₁ Y₂ c₂ a b γ).fderiv]
  simp

/-! ### (b) The lattice pairing is the Legendre form of the period vectors -/

/-- **The Legendre form of the extended period vectors is the lattice pairing times one
constant**: `legendreForm (P γ) (P δ) = ⟨γ, δ⟩ · legendreForm (P γ₁) (P γ₂)`.

v3: eq:app-symp, l. 6849 -/
theorem legendreForm_periodVec (γ δ : Γ) :
    legendreForm (periodVec Y₁ c₁ Y₂ c₂ γ) (periodVec Y₁ c₁ Y₂ c₂ δ)
      = (pair γ δ : ℂ) * legendreForm (periodVec Y₁ c₁ Y₂ c₂ γ₁) (periodVec Y₁ c₁ Y₂ c₂ γ₂) := by
  rw [periodVec_γ₁, periodVec_γ₂, periodVec_apply, periodVec_apply, pair_mk]
  simp only [legendreForm]
  push_cast
  ring

/-- **eq. `eq:app-symp` on the whole lattice**: for all `γ, δ ∈ Γ` and tangent vectors `v, w`,
`dZ(γ)(v) dZ(δ)(w) − dZ(γ)(w) dZ(δ)(v) = ¼ legendreForm (P γ) (P δ) (v₁w₂ − v₂w₁)
= ¼ ⟨γ, δ⟩ legendreForm (P γ₁) (P γ₂) (v₁w₂ − v₂w₁)`.

v3-note: Total differentials at the base point; for the explicit cycles assigned to `γ₁`, `γ₂`.

v3: eq:app-symp, l. 6849; l. 6846–6848 -/
theorem wedge_centralChargeFam (a b : ℂ) (γ δ : Γ) (v w : ℂ × ℂ) :
    let dZ := fun ε : Γ ↦ fderiv ℂ (centralChargeFam Y₁ c₁ Y₂ c₂ a b ε) (a, b)
    (dZ γ v * dZ δ w - dZ γ w * dZ δ v
        = legendreForm (periodVec Y₁ c₁ Y₂ c₂ γ) (periodVec Y₁ c₁ Y₂ c₂ δ) / 4
          * (v.1 * w.2 - v.2 * w.1)) ∧
    dZ γ v * dZ δ w - dZ γ w * dZ δ v
        = (pair γ δ : ℂ) * legendreForm (periodVec Y₁ c₁ Y₂ c₂ γ₁) (periodVec Y₁ c₁ Y₂ c₂ γ₂)
          / 4 * (v.1 * w.2 - v.2 * w.1) := by
  intro dZ
  have e : dZ γ v * dZ δ w - dZ γ w * dZ δ v
      = legendreForm (periodVec Y₁ c₁ Y₂ c₂ γ) (periodVec Y₁ c₁ Y₂ c₂ δ) / 4
          * (v.1 * w.2 - v.2 * w.1) := by
    simp only [dZ, fderiv_centralChargeFam_apply, legendreForm]
    ring
  exact ⟨e, by rw [e, legendreForm_periodVec]⟩

/-- **The pairing from the periods**: if `legendreForm (P γ₁) (P γ₂) = 8πi` (the normalisation of
`⟨γ₁, γ₂⟩ = 1` with the `+` sign of eq. `eq:app-symp`), then
`⟨γ, δ⟩ = legendreForm (P γ) (P δ)/8πi` for all `γ, δ ∈ Γ`.

v3: eq:app-symp, l. 6849; l. 6853–6858 -/
theorem pair_eq_of_legendre
    (hL : legendreForm (periodVec Y₁ c₁ Y₂ c₂ γ₁) (periodVec Y₁ c₁ Y₂ c₂ γ₂) = 8 * π * I)
    (γ δ : Γ) :
    (pair γ δ : ℂ)
      = legendreForm (periodVec Y₁ c₁ Y₂ c₂ γ) (periodVec Y₁ c₁ Y₂ c₂ δ) / (8 * π * I) := by
  have h8 : (8 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [legendreForm_periodVec, hL]
  field_simp

/-- **`dZ(γ) ∧ dZ(δ) = 2πi ⟨γ, δ⟩ da ∧ db`** under the normalisation of `pair_eq_of_legendre`:
the period map carries the constant form `2πi da ∧ db` of the unfolding space to the lattice
pairing.

v3-note: Total differentials at the base point; for the explicit cycles assigned to `γ₁`, `γ₂`.

v3: eq:app-symp, l. 6849; l. 6853–6858 -/
theorem wedge_eq_pair
    (hL : legendreForm (periodVec Y₁ c₁ Y₂ c₂ γ₁) (periodVec Y₁ c₁ Y₂ c₂ γ₂) = 8 * π * I)
    (a b : ℂ) (γ δ : Γ) (v w : ℂ × ℂ) :
    fderiv ℂ (centralChargeFam Y₁ c₁ Y₂ c₂ a b γ) (a, b) v
        * fderiv ℂ (centralChargeFam Y₁ c₁ Y₂ c₂ a b δ) (a, b) w
      - fderiv ℂ (centralChargeFam Y₁ c₁ Y₂ c₂ a b γ) (a, b) w
        * fderiv ℂ (centralChargeFam Y₁ c₁ Y₂ c₂ a b δ) (a, b) v
      = 2 * π * I * (pair γ δ : ℂ) * (v.1 * w.2 - v.2 * w.1) := by
  rw [(wedge_centralChargeFam Y₁ c₁ Y₂ c₂ a b γ δ v w).2, hL]
  ring

end Periods

/-! ### (b) Every point of the unfolding space with `Δ ≠ 0` -/

/-- **One central charge, at every `(a, b)` with `Δ ≠ 0`.** For `x³ + ax + b` with
`Δ = 4a³ + 27b² ≠ 0` there are explicit cycles with branches of `√(x³ + ax + b)` — the circles
`γ_B` around `[e₂, e₃]` and `γ_A` around `[e₁, e₂]` of `LegendreComplex.pairB`, `pairA`, for a
labelling of the roots with `λ ∈ domain` — such that, assigning `γ₁ ↦ γ_B` and `γ₂ ↦ γ_A`:
`legendreForm (P γ₁) (P γ₂) = 8πi`, `⟨γ, δ⟩ = legendreForm (P γ) (P δ)/8πi` and
`dZ(γ) ∧ dZ(δ) = 2πi ⟨γ, δ⟩ da ∧ db` for all `γ, δ ∈ Γ`.

v3-note: Explicit cycles (circles around two pairs of roots); that they form a basis of
`H₁(E_{a,b})` is not formalised. The order `γ₁ ↦ γ_B` gives the `+` sign of eq. `eq:app-symp`;
`γ₁ ↦ γ_A` gives `−`. Total differentials at the base point.

v3: eq:app-symp, l. 6849; l. 6853–6858; eq:periods, l. 4258 -/
theorem central_charge_cubic (a b : ℂ) (hΔ : disc a b ≠ 0) :
    ∃ (U₁ U₂ : Set ℂ) (Y₁ : Branch (cubic a b) U₁) (c₁ : ClosedPath U₁)
      (Y₂ : Branch (cubic a b) U₂) (c₂ : ClosedPath U₂),
      legendreForm (periodVec Y₁ c₁ Y₂ c₂ γ₁) (periodVec Y₁ c₁ Y₂ c₂ γ₂) = 8 * π * I ∧
      (∀ γ δ : Γ, (pair γ δ : ℂ)
        = legendreForm (periodVec Y₁ c₁ Y₂ c₂ γ) (periodVec Y₁ c₁ Y₂ c₂ δ) / (8 * π * I)) ∧
      ∀ (γ δ : Γ) (v w : ℂ × ℂ),
        fderiv ℂ (centralChargeFam Y₁ c₁ Y₂ c₂ a b γ) (a, b) v
            * fderiv ℂ (centralChargeFam Y₁ c₁ Y₂ c₂ a b δ) (a, b) w
          - fderiv ℂ (centralChargeFam Y₁ c₁ Y₂ c₂ a b γ) (a, b) w
            * fderiv ℂ (centralChargeFam Y₁ c₁ Y₂ c₂ a b δ) (a, b) v
          = 2 * π * I * (pair γ δ : ℂ) * (v.1 * w.2 - v.2 * w.1) := by
  obtain ⟨x, y, t, hQ, hD⟩ := cubic_roots a b
  have hprod : (x - y) * (x - t) * (y - t) ≠ 0 := fun h0 ↦ hΔ (by rw [hD, h0]; ring)
  have hxy : x ≠ y := fun h0 ↦ hprod (by rw [h0]; ring)
  have hxt : x ≠ t := fun h0 ↦ hprod (by rw [h0]; ring)
  have hyt : y ≠ t := fun h0 ↦ hprod (by rw [h0]; ring)
  obtain ⟨e₁, e₂, e₃, he, hl⟩ := exists_labelling hxy hxt hyt
  have hQ' : ∀ z : ℂ, (cubic a b).eval z = (z - e₁) * (z - e₂) * (z - e₃) := fun z ↦ by
    rw [hQ, he]
  have hσ := psqrt_sq (e₂ - e₁)
  set DA := pairA hσ hl hQ'
  set DB := pairB hσ hl hQ'
  have hL : legendreForm (periodVec DB.branch DB.circle DA.branch DA.circle γ₁)
      (periodVec DB.branch DB.circle DA.branch DA.circle γ₂) = 8 * π * I := by
    rw [periodVec_γ₁, periodVec_γ₂]
    simp only [legendreForm]
    linear_combination -(legendre_periods_complex hσ hl hQ')
  exact ⟨_, _, DB.branch, DB.circle, DA.branch, DA.circle, hL, pair_eq_of_legendre _ _ _ _ hL,
    fun γ δ v w ↦ wedge_eq_pair _ _ _ _ hL a b γ δ v w⟩

/-! ### (c) The positive slice: `γ₊`, `γ₋` -/

section Slice

variable {a : ℝ}

/-- The explicit cycle `γ_B` around `[0, √a]` for `Q₀ = w³ − a w` (`RealPeriods.cycleB`). -/
noncomputable def cycPlus (ha : 0 < a) : CycleData (lemQ √a) :=
  cycleB (neg_sqrt_neg ha) (Real.sqrt_pos.mpr ha) (lemQ_eval √a)

/-- The open set `i · annulus` carrying `γ₊`. -/
noncomputable abbrev UPlus (ha : 0 < a) : Set ℂ := rotSet I (cycPlus ha).annulus

/-- **The branch on `γ₊`**: `y(z) = e^{3iπ/4} y₀(z/i)` on `UPlus`, the same rotation and the same
sheet (`κ = e^{3iπ/4}`) as `SliceBetaPeriods.branchMinus`.

v3: l. 5562–5567; l. 6774–6782 -/
noncomputable def branchPlus (ha : 0 < a) : Branch (cubic (a : ℂ) 0) (UPlus ha) :=
  rotBranch (cycPlus ha).branch I κm I_ne_zero κm_ne_zero (cubic_rot ha)

/-- **The cycle `γ₊`** on `b = 0`, `a > 0`: the circle of `γ_B` rotated by `z = iw`, a closed path
around the turning-point pair `{0, i√a}` ("the conjugate vanishing cycle on the turning-point pair
`{0, +i√a}`").

v3: l. 5562–5567; l. 6774–6782 -/
noncomputable def gammaPlus (ha : 0 < a) : ClosedPath (UPlus ha) :=
  rotPath (cycPlus ha).circle I I_ne_zero

/-- `Z₀(γ_B) = ∮_{γ_B} y₀ dw = −2i a √(√a) ∫₀¹ √(t(1 − t²)) dt` for `Q₀ = w³ − a w`. -/
theorem cycPlus_Z0 (ha : 0 < a) :
    pathIntegral (cycPlus ha).circle (fun w ↦ (cycPlus ha).branch.y w)
      = -(2 * I * (a : ℂ) * ((√(√a) : ℝ) : ℂ)
          * ((∫ t in (0 : ℝ)..1, √(t * (1 - t ^ 2)) : ℝ) : ℂ)) := by
  have hs := Real.sqrt_pos.mpr ha
  have hyQ : EqOn (fun w ↦ (cycPlus ha).branch.y w)
      (fun w ↦ (lemQ √a).eval w / (cycPlus ha).branch.y w) (cycPlus ha).annulus := by
    intro w hw
    have h0 := (cycPlus ha).branch.ne_zero w hw
    simp only
    rw [← (cycPlus ha).branch.sq w hw]; field_simp
  rw [SliceBetaPeriods.pathIntegral_congr _ hyQ]
  have hm : ∀ x : ℝ, (lemQ √a).eval (x : ℂ) = ((Qr (-√a) 0 √a x : ℝ) : ℂ) := by
    intro x; rw [lemQ_eval]; unfold Qr; push_cast; ring
  obtain ⟨-, hc⟩ := cycleB_collapse (neg_sqrt_neg ha) hs (lemQ_eval √a)
    (fun z ↦ (lemQ √a).eval z) (Polynomial.differentiable _) _ hm
  rw [cycPlus, hc]
  have hdiv : ∀ x : ℝ, Qr (-√a) 0 √a x / √(-Qr (-√a) 0 √a x) = -√(-Qr (-√a) 0 √a x) := by
    intro x
    have h := Real.div_sqrt (x := -Qr (-√a) 0 √a x)
    rw [neg_div] at h
    linarith
  have hr : ∫ x in (0 : ℝ)..√a, Qr (-√a) 0 √a x / √(-Qr (-√a) 0 √a x)
      = -(a * √(√a) * ∫ t in (0 : ℝ)..1, √(t * (1 - t ^ 2))) := by
    simp_rw [hdiv]
    rw [intervalIntegral.integral_neg, integral_zero_s hs,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    refine LegendrePeriods.integral_congr_Ioo zero_le_one (fun t ht ↦ ?_)
    have hX : 0 ≤ t * (1 - t ^ 2) := (mul_pos ht.1 (by nlinarith [ht.1, ht.2])).le
    rw [(Qr_scale hs t).1, sqrt_scale hs hX]
    have : √a * √a = a := Real.mul_self_sqrt ha.le
    linear_combination (√(√a) * √(t * (1 - t ^ 2))) * this
  rw [hr]; push_cast; ring

/-- `e^{3iπ/4} = i e^{iπ/4}`. -/
theorem exp_three_pi_div_four : cexp (3 * π / 4 * I) = I * ζ := by
  rw [ζ, show (3 * π / 4 * I : ℂ) = π / 2 * I + π / 4 * I by ring, Complex.exp_add,
    Complex.exp_pi_div_two_mul_I]

/-- **`Z₀(γ₊)`**: for `a > 0`, `∮_{γ₊} y dz = β e^{3iπ/4} a^{5/4}`, `β = B(3/4, 3/2)`, as printed
for `Z(γ₊)` ("the conjugate vanishing cycle on the turning-point pair `{0, +i√a}`").

v3: l. 5562–5567; l. 6774–6782 -/
theorem gammaPlus_Z0 (ha : 0 < a) :
    pathIntegral (gammaPlus ha) (fun z ↦ (branchPlus ha).y z)
      = betaIntegral (3 / 4) (3 / 2) * cexp (3 * π / 4 * I) * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) := by
  refine (perZ0_rot (cycPlus ha).branch (cycPlus ha).circle I_ne_zero κm_ne_zero
    (cubic_rot ha)).trans ?_
  rw [cycPlus_Z0 ha, integral_beta_sqrt, exp_three_pi_div_four, κm_eq,
    show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add ha, Real.rpow_one, ofReal_mul,
    ← ofReal_sqrt_sqrt ha]
  linear_combination (-(ζ * (a : ℂ) * ((√(√a) : ℝ) : ℂ) * betaIntegral (3 / 4) (3 / 2) * I))
    * I_sq

/-- The period vectors of `γ₊`, `γ₋` are those of `γ_B`, `γ_A` scaled by `(i/κ, i²/κ)`. -/
theorem slice_periodVec (ha : 0 < a) :
    periodVec (branchPlus ha) (gammaPlus ha) (branchMinus ha) (gammaMinus ha) γ₁
        = (I / κm * perA (cycPlus ha).branch (cycPlus ha).circle,
            I ^ 2 / κm * perB (cycPlus ha).branch (cycPlus ha).circle) ∧
    periodVec (branchPlus ha) (gammaPlus ha) (branchMinus ha) (gammaMinus ha) γ₂
        = (I / κm * perA (cycMinus ha).branch (cycMinus ha).circle,
            I ^ 2 / κm * perB (cycMinus ha).branch (cycMinus ha).circle) := by
  rw [periodVec_γ₁, periodVec_γ₂]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · exact perA_rot (cycPlus ha).branch (cycPlus ha).circle I_ne_zero κm_ne_zero (cubic_rot ha)
  · exact perB_rot (cycPlus ha).branch (cycPlus ha).circle I_ne_zero κm_ne_zero (cubic_rot ha)
  · exact perA_rot (cycMinus ha).branch (cycMinus ha).circle I_ne_zero κm_ne_zero (cubic_rot ha)
  · exact perB_rot (cycMinus ha).branch (cycMinus ha).circle I_ne_zero κm_ne_zero (cubic_rot ha)

/-- **The symplectic constant on the slice**: `legendreForm (P γ₊) (P γ₋) = 8πi`, i.e.
`B(γ₊)A(γ₋) − A(γ₊)B(γ₋) = 8πi`. The rotation multiplies the Legendre form by `i³/κ² = 1`, and
`B_A A_B − A_A B_B = −8πi` for the real circles (`LegendrePeriods.legendre_periods`).

v3: eq:app-symp, l. 6849; l. 6331–6335 -/
theorem slice_legendre (ha : 0 < a) :
    legendreForm
        (periodVec (branchPlus ha) (gammaPlus ha) (branchMinus ha) (gammaMinus ha) γ₁)
        (periodVec (branchPlus ha) (gammaPlus ha) (branchMinus ha) (gammaMinus ha) γ₂)
      = 8 * π * I := by
  obtain ⟨h₁, h₂⟩ := slice_periodVec ha
  rw [h₁, h₂]
  have hL := LegendrePeriods.legendre_periods (neg_sqrt_neg ha) (Real.sqrt_pos.mpr ha)
    (lemQ_eval √a)
  change perB (cycMinus ha).branch (cycMinus ha).circle
        * perA (cycPlus ha).branch (cycPlus ha).circle
      - perA (cycMinus ha).branch (cycMinus ha).circle
        * perB (cycPlus ha).branch (cycPlus ha).circle = -8 * π * I at hL
  have h1 : I ^ 3 / κm ^ 2 = 1 := by
    rw [κm_sq, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
    exact div_self (neg_ne_zero.mpr I_ne_zero)
  simp only [legendreForm]
  calc I ^ 2 / κm * perB (cycPlus ha).branch (cycPlus ha).circle
          * (I / κm * perA (cycMinus ha).branch (cycMinus ha).circle)
        - I / κm * perA (cycPlus ha).branch (cycPlus ha).circle
          * (I ^ 2 / κm * perB (cycMinus ha).branch (cycMinus ha).circle)
      = I ^ 3 / κm ^ 2 * (perB (cycPlus ha).branch (cycPlus ha).circle
          * perA (cycMinus ha).branch (cycMinus ha).circle
        - perA (cycPlus ha).branch (cycPlus ha).circle
          * perB (cycMinus ha).branch (cycMinus ha).circle) := by ring
    _ = 8 * π * I := by rw [h1]; linear_combination -hL

/-- The central charge of the slice: `γ₁ ↦ γ₊`, `γ₂ ↦ γ₋`. -/
noncomputable def sliceZ (ha : 0 < a) : Γ →+ ℂ :=
  centralCharge (branchPlus ha) (gammaPlus ha) (branchMinus ha) (gammaMinus ha)

theorem betaIntegral_ne_zero : betaIntegral (3 / 4) (3 / 2) ≠ 0 := by
  intro h
  have := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 3 / 4) (t := 3 / 2)
    (by norm_num) (by norm_num)
  rw [h, mul_zero] at this
  exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
    (Complex.Gamma_ne_zero_of_re_pos (by norm_num)) this

theorem sliceZ_γ₁ (ha : 0 < a) :
    sliceZ ha γ₁ = betaIntegral (3 / 4) (3 / 2) * cexp (3 * π / 4 * I)
      * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) := by
  rw [sliceZ, centralCharge_γ₁]; exact gammaPlus_Z0 ha

theorem sliceZ_γ₂ (ha : 0 < a) :
    sliceZ ha γ₂ = -(cexp (π / 4 * I) * betaIntegral (3 / 4) (3 / 2))
      * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) := by
  rw [sliceZ, centralCharge_γ₂]; exact gammaMinus_Z0 ha

/-- The two charges are perpendicular: `Z(γ₊) = −i Z(γ₋)`, i.e. `Z(γ₊)/Z(γ₋) = e^{−iπ/2}`.

v3: l. 5567–5568 -/
theorem sliceZ_perp (ha : 0 < a) : sliceZ ha γ₁ = -I * sliceZ ha γ₂ := by
  rw [sliceZ_γ₁, sliceZ_γ₂, exp_three_pi_div_four, ζ_eq]
  ring

theorem sliceZ_ne_zero (ha : 0 < a) :
    sliceZ ha γ₁ ≠ 0 ∧ sliceZ ha γ₂ ≠ 0 ∧ sliceZ ha (γ₁ + γ₂) ≠ 0 := by
  have hβ := betaIntegral_ne_zero
  have hr : ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha _).ne'
  have hz : cexp (π / 4 * I) ≠ 0 := Complex.exp_ne_zero _
  have h2 : sliceZ ha γ₂ ≠ 0 := by
    rw [sliceZ_γ₂]; exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hz hβ)) hr
  have hI : (-I + 1 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  refine ⟨?_, h2, ?_⟩
  · rw [sliceZ_perp]; exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) h2
  · rw [map_add, sliceZ_perp, show -I * sliceZ ha γ₂ + sliceZ ha γ₂ = (-I + 1) * sliceZ ha γ₂ by
      ring]
    exact mul_ne_zero hI h2

/-- **The slice BPS structure**: `(Γ, Z, Ω)` with `Z = sliceZ` (the periods of `γ₊`, `γ₋`) and
`Ω` of the two-state (`three = false`) or three-state (`three = true`) chamber; the support
property holds in both (the charges of the active classes do not vanish).

v3: l. 4234–4248; l. 4274–4278; l. 5562–5567 -/
noncomputable def sliceBPS (ha : 0 < a) (three : Bool) : BPSStructure :=
  if three then
    threeState (sliceZ ha) (sliceZ_ne_zero ha).1 (sliceZ_ne_zero ha).2.1 (sliceZ_ne_zero ha).2.2
  else twoState (sliceZ ha) (sliceZ_ne_zero ha).1 (sliceZ_ne_zero ha).2.1

theorem sliceBPS_Z (ha : 0 < a) (three : Bool) : (sliceBPS ha three).Z = sliceZ ha := by
  cases three <;> rfl

/-- **(c) One central charge on the positive slice.** For `a > 0`, `b = 0`, with `γ₁ ↦ γ₊` and
`γ₂ ↦ γ₋` (the identification printed after Conjecture `conj:jumps`), the central charge of the
BPS structure `sliceBPS` is the period central charge:
`Z(γ₁) = Z₀(γ₊) = β e^{3iπ/4} a^{5/4}`, `Z(γ₂) = Z₀(γ₋) = −β e^{iπ/4} a^{5/4}`; the pairing of
`DetJumps.slice_conjAt_iff` is `⟨γ₋, −γ₊⟩ = 1`; and on all of `Γ` the lattice pairing is the
Legendre form of the period vectors, `⟨γ, δ⟩ = legendreForm (P γ) (P δ)/8πi`, equivalently
`dZ(γ) ∧ dZ(δ) = 2πi ⟨γ, δ⟩ da ∧ db`.

v3-note: Explicit cycles on one sheet; `γ₊`, `γ₋` spanning `H₁` is not formalised. Total
differentials at the base point `(a, 0)`.

v3: l. 5562–5567; eq:det-singlecycle, l. 5339; l. 6331–6335; eq:app-symp, l. 6849 -/
theorem slice_central_charge (ha : 0 < a) (three : Bool) :
    (sliceBPS ha three).Z γ₁ = pathIntegral (gammaPlus ha) (branchPlus ha).y ∧
    (sliceBPS ha three).Z γ₂ = pathIntegral (gammaMinus ha) (branchMinus ha).y ∧
    (sliceBPS ha three).Z γ₁
      = betaIntegral (3 / 4) (3 / 2) * cexp (3 * π / 4 * I) * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) ∧
    (sliceBPS ha three).Z γ₂
      = -(cexp (π / 4 * I) * betaIntegral (3 / 4) (3 / 2)) * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) ∧
    pair γ₂ (-γ₁) = 1 ∧
    (∀ γ δ : Γ, (pair γ δ : ℂ)
      = legendreForm
          (periodVec (branchPlus ha) (gammaPlus ha) (branchMinus ha) (gammaMinus ha) γ)
          (periodVec (branchPlus ha) (gammaPlus ha) (branchMinus ha) (gammaMinus ha) δ)
        / (8 * π * I)) ∧
    ∀ (γ δ : Γ) (v w : ℂ × ℂ),
      let dZ := fun ε : Γ ↦ fderiv ℂ (centralChargeFam (branchPlus ha) (gammaPlus ha)
        (branchMinus ha) (gammaMinus ha) a 0 ε) (a, 0)
      dZ γ v * dZ δ w - dZ γ w * dZ δ v = 2 * π * I * (pair γ δ : ℂ) * (v.1 * w.2 - v.2 * w.1) := by
  rw [sliceBPS_Z]
  refine ⟨centralCharge_γ₁ _ _ _ _, centralCharge_γ₂ _ _ _ _, sliceZ_γ₁ ha, sliceZ_γ₂ ha,
    by decide, pair_eq_of_legendre _ _ _ _ (slice_legendre ha), fun γ δ v w ↦ ?_⟩
  exact wedge_eq_pair _ _ _ _ (slice_legendre ha) a 0 γ δ v w

end Slice

end K3Atoms.CentralCharge
