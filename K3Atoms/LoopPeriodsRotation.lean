module

public import Mathlib
public import K3Atoms.LoopPeriods

/-!
# Lifted loops for a general cut direction

Supports, in arXiv:2608.12191 (v3), App. `app:det`, "The symplectic constant" (v3: l. 6844–6891):
periods over arbitrary lifted loops (beyond the paper). `LoopPeriods` cuts the plane along
downward vertical rays. A general cut direction is reduced to this one by the rotation
`w = μz` (`μ ≠ 0`, in practice `|μ| = 1`): the roots become `μeᵢ`, `Q(z) = μ⁻³ Q_μ(μz)`, and a lift
`Y` of `√Q` becomes `κY` with the fixed root `κ = √(μ³)`. A lifted loop in the `z`-plane is
admissible in direction `μ` when its rotated image is admissible for the vertical cuts, i.e. it
crosses the rays `eᵢ − i μ⁻¹ [0, ∞)` once at a time, transversally. Its period `∮ h(z) dz/y` is
the period of the rotated loop for `g(w) = (κ/μ) h(w/μ)`.

## Main definitions

* `rotRoots μ e`, `κ μ`, `LiftedPiece.rot`: the rotated roots, the root `√(μ³)`, rotated pieces;
* `LiftedLoopIn e μ n`: a lifted loop in the `z`-plane admissible for the cuts in direction `μ`;
* `jumpIn μ e h i`: the jump data of the cuts in direction `μ`, for the form `h(z) dz/y`.

## Main results

* `LiftedPiece.period_rot`: rotation does not change the period;
* `LiftedLoopIn.exists_int_period`: `∮ h dz/y = a(J₀ − J₁) + b(J₁ − J₂)` with `a, b ∈ ℤ`
  independent of `h`, for the jump data in direction `μ`;
* `period_two_crossings`: a closed curve cut into two pieces, each crossing one ray once, has
  period `±(J_a − J_b)`.

## References

* arXiv:2608.12191 (v3), App. `app:det`, eq. `eq:app-symp`
-/

@[expose] public section

namespace K3Atoms.LoopPeriods

open Complex Set Metric Filter Topology intervalIntegral
open K3Atoms.RealPeriods (psqrt psqrt_sq psqrt_ne_zero)

variable {e : Fin 3 → ℂ}

/-- The rotated roots `μeᵢ`. -/
def rotRoots (μ : ℂ) (e : Fin 3 → ℂ) : Fin 3 → ℂ := fun i ↦ μ * e i

/-- The fixed square root `κ = √(μ³)` rescaling the lift under `w = μz`. -/
noncomputable def κ (μ : ℂ) : ℂ := psqrt (μ ^ 3)

theorem κ_sq (μ : ℂ) : κ μ ^ 2 = μ ^ 3 := psqrt_sq _

theorem κ_ne_zero {μ : ℂ} (hμ : μ ≠ 0) : κ μ ≠ 0 := psqrt_ne_zero (pow_ne_zero 3 hμ)

theorem cubic_rot (μ z : ℂ) : cubic (rotRoots μ e) (μ * z) = μ ^ 3 * cubic e z := by
  simp only [cubic, rotRoots, Fin.prod_univ_three]; ring

/-- The form `g(w) dw` on the rotated plane matching `h(z) dz`: `g(w) = (κ/μ) h(w/μ)`. -/
noncomputable def rotForm (μ : ℂ) (h : ℂ → ℂ) (w : ℂ) : ℂ := κ μ / μ * h (w / μ)

theorem differentiable_rotForm {μ : ℂ} {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    Differentiable ℂ (rotForm μ h) :=
  (hh.comp (differentiable_id.div_const μ)).const_mul _

variable (e) in
/-- The **jump data of the cuts in direction `μ`** for the form `h(z) dz/y`: the jump data of the
vertical cuts of the rotated roots, for the rotated form.

v3: beyond (cf. eq:app-symp, l. 6849) -/
noncomputable def jumpIn (μ : ℂ) (h : ℂ → ℂ) (i : Fin 3) : ℂ :=
  jump (rotRoots μ e) (rotForm μ h) i

namespace LiftedPiece

/-- The **rotated piece** `w = μz`, with lift `κY`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
noncomputable def rot (P : LiftedPiece e) (μ : ℂ) : LiftedPiece (rotRoots μ e) where
  γ t := μ * P.γ t
  γ' t := μ * P.γ' t
  Y t := κ μ * P.Y t
  cont := continuousOn_const.mul P.cont
  deriv t ht := (P.deriv t ht).const_mul μ
  cont' := continuousOn_const.mul P.cont'
  contY := continuousOn_const.mul P.contY
  sq t ht := by rw [mul_pow, κ_sq, P.sq t ht, cubic_rot]

/-- **Rotation does not change the period**: `∫ h(γ)γ′/Y = ∫ g(μγ)(μγ′)/(κY)`,
`g = rotForm μ h`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem period_rot (P : LiftedPiece e) {μ : ℂ} (hμ : μ ≠ 0) (h : ℂ → ℂ) :
    (P.rot μ).period (rotForm μ h) = P.period h := by
  unfold period
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [rot, rotForm, mul_div_cancel_left₀ _ hμ]
  have hκ := κ_ne_zero hμ
  rcases eq_or_ne (P.Y t) 0 with h0 | h0
  · simp [h0]
  · field_simp

end LiftedPiece

variable (e) in
/-- A **lifted loop admissible in direction `μ`**: a closed concatenation of lifted pieces in the
`z`-plane (paths and lifts matching cyclically) whose rotated images `w = μz` are admissible for
the vertical cuts of the rotated roots.

v3: beyond (cf. eq:app-symp, l. 6849) -/
structure LiftedLoopIn (μ : ℂ) (n : ℕ) where
  /-- The pieces, in the `z`-plane. -/
  piece : Fin n → LiftedPiece e
  adm : ∀ k, ((piece k).rot μ).Admissible
  close_γ : ∀ k, (piece k).γ 1 = (piece (finRotate n k)).γ 0
  close_Y : ∀ k, (piece k).Y 1 = (piece (finRotate n k)).Y 0

namespace LiftedLoopIn

variable {μ : ℂ} {n : ℕ} (L : LiftedLoopIn e μ n)

/-- The period `∮ h(z) dz/y` of the loop, in the `z`-plane. -/
noncomputable def period (h : ℂ → ℂ) : ℂ := ∑ k, (L.piece k).period h

/-- The rotated loop, for the vertical cuts of the rotated roots. -/
noncomputable def toRot : LiftedLoop (rotRoots μ e) n where
  piece k := (L.piece k).rot μ
  adm := L.adm
  close_γ k := by simp only [LiftedPiece.rot, L.close_γ]
  close_Y k := by simp only [LiftedPiece.rot, L.close_Y]

theorem period_eq_toRot (hμ : μ ≠ 0) (h : ℂ → ℂ) : L.period h = L.toRot.period (rotForm μ h) := by
  simp only [period, LiftedLoop.period, toRot, LiftedPiece.period_rot _ hμ]

/-- **Periods of loops admissible in direction `μ`**: for rotated roots with distinct real parts
there are `a, b ∈ ℤ`, independent of the entire function `h`, with
`∮ h dz/y = a(J₀ − J₁) + b(J₁ − J₂)` for the jump data in direction `μ`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_int_period (hμ : μ ≠ 0)
    (hre : Function.Injective fun i ↦ (rotRoots μ e i).re) :
    ∃ a b : ℤ, ∀ h : ℂ → ℂ, Differentiable ℂ h →
      L.period h = a * (jumpIn e μ h 0 - jumpIn e μ h 1) +
        b * (jumpIn e μ h 1 - jumpIn e μ h 2) := by
  obtain ⟨a, b, hab⟩ := L.toRot.exists_int_period hre
  exact ⟨a, b, fun h hh ↦ by
    rw [L.period_eq_toRot hμ, hab _ (differentiable_rotForm hh)]; rfl⟩

end LiftedLoopIn

/-- **Two crossings**: if two lifted pieces form a closed loop (paths and lifts matching at both
junctions) and their rotated images cross the rays `R_a`, resp. `R_b`, once each, the period is
`σ (J_a − J_b)` with a sign `σ = ±1` independent of `h`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem period_two_crossings {μ : ℂ} (hμ : μ ≠ 0)
    (hre : Function.Injective fun i ↦ (rotRoots μ e i).re) (P₁ P₂ : LiftedPiece e)
    (h12 : P₁.γ 1 = P₂.γ 0) (h21 : P₂.γ 1 = P₁.γ 0) (k12 : P₁.Y 1 = P₂.Y 0)
    (k21 : P₂.Y 1 = P₁.Y 0) {a b : Fin 3} (ha : (P₁.rot μ).CrossesOnce a)
    (hb : (P₂.rot μ).CrossesOnce b) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ h : ℂ → ℂ, Differentiable ℂ h →
      P₁.period h + P₂.period h = σ * (jumpIn e μ h a - jumpIn e μ h b) := by
  obtain ⟨_, hτ₁, hs₁⟩ := (P₁.rot μ).period_eq_of_crosses hre (differentiable_const 0) ha
  have e1 : (P₁.rot μ).τe = (P₂.rot μ).τs := by
    simp only [LiftedPiece.τe, LiftedPiece.τs, LiftedPiece.rot, h12, k12]
  have e2 : (P₂.rot μ).τe = (P₁.rot μ).τs := by
    simp only [LiftedPiece.τe, LiftedPiece.τs, LiftedPiece.rot, h21, k21]
  refine ⟨(P₁.rot μ).τs, hs₁, fun h hh ↦ ?_⟩
  have hg := differentiable_rotForm (μ := μ) hh
  rw [← P₁.period_rot hμ, ← P₂.period_rot hμ,
    ((P₁.rot μ).period_eq_of_crosses hre hg ha).1, ((P₂.rot μ).period_eq_of_crosses hre hg hb).1,
    e2, ← e1, hτ₁]
  simp only [LiftedPiece.rot, h12, h21, jumpIn]
  ring

end K3Atoms.LoopPeriods
