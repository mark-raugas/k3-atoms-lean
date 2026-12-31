module

public import Mathlib
public import K3Atoms.LoopPeriodsBranch

/-!
# Periods over lifted loops crossing the cuts

Supports, in arXiv:2608.12191 (v3), App. `app:det`, "The symplectic constant" (v3: l. 6844–6891):
periods over arbitrary lifted loops of `y² = Q` (beyond the paper, which uses two cycles). For
`Q(z) = (z − e₀)(z − e₁)(z − e₂)` with roots of distinct real parts, cut the plane along the
downward vertical rays `Rᵢ` from the roots (`LoopPeriodsBranch`). A *lifted loop* is a closed
concatenation of `C¹` pieces `γ_k : [0, 1] → ℂ`, each with a continuous lift `Y_k`, `Y_k² = Q∘γ_k`,
the paths and the lifts matching at the junctions. Each piece either stays in the cut plane or
crosses one ray `Rᵢ` once, transversally (from one side to the other), away from the root. Then
for every entire `g` the period `∮ g(z) dz/y` is `Σ_k c_k J_{i_k}` with integers `c_k ∈ {0, ±1}`
of sum `0`, where `J i` is the jump datum of `Rᵢ` (`jump`); so it lies in the `ℤ`-span of
`J₀ − J₁`, `J₁ − J₂`, with coefficients independent of `g`.

## Main definitions

* `LiftedPiece e`: a `C¹` path on `[0, 1]` with a continuous lift through `y² = Q`;
* `LiftedPiece.InCut`, `LiftedPiece.CrossesOnce`: the two admissible kinds of pieces;
* `LiftedLoop e n`: a closed lifted loop of `n` admissible pieces; `LiftedLoop.period`.

## Main results

* `LiftedPiece.period_eq`: the period of one piece through the primitive `F` and the jump datum;
* `LiftedLoop.period_eq_sum_jump`: `∮ g dz/y = Σ_k c_k J_{i_k}`, `Σ_k c_k = 0`;
* `LiftedLoop.exists_int_period`: `∮ g dz/y = a(J₀ − J₁) + b(J₁ − J₂)`, `a, b ∈ ℤ` independent of
  `g` (in particular the same for `dz/y` and `z dz/y`).

## Implementation notes

**The loop class.** A piece is honest data: a path, its derivative and a lift `Y` with `Y² = Q∘γ`,
continuous on `[0, 1]`. The crossing condition is checkable on the path alone: one parameter `s`
with `γ(s)` on the open ray `Rᵢ` (strictly below the root), `γ(t)` in the cut plane for `t ≠ s`,
and `re γ − re eᵢ` of opposite constant signs just before and just after `s`. No sheet bookkeeping
is assumed: on each part of a piece in the cut plane the lift is `±yU` by connectedness
(`IsPreconnected.eq_or_eq_neg_of_sq_eq`), and across `Rᵢ` it is `±yAlt i`, so the sheet sign
relative to `yU` flips at a crossing as a consequence. Any piecewise-`C¹` loop meeting the rays
in finitely many transversal crossings away from the roots can be cut into such pieces;
reducing arbitrary loops to these is plane topology and is not formalised.

**Route.** On a part with `Y = σ yU`, the integral is `σ(F(end) − F(start))` (`F` the primitive).
Near the crossing, `Y = σ′ yAlt i`, the integral is `σ′(G(end) − G(start))`, and
`F − G i`, `F + G i` are constant on the two sides of `Rᵢ`. The piece contributes
`τ_end F(γ(1)) − τ_start F(γ(0)) + c J_i` with `τ = Y/yU` and `c = (τ_start − τ_end)/2`; summed
over the loop the boundary terms telescope.

**Continuation.** A general cut direction is in `LoopPeriodsRotation`; the identification of
`J_i − J_j` with the periods of the circles around the pair `{e_i, e_j}`
(`LegendreComplex.PairCycle`), and the resulting statement that lifted-loop periods lie in the
`ℤ`-span of the periods of two pair cycles, are in `LoopPeriodsCircle` and `LoopPeriodsBasis`.

## References

* arXiv:2608.12191 (v3), App. `app:det`, eq. `eq:app-symp`
-/

@[expose] public section

namespace K3Atoms.LoopPeriods

open Complex Set Metric Filter Topology intervalIntegral

variable {e : Fin 3 → ℂ}

/-! ### Integrals along a path with a lift -/

/-- Fundamental theorem of calculus along a path. -/
theorem integral_comp_eq_sub {Φ φ : ℂ → ℂ} {W : Set ℂ} {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hΦ : ∀ z ∈ W, HasDerivAt Φ (φ z) z) (hφ : ContinuousOn φ W)
    (hγ : ContinuousOn γ (Icc a b)) (hγ' : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hγ'c : ContinuousOn γ' (Icc a b)) (hW : MapsTo γ (Icc a b) W) :
    ∫ t in a..b, φ (γ t) * γ' t = Φ (γ b) - Φ (γ a) := by
  apply integral_eq_sub_of_hasDerivAt_of_le hab
  · intro t ht
    exact (hΦ _ (hW ht)).continuousAt.comp_continuousWithinAt (hγ t ht)
  · intro t ht
    exact (hΦ _ (hW (Ioo_subset_Icc_self ht))).comp t (hγ' t ht)
  · exact ((hφ.comp hγ hW).mul hγ'c).intervalIntegrable_of_Icc hab

/-- On a parameter interval mapped into a domain with a nowhere vanishing continuous branch `y`,
a continuous lift is `σ y∘γ` with a constant sign `σ = ±1`. -/
theorem exists_sign {y : ℂ → ℂ} {W : Set ℂ} {γ Y : ℝ → ℂ} {a b : ℝ}
    (hyc : ContinuousOn y W) (hy0 : ∀ z ∈ W, y z ≠ 0) (hγ : ContinuousOn γ (Icc a b))
    (hW : MapsTo γ (Icc a b) W) (hY : ContinuousOn Y (Icc a b))
    (hsq : ∀ t ∈ Icc a b, Y t ^ 2 = y (γ t) ^ 2) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ Icc a b, Y t = σ * y (γ t) := by
  rcases isPreconnected_Icc.eq_or_eq_neg_of_sq_eq hY (hyc.comp hγ hW) (fun t ht ↦ hsq t ht)
    (fun ht ↦ hy0 _ (hW ht)) with h | h
  · exact ⟨1, Or.inl rfl, fun t ht ↦ by rw [h ht]; simp⟩
  · exact ⟨-1, Or.inr rfl, fun t ht ↦ by rw [h ht]; simp⟩

/-- The integral of `g dz/Y` over a part where `Y = σ y∘γ`: `σ (Φ(γ b) − Φ(γ a))`, `Φ′ = g/y`. -/
theorem integral_of_sign {g y Φ : ℂ → ℂ} {W : Set ℂ} {γ γ' Y : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hΦ : ∀ z ∈ W, HasDerivAt Φ (g z / y z) z)
    (hc : ContinuousOn (fun z ↦ g z / y z) W)
    (hγ : ContinuousOn γ (Icc a b)) (hγ' : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hγ'c : ContinuousOn γ' (Icc a b)) (hW : MapsTo γ (Icc a b) W) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (hY : ∀ t ∈ Icc a b, Y t = s * y (γ t)) :
    ∫ t in a..b, g (γ t) * γ' t / Y t = s * (Φ (γ b) - Φ (γ a)) := by
  have hint := integral_comp_eq_sub hab hΦ hc hγ hγ' hγ'c hW
  rw [← hint, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  rw [hY t ht]
  rcases hs with rfl | rfl <;> ring

theorem intervalIntegrable_lift {g : ℂ → ℂ} (hg : Continuous g) {γ γ' Y : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (hγ'c : ContinuousOn γ' (Icc a b))
    (hY : ContinuousOn Y (Icc a b)) (hY0 : ∀ t ∈ Icc a b, Y t ≠ 0) :
    IntervalIntegrable (fun t ↦ g (γ t) * γ' t / Y t) MeasureTheory.volume a b :=
  (((hg.comp_continuousOn hγ).mul hγ'c).div hY hY0).intervalIntegrable_of_Icc hab

/-! ### Lifted pieces and loops -/

variable (e) in
/-- A **lifted piece**: a path `γ` on `[0, 1]` with continuous derivative `γ′` (on the open
interval, extended continuously to the ends) and a continuous lift `Y`, `Y² = Q∘γ`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
structure LiftedPiece where
  /-- The path. -/
  γ : ℝ → ℂ
  /-- Its derivative. -/
  γ' : ℝ → ℂ
  /-- The lift: the value of `y` along the path. -/
  Y : ℝ → ℂ
  cont : ContinuousOn γ (Icc 0 1)
  deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t
  cont' : ContinuousOn γ' (Icc 0 1)
  contY : ContinuousOn Y (Icc 0 1)
  sq : ∀ t ∈ Icc (0 : ℝ) 1, Y t ^ 2 = cubic e (γ t)

namespace LiftedPiece

variable (P : LiftedPiece e)

/-- The period `∫ g(γ) γ′ dt / Y` of a piece. -/
noncomputable def period (g : ℂ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, g (P.γ t) * P.γ' t / P.Y t

/-- The piece stays in the cut plane. -/
def InCut : Prop := ∀ t ∈ Icc (0 : ℝ) 1, P.γ t ∈ cutPlane e

/-- The piece **crosses the ray `Rᵢ` once, transversally**: at one parameter `s ∈ (0, 1)` the path
is on the open ray `Rᵢ` (strictly below `eᵢ`), at every other parameter in the cut plane, and the
sign of `re γ − re eᵢ` is constant and opposite just before and just after `s`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
def CrossesOnce (i : Fin 3) : Prop :=
  ∃ s ∈ Ioo (0 : ℝ) 1, (P.γ s).re = (e i).re ∧ (P.γ s).im < (e i).im ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t ≠ s → P.γ t ∈ cutPlane e) ∧ ∃ η > 0,
      ((∀ t ∈ Ioo (s - η) s, (P.γ t).re < (e i).re) ∧
          (∀ t ∈ Ioo s (s + η), (e i).re < (P.γ t).re)) ∨
        ((∀ t ∈ Ioo (s - η) s, (e i).re < (P.γ t).re) ∧
          (∀ t ∈ Ioo s (s + η), (P.γ t).re < (e i).re))

/-- An admissible piece: in the cut plane, or crossing one ray once. -/
def Admissible : Prop := P.InCut ∨ ∃ i, P.CrossesOnce i

/-- The sheet sign `Y/yU` at the start. -/
noncomputable def τs : ℂ := P.Y 0 / yU e (P.γ 0)

/-- The sheet sign `Y/yU` at the end. -/
noncomputable def τe : ℂ := P.Y 1 / yU e (P.γ 1)

theorem sq_yU {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : P.Y t ^ 2 = yU e (P.γ t) ^ 2 := by
  rw [P.sq t ht, yU_sq]

theorem sq_yAlt {i : Fin 3} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.Y t ^ 2 = yAlt e i (P.γ t) ^ 2 := by
  rw [P.sq t ht, yAlt_sq]

theorem continuousOn_yU : ContinuousOn (yU e) (cutPlane e) :=
  fun _ hz ↦ (differentiableAt_yU hz).continuousAt.continuousWithinAt

theorem continuousOn_yAlt (i : Fin 3) : ContinuousOn (yAlt e i) (stripV e i) :=
  fun _ hz ↦ (differentiableAt_yAlt hz).continuousAt.continuousWithinAt

/-- **Period of a piece in the cut plane**: `σ (F(γ 1) − F(γ 0))`, with constant sheet sign. -/
theorem period_eq_of_inCut {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h : P.InCut) :
    P.period g = P.τe * Fprim e g (P.γ 1) - P.τs * Fprim e g (P.γ 0) ∧ P.τs = P.τe := by
  obtain ⟨σ, hσ, hY⟩ := exists_sign (W := cutPlane e) continuousOn_yU
    (fun _ hz ↦ yU_ne_zero hz) P.cont h P.contY (fun t ht ↦ P.sq_yU ht)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs0 : P.τs = σ := by rw [τs, hY 0 h0, mul_div_cancel_right₀ _ (yU_ne_zero (h 0 h0))]
  have hs1 : P.τe = σ := by rw [τe, hY 1 h1, mul_div_cancel_right₀ _ (yU_ne_zero (h 1 h1))]
  refine ⟨?_, hs0.trans hs1.symm⟩
  rw [period, integral_of_sign zero_le_one (fun z hz ↦ hasDerivAt_Fprim hg hz)
    (differentiableOn_fU hg).continuousOn P.cont P.deriv P.cont' h hσ hY, hs0, hs1]
  ring

/-- **Period of a piece crossing `Rᵢ` once**: `τ_end F(γ 1) − τ_start F(γ 0) + τ_start J_i`, and
the sheet sign relative to `yU` flips, `τ_end = −τ_start`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem period_eq_of_crosses (hre : Function.Injective fun i ↦ (e i).re) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {i : Fin 3} (h : P.CrossesOnce i) :
    P.period g = P.τe * Fprim e g (P.γ 1) - P.τs * Fprim e g (P.γ 0) + P.τs * jump e g i ∧
      P.τe = -P.τs ∧ (P.τs = 1 ∨ P.τs = -1) := by
  obtain ⟨s, hs, hres, hims, hU, η, hη, hside⟩ := h
  have hδ := δ_pos hre i
  have hpV : P.γ s ∈ stripV e i :=
    ⟨show (P.γ s).re ∈ Ioo _ _ by rw [hres]; constructor <;> linarith, fun _ ↦ hims⟩
  have hcs : ContinuousAt P.γ s := P.cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.mem_nhds_iff.mp (hcs.preimage_mem_nhds ((isOpen_stripV i).mem_nhds hpV))
  set m := min (min ρ η) (min s (1 - s)) with hm
  have hm0 : 0 < m := lt_min (lt_min hρ hη) (lt_min hs.1 (by linarith [hs.2]))
  have hmρ : m ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hmη : m ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hms : m ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 - s := (min_le_right _ _).trans (min_le_right _ _)
  set t₁ := s - m / 2 with ht₁
  set t₂ := s + m / 2 with ht₂
  have h01 : (0 : ℝ) ≤ t₁ := by linarith
  have h12 : t₁ ≤ t₂ := by linarith
  have h21 : t₂ ≤ (1 : ℝ) := by linarith
  have sub1 : Icc 0 t₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by linarith)
  have sub2 : Icc t₁ t₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h01 h21
  have sub3 : Icc t₂ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by linarith) le_rfl
  have map1 : MapsTo P.γ (Icc 0 t₁) (cutPlane e) := fun t ht ↦
    hU t (sub1 ht) (ne_of_lt (by linarith [ht.2]))
  have map3 : MapsTo P.γ (Icc t₂ 1) (cutPlane e) := fun t ht ↦
    hU t (sub3 ht) (ne_of_gt (by linarith [ht.1]))
  have map2 : MapsTo P.γ (Icc t₁ t₂) (stripV e i) := fun t ht ↦ hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have der : ∀ {a b : ℝ}, Icc a b ⊆ Icc (0 : ℝ) 1 → ∀ t ∈ Ioo a b, HasDerivAt P.γ (P.γ' t) t :=
    fun hsub t ht ↦ P.deriv t ⟨lt_of_le_of_lt (hsub (left_mem_Icc.mpr (ht.1.trans ht.2).le)).1
      ht.1, lt_of_lt_of_le ht.2 (hsub (right_mem_Icc.mpr (ht.1.trans ht.2).le)).2⟩
  obtain ⟨σ₁, hσ₁, hY₁⟩ := exists_sign continuousOn_yU (fun _ hz ↦ yU_ne_zero hz)
    (P.cont.mono sub1) map1 (P.contY.mono sub1) (fun t ht ↦ P.sq_yU (sub1 ht))
  obtain ⟨σ₂, hσ₂, hY₂⟩ := exists_sign (continuousOn_yAlt i) (fun _ hz ↦ yAlt_ne_zero hz)
    (P.cont.mono sub2) map2 (P.contY.mono sub2) (fun t ht ↦ P.sq_yAlt (sub2 ht))
  obtain ⟨σ₃, hσ₃, hY₃⟩ := exists_sign continuousOn_yU (fun _ hz ↦ yU_ne_zero hz)
    (P.cont.mono sub3) map3 (P.contY.mono sub3) (fun t ht ↦ P.sq_yU (sub3 ht))
  have hσne : ∀ σ : ℂ, (σ = 1 ∨ σ = -1) → σ ≠ 0 := by
    rintro σ (rfl | rfl) <;> norm_num
  have I₁ := integral_of_sign (g := g) (y := yU e) (Φ := Fprim e g) h01
    (fun z hz ↦ hasDerivAt_Fprim hg hz) (differentiableOn_fU hg).continuousOn
    (P.cont.mono sub1) (der sub1) (P.cont'.mono sub1) map1 hσ₁ hY₁
  have I₂ := integral_of_sign (g := g) (y := yAlt e i) (Φ := Gprim e g i) h12
    (fun z hz ↦ hasDerivAt_Gprim hre hg hz) (differentiableOn_fAlt hg i).continuousOn
    (P.cont.mono sub2) (der sub2) (P.cont'.mono sub2) map2 hσ₂ hY₂
  have I₃ := integral_of_sign (g := g) (y := yU e) (Φ := Fprim e g) h21
    (fun z hz ↦ hasDerivAt_Fprim hg hz) (differentiableOn_fU hg).continuousOn
    (P.cont.mono sub3) (der sub3) (P.cont'.mono sub3) map3 hσ₃ hY₃
  have ii1 := intervalIntegrable_lift hg.continuous h01 (P.cont.mono sub1) (P.cont'.mono sub1)
    (P.contY.mono sub1) (fun t ht ↦ by
      rw [hY₁ t ht]; exact mul_ne_zero (hσne _ hσ₁) (yU_ne_zero (map1 ht)))
  have ii2 := intervalIntegrable_lift hg.continuous h12 (P.cont.mono sub2) (P.cont'.mono sub2)
    (P.contY.mono sub2) (fun t ht ↦ by
      rw [hY₂ t ht]; exact mul_ne_zero (hσne _ hσ₂) (yAlt_ne_zero (map2 ht)))
  have ii3 := intervalIntegrable_lift hg.continuous h21 (P.cont.mono sub3) (P.cont'.mono sub3)
    (P.contY.mono sub3) (fun t ht ↦ by
      rw [hY₃ t ht]; exact mul_ne_zero (hσne _ hσ₃) (yU_ne_zero (map3 ht)))
  have hsplit : P.period g = σ₁ * (Fprim e g (P.γ t₁) - Fprim e g (P.γ 0)) +
      (σ₂ * (Gprim e g i (P.γ t₂) - Gprim e g i (P.γ t₁)) +
        σ₃ * (Fprim e g (P.γ 1) - Fprim e g (P.γ t₂))) := by
    rw [period, ← integral_add_adjacent_intervals ii1 (ii2.trans ii3),
      ← integral_add_adjacent_intervals ii2 ii3, I₁, I₂, I₃]
  have m0 : (0 : ℝ) ∈ Icc 0 t₁ := left_mem_Icc.mpr h01
  have m1 : t₁ ∈ Icc 0 t₁ := right_mem_Icc.mpr h01
  have m1' : t₁ ∈ Icc t₁ t₂ := left_mem_Icc.mpr h12
  have m2 : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.mpr h12
  have m2' : t₂ ∈ Icc t₂ 1 := left_mem_Icc.mpr h21
  have m3 : (1 : ℝ) ∈ Icc t₂ 1 := right_mem_Icc.mpr h21
  have hτs : P.τs = σ₁ := by
    rw [τs, hY₁ 0 m0, mul_div_cancel_right₀ _ (yU_ne_zero (map1 m0))]
  have hτe : P.τe = σ₃ := by
    rw [τe, hY₃ 1 m3, mul_div_cancel_right₀ _ (yU_ne_zero (map3 m3))]
  have j1 : σ₁ * yU e (P.γ t₁) = σ₂ * yAlt e i (P.γ t₁) := by rw [← hY₁ _ m1, ← hY₂ _ m1']
  have j2 : σ₂ * yAlt e i (P.γ t₂) = σ₃ * yU e (P.γ t₂) := by rw [← hY₂ _ m2, ← hY₃ _ m2']
  have ht1η : t₁ ∈ Ioo (s - η) s := ⟨by linarith, by linarith⟩
  have ht2η : t₂ ∈ Ioo s (s + η) := ⟨by linarith, by linarith⟩
  have hV1 := map2 m1'
  have hV2 := map2 m2
  have hu1 := yU_ne_zero (map1 m1)
  have hu2 := yU_ne_zero (map3 m2')
  rw [hsplit, hτs, hτe, jump]
  rcases hside with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have a1 : P.γ t₁ ∈ halfL e i := ⟨hV1.1.1, hl t₁ ht1η⟩
    have a2 : P.γ t₂ ∈ halfR e i := ⟨hr t₂ ht2η, hV2.1.2⟩
    rw [yAlt_eq_left a1.2] at j1
    rw [yAlt_eq_right a2.1] at j2
    have e12 : σ₁ = σ₂ := mul_right_cancel₀ hu1 j1
    have e23 : σ₃ = -σ₂ := mul_right_cancel₀ hu2 (by rw [← j2]; ring)
    have hL := Fprim_sub_Gprim_left hre hg a1
    have hR := Fprim_add_Gprim_right hre hg a2
    refine ⟨?_, by rw [e23, e12], hσ₁⟩
    linear_combination σ₂ * hL + σ₂ * hR +
      (Fprim e g (P.γ t₁) - constL e g i - constR e g i) * e12 - Fprim e g (P.γ t₂) * e23
  · have a1 : P.γ t₁ ∈ halfR e i := ⟨hl t₁ ht1η, hV1.1.2⟩
    have a2 : P.γ t₂ ∈ halfL e i := ⟨hV2.1.1, hr t₂ ht2η⟩
    rw [yAlt_eq_right a1.1] at j1
    rw [yAlt_eq_left a2.2] at j2
    have e12 : σ₁ = -σ₂ := mul_right_cancel₀ hu1 (by rw [j1]; ring)
    have e23 : σ₂ = σ₃ := mul_right_cancel₀ hu2 j2
    have hR := Fprim_add_Gprim_right hre hg a1
    have hL := Fprim_sub_Gprim_left hre hg a2
    refine ⟨?_, by rw [← e23, e12, neg_neg], hσ₁⟩
    linear_combination (-σ₂) * hR + (-σ₂) * hL +
      (Fprim e g (P.γ t₁) - constL e g i - constR e g i) * e12 + Fprim e g (P.γ t₂) * e23

/-- **Period of an admissible piece**: `τ_end F(γ 1) − τ_start F(γ 0) + c J_i` with an integer
`c = (τ_start − τ_end)/2 ∈ {0, ±1}` and a ray index `i`, both independent of `g`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem period_eq (hre : Function.Injective fun i ↦ (e i).re) (hP : P.Admissible) :
    ∃ (c : ℤ) (i : Fin 3), (c : ℂ) = (P.τs - P.τe) / 2 ∧ ∀ g : ℂ → ℂ, Differentiable ℂ g →
      P.period g = P.τe * Fprim e g (P.γ 1) - P.τs * Fprim e g (P.γ 0) + c * jump e g i := by
  rcases hP with h | ⟨i, h⟩
  · have hτ := (P.period_eq_of_inCut (differentiable_const 0) h).2
    refine ⟨0, 0, by rw [hτ]; simp, fun g hg ↦ ?_⟩
    rw [(P.period_eq_of_inCut hg h).1]; simp
  · obtain ⟨_, hτ, hs⟩ := P.period_eq_of_crosses hre (differentiable_const 0) h
    have key : ∀ g : ℂ → ℂ, Differentiable ℂ g → P.period g =
        P.τe * Fprim e g (P.γ 1) - P.τs * Fprim e g (P.γ 0) + P.τs * jump e g i :=
      fun g hg ↦ (P.period_eq_of_crosses hre hg h).1
    rcases hs with h1 | h1
    · refine ⟨1, i, by rw [hτ, h1]; norm_num, fun g hg ↦ ?_⟩
      rw [key g hg, h1]; push_cast; ring
    · refine ⟨-1, i, by rw [hτ, h1]; norm_num, fun g hg ↦ ?_⟩
      rw [key g hg, h1]; push_cast; ring

end LiftedPiece

variable (e) in
/-- A **lifted loop**: `n` admissible lifted pieces, the end of each (path and lift) being the
start of the next, cyclically. The lift is continuous along the whole loop and closes up.

v3: beyond (cf. eq:app-symp, l. 6849) -/
structure LiftedLoop (n : ℕ) where
  /-- The pieces. -/
  piece : Fin n → LiftedPiece e
  adm : ∀ k, (piece k).Admissible
  close_γ : ∀ k, (piece k).γ 1 = (piece (finRotate n k)).γ 0
  close_Y : ∀ k, (piece k).Y 1 = (piece (finRotate n k)).Y 0

namespace LiftedLoop

variable {n : ℕ} (L : LiftedLoop e n)

/-- The period `∮ g(z) dz/y` of a lifted loop. -/
noncomputable def period (g : ℂ → ℂ) : ℂ := ∑ k, (L.piece k).period g

theorem τe_eq (k : Fin n) : (L.piece k).τe = (L.piece (finRotate n k)).τs := by
  rw [LiftedPiece.τe, LiftedPiece.τs, L.close_γ, L.close_Y]

/-- **The period of a lifted loop is an integral combination of jump data**:
`∮ g dz/y = Σ_k c_k J_{i_k}` with `c_k ∈ ℤ`, `Σ_k c_k = 0`, the `c_k`, `i_k` independent of `g`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem period_eq_sum_jump (hre : Function.Injective fun i ↦ (e i).re) :
    ∃ (c : Fin n → ℤ) (idx : Fin n → Fin 3), ∑ k, c k = 0 ∧ ∀ g : ℂ → ℂ, Differentiable ℂ g →
      L.period g = ∑ k, (c k : ℂ) * jump e g (idx k) := by
  choose c idx hc hp using fun k ↦ (L.piece k).period_eq hre (L.adm k)
  refine ⟨c, idx, ?_, fun g hg ↦ ?_⟩
  · have hsum : (∑ k, (c k : ℂ)) = 0 := by
      simp_rw [hc, L.τe_eq]
      rw [← Finset.sum_div, Finset.sum_sub_distrib,
        Equiv.sum_comp (finRotate n) (fun k ↦ (L.piece k).τs), sub_self, zero_div]
    exact_mod_cast hsum
  · rw [period]
    simp_rw [hp _ g hg, L.τe_eq, L.close_γ]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp (finRotate n) (fun k ↦ (L.piece k).τs * Fprim e g ((L.piece k).γ 0)),
      sub_self, zero_add]

/-- **Periods of lifted loops lie in the `ℤ`-span of the jump differences**: there are integers
`a, b`, independent of the entire function `g`, with `∮ g dz/y = a(J₀ − J₁) + b(J₁ − J₂)`. In
particular the period vector `(∮ dz/y, ∮ z dz/y)` is `a (J₀ − J₁) + b (J₁ − J₂)` for the period
vectors of the jump data of `dz/y` and `z dz/y`, with the same `a, b`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_int_period (hre : Function.Injective fun i ↦ (e i).re) :
    ∃ a b : ℤ, ∀ g : ℂ → ℂ, Differentiable ℂ g →
      L.period g = a * (jump e g 0 - jump e g 1) + b * (jump e g 1 - jump e g 2) := by
  obtain ⟨c, idx, hc, hp⟩ := L.period_eq_sum_jump hre
  let u : Fin 3 → ℤ := ![1, 0, 0]
  let v : Fin 3 → ℤ := ![1, 1, 0]
  refine ⟨∑ k, c k * u (idx k), ∑ k, c k * v (idx k), fun g hg ↦ ?_⟩
  have hc' : (∑ k, (c k : ℂ)) = 0 := by exact_mod_cast hc
  have hJ : ∀ i : Fin 3, jump e g i - jump e g 2 =
      u i * (jump e g 0 - jump e g 1) + v i * (jump e g 1 - jump e g 2) := by
    intro i; fin_cases i <;> norm_num [u, v]
  calc L.period g = ∑ k, (c k : ℂ) * jump e g (idx k) - (∑ k, (c k : ℂ)) * jump e g 2 := by
        rw [hp g hg, hc', zero_mul, sub_zero]
    _ = ∑ k, (c k : ℂ) * (jump e g (idx k) - jump e g 2) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; congr 1; ext k; ring
    _ = ∑ k, (c k : ℂ) * (u (idx k) * (jump e g 0 - jump e g 1) +
          v (idx k) * (jump e g 1 - jump e g 2)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hJ]
    _ = _ := by
        push_cast
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]; congr 1; ext k; ring

/-- The **period vector** `(∮ dz/y, ∮ z dz/y)` of a lifted loop is an integral combination of
the jump vectors `(J₀ − J₁)`, `(J₁ − J₂)` of the two forms.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_int_periodVector (hre : Function.Injective fun i ↦ (e i).re) :
    ∃ a b : ℤ, (L.period (fun _ ↦ 1), L.period id) =
      (a : ℂ) • (jump e (fun _ ↦ 1) 0 - jump e (fun _ ↦ 1) 1, jump e id 0 - jump e id 1) +
      (b : ℂ) • (jump e (fun _ ↦ 1) 1 - jump e (fun _ ↦ 1) 2, jump e id 1 - jump e id 2) := by
  obtain ⟨a, b, h⟩ := L.exists_int_period hre
  refine ⟨a, b, ?_⟩
  rw [h _ (differentiable_const 1), h _ differentiable_id]
  simp [Prod.smul_mk]

end LiftedLoop

end K3Atoms.LoopPeriods
