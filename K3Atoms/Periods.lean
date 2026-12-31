module

public import Mathlib
public import K3Atoms.QuantumPeriods

/-!
# Periods: exact forms integrate to zero, and the `Z₂`, `Z₄` reductions over closed paths

Supports, in arXiv:2608.12191 (v3), §`subsec:det-qp`: eq. `eq:det-Z2red` and the `Z₄` reduction,
which pass from the Griffiths–Dwork certificates (`QuantumPeriods.Z2_certificate`,
`QuantumPeriods.Z4_certificate`) to periods by "exact forms have zero periods".

Here `y` is any holomorphic branch of `√Q`, `Q = x³ + ax + b`, on an open set `U ⊆ ℂ`
(`y² = Q`, `y ≠ 0` on `U`); for instance a neighbourhood of a loop encircling two branch
points, along which `√Q` returns to itself. This is the only place where the choice of cycles
enters: a cycle of `E_{a,b}` that projects to a closed `C¹` path in such a `U` is covered.

## Main definitions

* `Branch`: a holomorphic branch of `√Q` on an open set;
* `ClosedPath`: a closed `C¹` path in `U`; `pathIntegral`: the integral of `f(z) dz` along it.

## Main results

* `Branch.principal`: the principal branch `Q^{1/2}` where `Q(z) ∉ (−∞, 0]` (non-vacuity);
* `deriv_branch`: `y′ = Q′/(2y)` on `U`;
* `hasDerivAt_div_pow_branch`: `d/dz (N/y^{n+1}) = gdOp_{n+1}(N)/y^{n+3}` (the complex version of
  `QuantumPeriods.hasDerivAt_div_sqrt_pow`);
* `Z2_exact_form_C`, `Z4_exact_form_C`: `Δ s₂ = (α₂ + β₂z)/y + d/dz(P₂/y³)` and
  `Δ³ s₄ = (α₄ + β₄z)/y + d/dz(P₄/y⁹)` on `U`, with `s_n = N_n/y^{3n−1}`;
* `integral_exact_closed`: `∫_γ F′(z) dz = 0` along a closed `C¹` path in `U` (fundamental theorem
  of calculus along the path);
* `Z2_period`, `Z4_period`: for every closed `C¹` path `γ` in `U`,
  `Δ ∮_γ s₂ dz = α₂ ∮_γ dz/y + β₂ ∮_γ z dz/y` and
  `Δ³ ∮_γ s₄ dz = α₄ ∮_γ dz/y + β₄ ∮_γ z dz/y` (coefficient `2457`).

The identification of these periods with `A`, `B` on explicit cycles (as real integrals over the
segments), and `A = 2∂_b Z₀`, `B = 2∂_a Z₀`, are in `K3Atoms.PeriodLink`.

## Implementation notes

Not formalised: the
homology of the elliptic curve (that the two cycles form a basis).

## References

* arXiv:2608.12191 (v3), §`subsec:det-qp`, eq. `eq:det-Z2red`.
-/

@[expose] public section

namespace K3Atoms.Periods

open Polynomial QuantumPeriods Set Filter Topology

/-- A holomorphic branch of `√Q` on an open set `U`. -/
structure Branch (Q : ℂ[X]) (U : Set ℂ) where
  /-- The branch `y` of `√Q`. -/
  y : ℂ → ℂ
  /-- The derivative `y′` of the branch. -/
  y' : ℂ → ℂ
  isOpen : IsOpen U
  hasDerivAt : ∀ z ∈ U, HasDerivAt y (y' z) z
  sq : ∀ z ∈ U, y z ^ 2 = Q.eval z
  ne_zero : ∀ z ∈ U, y z ≠ 0

/-- Non-vacuity of `Branch`: the principal branch `y = Q^{1/2}` on the open set where
`Q(z)` lies in the slit plane `ℂ ∖ (−∞, 0]`. -/
noncomputable def Branch.principal (Q : ℂ[X]) :
    Branch Q {z | Q.eval z ∈ Complex.slitPlane} where
  y z := Q.eval z ^ (2⁻¹ : ℂ)
  y' z := (2⁻¹ : ℂ) * Q.eval z ^ ((2⁻¹ : ℂ) - 1) * (derivative Q).eval z
  isOpen := Complex.isOpen_slitPlane.preimage Q.continuous
  hasDerivAt z hz := by
    have := (Q.hasDerivAt z).cpow_const (c := (2⁻¹ : ℂ)) hz
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  sq z _ := by simp
  ne_zero z hz h0 := by
    rw [Complex.cpow_eq_zero_iff] at h0
    exact Complex.slitPlane_ne_zero hz h0.1

variable {Q : ℂ[X]} {U : Set ℂ} (B : Branch Q U)

/-- `y′ = Q′/(2y)` on `U`. -/
theorem deriv_branch {z : ℂ} (hz : z ∈ U) : B.y' z = (derivative Q).eval z / (2 * B.y z) := by
  have h1 : HasDerivAt (fun w ↦ B.y w ^ 2) (↑2 * B.y z ^ (2 - 1) * B.y' z) z :=
    (B.hasDerivAt z hz).pow 2
  have h2 : HasDerivAt (fun w ↦ B.y w ^ 2) ((derivative Q).eval z) z := by
    apply (Q.hasDerivAt z).congr_of_eventuallyEq
    filter_upwards [B.isOpen.mem_nhds hz] with w hw
    exact B.sq w hw
  have h := h1.unique h2
  have hy := B.ne_zero z hz
  field_simp
  rw [← h]; push_cast; ring

/-- `d/dz (N / y^{n+1}) = gdOp_{n+1}(N) / y^{n+3}` on `U`. -/
theorem hasDerivAt_div_pow_branch (a b : ℂ) (hQ : Q = cubic a b) (N : ℂ[X]) (n : ℕ)
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w ↦ N.eval w / B.y w ^ (n + 1))
      ((gdOp a b ((n + 1 : ℕ) : ℂ) N).eval z / B.y z ^ (n + 3)) z := by
  have hy := B.ne_zero z hz
  have h := (N.hasDerivAt z).div ((B.hasDerivAt z hz).pow (n + 1)) (pow_ne_zero _ hy)
  simp only [Pi.pow_apply, Nat.add_sub_cancel] at h
  convert h using 1
  rw [deriv_branch B hz]
  have hsq := B.sq z hz
  subst hQ
  simp only [gdOp, eval_sub, eval_mul, eval_C]
  rw [← hsq]
  field_simp
  push_cast
  ring

/-- `Δ s₂ = (α₂ + β₂z)/y + gdOp₃(P₂)/y⁵` on `U` (the integrand of the exact part is the derivative
of `P₂/y³`).

v3: eq:det-Z2red, l. 4728; l. 4735–4738 -/
theorem Z2_exact_form_C (a b : ℂ) (hQ : Q = cubic a b) {z : ℂ} (hz : z ∈ U) :
    disc a b * ((N2 a b).eval z / B.y z ^ 5)
      = (alpha2 a b + beta2 a b * z) / B.y z + (gdOp a b 3 (P2 a b)).eval z / B.y z ^ 5 := by
  have hc := congrArg (eval z) (Z2_certificate a b)
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow] at hc
  have hy := B.ne_zero z hz
  have hsq := B.sq z hz
  subst hQ
  rw [← hsq] at hc
  field_simp
  linear_combination hc

/-- `Δ³ s₄ = (α₄ + β₄z)/y + gdOp₉(P₄)/y¹¹` on `U`.

v3: l. 4735–4738; l. 5258–5262 -/
theorem Z4_exact_form_C (a b : ℂ) (hQ : Q = cubic a b) {z : ℂ} (hz : z ∈ U) :
    disc a b ^ 3 * ((N4 a b).eval z / B.y z ^ 11)
      = (alpha4 a b + beta4 a b * z) / B.y z + (gdOp a b 9 (P4 a b)).eval z / B.y z ^ 11 := by
  have hc := congrArg (eval z) (Z4_certificate a b)
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow] at hc
  have hy := B.ne_zero z hz
  have hsq := B.sq z hz
  subst hQ
  rw [← hsq] at hc
  field_simp
  linear_combination hc

/-! ### Exact forms have zero periods -/

/-- A closed `C¹` path `γ : [t₀, t₁] → U` (with `HasDerivAt` at every point of the closed interval,
so `γ` is defined slightly beyond it). -/
structure ClosedPath (U : Set ℂ) where
  /-- The path `γ`. -/
  γ : ℝ → ℂ
  /-- The derivative `γ′`. -/
  γ' : ℝ → ℂ
  /-- The initial parameter. -/
  t₀ : ℝ
  /-- The final parameter. -/
  t₁ : ℝ
  le : t₀ ≤ t₁
  mem : ∀ t ∈ Icc t₀ t₁, γ t ∈ U
  hasDerivAt : ∀ t ∈ Icc t₀ t₁, HasDerivAt γ (γ' t) t
  cont' : ContinuousOn γ' (Icc t₀ t₁)
  closed : γ t₀ = γ t₁

/-- The integral of `f(z) dz` along a path. -/
noncomputable def pathIntegral (c : ClosedPath U) (f : ℂ → ℂ) : ℂ :=
  ∫ t in c.t₀..c.t₁, f (c.γ t) * c.γ' t

theorem continuousOn_comp (c : ClosedPath U) {f : ℂ → ℂ} (hf : ContinuousOn f U) :
    ContinuousOn (fun t ↦ f (c.γ t) * c.γ' t) (Icc c.t₀ c.t₁) := by
  have hγ : ContinuousOn c.γ (Icc c.t₀ c.t₁) := fun t ht ↦
    (c.hasDerivAt t ht).continuousAt.continuousWithinAt
  exact (hf.comp hγ c.mem).mul c.cont'

theorem intervalIntegrable_comp (c : ClosedPath U) {f : ℂ → ℂ} (hf : ContinuousOn f U) :
    IntervalIntegrable (fun t ↦ f (c.γ t) * c.γ' t) MeasureTheory.volume c.t₀ c.t₁ :=
  (continuousOn_comp c hf).intervalIntegrable_of_Icc c.le

/-- **Exact forms have zero periods.** If `F′ = f` on `U` with `f` continuous, then
`∮_γ f(z) dz = 0` for every closed `C¹` path in `U`. -/
theorem integral_exact_closed (c : ClosedPath U) {F f : ℂ → ℂ}
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) (hf : ContinuousOn f U) : pathIntegral c f = 0 := by
  have hderiv : ∀ t ∈ uIcc c.t₀ c.t₁, HasDerivAt (fun t ↦ F (c.γ t)) (f (c.γ t) * c.γ' t) t := by
    intro t ht
    rw [uIcc_of_le c.le] at ht
    exact (hF _ (c.mem t ht)).comp t (c.hasDerivAt t ht)
  rw [pathIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_comp c hf), c.closed, sub_self]

theorem pathIntegral_add (c : ClosedPath U) {f g : ℂ → ℂ} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) :
    pathIntegral c (fun z ↦ f z + g z) = pathIntegral c f + pathIntegral c g := by
  simp only [pathIntegral, add_mul]
  exact intervalIntegral.integral_add (intervalIntegrable_comp c hf) (intervalIntegrable_comp c hg)

theorem pathIntegral_const_mul (c : ClosedPath U) (k : ℂ) (f : ℂ → ℂ) :
    pathIntegral c (fun z ↦ k * f z) = k * pathIntegral c f := by
  simp only [pathIntegral, mul_assoc]
  exact intervalIntegral.integral_const_mul k _

theorem continuousOn_y : ContinuousOn B.y U := fun z hz ↦
  (B.hasDerivAt z hz).continuousAt.continuousWithinAt

theorem continuousOn_poly_div (N : ℂ[X]) (e : ℕ) :
    ContinuousOn (fun z ↦ N.eval z / B.y z ^ e) U :=
  (N.continuous.continuousOn).div ((continuousOn_y B).pow e)
    fun z hz ↦ pow_ne_zero _ (B.ne_zero z hz)

/-- The general reduction: if `k s = (α + βz)/y + d/dz(P/y^{n+1})` on `U`, then
`k ∮ s = α ∮ dz/y + β ∮ z dz/y`. -/
theorem period_reduction (a b : ℂ) (hQ : Q = cubic a b) (c : ClosedPath U) (k α β : ℂ)
    (N P : ℂ[X]) (e n : ℕ)
    (hform : ∀ z ∈ U, k * (N.eval z / B.y z ^ e)
      = (α + β * z) / B.y z + (gdOp a b ((n + 1 : ℕ) : ℂ) P).eval z / B.y z ^ (n + 3)) :
    k * pathIntegral c (fun z ↦ N.eval z / B.y z ^ e)
      = α * pathIntegral c (fun z ↦ 1 / B.y z) + β * pathIntegral c (fun z ↦ z / B.y z) := by
  have hcont1 : ContinuousOn (fun z ↦ 1 / B.y z) U :=
    continuousOn_const.div (continuousOn_y B) B.ne_zero
  have hcontz : ContinuousOn (fun z ↦ z / B.y z) U :=
    continuousOn_id.div (continuousOn_y B) B.ne_zero
  have hcontd := continuousOn_poly_div B (gdOp a b ((n + 1 : ℕ) : ℂ) P) (n + 3)
  have hexact : pathIntegral c (fun z ↦ (gdOp a b ((n + 1 : ℕ) : ℂ) P).eval z / B.y z ^ (n + 3))
      = 0 :=
    integral_exact_closed c (fun z hz ↦ hasDerivAt_div_pow_branch B a b hQ P n hz) hcontd
  rw [← pathIntegral_const_mul, ← pathIntegral_const_mul, ← pathIntegral_const_mul]
  have hcongr : pathIntegral c (fun z ↦ k * (N.eval z / B.y z ^ e)) =
      pathIntegral c (fun z ↦ (α * (1 / B.y z) + β * (z / B.y z)) +
        (gdOp a b ((n + 1 : ℕ) : ℂ) P).eval z / B.y z ^ (n + 3)) := by
    simp only [pathIntegral]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le c.le] at ht
    simp only
    rw [hform _ (c.mem t ht)]
    field_simp
  have hA : ContinuousOn (fun z ↦ α * (1 / B.y z)) U := continuousOn_const.mul hcont1
  have hB : ContinuousOn (fun z ↦ β * (z / B.y z)) U := continuousOn_const.mul hcontz
  have hAB : ContinuousOn (fun z ↦ α * (1 / B.y z) + β * (z / B.y z)) U := hA.add hB
  rw [hcongr, pathIntegral_add c hAB hcontd, hexact, add_zero, pathIntegral_add c hA hB]

/-- **eq. `eq:det-Z2red` over closed paths.** `Δ ∮_γ s₂ dz = α₂ ∮_γ dz/y + β₂ ∮_γ z dz/y`, with
`α₂ = a²/4`, `β₂ = −9b/8` and `s₂ = N₂/y⁵`.

v3: eq:det-Z2red, l. 4728 -/
theorem Z2_period (a b : ℂ) (hQ : Q = cubic a b) (c : ClosedPath U) :
    disc a b * pathIntegral c (fun z ↦ (N2 a b).eval z / B.y z ^ 5)
      = alpha2 a b * pathIntegral c (fun z ↦ 1 / B.y z)
        + beta2 a b * pathIntegral c (fun z ↦ z / B.y z) :=
  period_reduction B a b hQ c _ _ _ (N2 a b) (P2 a b) 5 2 fun z hz ↦ by
    rw [Z2_exact_form_C B a b hQ hz]; norm_num

/-- **The `Z₄` reduction over closed paths** (coefficient `2457`):
`Δ³ ∮_γ s₄ dz = α₄ ∮_γ dz/y + β₄ ∮_γ z dz/y`, with `s₄ = N₄/y¹¹`.

v3: l. 4735–4738; l. 5258–5262 -/
theorem Z4_period (a b : ℂ) (hQ : Q = cubic a b) (c : ClosedPath U) :
    disc a b ^ 3 * pathIntegral c (fun z ↦ (N4 a b).eval z / B.y z ^ 11)
      = alpha4 a b * pathIntegral c (fun z ↦ 1 / B.y z)
        + beta4 a b * pathIntegral c (fun z ↦ z / B.y z) :=
  period_reduction B a b hQ c _ _ _ (N4 a b) (P4 a b) 11 8 fun z hz ↦ by
    rw [Z4_exact_form_C B a b hQ hz]; norm_num

/-- **The symmetric slice at the level of periods**: for `Q = x³ + ax` (`b = 0`, `a ≠ 0`),
`∮_γ s₂ dz = A(γ)/(16a)`, for any branch and closed path (from `Z2_period` and
`QuantumPeriods.Z2_symmetric_slice`).

v3: l. 4796; l. 5272–5274 -/
theorem Z2_slice_period {a : ℂ} (ha : a ≠ 0) (hQ : Q = cubic a 0) (c : ClosedPath U) :
    pathIntegral c (fun z ↦ (N2 a 0).eval z / B.y z ^ 5)
      = pathIntegral c (fun z ↦ 1 / B.y z) / (16 * a) := by
  have hd : disc a (0 : ℂ) ≠ 0 := by simp [disc, ha]
  have h := Z2_period B a 0 hQ c
  obtain ⟨h1, h2⟩ := Z2_symmetric_slice a ha
  rw [div_eq_iff hd] at h1 h2
  rw [h1, h2] at h
  apply mul_left_cancel₀ hd
  rw [h]; ring

/-- **The symmetric slice of the `Z₄` reduction at the level of periods**: for `Q = x³ + ax`
(`b = 0`, `a ≠ 0`), `∮_γ s₄ dz = −(1617/5120) a^{−4} B(γ)`, for any branch and closed path (from
`Z4_period` and `QuantumPeriods.Z4_symmetric_slice`). This is the period formula that v3 states
as machine-checked.

v3: l. 4796; l. 5272–5274 -/
theorem Z4_slice_period {a : ℂ} (ha : a ≠ 0) (hQ : Q = cubic a 0) (c : ClosedPath U) :
    pathIntegral c (fun z ↦ (N4 a 0).eval z / B.y z ^ 11)
      = -(1617 / 5120) / a ^ 4 * pathIntegral c (fun z ↦ z / B.y z) := by
  have hd : disc a (0 : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ (by simp [disc, ha])
  have h := Z4_period B a 0 hQ c
  obtain ⟨h1, h2⟩ := Z4_symmetric_slice a ha
  rw [div_eq_iff hd] at h1 h2
  rw [h1, h2] at h
  apply mul_left_cancel₀ hd
  rw [h]; ring

end K3Atoms.Periods
