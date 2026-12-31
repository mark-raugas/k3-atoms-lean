module

public import Mathlib

/-!
# Orders of the wall splitting (App. `app:eps`)

Supports, in arXiv:2608.12191 (v3), the last part of the wall-splitting paragraph of App.
`app:eps` (v3: app:eps, l. 6640) (and its summary after Prop. `prop:prod-entry`): the separation
`τ₀(ψ + ε/2) − τ₀(ψ)` of the two double walls is `O(ε)`, and `O(ε²)` at `cos θ = 0`, where
`τ₀` is stationary because `τ₀(π − ψ) = τ₀(ψ)` (Lemma `lem:gap-monotone`; in Lean
`GapMonotone.gap_eq_of_reflect`).

## Main results

Stated for any function `τ₀` of the angle:

* `separation_isBigO`: if `τ₀` is differentiable at `ψ`, the separation is `O(ε)`;
* `deriv_zero_of_symm`: if `τ₀(π − ψ) = τ₀(ψ)` and `τ₀` is differentiable at `π/2`, then
  `τ₀′(π/2) = 0`;
* `isBigO_sq_of_deriv_zero`: if `f` is differentiable near `x₀`, `f′` is differentiable at `x₀` and
  `f′(x₀) = 0`, then `f(x) − f(x₀) = O((x − x₀)²)` (mean value theorem; the
  `O` companion of `Convex.isLittleO_pow_succ_real`);
* `separation_isBigO_sq`: at `ψ = π/2` the separation is `O(ε²)`.

## Implementation notes

Not formalised: the smoothness of `τ₀` in `ψ` (implicit function theorem for the real-analytic
gap `g(τ, ψ)` at the transversal crossing), and the nonvanishing of the separation for small
`ε ≠ 0` (the paper's "by analyticity").

## References

* arXiv:2608.12191 (v3), App. `app:eps`, Prop. `prop:prod-entry`, Lemma `lem:gap-monotone`
-/

@[expose] public section

namespace K3Atoms.WallSplitting

open Filter Topology Asymptotics Set
open scoped Real

/-- **The separation is `O(ε)`.**

v3: l. 2236–2237; l. 6695–6696 -/
theorem separation_isBigO {τ₀ : ℝ → ℝ} {ψ d : ℝ} (h : HasDerivAt τ₀ d ψ) :
    (fun ε ↦ τ₀ (ψ + ε / 2) - τ₀ ψ) =O[𝓝 0] fun ε ↦ ε := by
  have h1 := h.isBigO_sub
  have ht : Tendsto (fun ε : ℝ ↦ ψ + ε / 2) (𝓝 0) (𝓝 ψ) := by
    have : Continuous fun ε : ℝ ↦ ψ + ε / 2 := by fun_prop
    simpa using this.tendsto 0
  have h2 := h1.comp_tendsto ht
  refine h2.trans ?_
  refine IsBigO.of_bound (1 / 2) (Eventually.of_forall fun ε ↦ ?_)
  simp only [Function.comp_apply, add_sub_cancel_left, Real.norm_eq_abs, abs_div]
  norm_num
  linarith [abs_nonneg ε]

/-- **`τ₀` is stationary at `π/2`** under the reflection symmetry `τ₀(π − ψ) = τ₀(ψ)`.

v3-note: `τ₀(π − ψ) = τ₀(ψ)` is assumed for all real `ψ` (harmless: a symmetric extension exists and
the conclusion is local at `π/2`); smoothness of `τ₀` is an input, as in the paper.

v3: l. 2239–2240; l. 6697–6698 -/
theorem deriv_zero_of_symm {τ₀ : ℝ → ℝ} {d : ℝ} (hsym : ∀ ψ, τ₀ (π - ψ) = τ₀ ψ)
    (h : HasDerivAt τ₀ d (π / 2)) : d = 0 := by
  have h1 : HasDerivAt (fun ψ ↦ τ₀ (π - ψ)) (-d) (π / 2) := by
    have hc : HasDerivAt (fun ψ : ℝ ↦ π - ψ) (-1) (π / 2) := by
      simpa using (hasDerivAt_id (π / 2)).const_sub π
    have h' : HasDerivAt τ₀ d (π - π / 2) := by
      rwa [show π - π / 2 = π / 2 by ring]
    have := h'.comp (π / 2) hc
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun ψ ↦ τ₀ (π - ψ)) d (π / 2) := by
    have : (fun ψ ↦ τ₀ (π - ψ)) = τ₀ := funext hsym
    rw [this]; exact h
  have := h1.unique h2
  linarith

/-- **Second-order vanishing.** If `f` has derivative `f′ x` at every `x` near `x₀`, `f′` is
differentiable at `x₀` and `f′(x₀) = 0`, then `f(x) − f(x₀) = O((x − x₀)²)` as `x → x₀`. -/
theorem isBigO_sq_of_deriv_zero {f f' : ℝ → ℝ} {x₀ c : ℝ}
    (hf : ∀ᶠ x in 𝓝 x₀, HasDerivAt f (f' x) x) (hf' : HasDerivAt f' c x₀) (h0 : f' x₀ = 0) :
    (fun x ↦ f x - f x₀) =O[𝓝 x₀] fun x ↦ (x - x₀) ^ 2 := by
  obtain ⟨C, hC, hO⟩ := hf'.isBigO_sub.exists_pos
  have hb := hO.bound
  simp only [h0, sub_zero] at hb
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hb.and hf)
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
  set ρ := ‖x - x₀‖
  have hρ : ρ < r := by simpa [ρ, dist_eq_norm] using hx
  have hsub : Metric.closedBall x₀ ρ ⊆ Metric.ball x₀ r := Metric.closedBall_subset_ball hρ
  have hderiv : ∀ y ∈ Metric.closedBall x₀ ρ,
      HasDerivWithinAt f (f' y) (Metric.closedBall x₀ ρ) y :=
    fun y hy ↦ (hball y (hsub hy)).2.hasDerivWithinAt
  have hbound : ∀ y ∈ Metric.closedBall x₀ ρ, ‖f' y‖ ≤ C * ρ := by
    intro y hy
    refine (hball y (hsub hy)).1.trans ?_
    gcongr
    simpa [dist_eq_norm] using hy
  have hx₀ : x₀ ∈ Metric.closedBall x₀ ρ := Metric.mem_closedBall_self (norm_nonneg _)
  have hxm : x ∈ Metric.closedBall x₀ ρ := by simp [ρ, dist_eq_norm]
  have := (convex_closedBall x₀ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hx₀ hxm
  calc ‖f x - f x₀‖ ≤ C * ρ * ‖x - x₀‖ := this
    _ = C * ‖(x - x₀) ^ 2‖ := by simp only [ρ, norm_pow]; ring

/-- **At `cos θ = 0` the separation is `O(ε²)`**: if `τ₀(π − ψ) = τ₀(ψ)`, `τ₀` is differentiable
near `π/2` and `τ₀′` is differentiable at `π/2`, then `τ₀(π/2 + ε/2) − τ₀(π/2) = O(ε²)`.

v3-note: `τ₀(π − ψ) = τ₀(ψ)` is assumed for all real `ψ` (harmless: a symmetric extension exists and
the conclusion is local at `π/2`); smoothness of `τ₀` is an input, as in the paper.

v3: l. 2239–2240; l. 6695–6698 -/
theorem separation_isBigO_sq {τ₀ τ₀' : ℝ → ℝ} {c : ℝ} (hsym : ∀ ψ, τ₀ (π - ψ) = τ₀ ψ)
    (hd : ∀ᶠ ψ in 𝓝 (π / 2), HasDerivAt τ₀ (τ₀' ψ) ψ) (hd' : HasDerivAt τ₀' c (π / 2)) :
    (fun ε ↦ τ₀ (π / 2 + ε / 2) - τ₀ (π / 2)) =O[𝓝 0] fun ε ↦ ε ^ 2 := by
  have h0 : τ₀' (π / 2) = 0 := deriv_zero_of_symm hsym hd.self_of_nhds
  have h1 := isBigO_sq_of_deriv_zero hd hd' h0
  have ht : Tendsto (fun ε : ℝ ↦ π / 2 + ε / 2) (𝓝 0) (𝓝 (π / 2)) := by
    have : Continuous fun ε : ℝ ↦ π / 2 + ε / 2 := by fun_prop
    simpa using this.tendsto 0
  refine (h1.comp_tendsto ht).trans ?_
  refine IsBigO.of_bound (1 / 4) (Eventually.of_forall fun ε ↦ ?_)
  simp only [Function.comp_apply, add_sub_cancel_left, norm_pow, Real.norm_eq_abs, abs_div]
  norm_num
  rw [div_pow]; norm_num; linarith

end K3Atoms.WallSplitting
