module

public import Mathlib
public import K3Atoms.LevinSector
public import K3Atoms.LevinSingleRay

/-!
# `ρ`-trigonometric convexity of the growth indicator, and the indicator on the zero ray

Part of the Levin growth theory (Levin, Ch. I §§15–16), for the
input of Lemma `lem:det-tworay` (v3: lem:det-tworay, l. 5470; l. 5493–5499).

## Main results

* `indicator_le_trigFun`: if the indicator `h` of an entire function of order
  `< π / (θ₂ − θ₁)` lies strictly below a `ρ`-trigonometric function `H` at `θ₁` and `θ₂`, with
  `ρ (θ₂ − θ₁) < π`, then `h ≤ H` on `[θ₁, θ₂]`.
* `indicator_le_interp` (**`ρ`-trigonometric convexity**): if `h(θ₁) ≤ a₁` and `h(θ₂) ≤ a₂`
  (reals), then `h(θ) sin ρ(θ₂ − θ₁) ≤ a₁ sin ρ(θ₂ − θ) + a₂ sin ρ(θ − θ₁)` for
  `θ₁ ≤ θ ≤ θ₂`; with `aᵢ = h(θᵢ)` this is Levin's inequality.
* `indicator_le_of_norm_le`: finite type `‖f z‖ ≤ exp (K (1 + ‖z‖^ρ))` gives `h ≤ K`.
* `continuous_toReal_indicator`: for `f` of finite type with finite indicator, `θ ↦ h(θ)` is
  continuous (squeezed between two `ρ`-trigonometric functions at each point).
* `eq_zero_of_indicator_eq_bot`: for `f` of finite type, `h(θ₀) = ⊥` at one `θ₀` forces `f = 0`
  (`h ≡ ⊥` by convexity, then `f` is bounded by the sector bounds, and Liouville);
  `continuous_toReal_indicator_of_ne_zero`: the indicator of a nonzero entire function of finite
  type is a continuous real function.
* `norm_rayProduct_le`: the genus-one ray product has order at most two,
  `‖P(z)‖ ≤ exp (K (1 + ‖z‖²))`.
* `indicator_rayProduct_self`: **the indicator of the single-ray product on the zero ray** is
  Levin's `h_ψ(ψ)`, for `1 < ρ < 2` and zeros of regular density, used by
  `K3Atoms.DetTwoRay.single_ray`.

## Implementation notes

Everything is proved outright (no hypotheses beyond the stated ones). The convexity comes from
the sector Phragmén–Lindelöf bound `K3Atoms.LevinSector.norm_le_mul_exp_trigFun_of_sector` applied
with the a priori order `σ`; only `σ (θ₂ − θ₁) < π` is needed, not finite type.

On the zero ray: the a priori order `2` of the ray product makes the convexity available in
sectors of opening `< π/2` about the ray, where the indicator is known off the ray
(`K3Atoms.LevinSingleRay.indicator_rayProduct`). The symmetric sector `[ψ − δ, ψ + δ]` bounds
`h(ψ)` above by `h_ψ(ψ ± δ) / cos ρδ → h_ψ(ψ)`; the sector `[ψ, ψ + π/8]` bounds it below, since
`h(ψ) ≤ L` would give `h_ψ(ψ + ε) ≤ (L sin ρ(π/8 − ε) + h_ψ(ψ + π/8) sin ρε) / sin (ρπ/8)`, and
`ε → 0` gives `h_ψ(ψ) ≤ L`. A Tau Ceti module (apart from the ray product).

## References

* B. Ja. Levin, *Distribution of zeros of entire functions*, Ch. I §§15–16.
-/

@[expose] public section

namespace K3Atoms.LevinIndicator

open Complex Filter Topology
open Set (Icc Ioo Ioi)
open K3Atoms.DetTwoRay K3Atoms.LevinSector

/-! ### Upper bounds for the indicator -/

/-- Below a strict upper bound for the indicator, `‖f(r e^{iθ})‖ ≤ exp (r^ρ T)` for large `r`. -/
theorem eventually_norm_le_of_indicator_lt {f : ℂ → ℂ} {ρ θ T : ℝ}
    (h : indicator f ρ θ < T) :
    ∀ᶠ r : ℝ in atTop, ‖f (r * exp (θ * I))‖ ≤ Real.exp (r ^ ρ * T) := by
  unfold indicator at h
  filter_upwards [eventually_lt_of_limsup_lt h, eventually_gt_atTop 0] with r hr hr0
  by_cases hf : f (r * exp (θ * I)) = 0
  · rw [hf, norm_zero]; positivity
  · simp only [hf, ↓reduceIte] at hr
    rw [EReal.coe_lt_coe_iff, div_lt_iff₀ (Real.rpow_pos_of_pos hr0 ρ)] at hr
    rw [← Real.exp_log (norm_pos_iff.2 hf)]
    exact Real.exp_le_exp.2 (by linarith)

/-- A bound `‖f(r e^{iθ})‖ ≤ C exp (r^ρ T)` for large `r` gives `h(θ) ≤ T`. -/
theorem indicator_le_of_eventually_norm_le {f : ℂ → ℂ} {ρ θ C T : ℝ} (hρ : 0 < ρ) (hC : 0 < C)
    (h : ∀ᶠ r : ℝ in atTop, ‖f (r * exp (θ * I))‖ ≤ C * Real.exp (r ^ ρ * T)) :
    indicator f ρ θ ≤ T := by
  unfold indicator
  have hlim : Tendsto (fun r : ℝ ↦ ((Real.log C / r ^ ρ + T : ℝ) : EReal)) atTop
      (𝓝 (T : EReal)) := by
    have : Tendsto (fun r : ℝ ↦ Real.log C / r ^ ρ + T) atTop (𝓝 (0 + T)) :=
      (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hρ)).add_const T
    rw [zero_add] at this
    exact (continuous_coe_real_ereal.tendsto T).comp this
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [h, eventually_gt_atTop 0] with r hr hr0
  split_ifs with hf
  · exact bot_le
  · rw [EReal.coe_le_coe_iff]
    have hpos : 0 < r ^ ρ := Real.rpow_pos_of_pos hr0 ρ
    have := Real.log_le_log (norm_pos_iff.2 hf) hr
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    rw [div_add' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
    linarith

/-- **Finite type bounds the indicator**: if `‖f z‖ ≤ exp (K (1 + ‖z‖^ρ))`, `ρ > 0`, then
`h(θ) ≤ K` for every `θ`; in particular `h < ⊤`. -/
theorem indicator_le_of_norm_le {f : ℂ → ℂ} {ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ ρ))) (θ : ℝ) : indicator f ρ θ ≤ K := by
  refine indicator_le_of_eventually_norm_le hρ (Real.exp_pos K)
    ((eventually_gt_atTop 0).mono fun r hr ↦ ?_)
  refine (hK _).trans_eq ?_
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr.le, ← Real.exp_add]
  ring_nf

/-- **A uniform bound under a `ρ`-trigonometric majorant**: let `f` be entire with
`‖f z‖ ≤ exp (K (1 + ‖z‖^σ))`, `θ₁ < θ₂`, `σ (θ₂ − θ₁) < π`, `0 < ρ`, `ρ (θ₂ − θ₁) < π`, and
`H = trigFun ρ Λ`. If `h(θᵢ) < H(θᵢ)` at both ends, then `‖f(r e^{iθ})‖ ≤ C exp (r^ρ H(θ))` for
some `C > 0`, all `r > 0` and `θ₁ ≤ θ ≤ θ₂`. -/
theorem exists_norm_le_of_indicator_lt {f : ℂ → ℂ} (hf : Differentiable ℂ f) {θ₁ θ₂ σ ρ K : ℝ}
    (hθ : θ₁ < θ₂) (hσ : 0 ≤ σ) (hσπ : σ * (θ₂ - θ₁) < Real.pi) (hρ : 0 < ρ)
    (hρπ : ρ * (θ₂ - θ₁) < Real.pi) (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ σ))) {Λ : ℂ}
    (h₁ : indicator f ρ θ₁ < trigFun ρ Λ θ₁) (h₂ : indicator f ρ θ₂ < trigFun ρ Λ θ₂) :
    ∃ C, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ θ ∈ Icc θ₁ θ₂,
      ‖f (r * exp (θ * I))‖ ≤ C * Real.exp (r ^ ρ * trigFun ρ Λ θ) := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (eventually_norm_le_of_indicator_lt h₁)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 (eventually_norm_le_of_indicator_lt h₂)
  set R := max (max R₁ R₂) 1
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hR0.le))
  set C := max 1 (M * Real.exp (‖Λ‖ * R ^ ρ))
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hedge : ∀ θᵢ Rᵢ : ℝ, Rᵢ ≤ R →
      (∀ r, Rᵢ ≤ r → ‖f (r * exp (θᵢ * I))‖ ≤ Real.exp (r ^ ρ * trigFun ρ Λ θᵢ)) →
      ∀ r : ℝ, 0 < r → ‖f (r * exp (θᵢ * I))‖ ≤ C * Real.exp (r ^ ρ * trigFun ρ Λ θᵢ) := by
    intro θᵢ Rᵢ hRᵢ hi r hr
    rcases le_or_gt R r with hRr | hRr
    · exact (hi r (hRᵢ.trans hRr)).trans (le_mul_of_one_le_left (Real.exp_pos _).le
        (le_max_left _ _))
    · have hz : ‖(r : ℂ) * exp (θᵢ * I)‖ ≤ R := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr.le]
        exact hRr.le
      have h1 := hM _ (mem_closedBall_zero_iff.2 hz)
      have hT := abs_trigFun_le ρ Λ θᵢ
      have hrR : r ^ ρ ≤ R ^ ρ := Real.rpow_le_rpow hr.le hRr.le hρ.le
      have hexp : 0 ≤ ‖Λ‖ * R ^ ρ + r ^ ρ * trigFun ρ Λ θᵢ := by
        have h0 : 0 ≤ r ^ ρ := Real.rpow_nonneg hr.le ρ
        nlinarith [neg_abs_le (trigFun ρ Λ θᵢ), norm_nonneg Λ]
      calc ‖f (r * exp (θᵢ * I))‖ ≤ M * 1 := by rw [mul_one]; exact h1
        _ ≤ M * Real.exp (‖Λ‖ * R ^ ρ + r ^ ρ * trigFun ρ Λ θᵢ) := by
          gcongr; exact Real.one_le_exp hexp
        _ = M * Real.exp (‖Λ‖ * R ^ ρ) * Real.exp (r ^ ρ * trigFun ρ Λ θᵢ) := by
          rw [Real.exp_add, mul_assoc]
        _ ≤ C * Real.exp (r ^ ρ * trigFun ρ Λ θᵢ) := by gcongr; exact le_max_right _ _
  exact ⟨C, hC, fun r hr θ hθ' ↦ norm_le_mul_exp_trigFun_of_sector hf hθ hσ hσπ hρ.le hρπ hK Λ
    (hedge θ₁ R₁ ((le_max_left _ _).trans (le_max_left _ _)) hR₁)
    (hedge θ₂ R₂ ((le_max_right _ _).trans (le_max_left _ _)) hR₂) hr hθ'⟩


/-- **The indicator under a `ρ`-trigonometric majorant** (Levin, Ch. I §16): let `f` be entire
with `‖f z‖ ≤ exp (K (1 + ‖z‖^σ))`, `θ₁ < θ₂`, `σ (θ₂ − θ₁) < π`, `0 < ρ`, `ρ (θ₂ − θ₁) < π`,
and `H = trigFun ρ Λ`. If `h(θᵢ) < H(θᵢ)` at both ends, then `h ≤ H` on `[θ₁, θ₂]`. -/
theorem indicator_le_trigFun {f : ℂ → ℂ} (hf : Differentiable ℂ f) {θ₁ θ₂ σ ρ K : ℝ}
    (hθ : θ₁ < θ₂) (hσ : 0 ≤ σ) (hσπ : σ * (θ₂ - θ₁) < Real.pi) (hρ : 0 < ρ)
    (hρπ : ρ * (θ₂ - θ₁) < Real.pi) (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ σ))) {Λ : ℂ}
    (h₁ : indicator f ρ θ₁ < trigFun ρ Λ θ₁) (h₂ : indicator f ρ θ₂ < trigFun ρ Λ θ₂)
    {θ : ℝ} (hθ' : θ ∈ Icc θ₁ θ₂) : indicator f ρ θ ≤ trigFun ρ Λ θ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_le_of_indicator_lt hf hθ hσ hσπ hρ hρπ hK h₁ h₂
  exact indicator_le_of_eventually_norm_le hρ hC
    ((eventually_gt_atTop 0).mono fun r hr ↦ hb r hr θ hθ')

/-- **`ρ`-trigonometric convexity of the indicator** (Levin, Ch. I §16): let `f` be entire with
`‖f z‖ ≤ exp (K (1 + ‖z‖^σ))`, `θ₁ < θ₂`, `σ (θ₂ − θ₁) < π`, `0 < ρ`, `ρ (θ₂ − θ₁) < π`. If
`h(θ₁) ≤ a₁` and `h(θ₂) ≤ a₂`, then for `θ₁ ≤ θ ≤ θ₂`
`h(θ) ≤ (a₁ sin ρ(θ₂ − θ) + a₂ sin ρ(θ − θ₁)) / sin ρ(θ₂ − θ₁)`. -/
theorem indicator_le_interp {f : ℂ → ℂ} (hf : Differentiable ℂ f) {θ₁ θ₂ σ ρ K : ℝ}
    (hθ : θ₁ < θ₂) (hσ : 0 ≤ σ) (hσπ : σ * (θ₂ - θ₁) < Real.pi) (hρ : 0 < ρ)
    (hρπ : ρ * (θ₂ - θ₁) < Real.pi) (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ σ)))
    {a₁ a₂ : ℝ} (h₁ : indicator f ρ θ₁ ≤ a₁) (h₂ : indicator f ρ θ₂ ≤ a₂) {θ : ℝ}
    (hθ' : θ ∈ Icc θ₁ θ₂) :
    indicator f ρ θ ≤ (((a₁ * Real.sin (ρ * (θ₂ - θ)) + a₂ * Real.sin (ρ * (θ - θ₁))) /
      Real.sin (ρ * (θ₂ - θ₁)) : ℝ) : EReal) := by
  set s := Real.sin (ρ * (θ₂ - θ₁))
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (mul_pos hρ (sub_pos.2 hθ)) hρπ
  set G : ℝ → ℝ := fun ε ↦
    ((a₁ + ε) * Real.sin (ρ * (θ₂ - θ)) + (a₂ + ε) * Real.sin (ρ * (θ - θ₁))) / s
  have hG : Continuous G := by fun_prop
  have hlim : Tendsto (fun ε ↦ (G ε : EReal)) (𝓝[>] 0) (𝓝 (G 0 : EReal)) :=
    ((continuous_coe_real_ereal.comp hG).tendsto 0).mono_left nhdsWithin_le_nhds
  have hG0 : G 0 = (a₁ * Real.sin (ρ * (θ₂ - θ)) + a₂ * Real.sin (ρ * (θ - θ₁))) / s := by
    simp only [G, add_zero]
  rw [← hG0]
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hT := trigFun_interp ρ θ₁ θ₂ (a₁ + ε) (a₂ + ε)
  have hT₁ := hT θ₁
  have hT₂ := hT θ₂
  rw [sub_self, mul_zero, Real.sin_zero, mul_zero, add_zero, mul_div_assoc, div_self hs.ne',
    mul_one] at hT₁
  rw [sub_self, mul_zero, Real.sin_zero, mul_zero, zero_add, mul_div_assoc, div_self hs.ne',
    mul_one] at hT₂
  have := indicator_le_trigFun hf hθ hσ hσπ hρ hρπ hK
    (h₁.trans_lt (by rw [hT₁, EReal.coe_lt_coe_iff]; linarith))
    (h₂.trans_lt (by rw [hT₂, EReal.coe_lt_coe_iff]; linarith)) hθ'
  rwa [hT θ] at this

/-! ### Consequences for functions of finite type -/

/-- **`ρ`-trigonometric convexity for a real-valued indicator** (Levin, Ch. I §16): for `f` of
finite type, `‖f z‖ ≤ exp (K (1 + ‖z‖^ρ))`, whose indicator is the real function `g`, and
`θ₁ ≤ θ ≤ θ₂`, `0 < ρ (θ₂ − θ₁) < π`:
`g(θ) sin ρ(θ₂ − θ₁) ≤ g(θ₁) sin ρ(θ₂ − θ) + g(θ₂) sin ρ(θ − θ₁)`. -/
theorem trig_convex {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ ρ))) {g : ℝ → ℝ}
    (hg : ∀ θ, indicator f ρ θ = g θ) {θ₁ θ₂ θ : ℝ} (hθ : θ₁ < θ₂)
    (hρπ : ρ * (θ₂ - θ₁) < Real.pi) (hθ' : θ ∈ Icc θ₁ θ₂) :
    g θ * Real.sin (ρ * (θ₂ - θ₁)) ≤
      g θ₁ * Real.sin (ρ * (θ₂ - θ)) + g θ₂ * Real.sin (ρ * (θ - θ₁)) := by
  have hs : 0 < Real.sin (ρ * (θ₂ - θ₁)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hρ (sub_pos.2 hθ)) hρπ
  have := indicator_le_interp hf hθ hρ.le hρπ hρ hρπ hK (hg θ₁).le (hg θ₂).le hθ'
  rw [hg θ, EReal.coe_le_coe_iff, le_div_iff₀ hs] at this
  exact this

/-- **Continuity of the indicator** (Levin, Ch. I §16): for an entire `f` of finite type,
`‖f z‖ ≤ exp (K (1 + ‖z‖^ρ))`, whose indicator is finite (`h(θ) ≠ ⊥`; `h ≤ K` always), the
indicator is a continuous real function of `θ`. -/
theorem continuous_toReal_indicator {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ ρ)))
    (hbot : ∀ θ, indicator f ρ θ ≠ ⊥) : Continuous fun θ ↦ (indicator f ρ θ).toReal := by
  set g : ℝ → ℝ := fun θ ↦ (indicator f ρ θ).toReal
  have hg : ∀ θ, indicator f ρ θ = g θ := fun θ ↦ (EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top K) (indicator_le_of_norm_le hρ hK θ)) (hbot θ)).symm
  have hπ := Real.pi_pos
  refine continuous_iff_continuousAt.2 fun θ₀ ↦ ?_
  set δ := Real.pi / (4 * ρ) with hδ
  have hδ0 : 0 < δ := by positivity
  have hρδ : ρ * δ = Real.pi / 4 := by rw [hδ]; field_simp
  clear_value δ
  set s := Real.sin (ρ * δ)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (mul_pos hρ hδ0) (by linarith)
  have conv := fun θ₁ θ₂ θ hθ hρπ hθ' ↦ trig_convex hf hρ hK hg (θ₁ := θ₁) (θ₂ := θ₂) (θ := θ)
    hθ hρπ hθ'
  set Tp : ℝ → ℝ := fun θ ↦
    (g θ₀ * Real.sin (ρ * (θ₀ + δ - θ)) + g (θ₀ + δ) * Real.sin (ρ * (θ - θ₀))) / s
  set Tm : ℝ → ℝ := fun θ ↦
    (g (θ₀ - δ) * Real.sin (ρ * (θ₀ - θ)) + g θ₀ * Real.sin (ρ * (θ - θ₀ + δ))) / s
  have hTp : Continuous Tp := by fun_prop
  have hTm : Continuous Tm := by fun_prop
  have hTp0 : Tp θ₀ = g θ₀ := by
    simp only [Tp, add_sub_cancel_left, sub_self, mul_zero, Real.sin_zero, add_zero]
    exact mul_div_cancel_right₀ _ hs.ne'
  have hTm0 : Tm θ₀ = g θ₀ := by
    simp only [Tm, sub_self, mul_zero, Real.sin_zero, zero_add]
    exact mul_div_cancel_right₀ _ hs.ne'
  have hbounds : ∀ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ), min (Tp θ) (Tm θ) ≤ g θ ∧
      g θ ≤ max (Tp θ) (Tm θ) := by
    intro θ hθ
    have h1 := hθ.1
    have h2 := hθ.2
    have hneg : Real.sin (ρ * (θ₀ - θ)) = -Real.sin (ρ * (θ - θ₀)) := by
      rw [← Real.sin_neg]; ring_nf
    rcases le_total θ₀ θ with hle | hle
    · have hu := conv θ₀ (θ₀ + δ) θ (by linarith) (by rw [add_sub_cancel_left]; linarith)
        ⟨hle, h2.le⟩
      have hl := conv (θ₀ - δ) θ θ₀ (by linarith) (by nlinarith) ⟨by linarith, hle⟩
      rw [add_sub_cancel_left] at hu
      rw [show θ - (θ₀ - δ) = θ - θ₀ + δ by ring, show θ₀ - (θ₀ - δ) = δ by ring] at hl
      refine ⟨(min_le_right _ _).trans ?_, le_trans ?_ (le_max_left _ _)⟩
      · rw [div_le_iff₀ hs, hneg]; linarith
      · rw [le_div_iff₀ hs]; linarith
    · have hu := conv (θ₀ - δ) θ₀ θ (by linarith) (by rw [sub_sub_cancel]; linarith)
        ⟨h1.le, hle⟩
      have hl := conv θ (θ₀ + δ) θ₀ (by linarith) (by nlinarith) ⟨hle, by linarith⟩
      rw [sub_sub_cancel, show θ - (θ₀ - δ) = θ - θ₀ + δ by ring] at hu
      rw [add_sub_cancel_left, hneg] at hl
      refine ⟨(min_le_left _ _).trans ?_, le_trans ?_ (le_max_right _ _)⟩
      · rw [div_le_iff₀ hs]; linarith
      · rw [le_div_iff₀ hs]; linarith
  have hlo : Tendsto (fun θ ↦ min (Tp θ) (Tm θ)) (𝓝 θ₀) (𝓝 (g θ₀)) := by
    have := (hTp.min hTm).tendsto θ₀
    rwa [hTp0, hTm0, min_self] at this
  have hhi : Tendsto (fun θ ↦ max (Tp θ) (Tm θ)) (𝓝 θ₀) (𝓝 (g θ₀)) := by
    have := (hTp.max hTm).tendsto θ₀
    rwa [hTp0, hTm0, max_self] at this
  have hmem : Ioo (θ₀ - δ) (θ₀ + δ) ∈ 𝓝 θ₀ := Ioo_mem_nhds (by linarith) (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (Filter.mem_of_superset hmem fun θ hθ ↦ (hbounds θ hθ).1)
    (Filter.mem_of_superset hmem fun θ hθ ↦ (hbounds θ hθ).2)

/-! ### The indicator is `⊥` only for `f = 0` -/

/-- If the indicator is `⊥` at the left end of a sector of opening `< π/ρ`, it is `⊥` inside
(finite type). -/
theorem indicator_eq_bot_of_left {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ ρ))) {θ₁ θ₂ θ : ℝ} (hθ₁ : θ₁ < θ)
    (hθ₂ : θ < θ₂) (hρπ : ρ * (θ₂ - θ₁) < Real.pi) (h₁ : indicator f ρ θ₁ = ⊥) :
    indicator f ρ θ = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  have hs : 0 < Real.sin (ρ * (θ₂ - θ₁)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hρ (by linarith)) hρπ
  have hu : 0 < Real.sin (ρ * (θ₂ - θ)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hρ (by linarith)) (by nlinarith)
  set a := ((y - 1) * Real.sin (ρ * (θ₂ - θ₁)) - K * Real.sin (ρ * (θ - θ₁))) /
    Real.sin (ρ * (θ₂ - θ))
  have := indicator_le_interp hf (by linarith) hρ.le hρπ hρ hρπ hK (a₁ := a) (a₂ := K)
    (by rw [h₁]; exact bot_le) (indicator_le_of_norm_le hρ hK θ₂) ⟨hθ₁.le, hθ₂.le⟩
  refine this.trans_lt ?_
  rw [EReal.coe_lt_coe_iff]
  have he : (a * Real.sin (ρ * (θ₂ - θ)) + K * Real.sin (ρ * (θ - θ₁))) /
      Real.sin (ρ * (θ₂ - θ₁)) = y - 1 := by
    simp only [a]
    field_simp
    ring
  linarith

/-- If the indicator is `⊥` at the right end of a sector of opening `< π/ρ`, it is `⊥` inside
(finite type). -/
theorem indicator_eq_bot_of_right {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ ρ))) {θ₁ θ₂ θ : ℝ} (hθ₁ : θ₁ < θ)
    (hθ₂ : θ < θ₂) (hρπ : ρ * (θ₂ - θ₁) < Real.pi) (h₂ : indicator f ρ θ₂ = ⊥) :
    indicator f ρ θ = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  have hs : 0 < Real.sin (ρ * (θ₂ - θ₁)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hρ (by linarith)) hρπ
  have hv : 0 < Real.sin (ρ * (θ - θ₁)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hρ (by linarith)) (by nlinarith)
  set a := ((y - 1) * Real.sin (ρ * (θ₂ - θ₁)) - K * Real.sin (ρ * (θ₂ - θ))) /
    Real.sin (ρ * (θ - θ₁))
  have := indicator_le_interp hf (by linarith) hρ.le hρπ hρ hρπ hK (a₁ := K) (a₂ := a)
    (indicator_le_of_norm_le hρ hK θ₁) (by rw [h₂]; exact bot_le) ⟨hθ₁.le, hθ₂.le⟩
  refine this.trans_lt ?_
  rw [EReal.coe_lt_coe_iff]
  have he : (K * Real.sin (ρ * (θ₂ - θ)) + a * Real.sin (ρ * (θ - θ₁))) /
      Real.sin (ρ * (θ₂ - θ₁)) = y - 1 := by
    simp only [a]
    field_simp
    ring
  linarith

/-- `h(θ₀) = ⊥` forces `h = ⊥` on `|θ − θ₀| < π / (4ρ)` (finite type). -/
theorem indicator_eq_bot_of_abs_sub_lt {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ ρ))) {θ₀ θ : ℝ}
    (h₀ : indicator f ρ θ₀ = ⊥) (hθ : |θ - θ₀| < Real.pi / (4 * ρ)) : indicator f ρ θ = ⊥ := by
  have hρδ : ρ * (2 * (Real.pi / (4 * ρ))) = Real.pi / 2 := by field_simp; ring
  have hπ := Real.pi_pos
  rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at hθ
    exact indicator_eq_bot_of_right hf hρ hK (θ₁ := θ₀ - 2 * (Real.pi / (4 * ρ))) (by linarith)
      hlt (by rw [sub_sub_cancel, hρδ]; linarith) h₀
  · exact h₀
  · rw [abs_of_pos (sub_pos.2 hgt)] at hθ
    exact indicator_eq_bot_of_left hf hρ hK (θ₂ := θ₀ + 2 * (Real.pi / (4 * ρ))) hgt
      (by linarith) (by rw [add_sub_cancel_left, hρδ]; linarith) h₀

/-- `h(θ₀) = ⊥` at one `θ₀` forces `h ≡ ⊥` (finite type; the set where `h = ⊥` is clopen). -/
theorem indicator_eq_bot_of_eq_bot {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ ρ))) {θ₀ : ℝ}
    (h₀ : indicator f ρ θ₀ = ⊥) (θ : ℝ) : indicator f ρ θ = ⊥ := by
  have hδ : 0 < Real.pi / (4 * ρ) := by positivity
  have hS : IsClopen {θ | indicator f ρ θ = ⊥} := by
    constructor
    · rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro θ hθ
      refine ⟨_, hδ, fun θ' hθ' h' ↦ hθ (indicator_eq_bot_of_abs_sub_lt hf hρ hK h' ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq] at hθ'
      rwa [abs_sub_comm]
    · rw [Metric.isOpen_iff]
      intro θ hθ
      refine ⟨_, hδ, fun θ' hθ' ↦ indicator_eq_bot_of_abs_sub_lt hf hρ hK hθ ?_⟩
      rwa [Metric.mem_ball, Real.dist_eq] at hθ'
  have := (isClopen_iff.1 hS).resolve_left (Set.ne_empty_iff_nonempty.2 ⟨θ₀, h₀⟩)
  have hθ : θ ∈ {θ | indicator f ρ θ = ⊥} := this ▸ Set.mem_univ θ
  exact hθ

/-- **The indicator of a nonzero function of finite type is finite** (Levin, Ch. I §16): if `f`
is entire, `‖f z‖ ≤ exp (K (1 + ‖z‖^ρ))` and `h(θ₀) = ⊥` for one `θ₀`, then `f = 0`. Proof:
`h ≡ ⊥`, so the sector bounds with the majorant `H = 0` make `f` bounded, hence constant
(Liouville), and a nonzero constant has indicator `0`. -/
theorem eq_zero_of_indicator_eq_bot {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ ρ))) {θ₀ : ℝ}
    (h₀ : indicator f ρ θ₀ = ⊥) : f = 0 := by
  have hbot := indicator_eq_bot_of_eq_bot hf hρ hK h₀
  have hπ := Real.pi_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ρ)
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : 1 ≤ N := by exact_mod_cast hN0
  set δ := 2 * Real.pi / N with hδdef
  have hδ : 0 < δ := by positivity
  have hρδ : ρ * δ < Real.pi := by
    rw [hδdef, mul_div_assoc', div_lt_iff₀ hN0]; nlinarith
  have hsec : ∀ j : ℕ, ∃ C, 0 < C ∧ ∀ r : ℝ, 0 < r →
      ∀ θ ∈ Icc (-Real.pi + j * δ) (-Real.pi + (j + 1) * δ), ‖f (r * exp (θ * I))‖ ≤ C := by
    intro j
    have hw : -Real.pi + (j + 1) * δ - (-Real.pi + j * δ) = δ := by ring
    obtain ⟨C, hC, hb⟩ := exists_norm_le_of_indicator_lt hf (Λ := 0)
      (θ₁ := -Real.pi + j * δ) (θ₂ := -Real.pi + (j + 1) * δ) (by nlinarith) hρ.le
      (by rw [hw]; exact hρδ) hρ (by rw [hw]; exact hρδ) hK
      (by rw [hbot]; exact EReal.bot_lt_coe _) (by rw [hbot]; exact EReal.bot_lt_coe _)
    refine ⟨C, hC, fun r hr θ hθ ↦ ?_⟩
    simpa [trigFun] using hb r hr θ hθ
  choose C hC hCb using hsec
  set M := ∑ j ∈ Finset.range N, C j + ‖f 0‖
  have hbd : ∀ z, ‖f z‖ ≤ M := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ (hC j).le)
    set θ := arg z
    have h1 := neg_pi_lt_arg z
    have h2 := arg_le_pi z
    set x := (θ + Real.pi) / δ
    have hx0 : 0 ≤ x := div_nonneg (by linarith) hδ.le
    have hxN : x ≤ N := by
      rw [div_le_iff₀ hδ, hδdef, mul_div_assoc', le_div_iff₀ hN0]; nlinarith
    have hxδ : x * δ = θ + Real.pi := div_mul_cancel₀ _ hδ.ne'
    set j := min ⌊x⌋₊ (N - 1)
    have hj : j ∈ Finset.range N := Finset.mem_range.2 (by omega)
    have hθj : θ ∈ Icc (-Real.pi + j * δ) (-Real.pi + (j + 1) * δ) := by
      have hjx : (j : ℝ) ≤ x :=
        (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hx0)
      refine ⟨by nlinarith, ?_⟩
      rcases le_total ⌊x⌋₊ (N - 1) with hle | hle
      · have hjf : j = ⌊x⌋₊ := min_eq_left hle
        have := Nat.lt_floor_add_one x
        rw [← hjf] at this
        nlinarith
      · have hjN' : j = N - 1 := min_eq_right hle
        have hjN : (j : ℝ) + 1 = N := by
          rw [hjN', Nat.cast_sub hN1, Nat.cast_one]; ring
        rw [hjN]
        nlinarith
    have := hCb j ‖z‖ (norm_pos_iff.2 hz) θ hθj
    rw [norm_mul_exp_arg_mul_I] at this
    exact this.trans ((Finset.single_le_sum (fun j _ ↦ (hC j).le) hj).trans
      (le_add_of_nonneg_right (norm_nonneg _)))
  have hconst : ∀ z, f z = f 0 := fun z ↦ hf.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨w, rfl⟩; exact hbd w⟩) z 0
  by_contra hne
  have hf0 : f 0 ≠ 0 := fun h0 ↦ hne (funext fun z ↦ by rw [hconst z, h0]; rfl)
  have hlim : Tendsto (fun r : ℝ ↦ Real.log ‖f (r * exp (θ₀ * I))‖ / r ^ ρ) atTop (𝓝 0) := by
    simp_rw [hconst]
    exact tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hρ)
  have := LevinSingleRay.indicator_eq_of_tendsto
    (Eventually.of_forall fun r ↦ by rw [hconst]; exact hf0) hlim
  rw [h₀] at this
  exact EReal.bot_ne_coe 0 this

/-- **The indicator of a nonzero entire function of finite type** is a continuous real function:
`h(θ) ≠ ⊥`, `h(θ) ≤ K`, and `θ ↦ h(θ)` is continuous. -/
theorem continuous_toReal_indicator_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ρ K : ℝ} (hρ : 0 < ρ) (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ ρ))) (hf0 : f ≠ 0) :
    (∀ θ, indicator f ρ θ ≠ ⊥) ∧ Continuous fun θ ↦ (indicator f ρ θ).toReal := by
  have hbot : ∀ θ, indicator f ρ θ ≠ ⊥ := fun θ h ↦
    hf0 (eq_zero_of_indicator_eq_bot hf hρ hK h)
  exact ⟨hbot, continuous_toReal_indicator hf hρ hK hbot⟩

/-! ### The genus-one ray product on its zero ray -/

/-- **A priori order two** of the genus-one ray product:
`‖P(z)‖ ≤ exp (2 S ‖z‖²)`, `S = ∑ t_k^{−2}`, from `‖E₁(u)‖ ≤ exp (2 ‖u‖²)`. -/
theorem norm_rayProduct_le {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t) (hρ0 : 0 < ρ)
    (hρ2 : ρ < 2) (ψ : ℝ) :
    ∃ K, ∀ z, ‖rayProduct t ψ z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ (2 : ℝ))) := by
  set S := ∑' k, ‖((t k : ℂ) * exp (ψ * I))⁻¹‖ ^ 2
  have hS := summable_slopes h hρ0 hρ2 ψ
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨2 * S, fun z ↦ ?_⟩
  have hn := (continuous_norm.tendsto _).comp (multipliable_rayProduct h hρ0 hρ2 ψ z).hasProd
  have hle : ‖rayProduct t ψ z‖ ≤ Real.exp (2 * ‖z‖ ^ 2 * S) := by
    refine le_of_tendsto' hn fun s ↦ ?_
    simp only [Function.comp_apply, norm_prod]
    calc ∏ k ∈ s, ‖weierstrassFactor 1 (z / (t k * exp (ψ * I)))‖
        ≤ ∏ k ∈ s, Real.exp (2 * ‖z / (t k * exp (ψ * I))‖ ^ 2) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
          have := norm_weierstrassFactor_le_exp 1 (z / (t k * exp (ψ * I)))
          simpa [one_add_one_eq_two] using this
      _ = Real.exp (2 * ‖z‖ ^ 2 * ∑ k ∈ s, ‖((t k : ℂ) * exp (ψ * I))⁻¹‖ ^ 2) := by
          rw [← Real.exp_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [div_eq_mul_inv, norm_mul, mul_pow]
          ring
      _ ≤ Real.exp (2 * ‖z‖ ^ 2 * S) := by
          gcongr
          exact hS.sum_le_tsum s fun _ _ ↦ by positivity
  refine hle.trans (Real.exp_le_exp.2 ?_)
  rw [Real.rpow_two]
  nlinarith [sq_nonneg ‖z‖]

/-- **The indicator of the single-ray product on the zero ray**: for `1 < ρ < 2` and zeros
`t_k e^{iψ}` of regular density `c r^ρ`, `h(ψ) = h_ψ(ψ) = (πc / sin πρ) cos πρ`. With
`K3Atoms.LevinSingleRay.indicator_rayProduct` off the ray, the indicator of the ray product is
`h_ψ` everywhere (used by `K3Atoms.DetTwoRay.single_ray`).

v3: lem:det-tworay, l. 5470; l. 5493–5499 -/
theorem indicator_rayProduct_self {ρ c : ℝ} {t : ℕ → ℝ} (hρ1 : 1 < ρ) (hρ2 : ρ < 2)
    (h : RegularDensity ρ c t) (ψ : ℝ) :
    indicator (rayProduct t ψ) ρ ψ = rayIndicator ρ c ψ ψ := by
  have hρ0 : 0 < ρ := by linarith
  have hπ := Real.pi_pos
  obtain ⟨K, hK⟩ := norm_rayProduct_le h hρ0 hρ2 ψ
  have hf := differentiable_rayProduct h hρ0 hρ2 ψ
  set k := Real.pi * c / Real.sin (Real.pi * ρ)
  have hA₀ : rayIndicator ρ c ψ ψ = k * Real.cos (ρ * Real.pi) := by
    rw [rayIndicator_of_mem_Icc ⟨le_rfl, by linarith⟩,
      show ρ * (ψ - ψ - Real.pi) = -(ρ * Real.pi) by ring, Real.cos_neg]
  have hR : ∀ ε ∈ Ioo 0 (2 * Real.pi), indicator (rayProduct t ψ) ρ (ψ + ε) =
      ((k * Real.cos (ρ * (ε - Real.pi)) : ℝ) : EReal) := by
    intro ε hε
    rw [LevinSingleRay.indicator_rayProduct h hρ1 hρ2 (θ := ψ + ε) ?_,
      rayIndicator_of_mem_Icc ⟨by linarith [hε.1], by linarith [hε.2]⟩,
      show ψ + ε - ψ - Real.pi = ε - Real.pi by ring]
    rw [show (ψ + ε - ψ) / 2 = ε / 2 by ring]
    exact (LevinAbel.sin_half_pos hε).ne'
  have hL : ∀ ε ∈ Ioo 0 (2 * Real.pi), indicator (rayProduct t ψ) ρ (ψ - ε) =
      ((k * Real.cos (ρ * (ε - Real.pi)) : ℝ) : EReal) := by
    intro ε hε
    rw [LevinSingleRay.indicator_rayProduct h hρ1 hρ2 (θ := ψ - ε) ?_,
      rayIndicator_of_mem_Icc_sub ⟨by linarith [hε.2], by linarith [hε.1]⟩,
      show ρ * (ψ - ε + 2 * Real.pi - ψ - Real.pi) = -(ρ * (ε - Real.pi)) by ring, Real.cos_neg]
    rw [show (ψ - ε - ψ) / 2 = -(ε / 2) by ring, Real.sin_neg, neg_ne_zero]
    exact (LevinAbel.sin_half_pos hε).ne'
  clear_value k
  apply le_antisymm
  · -- upper bound: the symmetric sector `[ψ − δ, ψ + δ]`
    set G : ℝ → ℝ := fun δ ↦ k * Real.cos (ρ * (δ - Real.pi)) / Real.cos (ρ * δ)
    have hG : ContinuousAt G 0 := by
      show ContinuousAt (fun δ ↦ k * Real.cos (ρ * (δ - Real.pi)) / Real.cos (ρ * δ)) 0
      fun_prop (disch := simp)
    have hG0 : G 0 = k * Real.cos (ρ * Real.pi) := by
      simp only [G, mul_zero, Real.cos_zero, div_one, zero_sub, mul_neg, Real.cos_neg]
    rw [hA₀, ← hG0]
    refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ))
      (((continuous_coe_real_ereal.tendsto _).comp hG.tendsto).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 8 by positivity)] with δ hδ
    have hδ2 : δ ∈ Ioo 0 (2 * Real.pi) := ⟨hδ.1, by linarith [hδ.2]⟩
    have hconv := indicator_le_interp hf (θ₁ := ψ - δ) (θ₂ := ψ + δ) (θ := ψ)
      (by linarith [hδ.1]) (by norm_num) (by linarith [hδ.2]) hρ0 (by nlinarith [hδ.1, hδ.2])
      hK (hL δ hδ2).le (hR δ hδ2).le ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
    refine hconv.trans_eq ?_
    rw [Function.comp_apply, EReal.coe_eq_coe_iff]
    rw [show ψ + δ - ψ = δ by ring, show ψ - (ψ - δ) = δ by ring,
      show ρ * (ψ + δ - (ψ - δ)) = 2 * (ρ * δ) by ring, Real.sin_two_mul]
    have hs : 0 < Real.sin (ρ * δ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hρ0 hδ.1) (by nlinarith [hδ.1, hδ.2])
    have hc : 0 < Real.cos (ρ * δ) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hδ.1], by nlinarith [hδ.1, hδ.2]⟩
    simp only [G]
    field_simp
    ring
  · -- lower bound: the sector `[ψ, ψ + π/8]`
    by_contra hlt
    push Not at hlt
    obtain ⟨L, hL1, hL2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    rw [hA₀, EReal.coe_lt_coe_iff] at hL2
    set δ := Real.pi / 8 with hδ
    have hδ2 : δ ∈ Ioo 0 (2 * Real.pi) := ⟨by positivity, by linarith⟩
    clear_value δ
    set B := k * Real.cos (ρ * (δ - Real.pi))
    have hsδ : 0 < Real.sin (ρ * δ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hρ0 hδ2.1) (by nlinarith)
    have key : ∀ ε ∈ Ioo 0 δ, k * Real.cos (ρ * (ε - Real.pi)) ≤
        (L * Real.sin (ρ * (δ - ε)) + B * Real.sin (ρ * ε)) / Real.sin (ρ * δ) := by
      intro ε hε
      have hconv := indicator_le_interp hf (θ₁ := ψ) (θ₂ := ψ + δ) (θ := ψ + ε)
        (by linarith) (by norm_num) (by linarith) hρ0 (by nlinarith) hK hL1.le (hR δ hδ2).le
        ⟨by linarith [hε.1], by linarith [hε.2]⟩
      rw [hR ε ⟨hε.1, by linarith [hε.2]⟩, EReal.coe_le_coe_iff,
        show ψ + δ - (ψ + ε) = δ - ε by ring, show ψ + ε - ψ = ε by ring,
        show ψ + δ - ψ = δ by ring] at hconv
      exact hconv
    have h1 : Tendsto (fun ε ↦ k * Real.cos (ρ * (ε - Real.pi))) (𝓝[>] 0)
        (𝓝 (k * Real.cos (ρ * (0 - Real.pi)))) :=
      ((by fun_prop : Continuous fun ε ↦ k * Real.cos (ρ * (ε - Real.pi))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε ↦
        (L * Real.sin (ρ * (δ - ε)) + B * Real.sin (ρ * ε)) / Real.sin (ρ * δ)) (𝓝[>] 0)
        (𝓝 ((L * Real.sin (ρ * (δ - 0)) + B * Real.sin (ρ * 0)) / Real.sin (ρ * δ))) :=
      ((by fun_prop : Continuous fun ε ↦
        (L * Real.sin (ρ * (δ - ε)) + B * Real.sin (ρ * ε)) / Real.sin (ρ * δ)).tendsto
          0).mono_left nhdsWithin_le_nhds
    have := le_of_tendsto_of_tendsto h1 h2
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ2.1) fun ε hε ↦ key ε hε)
    rw [sub_zero, mul_zero, Real.sin_zero, mul_zero, add_zero, mul_div_assoc,
      div_self hsδ.ne', mul_one, zero_sub, mul_neg, Real.cos_neg] at this
    linarith

end K3Atoms.LevinIndicator
