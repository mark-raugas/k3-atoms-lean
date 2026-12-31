module

public import Mathlib

/-!
# Primitives on plane domains cut along vertical rays

Supports, in arXiv:2608.12191 (v3), App. `app:det`, "The symplectic constant" (v3: l. 6844–6891):
the periods over arbitrary lifted loops (beyond the paper). A holomorphic function on a domain
`Ω ⊆ ℂ` has a primitive as soon as `Ω` is *wedge-starlike* from a base point `b`: every point is
reached from `b` by a horizontal and then a vertical segment, with the small rectangles needed for
Cauchy's theorem inside `Ω` (`WedgeStar`). Plane cut along finitely many vertical rays is such a
domain (`wedgeStar_down`, `wedgeStar_up`, `wedgeStar_strip`, closed under intersections).

## Main definitions

* `WedgeStar b Ω`: the wedge-starlike condition.

## Main results

* `hasDerivAt_wedgeIntegral_of_wedgeStar`: on a wedge-starlike domain the wedge integral from the
  base point is a primitive of a holomorphic function.
* `wedgeStar_inter`, `wedgeStar_iInter`, `wedgeStar_down`, `wedgeStar_up`, `wedgeStar_strip`.

## Implementation notes

The primitive is Mathlib's `Complex.wedgeIntegral b w f`. Near a point `w`, its increment is the
wedge integral from `w` (Cauchy's theorem for one rectangle,
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`), whose derivative is Mathlib's
`Complex.IsConservativeOn.hasDerivAt_wedgeIntegral` on a small disc.

## References

* arXiv:2608.12191 (v3), App. `app:det`, eq. `eq:app-symp`
-/

@[expose] public section

namespace K3Atoms.LoopPeriods

open Complex Set Metric Filter Topology intervalIntegral
open scoped Interval

/-- `Ω` is **wedge-starlike from `b`**: for every `w ∈ Ω` the horizontal segment from `b` to
`w.re + b.im·i` lies in `Ω`, and for `w'` near `w` the rectangle `[w.re, w'.re] × [b.im, w.im]` and
`w'` lie in `Ω`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
def WedgeStar (b : ℂ) (Ω : Set ℂ) : Prop :=
  ∀ w ∈ Ω, [[b.re, w.re]] ×ℂ {b.im} ⊆ Ω ∧
    ∀ᶠ w' in 𝓝 w, w' ∈ Ω ∧ [[w.re, w'.re]] ×ℂ [[b.im, w.im]] ⊆ Ω

theorem intervalIntegrable_horiz {f : ℂ → ℂ} {Ω : Set ℂ} (hf : ContinuousOn f Ω) {a₁ a₂ c : ℝ}
    (h : [[a₁, a₂]] ×ℂ {c} ⊆ Ω) :
    IntervalIntegrable (fun t : ℝ ↦ f (t + c * I)) MeasureTheory.volume a₁ a₂ := by
  apply ContinuousOn.intervalIntegrable
  refine hf.comp (by fun_prop) fun t ht ↦ h ?_
  simp [mem_reProdIm, ht]

theorem intervalIntegrable_vert {f : ℂ → ℂ} {Ω : Set ℂ} (hf : ContinuousOn f Ω) {a₁ a₂ c : ℝ}
    (h : {c} ×ℂ [[a₁, a₂]] ⊆ Ω) :
    IntervalIntegrable (fun s : ℝ ↦ f (c + s * I)) MeasureTheory.volume a₁ a₂ := by
  apply ContinuousOn.intervalIntegrable
  refine hf.comp (by fun_prop) fun t ht ↦ h ?_
  simp [mem_reProdIm, ht]

/-- The increment of the wedge integral from `b` is the wedge integral from `w`, for `w'` near `w`
(one rectangle). -/
theorem wedgeIntegral_sub_eventually {f : ℂ → ℂ} {Ω : Set ℂ} {b : ℂ} (hb : WedgeStar b Ω)
    (hf : DifferentiableOn ℂ f Ω) {w : ℂ} (hw : w ∈ Ω) :
    ∃ ε > 0, ball w ε ⊆ Ω ∧ ∀ w' ∈ ball w ε,
      wedgeIntegral b w' f = wedgeIntegral b w f + wedgeIntegral w w' f := by
  obtain ⟨hH, hR⟩ := hb w hw
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hR
  refine ⟨ε, hε, fun w' hw' ↦ (hball w' hw').1, fun w' hw' ↦ ?_⟩
  have hrect := (hball w' hw').2
  have hc := hf.continuousOn
  set x0 := b.re
  set y0 := b.im
  set x := w.re
  set y := w.im
  set x' := w'.re
  set y' := w'.im
  -- the vertical segment from `x' + y i` to `w'` lies in the ball
  have hvseg : {x'} ×ℂ [[y, y']] ⊆ Ω := by
    intro p hp
    simp only [mem_reProdIm, mem_singleton_iff] at hp
    apply (hball p ?_).1
    rw [mem_ball, dist_eq_re_im] at hw' ⊢
    have h1 : |p.im - y| ≤ |y' - y| := abs_sub_left_of_mem_uIcc hp.2
    have h2 : (p.im - y) ^ 2 ≤ (y' - y) ^ 2 := sq_le_sq.mpr h1
    calc √((p.re - w.re) ^ 2 + (p.im - w.im) ^ 2)
        ≤ √((w'.re - w.re) ^ 2 + (w'.im - w.im) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hp.1]; linarith
      _ < ε := hw'
  have hH' : [[x, x']] ×ℂ {y0} ⊆ Ω := fun p hp ↦ hrect (by
    simp only [mem_reProdIm, mem_singleton_iff] at hp ⊢
    exact ⟨hp.1, hp.2 ▸ left_mem_uIcc⟩)
  have hV' : {x'} ×ℂ [[y0, y]] ⊆ Ω := fun p hp ↦ hrect (by
    simp only [mem_reProdIm, mem_singleton_iff] at hp ⊢
    exact ⟨hp.1 ▸ right_mem_uIcc, hp.2⟩)
  have s1 := integral_add_adjacent_intervals (intervalIntegrable_horiz hc hH)
    (intervalIntegrable_horiz hc hH')
  have s2 := integral_add_adjacent_intervals (intervalIntegrable_vert hc hV')
    (intervalIntegrable_vert hc hvseg)
  have hR0 := integral_boundary_rect_eq_zero_of_differentiableOn f (x + y0 * I) (x' + y * I)
    (hf.mono (by simpa using hrect))
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hR0
  simp only [wedgeIntegral, smul_eq_mul]
  rw [← s1, ← s2]
  linear_combination hR0

/-- **Primitive on a wedge-starlike domain**: for `f` holomorphic on `Ω`, wedge-starlike from `b`,
`w ↦ wedgeIntegral b w f` has derivative `f w` at every `w ∈ Ω`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem hasDerivAt_wedgeIntegral_of_wedgeStar {f : ℂ → ℂ} {Ω : Set ℂ} {b : ℂ}
    (hb : WedgeStar b Ω) (hf : DifferentiableOn ℂ f Ω) {w : ℂ} (hw : w ∈ Ω) :
    HasDerivAt (fun w' ↦ wedgeIntegral b w' f) (f w) w := by
  obtain ⟨ε, hε, hsub, heq⟩ := wedgeIntegral_sub_eventually hb hf hw
  have hball : DifferentiableOn ℂ f (ball w ε) := hf.mono hsub
  have hloc : HasDerivAt (fun w' ↦ wedgeIntegral w w' f) (f w) w :=
    hball.isConservativeOn.hasDerivAt_wedgeIntegral hball.continuousOn (mem_ball_self hε)
  refine (hloc.const_add (wedgeIntegral b w f)).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds w hε] with w' hw' using heq w' hw'

/-! ### Wedge-starlike domains -/

theorem wedgeStar_inter {b : ℂ} {Ω₁ Ω₂ : Set ℂ} (h₁ : WedgeStar b Ω₁) (h₂ : WedgeStar b Ω₂) :
    WedgeStar b (Ω₁ ∩ Ω₂) := fun w hw ↦ by
  obtain ⟨a₁, e₁⟩ := h₁ w hw.1
  obtain ⟨a₂, e₂⟩ := h₂ w hw.2
  exact ⟨subset_inter a₁ a₂, (e₁.and e₂).mono fun _ h ↦ ⟨⟨h.1.1, h.2.1⟩, subset_inter h.1.2 h.2.2⟩⟩

theorem wedgeStar_iInter {ι : Type*} [Finite ι] {b : ℂ} {Ω : ι → Set ℂ}
    (h : ∀ i, WedgeStar b (Ω i)) : WedgeStar b (⋂ i, Ω i) := fun w hw ↦ by
  rw [mem_iInter] at hw
  refine ⟨subset_iInter fun i ↦ (h i w (hw i)).1, ?_⟩
  have := eventually_all.mpr fun i ↦ (h i w (hw i)).2
  exact this.mono fun _ h' ↦ ⟨mem_iInter.mpr fun i ↦ (h' i).1, subset_iInter fun i ↦ (h' i).2⟩

/-- Points near `w` whose real part avoids `α ≠ w.re`, together with the rectangles back to the
height of the base point. -/
theorem eventually_re_ne {w : ℂ} {α : ℝ} (h : w.re ≠ α) :
    ∀ᶠ w' in 𝓝 w, w'.re ≠ α ∧ ∀ t ∈ [[w.re, w'.re]], t ≠ α := by
  have hpos : 0 < |w.re - α| := abs_pos.mpr (sub_ne_zero.mpr h)
  have hev : ∀ᶠ w' in 𝓝 w, w'.re ∈ ball w.re |w.re - α| :=
    (continuous_re.tendsto w).eventually (ball_mem_nhds _ hpos)
  filter_upwards [hev] with w' hw'
  rw [mem_ball, Real.dist_eq] at hw'
  have key : ∀ t ∈ [[w.re, w'.re]], t ≠ α := fun t ht hta ↦ by
    have := abs_sub_left_of_mem_uIcc ht
    rw [hta] at this
    rw [abs_sub_comm] at this
    linarith
  exact ⟨key _ right_mem_uIcc, key⟩

/-- The plane cut along the **downward** vertical ray `{re = α, im ≤ β}` is wedge-starlike from
any base point above the tip.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem wedgeStar_down {b : ℂ} {α β : ℝ} (hb : β < b.im) :
    WedgeStar b {z | z.re = α → β < z.im} := fun w hw ↦ by
  refine ⟨fun p hp _ ↦ ?_, ?_⟩
  · simp only [mem_reProdIm, mem_singleton_iff] at hp; rw [hp.2]; exact hb
  by_cases hα : w.re = α
  · have hy := hw hα
    have hev : ∀ᶠ w' in 𝓝 w, β < w'.im := (continuous_im.tendsto w).eventually (lt_mem_nhds hy)
    filter_upwards [hev] with w' hw'
    refine ⟨fun _ ↦ hw', fun p hp _ ↦ ?_⟩
    simp only [mem_reProdIm] at hp
    exact lt_of_lt_of_le (lt_min hb hy) hp.2.1
  · filter_upwards [eventually_re_ne hα] with w' hw'
    exact ⟨fun h ↦ absurd h hw'.1, fun p hp h ↦ absurd h (hw'.2 _ (by simpa using hp.1))⟩

/-- The plane cut along the **upward** vertical ray `{re = α, im ≥ β}` is wedge-starlike from
any base point below the tip.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem wedgeStar_up {b : ℂ} {α β : ℝ} (hb : b.im < β) :
    WedgeStar b {z | z.re = α → z.im < β} := fun w hw ↦ by
  refine ⟨fun p hp _ ↦ ?_, ?_⟩
  · simp only [mem_reProdIm, mem_singleton_iff] at hp; rw [hp.2]; exact hb
  by_cases hα : w.re = α
  · have hy := hw hα
    have hev : ∀ᶠ w' in 𝓝 w, w'.im < β := (continuous_im.tendsto w).eventually (gt_mem_nhds hy)
    filter_upwards [hev] with w' hw'
    refine ⟨fun _ ↦ hw', fun p hp _ ↦ ?_⟩
    simp only [mem_reProdIm] at hp
    exact lt_of_le_of_lt hp.2.2 (max_lt hb hy)
  · filter_upwards [eventually_re_ne hα] with w' hw'
    exact ⟨fun h ↦ absurd h hw'.1, fun p hp h ↦ absurd h (hw'.2 _ (by simpa using hp.1))⟩

/-- A **vertical strip** `{|re − α| < δ}` is wedge-starlike from any base point in it.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem wedgeStar_strip {b : ℂ} {α δ : ℝ} (hb : b.re ∈ Ioo (α - δ) (α + δ)) :
    WedgeStar b (re ⁻¹' Ioo (α - δ) (α + δ)) := fun w hw ↦ by
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · simp only [mem_reProdIm] at hp
    exact (ordConnected_Ioo.uIcc_subset hb hw) hp.1
  have hev : ∀ᶠ w' in 𝓝 w, w'.re ∈ Ioo (α - δ) (α + δ) :=
    (continuous_re.tendsto w).eventually (isOpen_Ioo.mem_nhds hw)
  filter_upwards [hev] with w' hw'
  refine ⟨hw', fun p hp ↦ ?_⟩
  simp only [mem_reProdIm] at hp
  exact (ordConnected_Ioo.uIcc_subset hw hw') hp.1

end K3Atoms.LoopPeriods
