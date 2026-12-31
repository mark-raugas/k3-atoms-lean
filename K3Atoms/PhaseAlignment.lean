module

public import Mathlib

/-!
# Phase alignment of shifted objects: an integer, not an even, condition

Supports, in arXiv:2608.12191 (v3), the alignment condition `g_B(t) ∈ ℤ` of Prop.
`prop:not-a-wall` (v3: prop:not-a-wall, l. 2249) and of App. `app:eps` (v3: app:eps, l. 6640):
shifts move phases by `1`, so `E₁[j] ⊕ E₂[k]` can be semistable iff the phase gap is
an integer, and for an affine gap the alignment (flicker) times are `1/s_f` apart. The abstract
model of sectoriality that uses this is `K3Atoms.Sectoriality`.

## Main results

* `aligned_iff_int`: two phases can be aligned by shifts iff their difference is an integer.
* `flicker_times`: the alignment times of an affine gap.
* `flicker_spacing`, `flicker_next`: spacing and existence for a gap of bounded rate.
* `flicker_spacing_tendsto`: the asymptotic spacing when the rate tends to `s > 0`.

## References

* arXiv:2608.12191 (v3), Prop. `prop:not-a-wall`; App. `app:eps`
-/

@[expose] public section

namespace K3Atoms.PhaseAlignment

open Set Filter Topology

/-- Two stable objects can be shifted to a common phase iff their phase difference is an
integer (shifts move phases by `1`, not `2`).

v3: l. 1196–1198 -/
theorem aligned_iff_int (φ₁ φ₂ : ℝ) :
    (∃ j k : ℤ, φ₁ + j = φ₂ + k) ↔ ∃ n : ℤ, φ₂ - φ₁ = n := by
  constructor
  · rintro ⟨j, k, h⟩
    exact ⟨j - k, by push_cast; linarith⟩
  · rintro ⟨n, h⟩
    exact ⟨n, 0, by push_cast; linarith⟩

/-- The condition "phase gap in `2ℤ`" is strictly stronger than alignment: a gap of
`1` aligns (`E₁[1]` and `E₂`) but is not in `2ℤ`.

v3: beyond (cf. l. 1194–1198) -/
theorem aligned_not_even_example :
    (∃ j k : ℤ, (0 : ℝ) + j = 1 + k) ∧ ¬ ∃ n : ℤ, (1 : ℝ) - 0 = 2 * n := by
  refine ⟨⟨1, 0, by norm_num⟩, ?_⟩
  rintro ⟨n, hn⟩
  have h : ((1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective h
  omega

/-- Flicker times. If the phase gap is affine in time, `g(t) = g₀ + s t` with `s > 0`, the
alignment times `{t : g(t) ∈ ℤ}` are exactly `t = (n − g₀)/s`, `n ∈ ℤ`: consecutive ones are
`1/s` apart.

v3-note: Exactly affine gap; a gap of bounded rate is `flicker_spacing`, the asymptotic spacing for
`g′ → s` is `flicker_spacing_tendsto`.

v3: l. 6701–6706; l. 2273–2277 -/
theorem flicker_times (g₀ s t : ℝ) (hs : 0 < s) :
    (∃ n : ℤ, g₀ + s * t = n) ↔ ∃ n : ℤ, t = (n - g₀) / s := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by field_simp; linarith⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [hn]; field_simp; ring⟩

/-- MVT helper: a derivative `≥ s₁` on `[t, u]` makes `g` grow by at least `s₁(u − t)`. -/
theorem gap_increment_ge {g g' : ℝ → ℝ} {s₁ t u : ℝ} (htu : t < u)
    (hd : ∀ x ∈ Icc t u, HasDerivAt g (g' x) x) (h₁ : ∀ x ∈ Icc t u, s₁ ≤ g' x) :
    s₁ * (u - t) ≤ g u - g t := by
  have hc : ContinuousOn g (Icc t u) := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope g g' htu hc
    (fun x hx ↦ hd x (Ioo_subset_Icc_self hx))
  have hpos : 0 < u - t := by linarith
  have e : g u - g t = g' ξ * (u - t) := by rw [hξe]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (h₁ ξ (Ioo_subset_Icc_self hξ)) hpos.le

/-- MVT helper: a derivative `≤ s₂` on `[t, u]` makes `g` grow by at most `s₂(u − t)`. -/
theorem gap_increment_le {g g' : ℝ → ℝ} {s₂ t u : ℝ} (htu : t < u)
    (hd : ∀ x ∈ Icc t u, HasDerivAt g (g' x) x) (h₂ : ∀ x ∈ Icc t u, g' x ≤ s₂) :
    g u - g t ≤ s₂ * (u - t) := by
  have := gap_increment_ge (g := fun x ↦ -g x) (g' := fun x ↦ -g' x) (s₁ := -s₂) htu
    (fun x hx ↦ (hd x hx).neg) (fun x hx ↦ neg_le_neg (h₂ x hx))
  linarith

/-- **Flicker spacing for a gap of bounded rate.** Let `g` be differentiable on `[t, t′]` with
`0 < s₁ ≤ g′ ≤ s₂`, and let `t < t′` be consecutive alignment times (`g(t), g(t′) ∈ ℤ`, no
alignment time in between). Then `g(t′) = g(t) + 1` and `1/s₂ ≤ t′ − t ≤ 1/s₁` (mean value
theorem); the affine case `s₁ = s₂` is `flicker_times`.

v3-note: `g` is an abstract differentiable gap; the bounds on `g′` are hypotheses.

v3: l. 2273–2277; l. 6701–6706 -/
theorem flicker_spacing {g g' : ℝ → ℝ} {s₁ s₂ t t' : ℝ} (hs₁ : 0 < s₁) (hlt : t < t')
    (hd : ∀ x ∈ Icc t t', HasDerivAt g (g' x) x) (h₁ : ∀ x ∈ Icc t t', s₁ ≤ g' x)
    (h₂ : ∀ x ∈ Icc t t', g' x ≤ s₂) (ht : ∃ n : ℤ, g t = n) (ht' : ∃ n : ℤ, g t' = n)
    (hcons : ∀ u ∈ Ioo t t', ¬ ∃ n : ℤ, g u = n) :
    g t' = g t + 1 ∧ 1 / s₂ ≤ t' - t ∧ t' - t ≤ 1 / s₁ := by
  obtain ⟨n, hn⟩ := ht
  obtain ⟨n', hn'⟩ := ht'
  have hpos : 0 < t' - t := by linarith
  have hlo := gap_increment_ge hlt hd h₁
  have hhi := gap_increment_le hlt hd h₂
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ ((h₁ t ⟨le_rfl, hlt.le⟩).trans (h₂ t ⟨le_rfl, hlt.le⟩))
  have hgt : g t < g t' := by nlinarith
  have hnn : n < n' := by
    have : (n : ℝ) < n' := by rw [← hn, ← hn']; exact hgt
    exact_mod_cast this
  have hstep : n' = n + 1 := by
    by_contra hne
    have h2 : n + 1 < n' := by omega
    have hc : ContinuousOn g (Icc t t') := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
    have hmem : ((n + 1 : ℤ) : ℝ) ∈ Icc (g t) (g t') := by
      rw [hn, hn']; constructor <;> norm_cast; omega
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc hlt.le hc hmem
    have hut : u ≠ t := by rintro rfl; rw [hn] at hgu; norm_cast at hgu; omega
    have hut' : u ≠ t' := by rintro rfl; rw [hn'] at hgu; norm_cast at hgu
    exact hcons u ⟨lt_of_le_of_ne hu.1 (Ne.symm hut), lt_of_le_of_ne hu.2 hut'⟩ ⟨n + 1, hgu⟩
  have he : g t' = g t + 1 := by rw [hn, hn', hstep]; push_cast; ring
  refine ⟨he, ?_, ?_⟩
  · rw [div_le_iff₀ hs₂]; nlinarith
  · rw [le_div_iff₀ hs₁]; nlinarith

/-- **The next alignment time exists.** If `g` is differentiable on `[t, t + 1/s₁]` with
`g′ ≥ s₁ > 0` there and `g(t) = n ∈ ℤ`, the next alignment time `t′` after `t` exists, lies in
`(t, t + 1/s₁]`, and has `g(t′) = n + 1`; there is no alignment time strictly between.

v3: beyond (cf. l. 6701–6706) -/
theorem flicker_next {g g' : ℝ → ℝ} {s₁ t : ℝ} {n : ℤ} (hs₁ : 0 < s₁)
    (hd : ∀ x ∈ Icc t (t + 1 / s₁), HasDerivAt g (g' x) x)
    (h₁ : ∀ x ∈ Icc t (t + 1 / s₁), s₁ ≤ g' x) (hn : g t = n) :
    ∃ t' ∈ Ioc t (t + 1 / s₁), g t' = n + 1 ∧ ∀ u ∈ Ioo t t', ¬ ∃ m : ℤ, g u = m := by
  have hδ : 0 < 1 / s₁ := by positivity
  have hlt : t < t + 1 / s₁ := by linarith
  have hc : ContinuousOn g (Icc t (t + 1 / s₁)) := fun x hx ↦
    (hd x hx).continuousAt.continuousWithinAt
  have hinc : ∀ u ∈ Ioc t (t + 1 / s₁), s₁ * (u - t) ≤ g u - g t := fun u hu ↦
    gap_increment_ge hu.1 (fun x hx ↦ hd x (Icc_subset_Icc le_rfl hu.2 hx))
      (fun x hx ↦ h₁ x (Icc_subset_Icc le_rfl hu.2 hx))
  have hend : (n : ℝ) + 1 ≤ g (t + 1 / s₁) := by
    have := hinc _ ⟨hlt, le_rfl⟩
    rw [show s₁ * (t + 1 / s₁ - t) = 1 by field_simp; ring] at this
    linarith
  obtain ⟨t', ht', hgt'⟩ := intermediate_value_Icc hlt.le hc
    (show (n : ℝ) + 1 ∈ Icc (g t) (g (t + 1 / s₁)) from ⟨by rw [hn]; linarith, hend⟩)
  have ht't : t' ≠ t := by rintro rfl; rw [hn] at hgt'; linarith
  have ht'' : t < t' := lt_of_le_of_ne ht'.1 (Ne.symm ht't)
  refine ⟨t', ⟨ht'', ht'.2⟩, hgt', fun u hu ↦ ?_⟩
  rintro ⟨m, hm⟩
  have hu' : u ∈ Ioc t (t + 1 / s₁) := ⟨hu.1, hu.2.le.trans ht'.2⟩
  have h1 : g t < g u := by
    have := hinc u hu'; nlinarith [hu.1]
  have h2 : g u < g t' := by
    have := gap_increment_ge hu.2 (fun x hx ↦ hd x ⟨hu'.1.le.trans hx.1, hx.2.trans ht'.2⟩)
      (fun x hx ↦ h₁ x ⟨hu'.1.le.trans hx.1, hx.2.trans ht'.2⟩)
    nlinarith [hu.2]
  rw [hn, hm] at h1
  rw [hm, hgt'] at h2
  have a : n < m := by exact_mod_cast h1
  have b : (m : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; exact h2
  have b' : m < n + 1 := by exact_mod_cast b
  omega

/-- Arithmetic for the asymptotic spacing: `1/(s + δ) ≤ d ≤ 1/(s − δ)` with
`δ = min(s/2, εs²/2)` gives `|d − 1/s| ≤ ε`. -/
theorem abs_sub_inv_le {s ε d : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (h₁ : 1 / (s + min (s / 2) (ε * s ^ 2 / 2)) ≤ d)
    (h₂ : d ≤ 1 / (s - min (s / 2) (ε * s ^ 2 / 2))) : |d - 1 / s| ≤ ε := by
  set δ := min (s / 2) (ε * s ^ 2 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ s / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε * s ^ 2 / 2 := min_le_right _ _
  have hsm : 0 < s - δ := by linarith
  have hsp : 0 < s + δ := by linarith
  have u : 1 / (s - δ) ≤ 1 / s + ε := by
    rw [div_le_iff₀ hsm, add_mul, div_mul_eq_mul_div, one_mul]
    have : δ / s ≤ ε * (s - δ) := by
      rw [div_le_iff₀ hs]; nlinarith
    have e : (s - δ) / s = 1 - δ / s := by field_simp
    rw [e]; linarith
  have l : 1 / s - ε ≤ 1 / (s + δ) := by
    rw [le_div_iff₀ hsp, sub_mul, div_mul_eq_mul_div, one_mul]
    have : δ / s ≤ ε * (s + δ) := by
      rw [div_le_iff₀ hs]; nlinarith
    have e : (s + δ) / s = 1 + δ / s := by field_simp
    rw [e]; linarith
  rw [abs_le]; constructor <;> linarith

/-- **Asymptotic flicker spacing.** If the gap `g` is differentiable on `[T, ∞)` and its rate tends
to `s > 0` (`g′ → s`), then for every `ε > 0` there is `T₁` beyond which (i) any two consecutive
alignment times `t < t′` (`g(t), g(t′) ∈ ℤ`, none in between) satisfy `|(t′ − t) − 1/s| ≤ ε`,
(ii) every alignment time has a next one, and (iii) an alignment time exists: the alignment times
are eventually an increasing sequence with spacing tending to `1/s`. With `g = g_B`, `s = s_f`:
the spacing `1/s_f` of the flicker times "when `g_B` grows at the rate `s_f`".

v3-note: `g` is an abstract differentiable gap and the rate `g′ → s` is the hypothesis (the
paper's "when `g_B` grows at the rate `s_f`"); that the paper's `g_B` has this rate is not
formalised.

v3: l. 2273–2277; l. 6701–6706 -/
theorem flicker_spacing_tendsto {g g' : ℝ → ℝ} {s T : ℝ} (hs : 0 < s)
    (hd : ∀ x, T ≤ x → HasDerivAt g (g' x) x) (hlim : Tendsto g' atTop (𝓝 s)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T₁, (∀ t t', T₁ ≤ t → t < t' → (∃ n : ℤ, g t = n) → (∃ n : ℤ, g t' = n) →
        (∀ u ∈ Ioo t t', ¬ ∃ n : ℤ, g u = n) → |t' - t - 1 / s| ≤ ε) ∧
      (∀ t, T₁ ≤ t → ∀ n : ℤ, g t = n →
        ∃ t' > t, g t' = n + 1 ∧ ∀ u ∈ Ioo t t', ¬ ∃ m : ℤ, g u = m) ∧
      ∃ t, T₁ ≤ t ∧ ∃ n : ℤ, g t = n := by
  set δ := min (s / 2) (ε * s ^ 2 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ s / 2 := min_le_left _ _
  have hs₁ : 0 < s - δ := by linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim (Ioo_mem_nhds (show s - δ < s by linarith)
    (show s < s + δ by linarith)))
  refine ⟨max T T₀, ?_, ?_, ?_⟩
  · intro t t' ht hlt han han' hcons
    have hX : ∀ x ∈ Icc t t', T ≤ x ∧ T₀ ≤ x := fun x hx ↦
      ⟨(le_max_left _ _).trans (ht.trans hx.1), (le_max_right _ _).trans (ht.trans hx.1)⟩
    obtain ⟨-, h1, h2⟩ := flicker_spacing hs₁ hlt (fun x hx ↦ hd x (hX x hx).1)
      (fun x hx ↦ (hT₀ x (hX x hx).2).1.le) (fun x hx ↦ (hT₀ x (hX x hx).2).2.le) han han' hcons
    exact abs_sub_inv_le hs hε h1 h2
  · intro t ht n hn
    have hX : ∀ x ∈ Icc t (t + 1 / (s - δ)), T ≤ x ∧ T₀ ≤ x := fun x hx ↦
      ⟨(le_max_left _ _).trans (ht.trans hx.1), (le_max_right _ _).trans (ht.trans hx.1)⟩
    obtain ⟨t', ht', h⟩ := flicker_next hs₁ (fun x hx ↦ hd x (hX x hx).1)
      (fun x hx ↦ (hT₀ x (hX x hx).2).1.le) hn
    exact ⟨t', ht'.1, h⟩
  · set t₀ := max T T₀
    have hlt : t₀ < t₀ + 1 / (s - δ) := by have : 0 < 1 / (s - δ) := by positivity
                                           linarith
    have hX : ∀ x ∈ Icc t₀ (t₀ + 1 / (s - δ)), T ≤ x ∧ T₀ ≤ x := fun x hx ↦
      ⟨(le_max_left _ _).trans hx.1, (le_max_right _ _).trans hx.1⟩
    have hinc := gap_increment_ge hlt (fun x hx ↦ hd x (hX x hx).1)
      (fun x hx ↦ (hT₀ x (hX x hx).2).1.le)
    rw [show (s - δ) * (t₀ + 1 / (s - δ) - t₀) = 1 by field_simp; ring] at hinc
    have hc : ContinuousOn g (Icc t₀ (t₀ + 1 / (s - δ))) := fun x hx ↦
      (hd x (hX x hx).1).continuousAt.continuousWithinAt
    have hmem : ((⌈g t₀⌉ : ℤ) : ℝ) ∈ Icc (g t₀) (g (t₀ + 1 / (s - δ))) :=
      ⟨Int.le_ceil _, by linarith [Int.ceil_lt_add_one (g t₀)]⟩
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc hlt.le hc hmem
    exact ⟨u, hu.1, ⌈g t₀⌉, hgu⟩

end K3Atoms.PhaseAlignment
