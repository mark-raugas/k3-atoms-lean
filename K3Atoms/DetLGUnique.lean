module

public import Mathlib
public import K3Atoms.DetLGSector

/-!
# Uniqueness of the recessive solutions on the line

In the proof of Theorem `thm:det-lg` (v3, App. `app:det-lg`) the Liouville–Green
solutions `𝒲₀ = e^{−ut}(1 + ε₀)` and `𝒲₂ = e^{ut}(1 + ε₂)` of `𝒲'' = (u² + ψ)𝒲` on the line are
matched with Sibuya's solutions (Step 6) through the uniqueness of the solution recessive at
`+∞` (resp. `−∞`). Here that uniqueness is proved, for `Re u > 0` and `ψ` continuous: two
solutions with `y e^{ut} → 1` at `+∞` and `(y′ + uy)e^{ut}` bounded there coincide. The
Wronskian of the two is constant and is `e^{−2ut}` times a bounded function, so it vanishes;
the ratio is then constant near `+∞` with limit `1`; and a solution vanishing to first order at
one point vanishes everywhere (Grönwall).

Consequences:

* `LGPair.eq_of_re_pos`: an `LGPair ψ u` is unique when `Re u > 0`; so the universal
  quantifier over `LGPair`s in `LiouvilleNormalForm` costs nothing;
* `RecessiveNormalForm D`: the Liouville normal form stated for **one** pair of recessive
  solutions per `a`, normalised only by their limits at `±∞` (the form in which Step 6 of the
  v3 proof produces them, via Sibuya's asymptotics), without Olver's error bounds; it
  implies `LiouvilleNormalForm D` (`RecessiveNormalForm.toLiouvilleNormalForm`), and the
  converse holds under `VolterraLG`;
* `det_log2_golden_of_recessive`: Prop. `prop:det-log2` and Cor. `cor:det-golden` from
  `RecessiveNormalForm` and `VolterraLG`, without a sector hypothesis on the zeros.

## Main results

* `ode_eq_zero`: a solution of `y'' = qy` (`q` continuous) with `y(t₀) = y′(t₀) = 0` vanishes;
* `recessive_unique`, `recessive_unique_atBot`: uniqueness of the recessive solution at `±∞`;
* `LGPair.eq_of_re_pos`, `LGPair.wronskian_eq_of_re_pos`;
* `RecessiveNormalForm.toLiouvilleNormalForm`, `LiouvilleNormalForm.toRecessiveNormalForm`;
* `det_log2_golden_of_recessive`.

## References

* arXiv:2608.12191 (v3), Prop. `prop:det-log2`, Cor. `cor:det-golden`; App. `app:det-lg` (Theorem
  `thm:det-lg`)
* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 6 §§10–11
-/

@[expose] public section

namespace K3Atoms.DetLG

open Complex Filter Topology MeasureTheory Set SpecialValues K3Atoms.HWKB
  K3Atoms.ZetaReflection

/-! ### Uniqueness for `y'' = q y` -/

/-- A solution of `y'' = q y` (`q` continuous) with `y(t₀) = y′(t₀) = 0` vanishes on
`[t₀, ∞)`, with its derivative (Grönwall). -/
theorem ode_eq_zero_right {q y y' : ℝ → ℂ} (hq : Continuous q)
    (hy : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, HasDerivAt y' (q t * y t) t) {t₀ : ℝ}
    (h0 : y t₀ = 0) (h0' : y' t₀ = 0) {t : ℝ} (ht : t₀ ≤ t) : y t = 0 ∧ y' t = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := t₀) (b := t)).exists_bound_of_continuousOn
    hq.continuousOn
  set K : ℝ := max M 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hf : ∀ x, HasDerivAt (fun s ↦ (y s, y' s)) (y' x, q x * y x) x :=
    fun x ↦ (hy x).prodMk (hy' x)
  have hb : ∀ x ∈ Ico t₀ t, ‖(y' x, q x * y x)‖ ≤ (⟨K, by positivity⟩ : NNReal) *
      ‖(fun s ↦ (y s, y' s)) x‖ := by
    intro x hx
    have hqx : ‖q x‖ ≤ K := (hM x (Ico_subset_Icc_self hx)).trans (le_max_left _ _)
    show max ‖y' x‖ ‖q x * y x‖ ≤ K * max ‖y x‖ ‖y' x‖
    refine max_le ?_ ?_
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) hK1)
    · rw [norm_mul]
      exact mul_le_mul hqx (le_max_left _ _) (norm_nonneg _) (by positivity)
  have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt)
    (by simp [h0, h0']) hb t ⟨ht, le_rfl⟩
  simpa [Prod.ext_iff] using this

/-- **Uniqueness for `y'' = q y`**: a solution (`q` continuous) with `y(t₀) = y′(t₀) = 0`
vanishes identically, with its derivative. -/
theorem ode_eq_zero {q y y' : ℝ → ℂ} (hq : Continuous q)
    (hy : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, HasDerivAt y' (q t * y t) t) {t₀ : ℝ}
    (h0 : y t₀ = 0) (h0' : y' t₀ = 0) (t : ℝ) : y t = 0 ∧ y' t = 0 := by
  rcases le_total t₀ t with ht | ht
  · exact ode_eq_zero_right hq hy hy' h0 h0' ht
  · have hr : ∀ s : ℝ, HasDerivAt (fun x ↦ y (-x)) (-y' (-s)) s := fun s ↦ by
      simpa [Function.comp_def] using (hy (-s)).scomp s (hasDerivAt_neg s)
    have hr' : ∀ s : ℝ, HasDerivAt (fun x ↦ -y' (-x)) (q (-s) * y (-s)) s := fun s ↦ by
      exact ((hy' (-s)).scomp s (hasDerivAt_neg s)).neg.congr_deriv (by simp)
    have := ode_eq_zero_right (q := fun s ↦ q (-s)) (hq.comp continuous_neg) hr hr' (t₀ := -t₀)
      (by simpa using h0) (by simp [h0']) (neg_le_neg ht)
    simpa using this

/-! ### The recessive solution at `+∞` -/

/-- **Uniqueness of the recessive solution at `+∞`**: for `Re u > 0` and `q` continuous, two
solutions `y, z` of `y'' = q y` with `y e^{ut} → 1`, `z e^{ut} → 1` at `+∞` and
`(y′ + uy)e^{ut}`, `(z′ + uz)e^{ut}` bounded near `+∞` coincide, with their derivatives
(used in Step 6 of the proof of Theorem `thm:det-lg`, v3, App. `app:det-lg`).

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem recessive_unique {q y y' z z' : ℝ → ℂ} (hq : Continuous q) {u : ℂ} (hu : 0 < u.re)
    (hy : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, HasDerivAt y' (q t * y t) t)
    (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : ∀ t, HasDerivAt z' (q t * z t) t)
    (hyl : Tendsto (fun t : ℝ ↦ y t * exp (u * t)) atTop (𝓝 1))
    (hzl : Tendsto (fun t : ℝ ↦ z t * exp (u * t)) atTop (𝓝 1))
    (hyb : IsBoundedUnder (· ≤ ·) atTop fun t : ℝ ↦ ‖(y' t + u * y t) * exp (u * t)‖)
    (hzb : IsBoundedUnder (· ≤ ·) atTop fun t : ℝ ↦ ‖(z' t + u * z t) * exp (u * t)‖) :
    y = z ∧ y' = z' := by
  -- the Wronskian is constant
  set w : ℝ → ℂ := fun t ↦ y t * z' t - y' t * z t with hw
  have hwd : ∀ t, HasDerivAt w 0 t := by
    intro t
    have h := ((hy t).mul (hz' t)).sub ((hy' t).mul (hz t))
    convert h using 1
    ring
  have hwc : ∀ t, w t = w 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hwd x).differentiableAt) (fun x ↦ (hwd x).deriv) t 0
  -- `w e^{2ut}` is bounded near `+∞`, so `w = 0`
  obtain ⟨My, hMy⟩ := hyb
  obtain ⟨Mz, hMz⟩ := hzb
  rw [eventually_map] at hMy hMz
  have hy2 : ∀ᶠ t : ℝ in atTop, ‖y t * exp (u * t)‖ ≤ 2 :=
    (hyl.norm.eventually (ge_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < 2)))
  have hz2 : ∀ᶠ t : ℝ in atTop, ‖z t * exp (u * t)‖ ≤ 2 :=
    (hzl.norm.eventually (ge_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < 2)))
  have hnE : ∀ t : ℝ, ‖exp (u * t)‖ = Real.exp (u.re * t) := fun t ↦ by
    rw [Complex.norm_exp]; simp
  have hw0 : w 0 = 0 := by
    by_contra hne
    have hX : Tendsto (fun t : ℝ ↦ Real.exp (u.re * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hu)
    have hT := ((hX.atTop_mul_atTop₀ hX).const_mul_atTop (norm_pos_iff.mpr hne)).eventually_gt_atTop
      (2 * Mz + My * 2)
    obtain ⟨t, h1, h2, h3, h4, h5⟩ := (hT.and (hMy.and (hMz.and (hy2.and hz2)))).exists
    have hid : w 0 * (exp (u * t) * exp (u * t)) =
        y t * exp (u * t) * ((z' t + u * z t) * exp (u * t)) -
          (y' t + u * y t) * exp (u * t) * (z t * exp (u * t)) := by
      rw [← hwc t, hw]; ring
    have hle : ‖w 0 * (exp (u * t) * exp (u * t))‖ ≤ 2 * Mz + My * 2 := by
      rw [hid]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul (y t * exp (u * t)), norm_mul ((y' t + u * y t) * exp (u * t))]
      exact add_le_add (mul_le_mul h4 h3 (norm_nonneg _) (by norm_num))
        (mul_le_mul h2 h5 (norm_nonneg _) ((norm_nonneg _).trans h2))
    rw [norm_mul, norm_mul, hnE] at hle
    linarith
  have hw0' : ∀ t, w t = 0 := fun t ↦ (hwc t).trans hw0
  -- `y ≠ 0` near `+∞`
  have hyne : ∀ᶠ t : ℝ in atTop, y t * exp (u * t) ≠ 0 :=
    hyl.eventually_ne one_ne_zero
  obtain ⟨T, hT⟩ := eventually_atTop.mp hyne
  have hyT : ∀ t, T < t → y t ≠ 0 := fun t ht h ↦ hT t ht.le (by rw [h, zero_mul])
  -- the ratio `z / y` is constant on `(T, ∞)`
  have hgd : ∀ t ∈ Ioi T, HasDerivAt (z / y) 0 t := by
    intro t ht
    have h := (hz t).div (hy t) (hyT t ht)
    convert h using 1
    have := hw0' t
    simp only [hw] at this
    rw [show z' t * y t - z t * y' t = y t * z' t - y' t * z t by ring, this, zero_div]
  have hgc : ∀ t ∈ Ioi T, (z / y) t = (z / y) (T + 1) := fun t ht ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx ↦ (hgd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hgd x hx).deriv) ht (by simp : T + 1 ∈ Ioi T)
  -- and tends to `1`
  have hlim : Tendsto (z / y) atTop (𝓝 1) := by
    have h := hzl.div hyl one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop T] with t ht
    simp only [Pi.div_apply]
    rw [mul_div_mul_right _ _ (Complex.exp_ne_zero _)]
  have hc : (z / y) (T + 1) = 1 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_gt_atTop T] with t ht
    exact (hgc t ht).symm
  have hzy : ∀ t, T < t → z t = y t := by
    intro t ht
    have h := hgc t ht
    rw [hc, Pi.div_apply, div_eq_one_iff_eq (hyT t ht)] at h
    exact h
  have hzy' : ∀ t, T < t → z' t = y' t := by
    intro t ht
    have hev : z =ᶠ[𝓝 t] y := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr ht)] with s hs
      exact hzy s hs
    exact (hz t).unique ((hy t).congr_of_eventuallyEq hev)
  -- the difference vanishes to first order at `T + 1`, hence everywhere
  have hd : ∀ t, HasDerivAt (fun s ↦ z s - y s) (z' t - y' t) t :=
    fun t ↦ (hz t).sub (hy t)
  have hd' : ∀ t, HasDerivAt (fun s ↦ z' s - y' s) (q t * (z t - y t)) t := fun t ↦ by
    rw [mul_sub]; exact (hz' t).sub (hy' t)
  have h1 : T < T + 1 := by linarith
  have hzero := ode_eq_zero hq hd hd' (t₀ := T + 1) (by simp [hzy _ h1])
    (by simp [hzy' _ h1])
  exact ⟨funext fun t ↦ (sub_eq_zero.mp (hzero t).1).symm,
    funext fun t ↦ (sub_eq_zero.mp (hzero t).2).symm⟩

/-- **Uniqueness of the recessive solution at `−∞`**: for `Re u > 0` and `q` continuous, two
solutions with `y e^{−ut} → 1` at `−∞` and `(y′ − uy)e^{−ut}` bounded near `−∞` coincide
(`recessive_unique` after `t ↦ −t`).

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem recessive_unique_atBot {q y y' z z' : ℝ → ℂ} (hq : Continuous q) {u : ℂ}
    (hu : 0 < u.re)
    (hy : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, HasDerivAt y' (q t * y t) t)
    (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : ∀ t, HasDerivAt z' (q t * z t) t)
    (hyl : Tendsto (fun t : ℝ ↦ y t * exp (-(u * t))) atBot (𝓝 1))
    (hzl : Tendsto (fun t : ℝ ↦ z t * exp (-(u * t))) atBot (𝓝 1))
    (hyb : IsBoundedUnder (· ≤ ·) atBot fun t : ℝ ↦ ‖(y' t - u * y t) * exp (-(u * t))‖)
    (hzb : IsBoundedUnder (· ≤ ·) atBot fun t : ℝ ↦ ‖(z' t - u * z t) * exp (-(u * t))‖) :
    y = z ∧ y' = z' := by
  have hr : ∀ {f f' : ℝ → ℂ}, (∀ t, HasDerivAt f (f' t) t) →
      ∀ s : ℝ, HasDerivAt (fun x ↦ f (-x)) (-f' (-s)) s := fun hf s ↦ by
    simpa [Function.comp_def] using (hf (-s)).scomp s (hasDerivAt_neg s)
  have hr' : ∀ {f f' : ℝ → ℂ}, (∀ t, HasDerivAt f' (q t * f t) t) →
      ∀ s : ℝ, HasDerivAt (fun x ↦ -f' (-x)) (q (-s) * f (-s)) s := fun hf s ↦ by
    exact ((hf (-s)).scomp s (hasDerivAt_neg s)).neg.congr_deriv (by simp)
  have hl : ∀ {f : ℝ → ℂ}, Tendsto (fun t : ℝ ↦ f t * exp (-(u * t))) atBot (𝓝 1) →
      Tendsto (fun t : ℝ ↦ f (-t) * exp (u * t)) atTop (𝓝 1) := fun hf ↦ by
    have := hf.comp tendsto_neg_atTop_atBot
    refine this.congr fun t ↦ ?_
    simp
  have hb : ∀ {f f' : ℝ → ℂ},
      IsBoundedUnder (· ≤ ·) atBot (fun t : ℝ ↦ ‖(f' t - u * f t) * exp (-(u * t))‖) →
      IsBoundedUnder (· ≤ ·) atTop
        (fun t : ℝ ↦ ‖(-f' (-t) + u * f (-t)) * exp (u * t)‖) := by
    intro f f' hf
    obtain ⟨M, hM⟩ := hf
    refine ⟨M, ?_⟩
    rw [eventually_map] at hM ⊢
    filter_upwards [tendsto_neg_atTop_atBot.eventually hM] with t ht
    rw [show (-f' (-t) + u * f (-t)) * exp (u * t) =
        -((f' (-t) - u * f (-t)) * exp (-(u * ((-t : ℝ) : ℂ)))) by
      push_cast; rw [mul_neg, neg_neg]; ring, norm_neg]
    exact ht
  obtain ⟨h1, h2⟩ := recessive_unique (q := fun s ↦ q (-s)) (hq.comp continuous_neg) hu
    (hr hy) (hr' hy') (hr hz) (hr' hz') (hl hyl) (hl hzl) (hb hyb) (hb hzb)
  refine ⟨funext fun t ↦ by simpa using congr_fun h1 (-t),
    funext fun t ↦ by simpa using congr_fun h2 (-t)⟩

/-! ### Uniqueness of Liouville–Green pairs -/

namespace LGPair

variable {ψ : ℝ → ℂ} {u : ℂ}

theorem tailR_le {ψ : ℝ → ℂ} (hψ : Integrable ψ) (t : ℝ) : tailR ψ t ≤ totalVar ψ := by
  linarith [tailL_add_tailR hψ t, tailL_nonneg ψ t]

theorem tailL_le {ψ : ℝ → ℂ} (hψ : Integrable ψ) (t : ℝ) : tailL ψ t ≤ totalVar ψ := by
  linarith [tailL_add_tailR hψ t, tailR_nonneg ψ t]

/-- The bounds of an `LGPair` make `ε₀′` bounded on the line. -/
theorem isBoundedUnder₀ (hψ : Integrable ψ) (P : LGPair ψ u) :
    IsBoundedUnder (· ≤ ·) atTop fun t : ℝ ↦ ‖(P.W₀' t + u * P.W₀ t) * exp (u * t)‖ := by
  refine isBoundedUnder_of ⟨‖u‖ * (Real.exp (totalVar ψ / ‖u‖) - 1), fun t ↦ ?_⟩
  refine (P.bound₀' t).trans ?_
  gcongr
  exact tailR_le hψ t

/-- The bounds of an `LGPair` make `ε₂′` bounded on the line. -/
theorem isBoundedUnder₂ (hψ : Integrable ψ) (P : LGPair ψ u) :
    IsBoundedUnder (· ≤ ·) atBot fun t : ℝ ↦ ‖(P.W₂' t - u * P.W₂ t) * exp (-(u * t))‖ := by
  refine isBoundedUnder_of ⟨‖u‖ * (Real.exp (totalVar ψ / ‖u‖) - 1), fun t ↦ ?_⟩
  refine (P.bound₂' t).trans ?_
  gcongr
  exact tailL_le hψ t

theorem tendsto₀' (P : LGPair ψ u) :
    Tendsto (fun t : ℝ ↦ P.W₀ t * exp (u * t)) atTop (𝓝 1) := by
  simpa using P.tendsto₀.add_const 1

theorem tendsto₂' (P : LGPair ψ u) :
    Tendsto (fun t : ℝ ↦ P.W₂ t * exp (-(u * t))) atBot (𝓝 1) := by
  simpa using P.tendsto₂.add_const 1

/-- **A Liouville–Green pair is unique** when `Re u > 0` (`ψ` continuous and integrable): both
solutions are recessive at their end, so `recessive_unique` applies.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem eq_of_re_pos (hψ : Continuous ψ) (hψi : Integrable ψ) (hu : 0 < u.re)
    (P Q : LGPair ψ u) : P = Q := by
  have hq : Continuous fun t ↦ u ^ 2 + ψ t := continuous_const.add hψ
  obtain ⟨h0, h0'⟩ := recessive_unique hq hu P.hasDerivAt_W₀ P.hasDerivAt_W₀' Q.hasDerivAt_W₀
    Q.hasDerivAt_W₀' P.tendsto₀' Q.tendsto₀' (P.isBoundedUnder₀ hψi) (Q.isBoundedUnder₀ hψi)
  obtain ⟨h2, h2'⟩ := recessive_unique_atBot hq hu P.hasDerivAt_W₂ P.hasDerivAt_W₂'
    Q.hasDerivAt_W₂ Q.hasDerivAt_W₂' P.tendsto₂' Q.tendsto₂' (P.isBoundedUnder₂ hψi)
    (Q.isBoundedUnder₂ hψi)
  cases P; cases Q
  simp only at h0 h0' h2 h2'
  subst h0 h0' h2 h2'
  rfl

theorem subsingleton (hψ : Continuous ψ) (hψi : Integrable ψ) (hu : 0 < u.re) :
    Subsingleton (LGPair ψ u) :=
  ⟨eq_of_re_pos hψ hψi hu⟩

/-- The Wronskian of a Liouville–Green pair depends only on `ψ` and `u` (`Re u > 0`). -/
theorem wronskian_eq_of_re_pos (hψ : Continuous ψ) (hψi : Integrable ψ) (hu : 0 < u.re)
    (P Q : LGPair ψ u) (t s : ℝ) : P.wronskian t = Q.wronskian s := by
  rw [eq_of_re_pos hψ hψi hu P Q]
  exact Q.wronskian_const t s

end LGPair

/-! ### The Liouville normal form for recessive solutions -/

/-- A solution `y` of `y'' = (u² + ψ)y` on the line, **recessive at `+∞`** with the
normalisation `y e^{ut} → 1` and `(y′ + uy)e^{ut}` bounded near `+∞`. -/
structure IsRecessiveTop (ψ : ℝ → ℂ) (u : ℂ) (y y' : ℝ → ℂ) : Prop where
  hasDerivAt : ∀ t, HasDerivAt y (y' t) t
  hasDerivAt' : ∀ t, HasDerivAt y' ((u ^ 2 + ψ t) * y t) t
  tendsto : Tendsto (fun t : ℝ ↦ y t * exp (u * t)) atTop (𝓝 1)
  bounded : IsBoundedUnder (· ≤ ·) atTop fun t : ℝ ↦ ‖(y' t + u * y t) * exp (u * t)‖

/-- A solution `y` of `y'' = (u² + ψ)y` on the line, **recessive at `−∞`** with the
normalisation `y e^{−ut} → 1` and `(y′ − uy)e^{−ut}` bounded near `−∞`. -/
structure IsRecessiveBot (ψ : ℝ → ℂ) (u : ℂ) (y y' : ℝ → ℂ) : Prop where
  hasDerivAt : ∀ t, HasDerivAt y (y' t) t
  hasDerivAt' : ∀ t, HasDerivAt y' ((u ^ 2 + ψ t) * y t) t
  tendsto : Tendsto (fun t : ℝ ↦ y t * exp (-(u * t))) atBot (𝓝 1)
  bounded : IsBoundedUnder (· ≤ ·) atBot fun t : ℝ ↦ ‖(y' t - u * y t) * exp (-(u * t))‖

theorem LGPair.isRecessiveTop {ψ : ℝ → ℂ} {u : ℂ} (hψi : Integrable ψ) (P : LGPair ψ u) :
    IsRecessiveTop ψ u P.W₀ P.W₀' :=
  ⟨P.hasDerivAt_W₀, P.hasDerivAt_W₀', P.tendsto₀', P.isBoundedUnder₀ hψi⟩

theorem LGPair.isRecessiveBot {ψ : ℝ → ℂ} {u : ℂ} (hψi : Integrable ψ) (P : LGPair ψ u) :
    IsRecessiveBot ψ u P.W₂ P.W₂' :=
  ⟨P.hasDerivAt_W₂, P.hasDerivAt_W₂', P.tendsto₂', P.isBoundedUnder₂ hψi⟩

/-- **The Liouville normal form of the determinant, for one pair of recessive solutions**
(Steps 1, 2, 4, 5 and 6 of the proof of Theorem `thm:det-lg`, v3,
App. `app:det-lg`): as `LiouvilleNormalForm`, but for each `a` in the sector the identity
`D(a) = e^{iπ/10} e^{−uC} u^{−1} W[y₀, y₂]` is asked for **some** pair of solutions `y₀`
recessive at `+∞` and `y₂` recessive at `−∞`, normalised only by their limits
(`IsRecessiveTop`, `IsRecessiveBot`), not by Olver's error bounds. This is the form in which
Step 6 of the v3 proof produces the identity: Sibuya's subdominant solutions, after the
scaling and the Liouville transformation, are such a pair. By the uniqueness of recessive
solutions it implies `LiouvilleNormalForm D` (`toLiouvilleNormalForm`). Not formalized (see
`LiouvilleNormalForm`).

v3: beyond (cf. lem:det-strip, l. 5717; prop:det-log2, l. 5791) -/
structure RecessiveNormalForm (D : ℂ → ℂ) where
  /-- The potential on the line, `t ↦ ψ(t + ic)`. -/
  ψ : ℝ → ℂ
  ψ_cont : Continuous ψ
  ψ_int : Integrable ψ
  /-- The constant `C = lim (Φ + G)` at the `S₂` end. -/
  C : ℂ
  /-- `D(a) = e^{iπ/10} e^{−uC} u^{−1} W[y₀, y₂]` for one pair of recessive solutions. -/
  wronskian : ∀ a : ℂ, a ≠ 0 → |arg a| < 2 * Real.pi / 5 → ∃ y₀ y₀' y₂ y₂' : ℝ → ℂ,
    IsRecessiveTop ψ (a ^ (5 / 4 : ℂ)) y₀ y₀' ∧ IsRecessiveBot ψ (a ^ (5 / 4 : ℂ)) y₂ y₂' ∧
      D a = e10 * exp (-(a ^ (5 / 4 : ℂ) * C)) * (a ^ (5 / 4 : ℂ))⁻¹ *
        (y₀ 0 * y₂' 0 - y₀' 0 * y₂ 0)

/-- **`RecessiveNormalForm` implies `LiouvilleNormalForm`**: every `LGPair` consists of the
given recessive solutions (`recessive_unique`, `recessive_unique_atBot`).

v3: beyond (cf. prop:det-log2, l. 5791) -/
def RecessiveNormalForm.toLiouvilleNormalForm {D : ℂ → ℂ} (R : RecessiveNormalForm D) :
    LiouvilleNormalForm D where
  ψ := R.ψ
  ψ_cont := R.ψ_cont
  ψ_int := R.ψ_int
  C := R.C
  wronskian a ha harg P := by
    obtain ⟨y₀, y₀', y₂, y₂', h₀, h₂, hD⟩ := R.wronskian a ha harg
    have hu := re_cpow_pos ha harg
    have hq : Continuous fun t ↦ (a ^ (5 / 4 : ℂ)) ^ 2 + R.ψ t := continuous_const.add R.ψ_cont
    obtain ⟨e₀, e₀'⟩ := recessive_unique hq hu h₀.hasDerivAt h₀.hasDerivAt' P.hasDerivAt_W₀
      P.hasDerivAt_W₀' h₀.tendsto P.tendsto₀' h₀.bounded (P.isBoundedUnder₀ R.ψ_int)
    obtain ⟨e₂, e₂'⟩ := recessive_unique_atBot hq hu h₂.hasDerivAt h₂.hasDerivAt'
      P.hasDerivAt_W₂ P.hasDerivAt_W₂' h₂.tendsto P.tendsto₂' h₂.bounded
      (P.isBoundedUnder₂ R.ψ_int)
    rw [hD, LGPair.wronskian, ← e₀, ← e₀', ← e₂, ← e₂']

/-- Conversely, under `VolterraLG` a `LiouvilleNormalForm` gives a `RecessiveNormalForm` (with
the pair of an `LGPair`). -/
def LiouvilleNormalForm.toRecessiveNormalForm {D : ℂ → ℂ} (N : LiouvilleNormalForm D)
    (hV : VolterraLG) : RecessiveNormalForm D where
  ψ := N.ψ
  ψ_cont := N.ψ_cont
  ψ_int := N.ψ_int
  C := N.C
  wronskian a ha harg := by
    obtain ⟨P⟩ := hV N.ψ N.ψ_cont N.ψ_int _ (re_cpow_pos ha harg)
    exact ⟨P.W₀, P.W₀', P.W₂, P.W₂', P.isRecessiveTop N.ψ_int, P.isRecessiveBot N.ψ_int,
      N.wronskian a ha harg P⟩

/-- **Prop. `prop:det-log2` and Cor. `cor:det-golden` from one pair of recessive solutions**:
`det_log2_golden_of_lg_no_sec` with `LiouvilleNormalForm` replaced by the weaker
`RecessiveNormalForm` (one pair per `a`, normalised only at `±∞`), and no sector hypothesis on
the zeros.

v3-note: `(H_WKB)` is replaced by `VolterraLG` and `RecessiveNormalForm`, as in v3; no sector
hypothesis on the zeros beyond the branch condition `arg λ < 3π/5` of the zero data.

v3: eq:det-zeta0, l. 4994; prop:det-log2, l. 5791; cor:det-golden, l. 5824 -/
theorem det_log2_golden_of_recessive {ι : Type*} (Z : ZeroData ι) (hσ : Z.σ₀ < 2)
    {D : ℂ → ℂ} (hD : Differentiable ℂ D) {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10))))
    (R : RecessiveNormalForm D) (hV : VolterraLG) :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation Z ζc),
      (∀ s : ℂ, -(5 / 4 : ℝ) < s.re → s ≠ 5 / 4 → s ∈ C.U) ∧
      ζc 0 = 0 ∧ DetHadamard.kappa1 D (ζc 1) = 0 ∧
      (DetHadamard.kappa0 D (deriv ζc 0)).re = Real.log 2 ∧
      (∀ a, ‖D a‖ = 2 * ‖DetHadamard.zetaDet Z.lam (deriv ζc 0) (ζc 1) a‖) ∧
      deriv ζc 0 = -(Real.log Real.goldenRatio : ℂ) ∧
      exp (DetHadamard.kappa0 D (deriv ζc 0)) = 2 * e10 ∧
      ∃ k : ℤ, DetHadamard.kappa0 D (deriv ζc 0) =
        Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) :=
  det_log2_golden_of_lg_no_sec Z hσ hD hρ hDo hzeros hsib R.toLiouvilleNormalForm hV

end K3Atoms.DetLG
