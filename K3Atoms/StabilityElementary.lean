/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Elementary steps of the stability-condition arguments (arXiv v4)

Supports arXiv:2608.12191v4: short elementary steps of
several proofs in §`sec:cubic` and the Outlook, proved outright.

## Main results

* `tendsto_of_near_discrete` (Lemma `lem:single-scale`, proof): a continuous real function on a
  half-line that lies within `o(1)` of a translate `c + 2ℤ` of `2ℤ` converges;
* `gap_even_of_I0_zero`, `I0_ne_zero_of_gap_lt_two`, `I0_ne_zero_before_wall` (Lemma
  `lem:prod-path`(1), proof): if `I₀(w) = 0` then `ρ = 1 + iπI₀/K₀ = 1`, so the gap `g`
  (`ρ = |ρ|e^{iπg}`) is an even integer, hence `≥ 2` when `g > 0`; so `I₀ ≠ 0` wherever
  `0 < g < 2`, in particular up to the wall `g(t₀) = 1` when `g` is increasing;
* `R_gt_one`, `nu_phases_of_b`, `nu_phases_feasible` (Outlook, after Question `ques:G4`): for
  `θ ∈ (0, π/6)`, `R = sin(π/3 − θ)/sin θ > 1`, and for every `b ∈ (0, 1)`, in particular every
  `b < 2 − s`, there are `a + 1`, `c + 2` with the inequalities `eq:nu-phases`;
* `ZLPZ`, `Z_EC`, `Z_PL`, `arg_Z_PL`, `FL_phase` (Proposition `prop:fourfold-obstruction`,
  proof): `Z_{α,−1}(r, c, d) = −d + (α²/2)r + ic` on `ch^{−1}_{B₀,≤2} = (r, c, d)`;
  `Z(E′_C) = 6i`, `−iZ(E′_C) = −6`, `−iZ(P_L) = 3 + i(2α² + 7/8)` in the open first quadrant,
  so `F_L[2]` has phase `1 + arg/π ∈ (1, 3/2) ⊂ (s − 1, s)` for `s = 2`;
* `theta_iterate_rpow`, `L_rpow`, `indicial_roots`, `zero_sector_recurrence`
  (Lemma `lem:zero-sector`(1), proof): with `ϑ = x d/dx`, `ϑ^m x^{−s} = (−s)^m x^{−s}`,
  `𝓛x^{−s} = (−s)^{n+1}x^{−s} + (−1)^n 27(s − 1/3)(s − 2/3)x^{1−s}`, the leading coefficient at
  `x = ∞` vanishes exactly at `s = 1/3, 2/3`, and
  `(3h − 3d + 2)(3h − 3d + 1)(3h − 3d) = −27(d − h − 2/3)(d − h − 1/3)(d − h)`.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

namespace K3Atoms.StabilityElementary

/-! ### Convergence near a discrete set (Lemma `lem:single-scale`) -/

theorem int_eq_of_abs_lt {k n : ℤ} (h : |(2 * k : ℝ) - 2 * n| < 1) : k = n := by
  have h' := abs_lt.mp h
  have h1 : ((k - n : ℤ) : ℝ) < 1 := by push_cast; linarith
  have h2 : (-1 : ℝ) < ((k - n : ℤ) : ℝ) := by push_cast; linarith
  have : k - n < 1 := by exact_mod_cast h1
  have : -1 < k - n := by exact_mod_cast h2
  omega

theorem odd_not_near {k n : ℤ} (h : |(2 * n + 1 : ℝ) - 2 * k| < 1 / 2) : False := by
  have h' := abs_lt.mp h
  have h1 : ((2 * n + 1 - 2 * k : ℤ) : ℝ) < 1 := by push_cast; linarith
  have h2 : (-1 : ℝ) < ((2 * n + 1 - 2 * k : ℤ) : ℝ) := by push_cast; linarith
  have : 2 * n + 1 - 2 * k < 1 := by exact_mod_cast h1
  have : -1 < 2 * n + 1 - 2 * k := by exact_mod_cast h2
  omega

/-- **Convergence near a discrete set** (proof of Lemma `lem:single-scale`): a function continuous
on `[T, ∞)` that lies within `o(1)` of `c + 2ℤ` converges (to a point of `c + 2ℤ`).

v3: beyond -/
theorem tendsto_of_near_discrete {f : ℝ → ℝ} {c T : ℝ} (hf : ContinuousOn f (Ici T))
    (hnear : ∀ ε > 0, ∃ T' ≥ T, ∀ t ≥ T', ∃ n : ℤ, |f t - (c + 2 * n)| < ε) :
    ∃ n₀ : ℤ, Tendsto f atTop (𝓝 (c + 2 * n₀)) := by
  obtain ⟨T₁, hT₁, h₁⟩ := hnear (1 / 2) (by norm_num)
  obtain ⟨n₀, hn₀⟩ := h₁ T₁ le_rfl
  -- for `t ≥ T₁` the integer is `n₀`: otherwise `f` crosses an odd point `c + 2n₀ ± 1`
  have stay : ∀ t ≥ T₁, |f t - (c + 2 * n₀)| < 1 / 2 := by
    intro t ht
    obtain ⟨m, hm⟩ := h₁ t ht
    by_cases hmn : m = n₀
    · rwa [hmn] at hm
    exfalso
    have hc : ContinuousOn f (Icc T₁ t) := hf.mono fun x hx ↦ le_trans hT₁ hx.1
    have a0 := abs_lt.mp hn₀
    have am := abs_lt.mp hm
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · -- `m < n₀`: `f` passes `c + 2(n₀ − 1) + 1`
      have hm' : (m : ℝ) ≤ n₀ - 1 := by
        have : m ≤ n₀ - 1 := by omega
        exact_mod_cast this
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht hc
        (⟨by push_cast; linarith, by push_cast; linarith⟩ : c + 2 * ((n₀ - 1 : ℤ) : ℝ) + 1 ∈ Icc (f t) (f T₁))
      obtain ⟨k, hk⟩ := h₁ s (le_trans le_rfl hs.1)
      rw [hfs] at hk
      exact odd_not_near (n := n₀ - 1) (k := k) (by
        have : (2 * ((n₀ - 1 : ℤ) : ℝ) + 1) - 2 * k = c + 2 * ((n₀ - 1 : ℤ) : ℝ) + 1 - (c + 2 * k) := by
          ring
        rw [this]; exact hk)
    · -- `m > n₀`: `f` passes `c + 2n₀ + 1`
      have hm' : (n₀ : ℝ) + 1 ≤ m := by
        have : n₀ + 1 ≤ m := by omega
        exact_mod_cast this
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht hc
        (⟨by linarith, by linarith⟩ : c + 2 * (n₀ : ℝ) + 1 ∈ Icc (f T₁) (f t))
      obtain ⟨k, hk⟩ := h₁ s (le_trans le_rfl hs.1)
      rw [hfs] at hk
      exact odd_not_near (n := n₀) (k := k) (by
        have : (2 * (n₀ : ℝ) + 1) - 2 * k = c + 2 * (n₀ : ℝ) + 1 - (c + 2 * k) := by ring
        rw [this]; exact hk)
  refine ⟨n₀, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨T₂, -, h₂⟩ := hnear (min ε (1 / 2)) (lt_min hε (by norm_num))
  refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
  obtain ⟨k, hk⟩ := h₂ t (le_trans (le_max_right _ _) ht)
  have hs := stay t (le_trans (le_max_left _ _) ht)
  have hk2 : |f t - (c + 2 * k)| < 1 / 2 := lt_of_lt_of_le hk (min_le_right _ _)
  have hkn : k = n₀ := int_eq_of_abs_lt (by
    have a := abs_lt.mp hk2
    have b := abs_lt.mp hs
    rw [abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, ← hkn]
  exact lt_of_lt_of_le hk (min_le_left _ _)

/-! ### The even-integer step of Lemma `lem:prod-path`(1) -/

/-- **`I₀(w) = 0` forces an even gap**: if `ρ = 1 + iπI₀/K₀ = r e^{iπg}` with `r > 0` and
`I₀ = 0`, then `g ∈ 2ℤ`.

v3: beyond (cf. lem:prod-path, l. 1824; lem:gap-monotone, l. 1512) -/
theorem gap_even_of_I0_zero {K I₀ : ℂ} {g r : ℝ} (hr : 0 < r)
    (hρ : 1 + π * I * I₀ / K = r * cexp (π * g * I)) (hI : I₀ = 0) : ∃ n : ℤ, g = 2 * n := by
  rw [hI, mul_zero, zero_div, add_zero] at hρ
  have hn : ‖(1 : ℂ)‖ = r := by
    rw [hρ, norm_mul, show (π * g * I : ℂ) = ((π * g : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [norm_one] at hn
  rw [← hn, ofReal_one, one_mul] at hρ
  obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.mp hρ.symm
  refine ⟨n, ?_⟩
  have h := congrArg Complex.im hn'
  simp at h
  have hπ := Real.pi_pos
  nlinarith [h]

/-- **`I₀ ≠ 0` where `0 < g < 2`** (Lemma `lem:prod-path`(1), proof): along the path,
`ρ(t) = 1 + iπI₀(t)/K₀(t) = r(t)e^{iπg(t)}` with `r(t) > 0`; if `0 < g < 2` on a set of times,
then `I₀ ≠ 0` there (so `b_j ≠ 0`).

v3: beyond (cf. lem:prod-path, l. 1824; lem:gap-monotone, l. 1512) -/
theorem I0_ne_zero_of_gap_lt_two {S : Set ℝ} {K I₀ : ℝ → ℂ} {g r : ℝ → ℝ}
    (hr : ∀ t ∈ S, 0 < r t) (hρ : ∀ t ∈ S, 1 + π * I * I₀ t / K t = r t * cexp (π * g t * I))
    (hpos : ∀ t ∈ S, 0 < g t) (hlt : ∀ t ∈ S, g t < 2) : ∀ t ∈ S, I₀ t ≠ 0 := by
  intro t ht h0
  obtain ⟨n, hn⟩ := gap_even_of_I0_zero (hr t ht) (hρ t ht) h0
  have h1 := hpos t ht
  have h2 := hlt t ht
  rw [hn] at h1 h2
  have : (0 : ℝ) < n := by linarith
  have : (n : ℝ) < 1 := by linarith
  have : (0 : ℤ) < n := by exact_mod_cast ‹(0 : ℝ) < n›
  have : n < (1 : ℤ) := by exact_mod_cast ‹(n : ℝ) < 1›
  omega

/-- **Up to the wall** (Lemma `lem:prod-path`(1), proof): if `g` is positive and increasing on
`(0, ∞)` with `g(t₀) = 1` at the wall, then `I₀(t) ≠ 0` for `0 < t ≤ t₀`.

v3: beyond (cf. lem:prod-path, l. 1824; lem:gap-monotone, l. 1512) -/
theorem I0_ne_zero_before_wall {K I₀ : ℝ → ℂ} {g r : ℝ → ℝ} {t₀ : ℝ}
    (hr : ∀ t, 0 < t → 0 < r t) (hρ : ∀ t, 0 < t → 1 + π * I * I₀ t / K t = r t * cexp (π * g t * I))
    (hpos : ∀ t, 0 < t → 0 < g t) (hmono : MonotoneOn g (Ioi 0)) (hwall : g t₀ = 1)
    (ht₀ : 0 < t₀) : ∀ t, 0 < t → t ≤ t₀ → I₀ t ≠ 0 := by
  intro t ht htt
  refine I0_ne_zero_of_gap_lt_two (S := Ioc 0 t₀) (fun s hs ↦ hr s hs.1) (fun s hs ↦ hρ s hs.1)
    (fun s hs ↦ hpos s hs.1) (fun s hs ↦ ?_) t ⟨ht, htt⟩
  have := hmono hs.1 (show t₀ ∈ Ioi 0 from ht₀) hs.2
  linarith

/-! ### The phase intervals of the Outlook (`eq:nu-phases`) -/

/-- `R = sin(π/3 − θ)/sin θ > 1` for `0 < θ < π/6`.

v3: beyond (cf. prop:twisted-path, l. 2927; ques:G4, l. 6203) -/
theorem R_gt_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 6) : 1 < Real.sin (π / 3 - θ) / Real.sin θ := by
  have hp := Real.pi_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  rw [one_lt_div hs]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- **Feasibility of `eq:nu-phases` for a given `b`**: for `0 < θ < π/6` and `0 < b < 1` there
are `x = a + 1`, `y = c + 2` with `b < x < y < 1` and `1 − b < R(1 − x)`.

v3: beyond (cf. prop:twisted-path, l. 2927; ques:G4, l. 6203) -/
theorem nu_phases_of_b {θ b : ℝ} (h0 : 0 < θ) (h1 : θ < π / 6) (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ x y : ℝ, b < x ∧ x < y ∧ y < 1 ∧
      1 - b < Real.sin (π / 3 - θ) / Real.sin θ * (1 - x) := by
  set R := Real.sin (π / 3 - θ) / Real.sin θ
  have hR : 1 < R := R_gt_one h0 h1
  have hR0 : 0 < R := by linarith
  -- `b < 1 − (1 − b)/R`
  have hq : (1 - b) / R < 1 - b := by rw [div_lt_iff₀ hR0]; nlinarith
  set x := (b + (1 - (1 - b) / R)) / 2
  refine ⟨x, (x + 1) / 2, by simp only [x]; linarith, ?_, ?_, ?_⟩
  · have : x < 1 := by simp only [x]; have := div_pos (by linarith : (0 : ℝ) < 1 - b) hR0; linarith
    linarith
  · have : x < 1 := by simp only [x]; have := div_pos (by linarith : (0 : ℝ) < 1 - b) hR0; linarith
    linarith
  · have hx : x < 1 - (1 - b) / R := by simp only [x]; linarith
    have : (1 - b) / R < 1 - x := by linarith
    rw [div_lt_iff₀ hR0] at this
    linarith

/-- **The Outlook's choice**: for `0 < θ < π/6` and `s < 2`, choose `b < 2 − s` first, then
`a + 1`, `c + 2` as in `eq:nu-phases`.

v3: beyond (cf. prop:twisted-path, l. 2927; ques:G4, l. 6203) -/
theorem nu_phases_feasible {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < π / 6) (hs : s < 2) :
    ∃ b x y : ℝ, b < 2 - s ∧ 0 < b ∧ b < x ∧ x < y ∧ y < 1 ∧
      1 - b < Real.sin (π / 3 - θ) / Real.sin θ * (1 - x) := by
  set b := min (2 - s) 1 / 2
  have hb0 : 0 < b := by simp only [b]; have : 0 < min (2 - s) 1 := lt_min (by linarith) one_pos; linarith
  have hb1 : b < 1 := by simp only [b]; have := min_le_right (2 - s) 1; linarith
  have hb2 : b < 2 - s := by
    simp only [b]; have := min_le_left (2 - s) 1; have : 0 < min (2 - s) 1 := lt_min (by linarith) one_pos
    linarith
  obtain ⟨x, y, h⟩ := nu_phases_of_b h0 h1 hb0 hb1
  exact ⟨b, x, y, hb2, hb0, h⟩

/-! ### The charges of Proposition `prop:fourfold-obstruction` -/

/-- `Z_{α,−1} = −ch₂ + (α²/2)ch₀ + i ch₁` on `ch^{−1}_{B₀,≤2} = (r, c, d)`.

v3: beyond (cf. prop:fourfold-obstruction, l. 4076) -/
noncomputable def ZLPZ (α r c d : ℝ) : ℂ := ((-d + α ^ 2 / 2 * r : ℝ) : ℂ) + (c : ℂ) * I

/-- `Z_{α,−1}(E′_C) = 6i` for `ch = (0, 6, 0)`; the shift `E′_C[1]` (that is, `F′_C[1]`) has
`−iZ = −iZ_{α,−1}(E′_C[1]) = −6`, of phase `1`.

v3: beyond (cf. prop:fourfold-obstruction, l. 4076) -/
theorem Z_EC (α : ℝ) : ZLPZ α 0 6 0 = 6 * I ∧ -I * (-ZLPZ α 0 6 0) = -6 ∧
    arg (-I * (-ZLPZ α 0 6 0)) = π := by
  have h : ZLPZ α 0 6 0 = 6 * I := by unfold ZLPZ; push_cast; ring
  have h2 : -I * (-ZLPZ α 0 6 0) = -6 := by rw [h]; linear_combination (6 : ℂ) * I_sq
  refine ⟨h, h2, ?_⟩
  rw [h2, show (-6 : ℂ) = ((-6 : ℝ) : ℂ) by push_cast; ring]
  exact Complex.arg_ofReal_of_neg (by norm_num)

/-- `−iZ_{α,−1}(P_L) = 3 + i(2α² + 7/8)` for `ch = (−4, 3, 7/8)`.

v3: beyond (cf. prop:fourfold-obstruction, l. 4076) -/
theorem Z_PL (α : ℝ) : -I * ZLPZ α (-4) 3 (7 / 8) = 3 + ((2 * α ^ 2 + 7 / 8 : ℝ) : ℂ) * I := by
  unfold ZLPZ
  push_cast
  linear_combination (-3 : ℂ) * I_sq

/-- `−iZ(P_L)` lies in the open first quadrant: `0 < arg < π/2`.

v3: beyond (cf. prop:fourfold-obstruction, l. 4076) -/
theorem arg_Z_PL (α : ℝ) :
    0 < arg (-I * ZLPZ α (-4) 3 (7 / 8)) ∧ arg (-I * ZLPZ α (-4) 3 (7 / 8)) < π / 2 := by
  rw [Z_PL]
  set z : ℂ := 3 + ((2 * α ^ 2 + 7 / 8 : ℝ) : ℂ) * I
  have hre : z.re = 3 := by
    simp only [z, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_zero, mul_one, sub_zero]
    norm_num
  have him : z.im = 2 * α ^ 2 + 7 / 8 := by
    simp only [z, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, mul_one, add_zero]
    norm_num
  have hpos : 0 < z.im := by rw [him]; positivity
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (fun h ↦ by rw [h] at hre; simp at hre)
  rw [Complex.arg_of_re_nonneg (by rw [hre]; norm_num)]
  constructor
  · exact Real.arcsin_pos.mpr (div_pos hpos hn)
  · rw [Real.arcsin_lt_pi_div_two, div_lt_one hn]
    have h1 := Complex.abs_im_le_norm z
    have h2 : |z.im| ≠ ‖z‖ := by
      intro h
      have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [← h, sq_abs, hre] at hsq
      linarith
    rw [abs_of_pos hpos] at h1 h2
    exact lt_of_le_of_ne h1 h2

/-- **The phase of `F_L[2]`**: `Φ(F_L) = P_L[−1]`, so `F_L[2] = Φ⁻¹(P_L[1])` has phase
`1 + arg(−iZ(P_L))/π ∈ (1, 3/2)`, inside `(s − 1, s)` for `s = φ(K^x) = 2`.

v3: beyond (cf. prop:fourfold-obstruction, l. 4076) -/
theorem FL_phase (α : ℝ) :
    let φ := 1 + arg (-I * ZLPZ α (-4) 3 (7 / 8)) / π
    1 < φ ∧ φ < 3 / 2 ∧ (2 : ℝ) - 1 < φ ∧ φ < 2 := by
  intro φ
  have h := arg_Z_PL α
  have hp := Real.pi_pos
  have h1 : 0 < arg (-I * ZLPZ α (-4) 3 (7 / 8)) / π := div_pos h.1 hp
  have h2 : arg (-I * ZLPZ α (-4) 3 (7 / 8)) / π < 1 / 2 := by
    rw [div_lt_iff₀ hp]; linarith
  refine ⟨by simp only [φ]; linarith, by simp only [φ]; linarith, by simp only [φ]; linarith,
    by simp only [φ]; linarith⟩

/-! ### The indicial equation of Lemma `lem:zero-sector` -/

/-- `ϑ = x d/dx`. -/
noncomputable def vt (f : ℝ → ℝ) : ℝ → ℝ := fun x ↦ x * deriv f x

/-- `ϑ^m x^{−s} = (−s)^m x^{−s}` on `x > 0`.

v3: beyond (cf. lem:zero-sector, l. 2765) -/
theorem theta_iterate_rpow (s : ℝ) (m : ℕ) :
    ∀ x : ℝ, 0 < x → (vt^[m] fun y ↦ y ^ (-s)) x = (-s) ^ m * x ^ (-s) := by
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    show x * deriv (vt^[m] fun y ↦ y ^ (-s)) x = _
    have heq : (vt^[m] fun y ↦ y ^ (-s)) =ᶠ[𝓝 x] fun y ↦ (-s) ^ m * y ^ (-s) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using ih y hy
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun y ↦ (-s) ^ m * y ^ (-s)) ((-s) ^ m * ((-s) * x ^ (-s - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _
    rw [hd.deriv, Real.rpow_sub_one hx.ne']
    field_simp
    ring

/-- `𝓛 = ϑ^{n+1} + (−1)^n 27 x (ϑ + 1/3)(ϑ + 2/3)`, with `(ϑ + 1/3)(ϑ + 2/3) = ϑ² + ϑ + 2/9`. -/
noncomputable def Lop (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ := fun x ↦
  (vt^[n + 1] f) x + (-1) ^ n * 27 * x * ((vt^[2] f) x + (vt f) x + 2 / 9 * f x)

/-- **`𝓛` on `x^{−s}`**: `𝓛x^{−s} = (−s)^{n+1}x^{−s} + (−1)^n 27(s − 1/3)(s − 2/3)x^{1−s}`; the
coefficient of the leading term at `x = ∞` is `(−1)^n 27(s − 1/3)(s − 2/3)`.

v3: beyond (cf. lem:zero-sector, l. 2765) -/
theorem L_rpow (n : ℕ) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    Lop n (fun y ↦ y ^ (-s)) x
      = (-s) ^ (n + 1) * x ^ (-s) + (-1) ^ n * 27 * (s - 1 / 3) * (s - 2 / 3) * x ^ (1 - s) := by
  unfold Lop
  have h1 := theta_iterate_rpow s 1 x hx
  have h2 := theta_iterate_rpow s 2 x hx
  rw [Function.iterate_one] at h1
  rw [theta_iterate_rpow s (n + 1) x hx, h1, h2, show (1 : ℝ) - s = 1 + -s by ring,
    Real.rpow_add hx, Real.rpow_one]
  ring

/-- The leading coefficient vanishes exactly at `s = 1/3` and `s = 2/3` (the formal solutions
`x^{−1/3} = z^{r/3}`, `x^{−2/3} = z^{2r/3}`).

v3: beyond (cf. lem:zero-sector, l. 2765) -/
theorem indicial_roots (n : ℕ) (s : ℝ) :
    (-1) ^ n * 27 * (s - 1 / 3) * (s - 2 / 3) = 0 ↔ s = 1 / 3 ∨ s = 2 / 3 := by
  have h : ((-1 : ℝ) ^ n * 27) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)
  rw [show (-1 : ℝ) ^ n * 27 * (s - 1 / 3) * (s - 2 / 3) = ((-1) ^ n * 27) * ((s - 1 / 3) * (s - 2 / 3))
    by ring, mul_eq_zero, or_iff_right h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **The recurrence of the coefficients of `𝓘`**:
`∏_{k=3d−2}^{3d}(3h − k) = −27(d − h − 2/3)(d − h − 1/3)(d − h)`.

v3: beyond (cf. lem:zero-sector, l. 2765) -/
theorem zero_sector_recurrence {R : Type*} [CommRing R] [Algebra ℚ R] (h d : R) :
    (3 * h - (3 * d - 2)) * (3 * h - (3 * d - 1)) * (3 * h - 3 * d)
      = -27 * (d - h - algebraMap ℚ R (2 / 3)) * (d - h - algebraMap ℚ R (1 / 3)) * (d - h) := by
  have hb : algebraMap ℚ R (2 / 3) = 2 * algebraMap ℚ R (1 / 3) := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have e1 : (3 : R) * algebraMap ℚ R (1 / 3) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; norm_num
  rw [hb]
  linear_combination (-(27 * (d - h) ^ 2 - 6 * (d - h) * (3 * algebraMap ℚ R (1 / 3) + 1))) * e1

end K3Atoms.StabilityElementary
