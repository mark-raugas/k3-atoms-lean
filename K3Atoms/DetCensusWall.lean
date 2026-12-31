module

public import Mathlib
public import K3Atoms.DetCensusCore
public import K3Atoms.DetWinding

/-!
# One simple zero per Bohr–Sommerfeld level near the wall, and disjoint discs

Supports, in arXiv:2608.12191 (v3), Cor. `cor:det-bs` and
Prop. `prop:det-zeros-eff`: the Rouché step in the coordinate `w = Z₀(γ₊)(a)`, its pull-back
along a conformal chart `a ↦ w`, and the disjointness of the discs `U_n`.

Near the wall the zeros of `D` are the zeros of `F = 1 + e^{−w} + ϱ₁`, with `w = Z₀(γ₊)(a)`
(proof of Prop. `prop:det-zeros-eff`, "Reduction near the wall"). The Bohr–Sommerfeld centres
are `c_n = −(2n+1)πi` (`wallCentre`).

* `exp_neg_wall`, `one_add_exp_neg_eq`: `1 + e^{−w} = 1 − e^{−(w − c_n)}`;
* `wall_rouche`: for `0 < η ≤ 3/5` and `|ϱ| ≤ η/2` on `|w − c_n| = η` (`ϱ` holomorphic on the
  closed disc), `F` has exactly one zero in `|w − c_n| < η`, and it is simple
  (from `K3Atoms.DetCensusCore.census_rouche`, Tau Ceti's Rouché theorem);
* `wall_balls_disjoint`: the discs `|w − c_n| < η`, `|w − c_m| < η'` with `η, η' ≤ π` are
  disjoint for `n ≠ m`;
* `wall_rouche_comp`: the same in the `a`-plane, for a chart `Φ` injective on `U` with
  nonvanishing derivative whose image covers the disc: one zero, simple;
* `cpow_five_quarter_inj`, `leadingChart_injOn`: `a ↦ κ a^{5/4}` (`κ ≠ 0`) is injective on
  `{a ≠ 0, 2π/5 ≤ arg a ≤ 4π/5}`, the chart of the leading period `Z₀(γ₊)`;
* `mapsTo_ball_of_deriv_le`, `disjoint_of_mapsTo`: if `r_n sup_{U_n} |Φ′| < 1` and
  `Φ(â_n) = c_n`, then `Φ(U_n) ⊆ {|w − c_n| < 1}` and the `U_n` are pairwise disjoint;
  `injective_of_mem_disjoint`: one zero per disc gives distinct zeros;
* `wall_deriv_margin`: the numerical step `2^{1/4} η ((x+1)/(x−1)) < 1` for `η ≤ 0.212`,
  `x ≥ 3π`.

The certified inputs (the bound `ϱ̄` of Lemma `lem:det-lg-eff`, `η_n ≤ η₁ < 0.212`, and the
remainder bound `|ϱ₁| ≤ η_n/2` on the circle) are hypotheses.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace K3Atoms.DetCensusWall

/-- The Bohr–Sommerfeld centre `c_n = −(2n+1)πi` in the coordinate `w = Z₀(γ₊)(a)`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
noncomputable def wallCentre (n : ℤ) : ℂ := -((2 * n + 1) * π * I)

theorem exp_neg_wall (n : ℤ) : exp (-((2 * n + 1) * π * I)) = -1 := by
  have : -((2 * (n : ℂ) + 1) * π * I) = ((-n - 1 : ℤ) : ℂ) * (2 * π * I) + π * I := by
    push_cast; ring
  rw [this, exp_add, exp_int_mul_two_pi_mul_I, exp_pi_mul_I]; ring

/-- `1 + e^{−w} = 1 − e^{−(w − c_n)}`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem one_add_exp_neg_eq (n : ℤ) (w : ℂ) :
    1 + exp (-w) = 1 - exp (-(w - wallCentre n)) := by
  rw [wallCentre, show -(w - -((2 * (n : ℂ) + 1) * π * I)) = -w + -((2 * n + 1) * π * I) by
    ring, exp_add, exp_neg_wall]
  ring

/-- **One simple zero per level** (Rouché step of Prop. `prop:det-zeros-eff`, Cor. `cor:det-bs`):
for `0 < η ≤ 3/5`, `ϱ` holomorphic on `|w − c_n| ≤ η` with `|ϱ| ≤ η/2` on `|w − c_n| = η`,
`1 + e^{−w} + ϱ(w)` has exactly one zero in `|w − c_n| < η`, and it is simple.

v3: beyond (cf. prop:det-zeros-eff, l. 9240; cor:det-bs, l. 7785) -/
theorem wall_rouche (n : ℤ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 3 / 5) {ϱ : ℂ → ℂ}
    (hϱ : AnalyticOnNhd ℂ ϱ (closedBall (wallCentre n) η))
    (hb : ∀ w ∈ sphere (wallCentre n) η, ‖ϱ w‖ ≤ η / 2) :
    (∃! w, w ∈ ball (wallCentre n) η ∧ 1 + exp (-w) + ϱ w = 0) ∧
      ∀ w ∈ ball (wallCentre n) η, 1 + exp (-w) + ϱ w = 0 →
        deriv (fun v ↦ 1 + exp (-v) + ϱ v) w ≠ 0 := by
  set c := wallCentre n with hc
  set ϱ' : ℂ → ℂ := fun z ↦ ϱ (z + c) with hϱ'
  have hshift : ∀ v, 1 + exp (-v) + ϱ v = 1 - exp (-(v - c)) + ϱ' (v - c) := by
    intro v; rw [one_add_exp_neg_eq n v, ← hc, hϱ']; simp
  have hA : AnalyticOnNhd ℂ ϱ' (closedBall 0 η) := by
    intro z hz
    have hz' : z + c ∈ closedBall c η := by simpa [mem_closedBall, dist_eq_norm] using hz
    exact AnalyticAt.comp (g := ϱ) (f := fun w ↦ w + c) (hϱ _ hz') (by fun_prop)
  have hB : ∀ z ∈ sphere (0 : ℂ) η, ‖ϱ' z‖ ≤ η / 2 := fun z hz ↦
    hb _ (by simpa [mem_sphere, dist_eq_norm] using hz)
  have hε : η / 2 < 2 * η + 1 - Real.exp η := by
    have := DetCensusCore.margin_two_mul (ε := η / 2) (by linarith) (by linarith)
    rwa [show 2 * (η / 2) = η by ring] at this
  obtain ⟨⟨z, ⟨hz, hGz⟩, hu⟩, hd⟩ :=
    DetCensusCore.census_rouche_of_bound hη (by linarith [Real.pi_gt_three]) hA hB hε
  have hF : (fun v ↦ 1 + exp (-v) + ϱ v) = fun v ↦ (fun z ↦ 1 - exp (-z) + ϱ' z) (v - c) := by
    funext v; exact hshift v
  have hmem : ∀ v, v ∈ ball c η ↔ v - c ∈ ball (0 : ℂ) η := fun v ↦ by
    simp [mem_ball, dist_eq_norm]
  refine ⟨⟨z + c, ⟨?_, ?_⟩, fun w ⟨hw, hFw⟩ ↦ ?_⟩, fun w hw hFw ↦ ?_⟩
  · rw [hmem]; simpa using hz
  · rw [hshift]; simpa using hGz
  · have := hu (w - c) ⟨(hmem w).1 hw, by rw [← hshift]; exact hFw⟩
    linear_combination this
  · rw [hF, deriv_comp_sub_const (f := fun z ↦ 1 - exp (-z) + ϱ' z)]
    exact hd (w - c) ((hmem w).1 hw) (by rw [← hshift]; exact hFw)

/-- `dist(c_n, c_m) = 2π|n − m|`. -/
theorem dist_wallCentre (n m : ℤ) : dist (wallCentre n) (wallCentre m) = 2 * π * |((n - m : ℤ) : ℝ)| := by
  rw [dist_eq_norm]
  have : wallCentre n - wallCentre m = ((-(2 * π * ((n - m : ℤ) : ℝ)) : ℝ) : ℂ) * I := by
    simp only [wallCentre]; push_cast; ring
  rw [this, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

/-- **The level discs are disjoint**: for `n ≠ m` and `η, η' ≤ π`, the discs `|w − c_n| < η`
and `|w − c_m| < η'` are disjoint.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem wall_balls_disjoint {n m : ℤ} (h : n ≠ m) {η η' : ℝ} (hη : η ≤ π) (hη' : η' ≤ π) :
    Disjoint (ball (wallCentre n) η) (ball (wallCentre m) η') := by
  refine ball_disjoint_ball ?_
  rw [dist_wallCentre]
  have h1 : (1 : ℝ) ≤ |((n - m : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  nlinarith [Real.pi_pos]

/-- **One simple zero per level in the `a`-plane** (Prop. `prop:det-zeros-eff`, Cor. `cor:det-bs`):
for a chart `Φ` (`w = Φ(a)`, e.g. `Z₀(γ₊)`) injective on `U`, differentiable with `Φ′ ≠ 0` there,
whose image covers `|w − c_n| < η`, the function `1 + e^{−Φ(a)} + ϱ(Φ(a))` has exactly one zero
`a ∈ U` with `|Φ(a) − c_n| < η`, and it is simple.

v3: beyond (cf. prop:det-zeros-eff, l. 9240; cor:det-bs, l. 7785) -/
theorem wall_rouche_comp (n : ℤ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 3 / 5) {ϱ : ℂ → ℂ}
    (hϱ : AnalyticOnNhd ℂ ϱ (closedBall (wallCentre n) η))
    (hb : ∀ w ∈ sphere (wallCentre n) η, ‖ϱ w‖ ≤ η / 2) {Φ : ℂ → ℂ} {U : Set ℂ}
    (hinj : InjOn Φ U) (hsurj : ball (wallCentre n) η ⊆ Φ '' U)
    (hΦ : ∀ a ∈ U, DifferentiableAt ℂ Φ a) (hΦ' : ∀ a ∈ U, deriv Φ a ≠ 0) :
    (∃! a, a ∈ U ∧ Φ a ∈ ball (wallCentre n) η ∧ 1 + exp (-Φ a) + ϱ (Φ a) = 0) ∧
      ∀ a ∈ U, Φ a ∈ ball (wallCentre n) η → 1 + exp (-Φ a) + ϱ (Φ a) = 0 →
        deriv (fun b ↦ 1 + exp (-Φ b) + ϱ (Φ b)) a ≠ 0 := by
  obtain ⟨⟨w, ⟨hw, hFw⟩, hu⟩, hd⟩ := wall_rouche n hη hη1 hϱ hb
  obtain ⟨a, ha, rfl⟩ := hsurj hw
  refine ⟨⟨a, ⟨ha, hw, hFw⟩, fun b ⟨hb', hbw, hFb⟩ ↦ hinj hb' ha (hu _ ⟨hbw, hFb⟩)⟩,
    fun b hb' hbw hFb ↦ ?_⟩
  have hϱd : DifferentiableAt ℂ ϱ (Φ b) :=
    (hϱ _ (ball_subset_closedBall hbw)).differentiableAt
  have hFd : DifferentiableAt ℂ (fun v ↦ 1 + exp (-v) + ϱ v) (Φ b) := by fun_prop
  have hcomp : (fun b ↦ 1 + exp (-Φ b) + ϱ (Φ b)) = (fun v ↦ 1 + exp (-v) + ϱ v) ∘ Φ := rfl
  rw [hcomp, deriv_comp b hFd (hΦ b hb')]
  exact mul_ne_zero (hd _ hbw hFb) (hΦ' b hb')

/-- If `|2πn| < 2π` for an integer `n`, then `n = 0`. -/
theorem int_eq_zero_of_abs_lt_two_pi {n : ℤ} (h : |2 * π * n| < 2 * π) : n = 0 := by
  by_contra hne
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h
  nlinarith [Real.pi_pos]

/-- **`a ↦ a^{5/4}` is injective on directions spanning less than `8π/5`.**

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem cpow_five_quarter_inj {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : |arg a - arg b| < 8 * π / 5) (h : a ^ (5 / 4 : ℂ) = b ^ (5 / 4 : ℂ)) : a = b := by
  rw [cpow_def_of_ne_zero ha, cpow_def_of_ne_zero hb] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hn
  have e54 : (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [e54] at him
  simp only [mul_im, ofReal_re, ofReal_im, mul_zero, add_zero, log_im, add_im, intCast_re,
    intCast_im, zero_mul, re_ofNat, im_ofNat, I_re, I_im, mul_re, mul_one, sub_zero,
    zero_add] at him
  have hn0 : n = 0 := by
    refine int_eq_zero_of_abs_lt_two_pi ?_
    have : 2 * π * n = 5 / 4 * (arg a - arg b) := by linarith
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    nlinarith [Real.pi_pos]
  subst hn0
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  have hl : log a = log b := mul_right_cancel₀ (by norm_num) hn
  rw [← exp_log ha, ← exp_log hb, hl]

/-- **The leading chart `a ↦ κ a^{5/4}` is injective** on `{a ≠ 0, 2π/5 ≤ arg a ≤ 4π/5}` for
`κ ≠ 0` (proof of Prop. `prop:det-zeros-eff`, with `κ = β e^{3πi/4}`).

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem leadingChart_injOn {κ : ℂ} (hκ : κ ≠ 0) :
    InjOn (fun a : ℂ ↦ κ * a ^ (5 / 4 : ℂ))
      {a | a ≠ 0 ∧ 2 * π / 5 ≤ arg a ∧ arg a ≤ 4 * π / 5} := by
  rintro a ⟨ha, ha1, ha2⟩ b ⟨hb, hb1, hb2⟩ h
  refine cpow_five_quarter_inj ha hb ?_ (mul_left_cancel₀ hκ h)
  rw [abs_lt]; constructor <;> nlinarith [Real.pi_pos]

/-- **Mean value step**: if `|Φ′| ≤ M` on `|a − â| < r`, `Φ(â) = c` and `rM < 1`, then `Φ` maps
the disc into `|w − c| < 1`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem mapsTo_ball_of_deriv_le {Φ : ℂ → ℂ} {â c : ℂ} {r M : ℝ}
    (hd : ∀ a ∈ ball â r, DifferentiableAt ℂ Φ a) (hM : ∀ a ∈ ball â r, ‖deriv Φ a‖ ≤ M)
    (hM0 : 0 ≤ M) (hc : Φ â = c) (hrM : r * M < 1) : MapsTo Φ (ball â r) (ball c 1) := by
  intro a ha
  have hâ : â ∈ ball â r := mem_ball_self (pos_of_mem_ball ha)
  have hmv := (convex_ball â r).norm_image_sub_le_of_norm_deriv_le hd hM hâ ha
  have h1 : ‖a - â‖ < r := by rwa [mem_ball, dist_eq_norm] at ha
  rw [mem_ball, dist_eq_norm, ← hc]
  calc ‖Φ a - Φ â‖ ≤ M * ‖a - â‖ := hmv
    _ ≤ M * r := mul_le_mul_of_nonneg_left h1.le hM0
    _ < 1 := by linarith

/-- **The discs `U_n` are pairwise disjoint** once a chart maps each `U_n` into `|w − c_n| < 1`
(proof of Prop. `prop:det-zeros-eff`).

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem disjoint_of_mapsTo {Φ : ℂ → ℂ} {U : ℤ → Set ℂ}
    (hU : ∀ n, MapsTo Φ (U n) (ball (wallCentre n) 1)) : Pairwise (Function.onFun Disjoint U) := by
  intro n m h
  refine Set.disjoint_left.mpr fun a han ham ↦ ?_
  have hd := wall_balls_disjoint (η := 1) (η' := 1) h (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ π)
  exact Set.disjoint_left.mp hd (hU n han) (hU m ham)

/-- **Distinct zeros**: points chosen in pairwise disjoint sets are distinct (the zeros
`ι a_n ∈ U_n` of Thm. `thm:det-census` are pairwise distinct).

v3: beyond (cf. thm:det-census, l. 9321) -/
theorem injective_of_mem_disjoint {U : ℤ → Set ℂ} (hU : Pairwise (Function.onFun Disjoint U))
    {z : ℤ → ℂ} (hz : ∀ n, z n ∈ U n) : Function.Injective z := by
  intro n m h
  by_contra hne
  exact Set.disjoint_left.mp (hU hne) (hz n) (h ▸ hz m)

/-- `2^{1/4} < 1.19`. -/
theorem quarter_rpow_two_lt : (2 : ℝ) ^ (1 / 4 : ℝ) < 1.19 := by
  calc (2 : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (((4 : ℕ) : ℝ)⁻¹) := by norm_num
    _ < ((1.19 : ℝ) ^ 4) ^ (((4 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by positivity)
    _ = 1.19 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

/-- **The numerical margin** of Prop. `prop:det-zeros-eff`: for `0 ≤ η ≤ 0.212` (`η_n ≤ η₁`) and
`x ≥ 3π` (`x = (2n+1)π`, `n ≥ 1`), `2^{1/4} η (x + 1)/(x − 1) < 1`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem wall_deriv_margin {η x : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 0.212) (hx : 3 * π ≤ x) :
    (2 : ℝ) ^ (1 / 4 : ℝ) * η * ((x + 1) / (x - 1)) < 1 := by
  have h2 := quarter_rpow_two_lt
  have hx' : 9.42 ≤ x := by linarith [Real.pi_gt_d2]
  have hq : (x + 1) / (x - 1) ≤ 1.24 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hq0 : 0 ≤ (x + 1) / (x - 1) := div_nonneg (by linarith) (by linarith)
  have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  calc (2 : ℝ) ^ (1 / 4 : ℝ) * η * ((x + 1) / (x - 1)) ≤ 1.19 * 0.212 * 1.24 := by
        apply mul_le_mul _ hq hq0 (by positivity)
        exact mul_le_mul h2.le hη hη0 (by norm_num)
    _ < 1 := by norm_num

end K3Atoms.DetCensusWall
