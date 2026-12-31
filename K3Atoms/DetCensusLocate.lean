module

public import Mathlib
public import K3Atoms.DetCensusWall

/-!
# Every zero near the wall lies in a level disc

Supports, in arXiv:2608.12191 (v3), the localisation step of
Prop. `prop:det-zeros-eff`: in the coordinate `w = Z₀(γ₊)(a)`, a zero of `1 + e^{−w} + ϱ(w)`
with `|ϱ(w)| ≤ ε ≤ 0.21` lies within `2ε` of a Bohr–Sommerfeld centre `c_n = −(2n+1)πi`
(`level_of_small`), and `n ≥ 1` when `Im w < 0` and `|w| ≥ 2π` (`one_le_of_near`).

The paper argues by the minimum modulus principle on the strip `|Im z| ≤ π`; here the lower
bound `|1 − e^{−z}| > ε` on `{|Im z| ≤ π, |z| ≥ 2ε}` (`strip_lower`) is proved by three
elementary cases: `|z| ≤ 1` (from `|e^{−z} − 1| ≥ 2|z| + 1 − e^{|z|}`), `|Re z| ≥ 1/4`
(the modulus of `e^{−z}`), and `|Re z| < 1/4 < 1 < |z|` (the real part, with `cos y ≤ 0.578`
for `0.968 ≤ |y| ≤ π`).
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace K3Atoms.DetCensusWall

/-- `2t + 1 − e^t > ε` for `2ε ≤ t ≤ 1`, `0 < ε ≤ 0.21`. -/
theorem g_gt_of_mem {t ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ 0.21) (h1 : 2 * ε ≤ t) (h2 : t ≤ 1) :
    ε < 2 * t + 1 - Real.exp t := by
  have ht0 : 0 ≤ t := by linarith
  have he := Real.exp_bound' ht0 h2 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he
  norm_num at he
  have : ε < t - t ^ 2 / 2 - 2 * t ^ 3 / 9 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) ht0]
  nlinarith

/-- **The strip bound**: for `0 < ε ≤ 0.21`, `|Im z| ≤ π` and `|z| ≥ 2ε`,
`|1 − e^{−z}| > ε` (proof of Prop. `prop:det-zeros-eff`, Rouché step).

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem strip_lower {z : ℂ} {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ 0.21) (hy : |z.im| ≤ π)
    (hz : 2 * ε ≤ ‖z‖) : ε < ‖1 - exp (-z)‖ := by
  rcases le_or_gt ‖z‖ 1 with h1 | h1
  · have := DetCensusCore.norm_exp_neg_sub_one_ge z
    rw [norm_sub_rev] at this
    linarith [g_gt_of_mem h0 hε hz h1]
  have hnorm : ‖exp (-z)‖ = Real.exp (-z.re) := by rw [Complex.norm_exp]; simp
  rcases le_or_gt (1 / 4 : ℝ) |z.re| with h2 | h2
  · have hl : |1 - Real.exp (-z.re)| ≤ ‖1 - exp (-z)‖ := by
      have := abs_norm_sub_norm_le (1 : ℂ) (exp (-z))
      rwa [norm_one, hnorm] at this
    have hq := Real.quadratic_le_exp_of_nonneg (x := 1 / 4) (by norm_num)
    rcases le_abs'.mp h2 with h3 | h3
    · -- `Re z ≤ −1/4`: `e^{−x} ≥ e^{1/4} ≥ 1.28`
      have : Real.exp (1 / 4) ≤ Real.exp (-z.re) := Real.exp_le_exp.2 (by linarith)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hl
      norm_num at hq; linarith
    · -- `Re z ≥ 1/4`: `e^{−x} ≤ e^{−1/4} < 0.7805`
      have h4 : Real.exp (-z.re) ≤ Real.exp (-(1 / 4)) := Real.exp_le_exp.2 (by linarith)
      have h5 : Real.exp (-(1 / 4)) * Real.exp (1 / 4) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h6 : Real.exp (-(1 / 4)) < 0.7805 := by
        norm_num at hq h5 ⊢; nlinarith [Real.exp_pos (-(1 / 4))]
      rw [abs_of_nonneg (by linarith)] at hl
      linarith
  · -- `|Re z| < 1/4 < 1 < |z|`: the real part
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]; ring
    have hy2 : 0.968 ≤ |z.im| := by
      by_contra hc
      push Not at hc
      have : z.im ^ 2 < 0.968 ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hc (abs_nonneg _) (by norm_num)
      have : z.re ^ 2 < 1 / 16 := by
        rw [← sq_abs]; nlinarith [abs_nonneg z.re]
      nlinarith
    have hcos : Real.cos z.im ≤ 0.578 := by
      have hc1 := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hy hy2
      have hb := Real.cos_bound (x := 0.968) (by norm_num [abs_of_pos])
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.968)] at hb
      have h3 : Real.cos 0.968 ≤ 0.578 := by
        have := (abs_le.mp hb).2
        norm_num at this ⊢; linarith
      rw [Real.cos_abs] at hc1
      linarith
    have hexp : Real.exp (-z.re) ≤ 1.2841 := by
      have h3 : -z.re ≤ 1 / 4 := by linarith [neg_abs_le z.re]
      have he := Real.exp_bound' (x := 1 / 4) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he
      norm_num at he
      linarith [Real.exp_le_exp.2 h3]
    have hre : (1 - exp (-z)).re = 1 - Real.exp (-z.re) * Real.cos z.im := by
      simp [Complex.exp_re, Real.cos_neg]
    have hprod : Real.exp (-z.re) * Real.cos z.im ≤ 1.2841 * 0.578 := by
      rcases le_or_gt 0 (Real.cos z.im) with hc | hc
      · exact mul_le_mul hexp hcos hc (by norm_num)
      · nlinarith [Real.exp_pos (-z.re)]
    have := Complex.re_le_norm (1 - exp (-z))
    rw [hre] at this
    norm_num at hprod
    linarith

/-- `Im c_n = −(2n+1)π`. -/
theorem wallCentre_im (n : ℤ) : (wallCentre n).im = -((2 * n + 1) * π) := by
  simp [wallCentre]

/-- `|c_n| = |2n+1|π`. -/
theorem norm_wallCentre (n : ℤ) : ‖wallCentre n‖ = |(2 * n + 1 : ℝ)| * π := by
  rw [wallCentre, norm_neg, show ((2 * (n : ℂ) + 1) * π * I) = (((2 * n + 1) * π : ℝ) : ℂ) * I by
    push_cast; ring, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos Real.pi_pos]

/-- **Every zero lies near a level** (Prop. `prop:det-zeros-eff`): if `|1 + e^{−w}| ≤ ε` with
`0 < ε ≤ 0.21`, then `|w − c_n| < 2ε` for some `n ∈ ℤ`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem level_of_small {w : ℂ} {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ 0.21)
    (h : ‖1 + exp (-w)‖ ≤ ε) : ∃ n : ℤ, ‖w - wallCentre n‖ < 2 * ε := by
  set n : ℤ := ⌊-w.im / (2 * π)⌋ with hn
  refine ⟨n, ?_⟩
  have hpi : 0 < 2 * π := by positivity
  have hfl := Int.floor_le (-w.im / (2 * π))
  have hfl' := Int.lt_floor_add_one (-w.im / (2 * π))
  rw [← hn] at hfl hfl'
  have ha : (n : ℝ) * (2 * π) ≤ -w.im := by rwa [le_div_iff₀ hpi] at hfl
  have hb : -w.im < ((n : ℝ) + 1) * (2 * π) := by rwa [div_lt_iff₀ hpi] at hfl'
  have hy : |(w - wallCentre n).im| ≤ π := by
    rw [sub_im, wallCentre_im, abs_le]; constructor <;> nlinarith
  by_contra hc
  push Not at hc
  have := strip_lower h0 hε hy hc
  rw [← one_add_exp_neg_eq] at this
  linarith

/-- **The level is `n ≥ 1`** when `Im w < 0`, `|w| ≥ 2π` and `|w − c_n| < 1`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem one_le_of_near {w : ℂ} {n : ℤ} (him : w.im < 0) (hw : 2 * π ≤ ‖w‖)
    (hn : ‖w - wallCentre n‖ < 1) : 1 ≤ n := by
  have hi := abs_im_le_norm (w - wallCentre n)
  rw [sub_im, wallCentre_im] at hi
  by_contra hc
  push Not at hc
  rcases (show n = 0 ∨ n ≤ -1 by omega) with h | h
  · subst h
    have := norm_sub_norm_le w (wallCentre 0)
    rw [norm_wallCentre] at this
    norm_num at this
    linarith [Real.pi_gt_three]
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast h
    have := (abs_lt.mp (lt_of_le_of_lt hi hn)).1
    nlinarith [Real.pi_gt_three]

end K3Atoms.DetCensusWall
