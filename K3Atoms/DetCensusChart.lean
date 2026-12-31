module

public import Mathlib
public import K3Atoms.DetCensusLocate
public import K3Atoms.DetCensusEta
public import K3Atoms.DetTwoTerm

/-!
# The leading chart `Z₀(γ₊)` near the wall and the census of zeros with `|a| ≥ ρ₀`

Supports, in arXiv:2608.12191 (v3), Prop. `prop:det-zeros-eff` and
Cor. `cor:det-bs`. The chart is `Φ(a) = κ a^{5/4}` with `κ = β e^{3πi/4}` (`Phi`), with
inverse `Ψ(w) = (w/κ)^{4/5}` (`Psi`); on the wall sector `S = {2π/5 ≤ arg a ≤ 4π/5}` it is
the leading period `Z₀(γ₊)(a) = Z₁(γ₋)(ω⁻¹a)` when `−i K₀ = κ`.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace K3Atoms.DetCensusWall

/-- `κ = β e^{3πi/4}`. -/
noncomputable def kap (β : ℝ) : ℂ := β * exp (3 * π / 4 * I)

/-- The leading chart `Φ(a) = κ a^{5/4}`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
noncomputable def Phi (β : ℝ) (a : ℂ) : ℂ := kap β * a ^ (5 / 4 : ℂ)

/-- Its inverse `Ψ(w) = (w/κ)^{4/5}`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
noncomputable def Psi (β : ℝ) (w : ℂ) : ℂ := (w / kap β) ^ (4 / 5 : ℂ)

variable {β : ℝ}

theorem norm_kap (hβ : 0 < β) : ‖kap β‖ = β := by
  rw [kap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ,
    show (3 * π / 4 * I : ℂ) = ((3 * π / 4 : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, mul_one]

theorem kap_ne_zero (hβ : 0 < β) : kap β ≠ 0 := by
  intro h; have := norm_kap hβ; rw [h, norm_zero] at this; linarith

theorem im_log_mul_real (x : ℂ) (c : ℝ) : (log x * (c : ℂ)).im = arg x * c := by
  simp [log_im]

/-- `Ψ(Φ(a)) = a` for `−4π/5 < arg a ≤ 4π/5`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem Psi_Phi (hβ : 0 < β) {a : ℂ} (h1 : -(4 * π / 5) < arg a) (h2 : arg a ≤ 4 * π / 5) :
    Psi β (Phi β a) = a := by
  have e : (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [Psi, Phi, mul_div_cancel_left₀ _ (kap_ne_zero hβ), ← cpow_mul]
  · norm_num
  · rw [e, im_log_mul_real]; linarith
  · rw [e, im_log_mul_real]; linarith

/-- `Φ(Ψ(w)) = w` for all `w`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem Phi_Psi (hβ : 0 < β) (w : ℂ) : Phi β (Psi β w) = w := by
  have e : (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) := by push_cast; ring
  have hpi := Real.pi_pos
  rw [Phi, Psi, ← cpow_mul]
  · norm_num; field_simp [kap_ne_zero hβ]
  · rw [e, im_log_mul_real]; nlinarith [neg_pi_lt_arg (w / kap β)]
  · rw [e, im_log_mul_real]; nlinarith [arg_le_pi (w / kap β)]

theorem cos_three_pi_div_four : Real.cos (3 * π / 4) = -(√2 / 2) := by
  rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]

theorem sin_three_pi_div_four : Real.sin (3 * π / 4) = √2 / 2 := by
  rw [show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]

theorem div_kap (hβ : 0 < β) (w : ℂ) : w / kap β = w * exp (-(3 * π / 4 * I)) / β := by
  rw [kap, Complex.exp_neg]
  have := exp_ne_zero (3 * π / 4 * I)
  have : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  field_simp

/-- Near a level `n ≥ 1`, `w/κ` lies in the open second quadrant.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem div_kap_quadrant (hβ : 0 < β) {n : ℤ} (hn : 1 ≤ n) {w : ℂ}
    (hw : w ∈ ball (wallCentre n) 1) : (w / kap β).re < 0 ∧ 0 < (w / kap β).im := by
  rw [div_kap hβ]
  have hu : exp (-(3 * π / 4 * I)) = ((-(√2 / 2) : ℝ) : ℂ) + ((-(√2 / 2) : ℝ) : ℂ) * I := by
    rw [show -(3 * π / 4 * I) = ((-(3 * π / 4)) : ℝ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, cos_three_pi_div_four,
      sin_three_pi_div_four]
  have hd : ‖w - wallCentre n‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hw
  have hre := (abs_lt.mp (lt_of_le_of_lt (abs_re_le_norm _) hd))
  have him := (abs_lt.mp (lt_of_le_of_lt (abs_im_le_norm _) hd))
  simp only [sub_re, sub_im, wallCentre_im] at hre him
  have hc0 : (wallCentre n).re = 0 := by simp [wallCentre]
  rw [hc0] at hre
  have hA : 3 * π ≤ (2 * n + 1) * π := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hs2 : 0 < √2 := by positivity
  rw [hu, Complex.div_ofReal_re, Complex.div_ofReal_im]
  simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
  constructor
  · apply div_neg_of_neg_of_pos _ hβ
    nlinarith [Real.pi_gt_three]
  · apply div_pos _ hβ
    nlinarith [Real.pi_gt_three]

/-- `arg Ψ(w) = (4/5) arg(w/κ)`. -/
theorem arg_Psi {w : ℂ} (hw : w / kap β ≠ 0) : arg (Psi β w) = 4 / 5 * arg (w / kap β) := by
  have e : (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) := by push_cast; ring
  rw [Psi, cpow_def_of_ne_zero hw, ← log_im, log_exp]
  · rw [e, im_log_mul_real]; ring
  · rw [e, im_log_mul_real]; nlinarith [neg_pi_lt_arg (w / kap β), Real.pi_pos]
  · rw [e, im_log_mul_real]; nlinarith [arg_le_pi (w / kap β), Real.pi_pos]

/-- Near a level `n ≥ 1`, `2π/5 < arg Ψ(w) < 4π/5`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem arg_Psi_mem (hβ : 0 < β) {n : ℤ} (hn : 1 ≤ n) {w : ℂ}
    (hw : w ∈ ball (wallCentre n) 1) :
    2 * π / 5 < arg (Psi β w) ∧ arg (Psi β w) < 4 * π / 5 := by
  obtain ⟨hre, him⟩ := div_kap_quadrant hβ hn hw
  have hne : w / kap β ≠ 0 := fun h ↦ by rw [h] at hre; simp at hre
  rw [arg_Psi hne]
  have h1 : π / 2 < arg (w / kap β) := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ arg (w / kap β) := arg_nonneg_iff.mpr him.le
    have := abs_arg_le_pi_div_two_iff.mp (abs_le.mpr ⟨by linarith [Real.pi_pos], hc⟩)
    linarith
  have h2 : arg (w / kap β) < π := arg_lt_pi_iff.mpr (Or.inr him.ne')
  constructor <;> linarith

/-- `|Ψ(w)| = (|w|/β)^{4/5}`. -/
theorem norm_Psi (hβ : 0 < β) (w : ℂ) : ‖Psi β w‖ = (‖w‖ / β) ^ (4 / 5 : ℝ) := by
  rw [Psi, show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, norm_div,
    norm_kap hβ]

theorem im_pos_of_arg {a : ℂ} (h1 : 0 < arg a) (h2 : arg a < π) : 0 < a.im := by
  have ha : a ≠ 0 := fun h ↦ by rw [h, arg_zero] at h1; linarith
  rw [← norm_mul_sin_arg]
  exact mul_pos (norm_pos_iff.mpr ha) (Real.sin_pos_of_pos_of_lt_pi h1 h2)

/-- `Φ` is differentiable with `Φ′ ≠ 0` off the negative axis.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem hasDerivAt_Phi {a : ℂ} (ha : a ∈ slitPlane) :
    HasDerivAt (Phi β) (kap β * (5 / 4 * a ^ ((5 / 4 : ℂ) - 1))) a :=
  ((Complex.hasStrictDerivAt_cpow_const ha).hasDerivAt).const_mul _

theorem deriv_Phi_ne_zero (hβ : 0 < β) {a : ℂ} (ha : a ∈ slitPlane) : deriv (Phi β) a ≠ 0 := by
  rw [(hasDerivAt_Phi ha).deriv]
  have ha0 : a ≠ 0 := slitPlane_ne_zero ha
  refine mul_ne_zero (kap_ne_zero hβ) (mul_ne_zero (by norm_num) ?_)
  rw [cpow_def_of_ne_zero ha0]; exact exp_ne_zero _

end K3Atoms.DetCensusWall

/-! ### The census near the wall -/

namespace K3Atoms.DetCensusWall

open K3Atoms.SpecialValues K3Atoms.DetTSystem K3Atoms.DetCensusEta

variable {β : ℝ}

/-- `ρ₀ = (2π/β)^{4/5}`. -/
noncomputable def rho0 (β : ℝ) : ℝ := (2 * π / β) ^ (4 / 5 : ℝ)

/-- The remainder in the chart: `ϱ(w) = d(ω⁻¹Ψ(w)) e^{−w} − 1`, i.e. the multiplicative remainder
`d(b) e^{−Z₀(γ₋)(b)} − 1` of eq. `eq:lg-main` at `b = ω⁻¹Ψ(w)`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
noncomputable def rhoW (D : ℂ → ℂ) (β : ℝ) (w : ℂ) : ℂ := dn D (ω⁻¹ * Psi β w) * exp (-w) - 1

/-- **The certified remainder bound** (Lemma `lem:det-lg-eff`, eq. `eq:lg-eff`) in multiplicative
form: `|d(b) e^{−Z₁(γ₋)(b)} − 1| ≤ ϱ̄(|b|)` for `|arg b| ≤ 2π/5`, `|b| ≥ ρ₀`. A true statement of
the paper (computer-assisted), here a hypothesis.

v3: beyond (cf. lem:det-lg-eff, l. 9169) -/
structure EffBound (D : ℂ → ℂ) (K : ℕ → ℂ) (β : ℝ) : Prop where
  bound : ∀ b : ℂ, b ≠ 0 → |arg b| ≤ 2 * π / 5 → rho0 β ≤ ‖b‖ →
    ‖dn D b * exp (-Zm K 1 b) - 1‖ ≤ rhoBar ‖b‖

theorem Zp_one (K : ℕ → ℂ) (a : ℂ) : Zp K 1 a = -I * K 0 * a ^ (5 / 4 : ℂ) := by
  simp [Zp, nu]

/-- `Z₁(γ₋)(ω⁻¹x) = Φ(x)` when `−iK₀ = κ`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem Zm_rot_eq_Phi {K : ℕ → ℂ} (hK : -I * K 0 = kap β) {x : ℂ} (hx : x ≠ 0)
    (h : -(3 * π / 5) < arg x) : Zm K 1 (ω⁻¹ * x) = Phi β x := by
  rw [Zm_rot_one K 1 hx h, Zp_one, hK, Phi]

theorem rho0_pos (hβ : 0 < β) : 0 < rho0 β := by unfold rho0; positivity

/-- On the disc `|w − c_n| ≤ 1`, `n ≥ 1`: `|Ψ(w)| ≥ (((2n+1)π − ‖w − c_n‖)/β)^{4/5}`. -/
theorem norm_Psi_ge (hβ : 0 < β) {n : ℕ} {w : ℂ} {η : ℝ} (hw : ‖w - wallCentre n‖ ≤ η) :
    ((((2 * n + 1) * π - η)) / β) ^ (4 / 5 : ℝ) ≤ ‖Psi β w‖ ∨ (2 * n + 1) * π - η < 0 := by
  rcases lt_or_ge ((2 * n + 1) * π - η) 0 with h | h
  · exact Or.inr h
  left
  rw [norm_Psi hβ]
  apply Real.rpow_le_rpow (div_nonneg h hβ.le) _ (by norm_num)
  apply div_le_div_of_nonneg_right _ hβ.le
  have h1 := norm_sub_norm_le (wallCentre n) w
  rw [norm_wallCentre, norm_sub_rev] at h1
  have : |(2 * ((n : ℤ) : ℝ) + 1)| = 2 * n + 1 := by
    rw [abs_of_pos (by push_cast; positivity)]; push_cast; ring
  rw [this] at h1
  linarith

theorem rho0_le_of_level (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : η ≤ 1) :
    rho0 β ≤ ((((2 * n + 1) * π - η)) / β) ^ (4 / 5 : ℝ) := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  apply div_le_div_of_nonneg_right _ hβ.le
  nlinarith [Real.pi_gt_three]

/-- `|Φ(a)| = β|a|^{5/4}`. -/
theorem norm_Phi (hβ : 0 < β) (a : ℂ) : ‖Phi β a‖ = β * ‖a‖ ^ (5 / 4 : ℝ) := by
  rw [Phi, norm_mul, norm_kap hβ, show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_real]

/-- On the wall sector, `Im Φ(a) < 0`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem im_Phi_neg (hβ : 0 < β) {a : ℂ} (ha : a ≠ 0) (h1 : 2 * π / 5 ≤ arg a)
    (h2 : arg a ≤ 4 * π / 5) : (Phi β a).im < 0 := by
  have e : Phi β a = β * exp (3 * π / 4 * I + log a * (5 / 4 : ℂ)) := by
    rw [Phi, kap, cpow_def_of_ne_zero ha, Complex.exp_add]; ring
  rw [e, show (β : ℂ) * exp (3 * π / 4 * I + log a * (5 / 4 : ℂ)) =
    ((β : ℝ) : ℂ) * exp (3 * π / 4 * I + log a * (5 / 4 : ℂ)) from rfl, im_ofReal_mul,
    Complex.exp_im]
  have him : (3 * π / 4 * I + log a * (5 / 4 : ℂ)).im = 3 * π / 4 + arg a * (5 / 4) := by
    rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; ring, add_im, im_log_mul_real]
    simp
  rw [him]
  have hs : Real.sin (3 * π / 4 + arg a * (5 / 4)) < 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := 3 * π / 4 + arg a * (5 / 4) - π)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [Real.sin_sub_pi] at this; linarith
  have := Real.exp_pos (3 * π / 4 * I + log a * (5 / 4 : ℂ)).re
  exact mul_neg_of_pos_of_neg hβ (mul_neg_of_pos_of_neg this hs)


theorem norm_Psi_ge' (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) {w : ℂ} {η : ℝ} (hη : η ≤ 1)
    (hw : ‖w - wallCentre n‖ ≤ η) :
    ((((2 * n + 1) * π - η)) / β) ^ (4 / 5 : ℝ) ≤ ‖Psi β w‖ := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (norm_Psi_ge hβ hw).resolve_right ?_
  nlinarith [Real.pi_gt_three]

/-- The open wall sector `2π/5 < arg a < 4π/5`. -/
def wallOpen : Set ℂ := {a | 2 * π / 5 < arg a ∧ arg a < 4 * π / 5}

theorem ne_zero_of_wallOpen {a : ℂ} (h : a ∈ wallOpen) : a ≠ 0 := fun h0 ↦ by
  have := h.1; rw [h0, arg_zero] at this; linarith [Real.pi_pos]

theorem mem_slitPlane_of_wallOpen {a : ℂ} (h : a ∈ wallOpen) : a ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (im_pos_of_arg (by linarith [h.1, Real.pi_pos])
    (by linarith [h.2, Real.pi_pos])).ne')

theorem Phi_injOn (hβ : 0 < β) : InjOn (Phi β) wallOpen := fun a ha b hb h ↦
  cpow_five_quarter_inj (ne_zero_of_wallOpen ha) (ne_zero_of_wallOpen hb)
    (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, Real.pi_pos])
    (mul_left_cancel₀ (kap_ne_zero hβ) h)

section Census

variable {D : ℂ → ℂ} {K : ℕ → ℂ}

/-- `ϱ` is holomorphic near a level `n ≥ 1`. -/
theorem analyticOnNhd_rhoW (hD : Differentiable ℂ D) (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) {η : ℝ}
    (hη : η < 1) : AnalyticOnNhd ℂ (rhoW D β) (closedBall (wallCentre n) η) := by
  have hdiff : DifferentiableOn ℂ (rhoW D β) (ball (wallCentre n) 1) := by
    intro w hw
    have hq := div_kap_quadrant hβ (by exact_mod_cast hn) hw
    have hs : w / kap β ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hq.2.ne')
    have h1 : DifferentiableAt ℂ (Psi β) w :=
      (differentiableAt_id.div_const (kap β)).cpow_const (c := (4 / 5 : ℂ)) hs
    have h2 : DifferentiableAt ℂ (fun w ↦ D (ω⁻¹ * Psi β w)) w :=
      (hD _).comp w (h1.const_mul _)
    have : DifferentiableAt ℂ (rhoW D β) w := by
      unfold rhoW dn
      fun_prop
    exact this.differentiableWithinAt
  exact (hdiff.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hη)

/-- `|ϱ(w)| ≤ ϱ̄(|Ψ(w)|)` near a level `n ≥ 1`. -/
theorem rhoW_le (hβ : 0 < β) (hK : -I * K 0 = kap β) (E : EffBound D K β) {n : ℕ} (hn : 1 ≤ n)
    {w : ℂ} (hw : w ∈ ball (wallCentre n) 1) : ‖rhoW D β w‖ ≤ rhoBar ‖Psi β w‖ := by
  obtain ⟨h1, h2⟩ := arg_Psi_mem hβ (by exact_mod_cast hn) hw
  set x := Psi β w with hxdef
  have hx : x ≠ 0 := fun h ↦ by rw [h, arg_zero] at h1; linarith [Real.pi_pos]
  have harg : arg (ω⁻¹ * x) = arg x - 2 * π / 5 := by
    have := arg_rot 1 hx (by push_cast; linarith [Real.pi_pos]); simpa using this
  have hb : ω⁻¹ * x ≠ 0 := by simpa using rot_ne_zero 1 hx
  have hnorm : ‖ω⁻¹ * x‖ = ‖x‖ := by simpa using norm_rot 1 x
  have hwd : ‖w - wallCentre n‖ ≤ 1 := by
    rw [mem_ball, dist_eq_norm] at hw; exact hw.le
  have hρ : rho0 β ≤ ‖x‖ :=
    le_trans (rho0_le_of_level hβ hn le_rfl) (norm_Psi_ge' hβ hn le_rfl hwd)
  have := E.bound _ hb (by rw [harg, abs_le]; constructor <;> linarith [Real.pi_pos])
    (by rw [hnorm]; exact hρ)
  rwa [Zm_rot_eq_Phi hK hx (by linarith [Real.pi_pos]), hxdef, Phi_Psi hβ, ← hxdef,
    hnorm] at this

theorem one_add_dn_eq_zero_of (hT : TSystem D) {a : ℂ} (h : D a = 0) :
    1 + dn D (ω⁻¹ * a) = 0 := by
  rw [← (tsystem_iff_dn D).mp hT a, dn, h]; simp

theorem eq_zero_of_one_add_dn (hT : TSystem D) {a : ℂ} (h0 : dn D (ω⁻¹ ^ 2 * a) ≠ 0)
    (h : 1 + dn D (ω⁻¹ * a) = 0) : D a = 0 := by
  have h1 := (tsystem_iff_dn D).mp hT a
  rw [h] at h1
  rw [D_eq_exp_kappa0_mul_dn D a, (mul_eq_zero.mp h1).resolve_right h0, mul_zero]

/-- `d(ω⁻²a) ≠ 0` on the closed wall sector with `|a| ≥ ρ₀` (from the remainder bound). -/
theorem dn_rot_two_ne_zero (hβ : 0 < β) (hβ1 : β ≤ 0.959) (E : EffBound D K β) {a : ℂ}
    (ha : a ≠ 0) (h1 : 2 * π / 5 ≤ arg a) (h2 : arg a ≤ 4 * π / 5) (hρ : rho0 β ≤ ‖a‖) :
    dn D (ω⁻¹ ^ 2 * a) ≠ 0 := by
  intro h
  have harg := arg_rot 2 ha (by push_cast; linarith [Real.pi_pos])
  have hb := rot_ne_zero 2 ha
  have hn := norm_rot 2 a
  have := E.bound _ hb (by rw [harg]; push_cast; rw [abs_le]; constructor <;> linarith)
    (by rw [hn]; exact hρ)
  rw [h, zero_mul, zero_sub, norm_neg, norm_one, hn] at this
  have h3 := rhoBar_antitone (rho0_pos hβ) hρ
  have h4 := rhoBar_rho0_lt hβ hβ1
  unfold rho0 at h3
  linarith

/-- `e^{Φ(x)} F(Φ(x)) = 1 + d(ω⁻¹x)` with `F(w) = 1 + e^{−w} + ϱ(w)`. -/
theorem F_Phi (hβ : 0 < β) {x : ℂ} (h1 : -(4 * π / 5) < arg x) (h2 : arg x ≤ 4 * π / 5) :
    exp (Phi β x) * (1 + exp (-Phi β x) + rhoW D β (Phi β x)) = 1 + dn D (ω⁻¹ * x) := by
  rw [rhoW, Psi_Phi hβ h1 h2]
  have he : exp (Phi β x) * exp (-Phi β x) = 1 := by rw [← Complex.exp_add]; simp
  linear_combination (1 + dn D (ω⁻¹ * x)) * he

/-- **Simple zeros**: at a zero `x` of `D` with `D′(ω⁻¹x) ≠ 0`, the `T`-system gives `D′(x) ≠ 0`
(differentiating `D(x)D(ω⁻²x) = 4e^{iπ/5} + 2e^{iπ/10}D(ω⁻¹x)`). -/
theorem deriv_ne_zero_of_rot (hD : Differentiable ℂ D) (hT : TSystem D) {x : ℂ} (hx : D x = 0)
    (h : deriv D (ω⁻¹ * x) ≠ 0) : deriv D x ≠ 0 := by
  have hω : ω⁻¹ ≠ 0 := inv_ne_zero (by rw [omega_eq]; exact pow_ne_zero _ e10_ne_zero)
  have hH : HasDerivAt (fun y ↦ D y * D (ω⁻¹ ^ 2 * y))
      (deriv D x * D (ω⁻¹ ^ 2 * x) + D x * (deriv D (ω⁻¹ ^ 2 * x) * (ω⁻¹ ^ 2 * 1))) x :=
    (hD x).hasDerivAt.mul ((hD _).hasDerivAt.comp x ((hasDerivAt_id x).const_mul _))
  have hR : HasDerivAt (fun y ↦ 4 * e10 ^ 2 + 2 * e10 * D (ω⁻¹ * y))
      (2 * e10 * (deriv D (ω⁻¹ * x) * (ω⁻¹ * 1))) x :=
    (((hD _).hasDerivAt.comp x ((hasDerivAt_id x).const_mul _)).const_mul _).const_add _
  have hHR : (fun y ↦ D y * D (ω⁻¹ ^ 2 * y)) = fun y ↦ 4 * e10 ^ 2 + 2 * e10 * D (ω⁻¹ * y) :=
    funext hT
  rw [hHR] at hH
  have heq := hH.unique hR
  rw [hx, zero_mul, add_zero] at heq
  intro h0
  rw [h0, zero_mul] at heq
  have : 2 * e10 * (deriv D (ω⁻¹ * x) * (ω⁻¹ * 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero e10_ne_zero) (mul_ne_zero h (by simpa using hω))
  exact this heq.symm

/-- **One simple zero per Bohr–Sommerfeld level** (Prop. `prop:det-zeros-eff`, Cor. `cor:det-bs`):
for `n ≥ 1`, `D` has exactly one zero `a` in the open wall sector with `|Z₀(γ₊)(a) − c_n| < η_n`,
and it is simple. Inputs: `D` entire, the `T`-system, the enclosure `0 < β ≤ 0.959`,
`−iK₀ = βe^{3πi/4}`, and the certified bound `EffBound`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240; cor:det-bs, l. 7785) -/
theorem wall_level (hD : Differentiable ℂ D) (hT : TSystem D) (hβ : 0 < β) (hβ1 : β ≤ 0.959)
    (hK : -I * K 0 = kap β) (E : EffBound D K β) {n : ℕ} (hn : 1 ≤ n) :
    (∃! a, a ∈ wallOpen ∧ Phi β a ∈ ball (wallCentre n) (eta β n) ∧ D a = 0) ∧
      ∀ a ∈ wallOpen, Phi β a ∈ ball (wallCentre n) (eta β n) → D a = 0 → deriv D a ≠ 0 := by
  set η := eta β n with hηdef
  have hη0 : 0 < η := eta_pos hβ n
  have hη1 : η < 0.212 := eta_lt hβ hβ1 hn
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hA := analyticOnNhd_rhoW hD hβ hn (by linarith : η < 1)
  have hB : ∀ w ∈ sphere (wallCentre n) η, ‖rhoW D β w‖ ≤ η / 2 := by
    intro w hw
    have hw' : ‖w - wallCentre n‖ = η := by rwa [mem_sphere, dist_eq_norm] at hw
    have hwb : w ∈ ball (wallCentre n) 1 := by
      rw [mem_ball, dist_eq_norm, hw']; linarith
    have hpos : 0 < ((((2 * n + 1) * π - 1)) / β) ^ (4 / 5 : ℝ) :=
      lt_of_lt_of_le (rho0_pos hβ) (rho0_le_of_level hβ hn le_rfl)
    calc ‖rhoW D β w‖ ≤ rhoBar ‖Psi β w‖ := rhoW_le hβ hK E hn hwb
      _ ≤ rhoBar ((((2 * n + 1) * π - 1) / β) ^ (4 / 5 : ℝ)) :=
          rhoBar_antitone hpos (norm_Psi_ge' hβ hn le_rfl (by rw [hw']; linarith))
      _ = η / 2 := by rw [hηdef, DetCensusEta.eta]; ring
  have hsurj : ball (wallCentre n) η ⊆ Phi β '' wallOpen := fun w hw ↦
    ⟨Psi β w, arg_Psi_mem hβ hn' (ball_subset_ball (by linarith) hw), Phi_Psi hβ w⟩
  obtain ⟨⟨a, ⟨haU, haB, haF⟩, hu⟩, hd⟩ := wall_rouche_comp n hη0 (by linarith) hA hB
    (Phi_injOn hβ) hsurj
    (fun a ha ↦ (hasDerivAt_Phi (mem_slitPlane_of_wallOpen ha)).differentiableAt)
    (fun a ha ↦ deriv_Phi_ne_zero hβ (mem_slitPlane_of_wallOpen ha))
  have key : ∀ x ∈ wallOpen, Phi β x ∈ ball (wallCentre n) η →
      (D x = 0 ↔ 1 + exp (-Phi β x) + rhoW D β (Phi β x) = 0) := by
    intro x hx hxb
    have hF := F_Phi (D := D) hβ (x := x) (by linarith [hx.1, Real.pi_pos]) hx.2.le
    have hρ : rho0 β ≤ ‖x‖ := by
      have hxd : ‖Phi β x - wallCentre n‖ ≤ 1 := by
        rw [mem_ball, dist_eq_norm] at hxb; linarith
      have := norm_Psi_ge' hβ hn le_rfl hxd
      rw [Psi_Phi hβ (by linarith [hx.1, Real.pi_pos]) hx.2.le] at this
      exact le_trans (rho0_le_of_level hβ hn le_rfl) this
    constructor
    · intro h
      have h1 := one_add_dn_eq_zero_of hT h
      rw [← hF] at h1
      exact (mul_eq_zero.mp h1).resolve_left (exp_ne_zero _)
    · intro h
      refine eq_zero_of_one_add_dn hT
        (dn_rot_two_ne_zero hβ hβ1 E (ne_zero_of_wallOpen hx) hx.1.le hx.2.le hρ) ?_
      rw [← hF, h, mul_zero]
  refine ⟨⟨a, ⟨haU, haB, (key a haU haB).2 haF⟩, fun b ⟨hbU, hbB, hbD⟩ ↦
    hu b ⟨hbU, hbB, (key b hbU hbB).1 hbD⟩⟩, ?_⟩
  intro x hx hxb hDx
  have hFx := (key x hx hxb).1 hDx
  set F : ℂ → ℂ := fun w ↦ 1 + exp (-w) + rhoW D β w with hFdef
  have hslit := mem_slitPlane_of_wallOpen hx
  have hc := continuousAt_arg hslit
  have hev : (fun y ↦ 1 + dn D (ω⁻¹ * y)) =ᶠ[𝓝 x] fun y ↦ exp (Phi β y) * F (Phi β y) := by
    filter_upwards [continuousAt_const.eventually_lt hc
        (show -(4 * π / 5) < arg x by linarith [hx.1, Real.pi_pos]),
      hc.eventually_lt continuousAt_const hx.2] with y hy1 hy2
    exact (F_Phi hβ hy1 hy2.le).symm
  have hΦd := (hasDerivAt_Phi (β := β) hslit).differentiableAt
  have hFd : DifferentiableAt ℂ F (Phi β x) := by
    have := (hA _ (ball_subset_closedBall hxb)).differentiableAt
    rw [hFdef]; fun_prop
  have hcomp : DifferentiableAt ℂ (fun y ↦ F (Phi β y)) x := hFd.comp x hΦd
  have hprod : HasDerivAt (fun y ↦ exp (Phi β y) * F (Phi β y))
      (exp (Phi β x) * deriv (Phi β) x * F (Phi β x) +
        exp (Phi β x) * deriv (fun y ↦ F (Phi β y)) x) x :=
    (hΦd.hasDerivAt.cexp).mul hcomp.hasDerivAt
  have hd' := hd x hx hxb hFx
  have hdn : deriv (fun y ↦ 1 + dn D (ω⁻¹ * y)) x ≠ 0 := by
    rw [hev.deriv_eq, hprod.deriv]
    have : F (Phi β x) = 0 := hFx
    rw [this, mul_zero, zero_add]
    exact mul_ne_zero (exp_ne_zero _) hd'
  have hG : HasDerivAt (fun y ↦ 1 + dn D (ω⁻¹ * y))
      (exp (-kappa0) * (deriv D (ω⁻¹ * x) * (ω⁻¹ * 1))) x := by
    unfold dn
    exact (((hD _).hasDerivAt.comp x ((hasDerivAt_id x).const_mul _)).const_mul _).const_add _
  rw [hG.deriv] at hdn
  refine deriv_ne_zero_of_rot hD hT hDx fun h0 ↦ hdn ?_
  rw [h0]; ring

/-- A point of the open wall sector whose chart value is within `1` of `c_n` (`n ≥ 1`) has
`|a| ≥ ρ₀`. -/
theorem rho0_le_of_mem_level (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) {x : ℂ} (hx : x ∈ wallOpen)
    (hxb : Phi β x ∈ ball (wallCentre n) 1) : rho0 β ≤ ‖x‖ := by
  have hxd : ‖Phi β x - wallCentre n‖ ≤ 1 := by
    rw [mem_ball, dist_eq_norm] at hxb; linarith
  have := norm_Psi_ge' hβ hn le_rfl hxd
  rw [Psi_Phi hβ (by linarith [hx.1, Real.pi_pos]) hx.2.le] at this
  exact le_trans (rho0_le_of_level hβ hn le_rfl) this

/-- **Every zero near the wall lies in a level disc** (Prop. `prop:det-zeros-eff`): a zero `a`
of `D` with `2π/5 ≤ arg a ≤ 4π/5` and `|a| ≥ ρ₀` lies in the open wall sector and has
`|Z₀(γ₊)(a) − c_n| < η_n` for some `n ≥ 1`.

v3: beyond (cf. prop:det-zeros-eff, l. 9240) -/
theorem wall_zero_mem_level (hT : TSystem D) (hβ : 0 < β) (hβ1 : β ≤ 0.959)
    (hK : -I * K 0 = kap β) (E : EffBound D K β) {a : ℂ} (ha : a ≠ 0) (h1 : 2 * π / 5 ≤ arg a)
    (h2 : arg a ≤ 4 * π / 5) (hρ : rho0 β ≤ ‖a‖) (hDa : D a = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ a ∈ wallOpen ∧ Phi β a ∈ ball (wallCentre n) (DetCensusEta.eta β n) := by
  set w := Phi β a with hwdef
  have hdn := one_add_dn_eq_zero_of hT hDa
  have harg : arg (ω⁻¹ * a) = arg a - 2 * π / 5 := by
    simpa using arg_rot 1 ha (by push_cast; linarith [Real.pi_pos])
  have hb : ω⁻¹ * a ≠ 0 := by simpa using rot_ne_zero 1 ha
  have hnorm : ‖ω⁻¹ * a‖ = ‖a‖ := by simpa using norm_rot 1 a
  have hbd := E.bound _ hb (by rw [harg, abs_le]; constructor <;> linarith [Real.pi_pos])
    (by rw [hnorm]; exact hρ)
  rw [Zm_rot_eq_Phi hK ha (by linarith [Real.pi_pos]), hnorm, ← hwdef] at hbd
  have heq : 1 + exp (-w) = -(dn D (ω⁻¹ * a) * exp (-w) - 1) := by
    have : dn D (ω⁻¹ * a) = -1 := by linear_combination hdn
    rw [this]; ring
  set ε := rhoBar ‖a‖ with hεdef
  have hε0 : 0 < ε := rhoBar_pos (norm_pos_iff.mpr ha)
  have hε1 : ε < 0.2 := by
    have h3 := rhoBar_antitone (rho0_pos hβ) hρ
    have h4 := rhoBar_rho0_lt hβ hβ1
    unfold rho0 at h3; linarith
  have hsmall : ‖1 + exp (-w)‖ ≤ ε := by rw [heq, norm_neg]; exact hbd
  obtain ⟨m, hm⟩ := level_of_small hε0 (by linarith) hsmall
  have hw2 : 2 * π ≤ ‖w‖ := by
    rw [hwdef, norm_Phi hβ]
    have : 2 * π / β ≤ ‖a‖ ^ (5 / 4 : ℝ) := by
      calc 2 * π / β = (rho0 β) ^ (5 / 4 : ℝ) := by
            unfold rho0; rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ ‖a‖ ^ (5 / 4 : ℝ) := Real.rpow_le_rpow (rho0_pos hβ).le hρ (by norm_num)
    rw [div_le_iff₀ hβ] at this; linarith
  have hm1 : 1 ≤ m := one_le_of_near (im_Phi_neg hβ ha h1 h2) hw2 (by linarith)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hn : 1 ≤ n := by exact_mod_cast hm1
  have hPsi : Psi β w = a := Psi_Phi hβ (by linarith [Real.pi_pos]) h2
  have hwb1 : w ∈ ball (wallCentre n) 1 := by rw [mem_ball, dist_eq_norm]; linarith
  refine ⟨n, hn, ?_, ?_⟩
  · have := arg_Psi_mem hβ (by exact_mod_cast hn) hwb1; rw [hPsi] at this; exact this
  · rw [mem_ball, dist_eq_norm]
    have hη1 := eta_lt hβ hβ1 hn
    have hge : (((2 * n + 1) * π - 1) / β) ^ (4 / 5 : ℝ) ≤ ‖a‖ := by
      have := norm_Psi_ge' hβ hn le_rfl (by linarith : ‖w - wallCentre n‖ ≤ 1)
      rwa [hPsi] at this
    have hεη : ε ≤ DetCensusEta.eta β n / 2 := by
      have := rhoBar_antitone (lt_of_lt_of_le (rho0_pos hβ) (rho0_le_of_level hβ hn le_rfl)) hge
      rw [DetCensusEta.eta]; linarith
    by_contra hc
    push Not at hc
    have hy : |(w - wallCentre n).im| ≤ π :=
      le_trans (abs_im_le_norm _) (by linarith [Real.pi_gt_three])
    have := strip_lower (ε := DetCensusEta.eta β n / 2) (by linarith [eta_pos hβ n])
      (by linarith) hy (by linarith)
    rw [← one_add_exp_neg_eq] at this
    linarith

/-- **The census of zeros near the wall** (Prop. `prop:det-zeros-eff`, Thm. `thm:det-census`):
the zeros of `D` with `2π/5 ≤ arg a ≤ 4π/5` and `|a| ≥ ρ₀` are exactly the points `z_n`,
`n ≥ 1`, one per level disc `|Z₀(γ₊)(a) − c_n| < η_n`; they are simple and pairwise distinct.

v3: beyond (cf. prop:det-zeros-eff, l. 9240; thm:det-census, l. 9321) -/
theorem wall_census (hD : Differentiable ℂ D) (hT : TSystem D) (hβ : 0 < β) (hβ1 : β ≤ 0.959)
    (hK : -I * K 0 = kap β) (E : EffBound D K β) :
    ∃ z : ℕ → ℂ,
      (∀ n, 1 ≤ n → z n ∈ wallOpen ∧ Phi β (z n) ∈ ball (wallCentre n) (DetCensusEta.eta β n) ∧
        D (z n) = 0 ∧ deriv D (z n) ≠ 0 ∧ rho0 β ≤ ‖z n‖) ∧
      (∀ n m, 1 ≤ n → 1 ≤ m → z n = z m → n = m) ∧
      (∀ a, a ≠ 0 → 2 * π / 5 ≤ arg a → arg a ≤ 4 * π / 5 → rho0 β ≤ ‖a‖ → D a = 0 →
        ∃ n, 1 ≤ n ∧ a = z n) := by
  classical
  let z : ℕ → ℂ := fun n ↦
    if h : 1 ≤ n then Classical.choose (wall_level hD hT hβ hβ1 hK E h).1.exists else 0
  have hz : ∀ n (h : 1 ≤ n), z n ∈ wallOpen ∧
      Phi β (z n) ∈ ball (wallCentre n) (DetCensusEta.eta β n) ∧ D (z n) = 0 := fun n h ↦ by
    simp only [z, h, ↓reduceDIte]
    exact Classical.choose_spec (wall_level hD hT hβ hβ1 hK E h).1.exists
  refine ⟨z, fun n h ↦ ?_, fun n m hn hm hnm ↦ ?_, fun a ha h1 h2 hρ hDa ↦ ?_⟩
  · obtain ⟨hU, hB, hD0⟩ := hz n h
    have hη := eta_lt hβ hβ1 h
    exact ⟨hU, hB, hD0, (wall_level hD hT hβ hβ1 hK E h).2 _ hU hB hD0,
      rho0_le_of_mem_level hβ h hU (ball_subset_ball (by linarith) hB)⟩
  · by_contra hne
    have hne' : (n : ℤ) ≠ m := by exact_mod_cast hne
    have hd := wall_balls_disjoint hne' (η := DetCensusEta.eta β n) (η' := DetCensusEta.eta β m)
      (by linarith [eta_lt hβ hβ1 hn, Real.pi_gt_three])
      (by linarith [eta_lt hβ hβ1 hm, Real.pi_gt_three])
    exact Set.disjoint_left.mp hd (hz n hn).2.1 (hnm ▸ (hz m hm).2.1)
  · obtain ⟨n, hn, hU, hB⟩ := wall_zero_mem_level hT hβ hβ1 hK E ha h1 h2 hρ hDa
    refine ⟨n, hn, (wall_level hD hT hβ hβ1 hK E hn).1.unique ⟨hU, hB, hDa⟩ (hz n hn)⟩

/-- `arg(ω⁻¹x) = arg x + 8π/5` when `arg x ≤ −3π/5` (the rotation wraps past `−π`). -/
theorem arg_rot_one_wrap {x : ℂ} (hx : x ≠ 0) (h : arg x ≤ -(3 * π / 5)) :
    arg (ω⁻¹ * x) = arg x + 8 * π / 5 := by
  have hrep : ω⁻¹ * x = (‖x‖ : ℂ) * exp (((arg x + 8 * π / 5 : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I x]
    rw [ZetaReflection.omega_inv_eq, mul_left_comm, ← Complex.exp_add]
    congr 1
    have h2 : exp (((arg x + 8 * π / 5 : ℝ) : ℂ) * I) =
        exp (-(2 * π * I / 5) + arg x * I) * exp ((1 : ℤ) * (2 * π * I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h2, exp_int_mul_two_pi_mul_I, mul_one]
  rw [hrep, ← log_im, log_ofReal_mul_exp (norm_pos_iff.mpr hx)
    (by linarith [neg_pi_lt_arg x, Real.pi_pos]) (by linarith)]
  simp

/-- **No zeros on `|arg a| ≤ 2π/5`, `|a| ≥ ρ₀`** (Lemma `lem:det-lg-eff`).

v3: beyond (cf. lem:det-lg-eff, l. 9169) -/
theorem ne_zero_of_sector (hβ : 0 < β) (hβ1 : β ≤ 0.959) (E : EffBound D K β) {a : ℂ}
    (ha : a ≠ 0) (harg : |arg a| ≤ 2 * π / 5) (hρ : rho0 β ≤ ‖a‖) : D a ≠ 0 := by
  intro h
  have := E.bound a ha harg hρ
  rw [dn, h, mul_zero, zero_mul, zero_sub, norm_neg, norm_one] at this
  have h3 := rhoBar_antitone (rho0_pos hβ) hρ
  have h4 := rhoBar_rho0_lt hβ hβ1
  unfold rho0 at h3
  linarith

/-- **The census of the zeros of `D`** (Thm. `thm:det-census`): given the certificate for
`|a| < ρ₀` (exactly the zeros `a₀` and `ι a₀ = ω⁻¹ ā₀` there, with `|a₀| < ρ₀`; in the paper,
winding number `2` on a certified polygon) and the reflection (Lemma `lem:det-reflection`), the
zeros of `D` are exactly `a₀`, `ι a₀`, and `z_n`, `ι z_n` for `n ≥ 1`, with `z_n` the zeros of
`wall_census` (simple, one per level disc).

v3: beyond (cf. thm:det-census, l. 9321; prop:det-zeros-eff, l. 9240) -/
theorem census (hD : Differentiable ℂ D) (hT : TSystem D) (hR : Reflection D) (hβ : 0 < β)
    (hβ1 : β ≤ 0.959) (hK : -I * K 0 = kap β) (E : EffBound D K β) {a₀ : ℂ}
    (ha₀ : ‖a₀‖ < rho0 β)
    (hcert : ∀ a, ‖a‖ < rho0 β → (D a = 0 ↔ a = a₀ ∨ a = ω⁻¹ * (starRingEnd ℂ) a₀)) :
    ∃ z : ℕ → ℂ,
      (∀ n, 1 ≤ n → z n ∈ wallOpen ∧ Phi β (z n) ∈ ball (wallCentre n) (DetCensusEta.eta β n) ∧
        D (z n) = 0 ∧ deriv D (z n) ≠ 0 ∧ rho0 β ≤ ‖z n‖) ∧
      (∀ n m, 1 ≤ n → 1 ≤ m → z n = z m → n = m) ∧
      ∀ a, D a = 0 ↔ (a = a₀ ∨ a = ω⁻¹ * (starRingEnd ℂ) a₀ ∨
        ∃ n, 1 ≤ n ∧ (a = z n ∨ a = ω⁻¹ * (starRingEnd ℂ) (z n))) := by
  obtain ⟨z, hz, hinj, hsurj⟩ := wall_census hD hT hβ hβ1 hK E
  have hι : ∀ a, D a = 0 → D (ω⁻¹ * (starRingEnd ℂ) a) = 0 := fun a h ↦ by
    rw [hR a, h, map_zero, mul_zero]
  have hιι : ∀ a, ω⁻¹ * (starRingEnd ℂ) (ω⁻¹ * (starRingEnd ℂ) a) = a :=
    ZetaReflection.lamRefl_lamRefl
  have hιn : ∀ a, ‖ω⁻¹ * (starRingEnd ℂ) a‖ = ‖a‖ := fun a ↦
    ZetaReflection.norm_lamRefl a
  refine ⟨z, hz, hinj, fun a ↦ ⟨fun hDa ↦ ?_, fun h ↦ ?_⟩⟩
  · rcases lt_or_ge ‖a‖ (rho0 β) with hsm | hρ
    · rcases (hcert a hsm).1 hDa with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have ha : a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hρ; linarith [rho0_pos hβ]
    have hπ := Real.pi_pos
    -- the wall sector
    have hwall : ∀ b, b ≠ 0 → 2 * π / 5 ≤ arg b → arg b ≤ 4 * π / 5 → rho0 β ≤ ‖b‖ →
        D b = 0 → ∃ n, 1 ≤ n ∧ b = z n := fun b hb h1 h2 hb' hDb ↦
      hsurj b hb h1 h2 hb' hDb
    by_cases h1 : 2 * π / 5 ≤ arg a ∧ arg a ≤ 4 * π / 5
    · obtain ⟨n, hn, rfl⟩ := hwall a ha h1.1 h1.2 hρ hDa
      exact Or.inr (Or.inr ⟨n, hn, Or.inl rfl⟩)
    by_cases h2 : |arg a| ≤ 2 * π / 5
    · exact absurd hDa (ne_zero_of_sector hβ hβ1 E ha h2 hρ)
    -- reflect
    set b := ω⁻¹ * (starRingEnd ℂ) a with hbdef
    have hcb : (starRingEnd ℂ) a ≠ 0 := by simpa using ha
    have hb : b ≠ 0 := mul_ne_zero (inv_ne_zero (by rw [omega_eq]; exact pow_ne_zero _ e10_ne_zero)) hcb
    have hbρ : rho0 β ≤ ‖b‖ := by rw [hbdef, hιn]; exact hρ
    have hDb : D b = 0 := hι a hDa
    have hconj := arg_conj a
    have hlt := neg_pi_lt_arg a
    have hle := arg_le_pi a
    have hargb : 2 * π / 5 ≤ arg b ∧ arg b ≤ 4 * π / 5 ∨ |arg b| ≤ 2 * π / 5 := by
      by_cases hpi : arg a = π
      · simp only [hpi, ↓reduceIte] at hconj
        have := arg_rot 1 hcb (by push_cast; rw [hconj]; linarith)
        simp only [pow_one, Nat.cast_one] at this
        rw [hbdef, this, hconj]; left; constructor <;> linarith
      simp only [hpi, ↓reduceIte] at hconj
      rcases lt_or_ge (4 * π / 5) (arg a) with h3 | h3
      · have := arg_rot_one_wrap hcb (by rw [hconj]; linarith)
        rw [hbdef, this, hconj]; left
        have : arg a < π := lt_of_le_of_ne hle hpi
        constructor <;> linarith
      · have h4 : arg a < -(2 * π / 5) := by
          by_contra hc; push Not at hc
          rcases le_or_gt (arg a) (2 * π / 5) with h5 | h5
          · exact h2 (abs_le.mpr ⟨hc, h5⟩)
          · exact h1 ⟨h5.le, h3⟩
        have := arg_rot 1 hcb (by push_cast; rw [hconj]; linarith)
        simp only [pow_one, Nat.cast_one] at this
        rw [hbdef, this, hconj]
        rcases le_or_gt (arg a) (-(4 * π / 5)) with h5 | h5
        · left; constructor <;> linarith
        · right; rw [abs_le]; constructor <;> linarith
    rcases hargb with hw | hs
    · obtain ⟨n, hn, hbn⟩ := hwall b hb hw.1 hw.2 hbρ hDb
      refine Or.inr (Or.inr ⟨n, hn, Or.inr ?_⟩)
      rw [← hbn, hbdef, hιι]
    · exact absurd hDb (ne_zero_of_sector hβ hβ1 E hb hs hbρ)
  · rcases h with rfl | rfl | ⟨n, hn, rfl | rfl⟩
    · exact (hcert _ ha₀).2 (Or.inl rfl)
    · exact (hcert _ (by rw [hιn]; exact ha₀)).2 (Or.inr rfl)
    · exact (hz n hn).2.2.1
    · exact hι _ (hz n hn).2.2.1

end Census

end K3Atoms.DetCensusWall
