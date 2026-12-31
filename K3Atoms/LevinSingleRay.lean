module

public import Mathlib
public import K3Atoms.LevinAbel

/-!
# Levin's single-ray theorem off the zero ray

Layer L4 of the Levin growth theory (the single-ray theorem), for the input of Lemma
`lem:det-tworay` (v3: lem:det-tworay, l. 5470; l. 5493–5499). For `1 < ρ < 2` and zeros
`t_k e^{iψ}` of regular density, `n(r) = c r^ρ (1 + o(1))`, the genus-one product
`P = rayProduct t ψ` satisfies, off the zero ray,

  `log |P(r e^{iθ})| / r^ρ → h_ψ(θ) = (πc / sin πρ) cos ρ(θ − ψ − π)`,

uniformly on every set `{θ | |sin ((θ − ψ)/2)| ≥ δ}`, `δ > 0`.

## Main results

* `tendstoUniformlyOn_log_norm_rayProduct`: the uniform limit above; `tendsto_log_norm_rayProduct`
  its pointwise form.
* `indicator_rayProduct`: the growth indicator of `P` is `h_ψ` off the zero ray, with no
  hypothesis.
* `integral_dLogNorm_mul_rpow`: `∫₀^∞ g'(x) x^{−ρ} dx = (π / sin πρ) cos ρ(φ − π)`.
* `indicator_eq_of_tendsto`: a limit along a ray is the indicator there.

## Implementation notes

By Abel summation (`K3Atoms.LevinAbel.log_norm_rayProduct_eq_integral`), for
`θ = ψ + φ`, `0 < φ < 2π`,
`log |P(r e^{iθ})| / r^ρ = ∫₀^∞ N_r(x) x^{−ρ} g'(x) dx`, `N_r(x) = n(r/x) / (r/x)^ρ`,
`g(x) = log |E₁(x e^{iφ})|`. The main term `c ∫₀^∞ x^{−ρ} g'(x) dx = h_ψ(θ)` is the Mellin
integral of `K3Atoms.LevinIntegrals` in its derivative form (`integral_dLogNorm_mul_rpow`, via
Tau Ceti's complex Stieltjes integral). The error is at most
`(1 / sin (φ/2)) ∫₀^∞ |N_r(x) − c| x^{1−ρ} / (1 + x) dx`, which tends to `0` by dominated
convergence (`N_r(x) → c` pointwise and `N_r` is bounded, `RegularDensity.exists_bound`) and does
not depend on `θ`: this gives the uniformity.

What this does not give is the behaviour on the zero ray `θ = ψ` and the uniform convergence
near it outside an exceptional `C₀`-set (layers L1, L5); these are `K3Atoms.LevinIndicator` and
`K3Atoms.LevinNear`. A Tau Ceti module.

## References

* B. Ja. Levin, *Distribution of zeros of entire functions*, Ch. II.
-/

@[expose] public section

namespace K3Atoms.LevinSingleRay

open Real Set MeasureTheory Filter Topology
open Complex (I exp slitPlane weierstrassFactor)
open K3Atoms.DetTwoRay K3Atoms.LevinIntegrals K3Atoms.LevinAbel

variable {φ : ℝ}

/-- **The Mellin integral in derivative form**: for `1 < ρ < 2` and `0 < φ < 2π`,
`∫₀^∞ g'(x) x^{−ρ} dx = (π / sin πρ) cos ρ(φ − π)`, `g(x) = log |E₁(x e^{iφ})|` (integrable).
Equivalently `ρ` times `K3Atoms.LevinIntegrals.integral_log_norm_weierstrassFactor_one_mul_rpow`
(integration by parts); proved here directly from Tau Ceti's complex Stieltjes integral. -/
theorem integral_dLogNorm_mul_rpow {ρ : ℝ} (hρ1 : 1 < ρ) (hρ2 : ρ < 2)
    (hφ : φ ∈ Ioo 0 (2 * π)) :
    IntegrableOn (fun x ↦ dLogNorm (exp (φ * I)) x * x ^ (-ρ)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), dLogNorm (exp (φ * I)) x * x ^ (-ρ) =
        π / Real.sin (π * ρ) * Real.cos (ρ * (φ - π)) := by
  set w : ℂ := exp (φ * I) with hw_def
  set z : ℂ := -w⁻¹ with hz_def
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hz : z ∈ slitPlane := neg_inv_exp_mem_slitPlane hφ
  set α : ℝ := ρ - 1 with hα_def
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith
  have hfac : ∀ x : ℝ, 1 - (x : ℂ) * w = -w * ((x : ℂ) + z) := by
    intro x; rw [hz_def]; field_simp; ring
  have hne : ∀ x : ℝ, 0 ≤ x → (x : ℂ) * w ≠ 1 := fun x hx ↦ ofReal_mul_exp_ne_one hφ hx
  set F : ℝ → ℂ := fun x ↦ w ^ 2 * ((x ^ (1 - ρ) : ℝ) : ℂ) / (1 - (x : ℂ) * w)
  have hFk : ∀ x ∈ Ioi (0 : ℝ),
      F x = -w * ((x : ℂ) ^ (-(α : ℂ)) * ((x : ℂ) + z)⁻¹) := by
    intro x hx
    have hx : (0 : ℝ) < x := hx
    have hxz : (x : ℂ) + z ≠ 0 := by
      intro h; have := hfac x; rw [h, mul_zero] at this
      exact hne x hx.le (sub_eq_zero.1 this).symm
    simp only [F]
    rw [Complex.ofReal_cpow hx.le, hfac,
      show (((1 - ρ : ℝ)) : ℂ) = -(α : ℂ) by rw [hα_def]; push_cast; ring]
    field_simp
  have hker := Complex.integrableOn_cpow_neg_mul_inv_add hα0 hα1 hz
  have hFint : IntegrableOn F (Ioi 0) :=
    IntegrableOn.congr_fun (hker.const_mul (-w)) (fun x hx ↦ (hFk x hx).symm) measurableSet_Ioi
  have hFI : ∫ x in Ioi (0 : ℝ), F x =
      -w * (((π / Real.sin (π * α) : ℝ) : ℂ) * z ^ (-(α : ℂ))) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hFk, integral_const_mul,
      Complex.integral_cpow_neg_mul_inv_add hα0 hα1 hz]
  have hd : ∀ x ∈ Ioi (0 : ℝ), dLogNorm w x * x ^ (-ρ) = -(F x).re := by
    intro x hx
    have hx : (0 : ℝ) < x := hx
    have h1 : 1 - (x : ℂ) * w ≠ 0 := sub_ne_zero.2 (hne x hx.le).symm
    have he : -w / (1 - (x : ℂ) * w) + w = -((x : ℂ) * (w ^ 2 / (1 - (x : ℂ) * w))) := by
      rw [div_add' _ _ _ h1, ← mul_div_assoc, ← neg_div]
      congr 1
      ring
    have hF : F x = ((x ^ (1 - ρ) : ℝ) : ℂ) * (w ^ 2 / (1 - (x : ℂ) * w)) := by
      simp only [F]; ring
    rw [dLogNorm, he, hF, Complex.neg_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      show 1 - ρ = -ρ + 1 by ring, Real.rpow_add_one hx.ne']
    ring
  refine ⟨IntegrableOn.congr_fun hFint.re.neg (fun x hx ↦ (hd x hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hd, integral_neg]
  have hre : ∫ x in Ioi (0 : ℝ), (F x).re = (∫ x in Ioi (0 : ℝ), F x).re := by
    have := integral_re hFint
    simpa using this
  rw [hre, hFI]
  have hzexp : z = exp (((π - φ : ℝ)) * I) := by
    rw [hz_def, hw_def, ← Complex.exp_neg,
      show ((π - φ : ℝ) : ℂ) * I = π * I + -(φ * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hzpow : z ^ (-(α : ℂ)) = exp (((-(α * (π - φ)) : ℝ)) * I) := by
    rw [hzexp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp; linarith [hφ.2]) (by simp; linarith [hφ.1])]
    congr 1; push_cast; ring
  have hprod : -w * (((π / Real.sin (π * α) : ℝ) : ℂ) * z ^ (-(α : ℂ))) =
      ((-(π / Real.sin (π * α)) : ℝ) : ℂ) * exp (((φ - α * (π - φ)) : ℝ) * I) := by
    rw [hzpow, hw_def, show ∀ a b c : ℂ, -a * (b * c) = -b * (a * c) by intros; ring,
      ← Complex.exp_add]
    push_cast; ring_nf
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    show φ - α * (π - φ) = ρ * (φ - π) + π by rw [hα_def]; ring, Real.cos_add_pi,
    show π * α = π * ρ - π by rw [hα_def]; ring, Real.sin_sub_pi]
  have : Real.sin (π * ρ) ≠ 0 := by
    have : Real.sin (π * ρ) < 0 := by
      rw [show π * ρ = (π * ρ - π) + π by ring, Real.sin_add_pi, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    exact this.ne
  field_simp

/-! ### Bounds on the counting function -/

/-- The counting function is monotone. -/
theorem count_mono {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) : Monotone (count t) :=
  fun a b hab ↦ Set.ncard_le_ncard (fun k (hk : t k ≤ a) ↦ show t k ≤ b from hk.trans hab)
    (count_finite ht b)

/-- Regular density bounds `n(s) / s^ρ` on `s > 0`. -/
theorem _root_.K3Atoms.DetTwoRay.RegularDensity.exists_bound {ρ c : ℝ} {t : ℕ → ℝ}
    (h : RegularDensity ρ c t) (hρ0 : 0 < ρ) :
    ∃ M, 0 ≤ M ∧ ∀ s, 0 < s → (count t s : ℝ) / s ^ ρ ≤ M := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 (h.density.eventually (eventually_le_nhds (lt_add_one c)))
  have ht0 := h.pos 0
  set M₀ : ℝ := (count t S : ℝ) / t 0 ^ ρ
  have hM₀ : 0 ≤ M₀ := by positivity
  refine ⟨max (max (c + 1) 0) M₀, by positivity, fun s hs ↦ ?_⟩
  rcases le_or_gt S s with hSs | hSs
  · exact (hS s hSs).trans ((le_max_left _ _).trans (le_max_left _ _))
  rcases lt_or_ge s (t 0) with hst | hst
  · have : count t s = 0 := by
      rw [count, Set.ncard_eq_zero (count_finite h.tendsto s)]
      ext k
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hst.trans_le (h.mono (Nat.zero_le k))
    rw [this, Nat.cast_zero, zero_div]
    positivity
  · have h1 : (count t s : ℝ) ≤ count t S := by exact_mod_cast count_mono h.tendsto hSs.le
    have h2 : t 0 ^ ρ ≤ s ^ ρ := Real.rpow_le_rpow ht0.le hst hρ0.le
    calc (count t s : ℝ) / s ^ ρ ≤ count t S / t 0 ^ ρ := by gcongr
      _ ≤ _ := le_max_right _ _

/-! ### The uniform limit -/

/-- The normalized counting function `N_r(x) = n(r/x) / (r/x)^ρ`. -/
noncomputable def normCount (t : ℕ → ℝ) (ρ r x : ℝ) : ℝ := (count t (r / x) : ℝ) / (r / x) ^ ρ

/-- The kernel `x^{−ρ} · x / (1 + x)` dominating `x^{−ρ} |g'(x)|`. -/
noncomputable def kernel (ρ x : ℝ) : ℝ := x ^ (-ρ) * (x / (1 + x))

/-- The error integral `E(r) = ∫₀^∞ |N_r(x) − c| x^{−ρ} x / (1 + x) dx`. -/
noncomputable def errInt (t : ℕ → ℝ) (ρ c r : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), |normCount t ρ r x - c| * kernel ρ x

theorem integrableOn_kernel {ρ : ℝ} (hρ1 : 1 < ρ) (hρ2 : ρ < 2) :
    IntegrableOn (kernel ρ) (Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_div_add (2 - ρ) 1 (by linarith) (by linarith)
    one_pos).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx : (0 : ℝ) < x := hx
  dsimp only
  rw [kernel, show 2 - ρ - 1 = -ρ + 1 by ring, Real.rpow_add_one hx.ne', add_comm x 1]
  ring

theorem measurable_normCount {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (ρ r : ℝ) :
    Measurable (normCount t ρ r) := by
  have hm : Measurable fun s : ℝ ↦ (count t s : ℝ) :=
    (Monotone.measurable fun a b hab ↦ Nat.cast_le.2 (count_mono ht hab))
  exact (hm.comp (measurable_const.div measurable_id)).div
    ((measurable_const.div measurable_id).pow_const ρ)

theorem normCount_nonneg (t : ℕ → ℝ) (ρ : ℝ) {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    0 ≤ normCount t ρ r x := by
  unfold normCount
  have : 0 < r / x := div_pos hr hx
  positivity

theorem integrable_errInt {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t) (hρ1 : 1 < ρ)
    (hρ2 : ρ < 2) {M : ℝ} (hM : ∀ s, 0 < s → (count t s : ℝ) / s ^ ρ ≤ M) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x ↦ |normCount t ρ r x - c| * kernel ρ x) (Ioi 0) := by
  refine (integrableOn_kernel hρ1 hρ2).bdd_mul (c := M + |c|)
    ((measurable_normCount h.tendsto ρ r).sub_const c).abs.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
  have hx : (0 : ℝ) < x := hx
  have h0 := normCount_nonneg t ρ hr hx
  have h1 : normCount t ρ r x ≤ M := hM _ (div_pos hr hx)
  rw [Real.norm_eq_abs, abs_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h0]
  linarith

/-- **The error integral tends to `0`** (dominated convergence). -/
theorem tendsto_errInt {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t) (hρ1 : 1 < ρ)
    (hρ2 : ρ < 2) : Tendsto (errInt t ρ c) atTop (𝓝 0) := by
  obtain ⟨M, -, hM⟩ := h.exists_bound (by linarith)
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (l := atTop) (F := fun r x ↦ |normCount t ρ r x - c| * kernel ρ x) (f := fun _ ↦ 0)
    (fun x ↦ (M + |c|) * kernel ρ x)
    (Eventually.of_forall fun r ↦ (((measurable_normCount h.tendsto ρ r).sub_const c).abs.mul
      (by unfold kernel; fun_prop)).aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono fun r hr ↦ (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun x hx ↦ by
        have hx : (0 : ℝ) < x := hx
        have hk : 0 ≤ kernel ρ x := by unfold kernel; positivity
        have h0 := normCount_nonneg t ρ hr hx
        have h1 : normCount t ρ r x ≤ M := hM _ (div_pos hr hx)
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hk]
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg h0]
        linarith))
    ((integrableOn_kernel hρ1 hρ2).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ by
      have hx : (0 : ℝ) < x := hx
      have hN : Tendsto (fun r ↦ normCount t ρ r x) atTop (𝓝 c) :=
        h.density.comp (tendsto_id.atTop_div_const hx)
      simpa using ((hN.sub_const c).abs.mul_const (kernel ρ x))))
  simp only [integral_zero] at hlim
  exact hlim

/-- **The error estimate** off the zero ray: for `r > 0` and `θ = ψ + φ`, `0 < φ < 2π`,
`|log |P(r e^{iθ})| / r^ρ − h_ψ(θ)| ≤ E(r) / sin (φ/2)`. -/
theorem abs_log_norm_rayProduct_sub_le {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t)
    (hρ1 : 1 < ρ) (hρ2 : ρ < 2) (ψ : ℝ) (hφ : φ ∈ Ioo 0 (2 * π)) {r : ℝ} (hr : 0 < r) :
    |Real.log ‖rayProduct t ψ (r * exp ((ψ + φ : ℝ) * I))‖ / r ^ ρ -
        π * c / Real.sin (π * ρ) * Real.cos (ρ * (φ - π))| ≤
      errInt t ρ c r / Real.sin (φ / 2) := by
  have hρ0 : 0 < ρ := by linarith
  have hs := sin_half_pos hφ
  obtain ⟨M, hM0, hM⟩ := h.exists_bound hρ0
  set d := dLogNorm (exp (φ * I))
  obtain ⟨hI, hIv⟩ := integral_dLogNorm_mul_rpow hρ1 hρ2 hφ
  have hNmeas := measurable_normCount h.tendsto ρ r
  have hNI : IntegrableOn (fun x ↦ normCount t ρ r x * (d x * x ^ (-ρ))) (Ioi 0) := by
    refine hI.bdd_mul (c := M) hNmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (normCount_nonneg t ρ hr hx)]
    exact hM _ (div_pos hr hx)
  have hA : Real.log ‖rayProduct t ψ (r * exp ((ψ + φ : ℝ) * I))‖ / r ^ ρ =
      ∫ x in Ioi (0 : ℝ), normCount t ρ r x * (d x * x ^ (-ρ)) := by
    rw [log_norm_rayProduct_eq_integral h hρ0 hρ2 ψ hφ hr, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx : (0 : ℝ) < x := hx
    simp only [normCount]
    rw [Real.div_rpow hr.le hx.le, Real.rpow_neg hx.le]
    have : 0 < r ^ ρ := Real.rpow_pos_of_pos hr ρ
    have : 0 < x ^ ρ := Real.rpow_pos_of_pos hx ρ
    field_simp
    rfl
  have hB : π * c / Real.sin (π * ρ) * Real.cos (ρ * (φ - π)) =
      ∫ x in Ioi (0 : ℝ), c * (d x * x ^ (-ρ)) := by
    rw [integral_const_mul, hIv]; ring
  rw [hA, hB, ← integral_sub hNI (hI.const_mul c)]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [errInt, ← integral_div]
  refine setIntegral_mono_on ((hNI.sub (hI.const_mul c)).abs)
    ((integrable_errInt h hρ1 hρ2 hM hr).div_const _) measurableSet_Ioi fun x hx ↦ ?_
  have hx : (0 : ℝ) < x := hx
  have hdx : |d x| ≤ x / (Real.sin (φ / 2) * (1 + x)) := by
    rw [le_div_iff₀ (by positivity)]
    have := abs_dLogNorm_le hφ hx.le
    linarith
  have hxρ : 0 < x ^ (-ρ) := Real.rpow_pos_of_pos hx _
  rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hxρ, kernel]
  calc |normCount t ρ r x - c| * (|d x| * x ^ (-ρ))
      ≤ |normCount t ρ r x - c| * (x / (Real.sin (φ / 2) * (1 + x)) * x ^ (-ρ)) := by gcongr
    _ = |normCount t ρ r x - c| * (x ^ (-ρ) * (x / (1 + x))) / Real.sin (φ / 2) := by
        field_simp

/-- Reduction of an angle off the ray `arg = ψ` to `θ ≡ ψ + φ`, `0 < φ < 2π`. -/
theorem exists_eq_add_of_sin_ne_zero (ρ c : ℝ) {ψ θ : ℝ} (hθ : Real.sin ((θ - ψ) / 2) ≠ 0) :
    ∃ φ ∈ Ioo 0 (2 * π), exp (θ * I) = exp ((ψ + φ : ℝ) * I) ∧
      Real.sin (φ / 2) = |Real.sin ((θ - ψ) / 2)| ∧
      rayIndicator ρ c ψ θ = π * c / Real.sin (π * ρ) * Real.cos (ρ * (φ - π)) := by
  set φ := toIcoMod Real.two_pi_pos ψ θ - ψ
  set n := toIcoDiv Real.two_pi_pos ψ θ
  have hθφ : θ = ψ + φ + n * (2 * π) := by
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos ψ θ
    rw [zsmul_eq_mul] at this
    simp only [φ]; linarith
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos ψ θ
  have hsin : Real.sin ((θ - ψ) / 2) = (-1) ^ n * Real.sin (φ / 2) := by
    rw [← Real.sin_add_int_mul_pi]; congr 1; rw [hθφ]; ring
  have hsφ : Real.sin (φ / 2) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsin; exact hθ hsin
  have hφ : φ ∈ Ioo 0 (2 * π) := by
    refine ⟨lt_of_le_of_ne (by simp only [φ]; linarith [hmem.1]) fun h0 ↦ hsφ ?_,
      by simp only [φ]; linarith [hmem.2]⟩
    rw [← h0, zero_div, Real.sin_zero]
  refine ⟨φ, hφ, ?_, ?_, rfl⟩
  · rw [hθφ, show ((ψ + φ + n * (2 * π) : ℝ) : ℂ) * I = (ψ + φ : ℝ) * I + n * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [hsin, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_pos (sin_half_pos hφ)]

/-- **Levin's single-ray theorem off the zero ray** (Levin, Ch. II; layer L4): for `1 < ρ < 2`
and zeros `t_k e^{iψ}` of regular density `c r^ρ`,
`log |P(r e^{iθ})| / r^ρ → h_ψ(θ)` as `r → ∞`, uniformly on `{θ | |sin ((θ − ψ)/2)| ≥ δ}` for
every `δ > 0` (locally uniformly off the zero ray).

v3: beyond (cf. lem:det-tworay, l. 5470; l. 5493–5499) -/
theorem tendstoUniformlyOn_log_norm_rayProduct {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t)
    (hρ1 : 1 < ρ) (hρ2 : ρ < 2) (ψ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    TendstoUniformlyOn (fun r θ : ℝ ↦ Real.log ‖rayProduct t ψ (r * exp (θ * I))‖ / r ^ ρ)
      (rayIndicator ρ c ψ) atTop {θ : ℝ | δ ≤ |Real.sin ((θ - ψ) / 2)|} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_errInt h hρ1 hρ2).eventually (gt_mem_nhds (mul_pos hε hδ)),
    eventually_gt_atTop 0] with r hE hr θ hθ
  have hθ' : δ ≤ |Real.sin ((θ - ψ) / 2)| := hθ
  obtain ⟨φ, hφ, hexp, hsin, hind⟩ :=
    exists_eq_add_of_sin_ne_zero ρ c (abs_pos.1 (hδ.trans_le hθ'))
  have hE0 : 0 ≤ errInt t ρ c r :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦ mul_nonneg (abs_nonneg _)
      (by have hx : (0 : ℝ) < x := hx; unfold kernel; positivity)
  rw [dist_comm, Real.dist_eq, hexp, hind]
  calc _ ≤ errInt t ρ c r / Real.sin (φ / 2) := abs_log_norm_rayProduct_sub_le h hρ1 hρ2 ψ hφ hr
    _ ≤ errInt t ρ c r / δ := div_le_div_of_nonneg_left hE0 hδ (hsin ▸ hθ')
    _ < ε := (div_lt_iff₀ hδ).2 hE

/-- Pointwise form: off the zero ray, `log |P(r e^{iθ})| / r^ρ → h_ψ(θ)`.

v3: beyond (cf. lem:det-tworay, l. 5470; l. 5493–5499) -/
theorem tendsto_log_norm_rayProduct {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t)
    (hρ1 : 1 < ρ) (hρ2 : ρ < 2) {ψ θ : ℝ} (hθ : Real.sin ((θ - ψ) / 2) ≠ 0) :
    Tendsto (fun r : ℝ ↦ Real.log ‖rayProduct t ψ (r * exp (θ * I))‖ / r ^ ρ) atTop
      (𝓝 (rayIndicator ρ c ψ θ)) :=
  (tendstoUniformlyOn_log_norm_rayProduct h hρ1 hρ2 ψ (abs_pos.2 hθ)).tendsto_at
    (show |Real.sin ((θ - ψ) / 2)| ≤ |Real.sin ((θ - ψ) / 2)| from le_rfl)

/-- Off the zero ray the product does not vanish. -/
theorem rayProduct_ne_zero {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t) (hρ0 : 0 < ρ)
    (hρ2 : ρ < 2) {ψ θ : ℝ} (hθ : Real.sin ((θ - ψ) / 2) ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    rayProduct t ψ (r * exp (θ * I)) ≠ 0 := by
  obtain ⟨φ, hφ, hexp, -⟩ := exists_eq_add_of_sin_ne_zero 0 0 hθ
  rw [hexp]
  exact (log_norm_rayProduct_eq_tsum h hρ0 hρ2 ψ hφ hr).1

/-- A limit of `log |f(r e^{iθ})| / r^ρ` along a ray where `f` eventually does not vanish is the
growth indicator there. -/
theorem indicator_eq_of_tendsto {f : ℂ → ℂ} {ρ θ L : ℝ}
    (hne : ∀ᶠ r : ℝ in atTop, f (r * exp (θ * I)) ≠ 0)
    (hlim : Tendsto (fun r : ℝ ↦ Real.log ‖f (r * exp (θ * I))‖ / r ^ ρ) atTop (𝓝 L)) :
    DetTwoRay.indicator f ρ θ = L := by
  unfold DetTwoRay.indicator
  rw [limsup_congr (v := fun r : ℝ ↦ ((Real.log ‖f (r * exp (θ * I))‖ / r ^ ρ : ℝ) : EReal))
    (hne.mono fun r hr ↦ by simp [hr])]
  exact ((continuous_coe_real_ereal.tendsto L).comp hlim).limsup_eq

/-- **The indicator of the single-ray product off the zero ray** is Levin's `h_ψ`
(unconditional).

v3: beyond (cf. lem:det-tworay, l. 5470; l. 5493–5499) -/
theorem indicator_rayProduct {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t) (hρ1 : 1 < ρ)
    (hρ2 : ρ < 2) {ψ θ : ℝ} (hθ : Real.sin ((θ - ψ) / 2) ≠ 0) :
    DetTwoRay.indicator (rayProduct t ψ) ρ θ = rayIndicator ρ c ψ θ :=
  indicator_eq_of_tendsto ((eventually_ge_atTop 0).mono fun _ hr ↦
    rayProduct_ne_zero h (by linarith) hρ2 hθ hr) (tendsto_log_norm_rayProduct h hρ1 hρ2 hθ)

end K3Atoms.LevinSingleRay
