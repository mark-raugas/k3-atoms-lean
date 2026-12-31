/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import K3Atoms.QuasiConvergence

/-!
# A single mass scale on a factor of a quasi-convergent path

Supports arXiv:2608.12191v4, Propositions `prop:terminality` and
`prop:threefold-terminality`: along a quasi-convergent path whose central charge on a factor has
a leading form `ϖ`, any two limit semistable objects of that factor are equivalent for the
relation `∼` of Halpern-Leistner–Jiang–Robotis, *Quasi-convergence of stability conditions*
(arXiv:2401.00600; [HLJR] below), Def. 2.17(5), so the filtration of [HLJR, Thm. 2.30] does not
refine the factor. The leading form need not be injective: it is enough that the charge itself
vanishes on its kernel, as the quantum central charge of a cubic fourfold does on `A₂^⊥`.

This file contains the elementary part of that argument: the statements about charges, limits and
lattices. The categorical inputs enter as hypotheses, named in the docstrings.

## Main results

* `charge_eq_zero_of_leading_eq_zero`: if a multiple of every class splits as `a + p` with
  `a ∈ A`, `p ∈ P`, both the charge `Z` and the leading form `ϖ` vanish on `P`, and `ϖ` is
  injective on `A`, then `ϖ v = 0` implies `Z v = 0`;
* `leading_ne_zero`, `tendsto_charge_ratio`, `tendsto_log_norm_sub`: if `Z_t / c_t → ϖ` pointwise,
  `Z_t` vanishes on `ker ϖ` for arbitrarily large `t`, and `Z_t e ≠ 0`, `Z_t f ≠ 0` for large `t`,
  then `ϖ e ≠ 0`, `ϖ f ≠ 0`, `Z_t e / Z_t f → ϖ e / ϖ f` and
  `log |Z_t e| - log |Z_t f| → log |ϖ e / ϖ f|`;
* `eq_of_continuousOn_of_int`: a continuous real function on `[T, ∞)` with integer values is
  constant; `tendsto_of_tendsto_exp`: if `g` is continuous on `[T, ∞)` and `exp (iπ g(t))`
  converges, then `g` converges;
* `Profile.sim_of_tendsto`: convergence of the log mass difference and of the phase difference
  gives `E ∼ F`; `Profile.tendsto_ell_sub`: then `ℓ_t(E) - ℓ_t(F)` converges;
* `sim_of_leading_form`: the combination, for a `Profile`;
* `neg_four_of_even_neg`, `norm_bound_of_sq_ge`: the lattice estimate behind the support property
  when the leading form has a kernel: an even negative definite lattice without vectors of square
  `-2` has all squares `≤ -4`, and a class of square `≥ -2` is bounded by its leading charge.

## References

* arXiv:2608.12191v4, Propositions `prop:terminality`, `prop:threefold-terminality`
* [HLJR], Lemma 2.5, Defs 2.6, 2.17, Thm. 2.30
-/

@[expose] public section

namespace K3Atoms.SingleMassScale

open Filter Topology

/-! ### The kernel of the leading form -/

section Kernel

variable {Λ : Type*} [AddCommGroup Λ]

/-- **The charge vanishes on the kernel of the leading form.** Suppose a nonzero multiple of every
class is a sum `a + p` with `a ∈ A`, `p ∈ P` (for the cubic fourfold, `A = A₂` and `P = A₂^⊥`),
the charge `Z` and the leading form `ϖ` vanish on `P`, and `ϖ` is injective on `A`. Then `Z`
vanishes wherever `ϖ` does. -/
theorem charge_eq_zero_of_leading_eq_zero (Z ϖ : Λ →+ ℂ) (A P : AddSubgroup Λ)
    (hsplit : ∀ v : Λ, ∃ N : ℕ, N ≠ 0 ∧ ∃ a ∈ A, ∃ p ∈ P, N • v = a + p)
    (hZP : ∀ p ∈ P, Z p = 0) (hϖP : ∀ p ∈ P, ϖ p = 0)
    (hinj : ∀ a ∈ A, ϖ a = 0 → a = 0) (v : Λ) (hv : ϖ v = 0) : Z v = 0 := by
  obtain ⟨N, hN, a, ha, p, hp, h⟩ := hsplit v
  have h1 : ϖ a = 0 := by
    have := congrArg ϖ h
    rw [map_nsmul, hv, smul_zero, map_add, hϖP p hp, add_zero] at this
    exact this.symm
  have ha0 : a = 0 := hinj a ha h1
  have h2 : N • Z v = 0 := by
    have := congrArg Z h
    rw [map_nsmul, map_add, ha0, map_zero, zero_add, hZP p hp] at this
    exact this
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hN
  · exact h3

end Kernel

/-! ### Ratios of charges -/

section Ratio

variable {Λ : Type*} [AddCommGroup Λ] {ι : Type*} {l : Filter ι}

/-- **A class carrying a nonzero charge for large `t` has a nonzero leading charge**, provided the
charge vanishes on the kernel of the leading form for arbitrarily large `t`. For a limit
semistable object the hypothesis `he` is [HLJR, Lemma 2.5]
(`K3Atoms.QuasiConvergence.eventually_Z_ne_zero`). -/
theorem leading_ne_zero (Z : ι → Λ →+ ℂ) (ϖ : Λ →+ ℂ)
    (hker : ∀ v, ϖ v = 0 → ∃ᶠ t in l, Z t v = 0)
    (e : Λ) (he : ∀ᶠ t in l, Z t e ≠ 0) : ϖ e ≠ 0 := by
  intro h
  obtain ⟨t, h0, h1⟩ := ((hker e h).and_eventually he).exists
  exact h1 h0

/-- **The ratio of two charges converges to the ratio of the leading charges.** -/
theorem tendsto_charge_ratio (Z : ι → Λ →+ ℂ) (c : ι → ℂ) (ϖ : Λ →+ ℂ)
    (hc : ∀ᶠ t in l, c t ≠ 0)
    (hlim : ∀ v, Tendsto (fun t ↦ Z t v / c t) l (𝓝 (ϖ v)))
    (e f : Λ) (hf : ϖ f ≠ 0) :
    Tendsto (fun t ↦ Z t e / Z t f) l (𝓝 (ϖ e / ϖ f)) := by
  have h := (hlim e).div (hlim f) hf
  refine h.congr' ?_
  filter_upwards [hc] with t ht
  simp only [Pi.div_apply]
  field_simp

/-- **The difference of the log masses converges**: `log |Z_t e| - log |Z_t f| → log |ϖ e / ϖ f|`. -/
theorem tendsto_log_norm_sub (Z : ι → Λ →+ ℂ) (c : ι → ℂ) (ϖ : Λ →+ ℂ)
    (hc : ∀ᶠ t in l, c t ≠ 0)
    (hlim : ∀ v, Tendsto (fun t ↦ Z t v / c t) l (𝓝 (ϖ v)))
    (hker : ∀ v, ϖ v = 0 → ∃ᶠ t in l, Z t v = 0)
    (e f : Λ) (he : ∀ᶠ t in l, Z t e ≠ 0) (hf : ∀ᶠ t in l, Z t f ≠ 0) :
    Tendsto (fun t ↦ Real.log ‖Z t e‖ - Real.log ‖Z t f‖) l (𝓝 (Real.log ‖ϖ e / ϖ f‖)) := by
  have he' := leading_ne_zero Z ϖ hker e he
  have hf' := leading_ne_zero Z ϖ hker f hf
  have h := (tendsto_charge_ratio Z c ϖ hc hlim e f hf').norm
  have hne : ‖ϖ e / ϖ f‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact div_ne_zero he' hf'
  have h2 := (Real.continuousAt_log hne).tendsto.comp h
  refine h2.congr' ?_
  filter_upwards [he, hf] with t h1 h2
  simp only [Function.comp_apply, norm_div]
  exact Real.log_div (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)

end Ratio

/-! ### Phases: a continuous function close to a discrete set converges -/

section Phase

/-- A continuous real function on `[T, ∞)` with integer values is constant. -/
theorem eq_of_continuousOn_of_int {F : ℝ → ℝ} {T : ℝ} (hF : ContinuousOn F (Set.Ici T))
    (hint : ∀ t ∈ Set.Ici T, ∃ n : ℤ, F t = n) :
    ∀ s ∈ Set.Ici T, ∀ t ∈ Set.Ici T, F s = F t := by
  have key : ∀ s ∈ Set.Ici T, ∀ t ∈ Set.Ici T, ¬ F s < F t := by
    intro s hs t ht hlt
    obtain ⟨n, hn⟩ := hint s hs
    obtain ⟨m, hm⟩ := hint t ht
    have hpre : IsPreconnected (F '' Set.Ici T) := isPreconnected_Ici.image F hF
    have hsub := hpre.Icc_subset (Set.mem_image_of_mem F hs) (Set.mem_image_of_mem F ht)
    have hnm : n < m := by
      rw [hn, hm] at hlt; exact_mod_cast hlt
    have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have hmem : F s + 1 / 2 ∈ Set.Icc (F s) (F t) := by
      constructor
      · linarith
      · rw [hn, hm]; linarith
    obtain ⟨r, hr, hrv⟩ := hsub hmem
    obtain ⟨k, hk⟩ := hint r hr
    rw [hk, hn] at hrv
    have h2 : (2 * k : ℝ) = 2 * n + 1 := by linarith
    have h3 : (2 * k : ℤ) = 2 * n + 1 := by exact_mod_cast h2
    omega
  intro s hs t ht
  exact le_antisymm (not_lt.mp (key t ht s hs)) (not_lt.mp (key s hs t ht))

/-- **A continuous phase whose exponential converges, converges.** If `g` is continuous on
`[T, ∞)` and `exp (iπ g(t)) → u`, then `g` has a limit. In the application
`g = φ_t(E) - φ_t(F)` and `u = w / |w|`, `w = ϖ e / ϖ f`. -/
theorem tendsto_of_tendsto_exp {g : ℝ → ℝ} {T : ℝ} (hg : ContinuousOn g (Set.Ici T)) {u : ℂ}
    (hu : Tendsto (fun t ↦ Complex.exp (Real.pi * g t * Complex.I)) atTop (𝓝 u)) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
  -- `u` has norm one
  have hnorm : ‖u‖ = 1 := by
    have h1 := hu.norm
    have h2 : (fun t ↦ ‖Complex.exp (Real.pi * g t * Complex.I)‖) = fun _ ↦ (1 : ℝ) := by
      funext t
      have : (Real.pi * g t * Complex.I : ℂ) = ((Real.pi * g t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; exact zero_ne_one hnorm
  -- `k t = exp (iπ g t) / u → 1`
  set k : ℝ → ℂ := fun t ↦ Complex.exp (Real.pi * g t * Complex.I) / u with hk
  have hk1 : Tendsto k atTop (𝓝 1) := by
    have := hu.div_const u
    rwa [div_self hu0] at this
  have hkcont : ContinuousOn k (Set.Ici T) := by
    refine ContinuousOn.div_const ?_ u
    refine Complex.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) continuousOn_const
    exact Complex.continuous_ofReal.comp_continuousOn hg
  -- eventually `k t` is in the slit plane, with positive real part
  have hre : ∀ᶠ t in atTop, 0 < (k t).re := by
    have h := (Complex.continuous_re.tendsto 1).comp hk1
    simp only [Complex.one_re] at h
    exact h.eventually (lt_mem_nhds one_pos)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hre
  set T₂ := max T T₁ with hT₂
  have hsub : Set.Ici T₂ ⊆ Set.Ici T := Set.Ici_subset_Ici.mpr (le_max_left _ _)
  have hpos : ∀ t ∈ Set.Ici T₂, 0 < (k t).re := fun t ht ↦ hT₁ t (le_trans (le_max_right _ _) ht)
  have hslit : ∀ t ∈ Set.Ici T₂, k t ∈ Complex.slitPlane := fun t ht ↦ Or.inl (hpos t ht)
  have hne : ∀ t ∈ Set.Ici T₂, k t ≠ 0 := fun t ht ↦ Complex.slitPlane_ne_zero (hslit t ht)
  -- the argument of `k` is continuous on `[T₂, ∞)` and tends to `0`
  have hargc : ContinuousOn (fun t ↦ Complex.arg (k t)) (Set.Ici T₂) := by
    intro t ht
    exact (Complex.continuousAt_arg (hslit t ht)).comp_continuousWithinAt
      ((hkcont t (hsub ht)).mono hsub)
  have harg0 : Tendsto (fun t ↦ Complex.arg (k t)) atTop (𝓝 0) := by
    have h := (Complex.continuousAt_arg (x := 1) (Or.inl (by simp))).tendsto.comp hk1
    simpa [Function.comp_def] using h
  -- `F t = (π (g t - a) - arg (k t)) / (2π)` is integer valued, where `u = exp (i a)`
  set a : ℝ := Complex.arg u with ha
  have hua : Complex.exp (a * Complex.I) = u := by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hnorm] at this
    simpa using this
  set F : ℝ → ℝ := fun t ↦ (Real.pi * g t - a - Complex.arg (k t)) / (2 * Real.pi) with hF
  have hFc : ContinuousOn F (Set.Ici T₂) := by
    refine ContinuousOn.div_const ?_ _
    refine ContinuousOn.sub (ContinuousOn.sub (continuousOn_const.mul (hg.mono hsub))
      continuousOn_const) hargc
  have hFint : ∀ t ∈ Set.Ici T₂, ∃ n : ℤ, F t = n := by
    intro t ht
    have hnk : ‖k t‖ = 1 := by
      simp only [hk, norm_div, hnorm, div_one]
      have : (Real.pi * g t * Complex.I : ℂ) = ((Real.pi * g t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have h1 : Complex.exp (Complex.arg (k t) * Complex.I) = k t := by
      have := Complex.norm_mul_exp_arg_mul_I (k t)
      rw [hnk] at this
      simpa using this
    have h2 : Complex.exp (Real.pi * g t * Complex.I) =
        Complex.exp ((a + Complex.arg (k t) : ℝ) * Complex.I) := by
      have h3 : Complex.exp (Real.pi * g t * Complex.I) = k t * u := by
        simp only [hk]; field_simp
      calc Complex.exp (Real.pi * g t * Complex.I) = k t * u := h3
        _ = Complex.exp (Complex.arg (k t) * Complex.I) * Complex.exp (a * Complex.I) := by
          rw [h1, hua]
        _ = Complex.exp ((a + Complex.arg (k t) : ℝ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
    refine ⟨n, ?_⟩
    have h4 : (Real.pi * g t : ℝ) = (a + Complex.arg (k t)) + n * (2 * Real.pi) := by
      have h5 : ((Real.pi * g t : ℝ) : ℂ) * Complex.I =
          ((a + Complex.arg (k t) + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast
        push_cast at hn
        rw [hn]; ring
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h5
    simp only [hF]
    rw [h4]
    field_simp
    ring
  have hconst := eq_of_continuousOn_of_int hFc hFint
  -- so `g t = (a + arg (k t)) / π + 2 F T₂` for `t ≥ T₂`
  refine ⟨a / Real.pi + 2 * F T₂, ?_⟩
  have hlim : Tendsto (fun t ↦ (a + Complex.arg (k t)) / Real.pi + 2 * F T₂) atTop
      (𝓝 (a / Real.pi + 2 * F T₂)) := by
    have := ((tendsto_const_nhds (x := a)).add harg0).div_const Real.pi
    simpa using this.add_const (2 * F T₂)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop T₂] with t ht
  have h := hconst t ht T₂ Set.self_mem_Ici
  rw [← h]
  simp only [hF]
  field_simp
  ring

end Phase

/-! ### The relation `∼` -/

section Sim

open K3Atoms.QuasiConvergence

variable {C : Type*} (P : Profile C)

/-- **Convergence of log mass and phase differences gives `E ∼ F`** [HLJR, Def. 2.17(5)]. -/
theorem _root_.K3Atoms.QuasiConvergence.Profile.sim_of_tendsto {E F : C} {m p : ℝ}
    (hm : Tendsto (fun t ↦ P.logMass t E - P.logMass t F) atTop (𝓝 m))
    (hp : Tendsto (fun t ↦ P.phase t E - P.phase t F) atTop (𝓝 p)) : P.Sim E F := by
  have hm' : Tendsto (fun t ↦ P.logMass t F - P.logMass t E) atTop (𝓝 (-m)) := by
    simpa using hm.neg
  have hp' : Tendsto (fun t ↦ P.phase t F - P.phase t E) atTop (𝓝 (-p)) := by
    simpa using hp.neg
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨-, h⟩)
    · exact not_tendsto_atTop_of_tendsto_nhds hp h
    · exact not_tendsto_atTop_of_tendsto_nhds hm h
  · rintro (h | ⟨-, h⟩)
    · exact not_tendsto_atTop_of_tendsto_nhds hp' h
    · exact not_tendsto_atTop_of_tendsto_nhds hm' h

/-- Under the same hypotheses `ℓ_t(E) - ℓ_t(F)` converges. -/
theorem _root_.K3Atoms.QuasiConvergence.Profile.tendsto_ell_sub {E F : C} {m p : ℝ}
    (hm : Tendsto (fun t ↦ P.logMass t E - P.logMass t F) atTop (𝓝 m))
    (hp : Tendsto (fun t ↦ P.phase t E - P.phase t F) atTop (𝓝 p)) :
    Tendsto (fun t ↦ P.ell t E - P.ell t F) atTop (𝓝 ⟨m, Real.pi * p⟩) := by
  have h1 : Tendsto (fun t ↦ ((P.logMass t E - P.logMass t F : ℝ) : ℂ) +
      ((Real.pi * (P.phase t E - P.phase t F) : ℝ) : ℂ) * Complex.I) atTop
      (𝓝 ((m : ℂ) + ((Real.pi * p : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto m).comp hm).add
      (((Complex.continuous_ofReal.tendsto _).comp (hp.const_mul Real.pi)).mul_const Complex.I)
  have h2 : (⟨m, Real.pi * p⟩ : ℂ) = (m : ℂ) + ((Real.pi * p : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h2]
  refine h1.congr' (Eventually.of_forall fun t ↦ ?_)
  apply Complex.ext <;> simp [Profile.ell, mul_sub]

variable {Λ : Type*} [AddCommGroup Λ]

/-- **A single mass scale.** Let `P` be the profile of a path, `Z t` its central charges on a
lattice `Λ`, and `E`, `F` objects of classes `e`, `f`. Suppose

* `Z t v / c t → ϖ v` for every class `v`, and `Z t` vanishes on `ker ϖ` for arbitrarily large `t`;
* `Z t e ≠ 0`, `Z t f ≠ 0` for large `t`, and `log m_t - log |Z t| → 0` on `E` and on `F`
  ([HLJR, Lemma 2.5], real part: `K3Atoms.QuasiConvergence.eventually_Z_ne_zero`,
  `tendsto_logMass_sub_log_norm_Z` for limit semistable objects);
* the phase difference `φ_t(E) - φ_t(F)` is continuous on `[T, ∞)`, and
  `exp (iπ (φ_t(E) - φ_t(F))) - (Z t e / Z t f) / |Z t e / Z t f| → 0`
  ([HLJR, Lemma 2.5], imaginary part).

Then `ϖ e ≠ 0`, `ϖ f ≠ 0`, and `E ∼ F`. -/
theorem sim_of_leading_form (Z : ℝ → Λ →+ ℂ) (c : ℝ → ℂ) (ϖ : Λ →+ ℂ)
    (hc : ∀ᶠ t in atTop, c t ≠ 0)
    (hlim : ∀ v, Tendsto (fun t ↦ Z t v / c t) atTop (𝓝 (ϖ v)))
    (hker : ∀ v, ϖ v = 0 → ∃ᶠ t in atTop, Z t v = 0)
    {E F : C} (e f : Λ)
    (he : ∀ᶠ t in atTop, Z t e ≠ 0) (hf : ∀ᶠ t in atTop, Z t f ≠ 0)
    (hmE : Tendsto (fun t ↦ P.logMass t E - Real.log ‖Z t e‖) atTop (𝓝 0))
    (hmF : Tendsto (fun t ↦ P.logMass t F - Real.log ‖Z t f‖) atTop (𝓝 0))
    {T : ℝ} (hcont : ContinuousOn (fun t ↦ P.phase t E - P.phase t F) (Set.Ici T))
    (hphase : Tendsto (fun t ↦ Complex.exp (Real.pi * (P.phase t E - P.phase t F) * Complex.I)
      - (Z t e / Z t f) / ‖Z t e / Z t f‖) atTop (𝓝 0)) :
    ϖ e ≠ 0 ∧ ϖ f ≠ 0 ∧ P.Sim E F := by
  have he' := leading_ne_zero Z ϖ hker e he
  have hf' := leading_ne_zero Z ϖ hker f hf
  refine ⟨he', hf', ?_⟩
  -- masses
  have h1 := tendsto_log_norm_sub Z c ϖ hc hlim hker e f he hf
  have hm : Tendsto (fun t ↦ P.logMass t E - P.logMass t F) atTop
      (𝓝 (Real.log ‖ϖ e / ϖ f‖)) := by
    have := (hmE.sub hmF).add h1
    simp only [sub_zero, zero_add] at this
    refine this.congr' (Eventually.of_forall fun t ↦ ?_)
    ring
  -- phases
  have hw : ϖ e / ϖ f ≠ 0 := div_ne_zero he' hf'
  have hr := tendsto_charge_ratio Z c ϖ hc hlim e f hf'
  have hunit : Tendsto (fun t ↦ (Z t e / Z t f) / (‖Z t e / Z t f‖ : ℂ)) atTop
      (𝓝 ((ϖ e / ϖ f) / (‖ϖ e / ϖ f‖ : ℂ))) := by
    refine hr.div ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto _).comp hr.norm
    · exact_mod_cast (norm_ne_zero_iff.mpr hw)
  have hexp := hphase.add hunit
  simp only [sub_add_cancel, zero_add] at hexp
  have hexp' : Tendsto (fun t ↦ Complex.exp (Real.pi * (fun t ↦ P.phase t E - P.phase t F) t *
      Complex.I)) atTop (𝓝 ((ϖ e / ϖ f) / (‖ϖ e / ϖ f‖ : ℂ))) := by
    refine hexp.congr' (Eventually.of_forall fun t ↦ ?_)
    simp
  obtain ⟨L, hL⟩ := tendsto_of_tendsto_exp hcont hexp'
  exact P.sim_of_tendsto hm hL

end Sim

/-! ### The lattice estimate behind the support property -/

section Lattice

/-- In an even negative definite lattice without vectors of square `-2`, every nonzero vector has
square `≤ -4`. For a smooth cubic fourfold this is `A₂^⊥ ⊂ K_num(𝒜_X)`, so no class of square
`≥ -2` lies in the kernel of the leading form. -/
theorem neg_four_of_even_neg (q : ℤ) (heven : Even q) (hneg : q < 0) (hroot : q ≠ -2) :
    q ≤ -4 := by
  obtain ⟨k, hk⟩ := heven
  omega

/-- **A class of square `≥ -2` is bounded by its leading charge.** Write the square of a class as
`x - y`, with `x ≥ 0` the square of its component in `A` and `-y ≤ 0` that of its component in
`P`. If `x ≤ K w²` and `w ≥ δ > 0`, where `w = |ϖ v|`, and `x - y ≥ -2`, then
`x + y ≤ (2K + 2/δ²) w²`. -/
theorem norm_bound_of_sq_ge (x y w K δ : ℝ) (hsq : -2 ≤ x - y)
    (hK : x ≤ K * w ^ 2) (hδ : 0 < δ) (hw : δ ≤ w) :
    x + y ≤ (2 * K + 2 / δ ^ 2) * w ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := by positivity
  have h1 : δ ^ 2 ≤ w ^ 2 := by nlinarith
  have h2 : 2 ≤ 2 / δ ^ 2 * w ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ2]; linarith
  nlinarith

end Lattice

end K3Atoms.SingleMassScale
