module

public import Mathlib
public import TauCeti.Analysis.Complex.CanonicalProduct.Convergence
public import K3Atoms.LevinIntegrals

/-!
# Growth indicators and genus-one products with zeros on a ray

The general definitions behind Lemma `lem:det-tworay` (v3: lem:det-tworay, l. 5470) of
arXiv:2608.12191, after Levin; the lemma itself and its proof table are in `K3Atoms.DetTwoRay`.
The definitions keep the namespace `K3Atoms.DetTwoRay` of the lemma they serve.

## Main definitions

* `indicator f ρ θ = limsup_{r → ∞} log |f(r e^{iθ})| / r^ρ` in `EReal`, with `log 0 = −∞`
  (so zeros on the ray do not raise the `limsup`).
* `IsC0Set E`: `E` is covered by discs `B(c_k, s_k)` with `(1/R) ∑_{|c_k| < R} s_k → 0`
  (Levin's `C₀`-sets, Ch. II §1).
* `IsCRG f ρ h` (completely regular growth, Levin Ch. III §1): `h` is the indicator of `f`, and
  `log |f(z)| / |z|^ρ − h(arg z) → 0` as `|z| → ∞` outside a `C₀`-set, uniformly in `arg z`.
* `RegularDensity ρ c t`: positive, nondecreasing moduli `t k → ∞` whose counting function
  `n(r) = #{k | t k ≤ r}` satisfies `n(r) / r^ρ → c`.
* `rayProduct t ψ z = ∏' k, E₁(z / (t k e^{iψ}))`, the genus-one canonical product with zeros
  `t k e^{iψ}`.
* `rayIndicator ρ c ψ θ = (πc / sin πρ) cos ρ(θ − ψ − π)` on `ψ ≤ θ ≤ ψ + 2π`, Levin's
  single-ray indicator.

## Main results

* `RegularDensity.summable_inv_sq`, `differentiable_rayProduct`: the ray product converges and is
  entire (Tau Ceti's genus-one canonical products).
* `rayIndicator_eq_mul_integral`: `h_ψ` is `cρ` times the Mellin integral of
  `K3Atoms.LevinIntegrals`.

## Implementation notes

`IsCRG` is Levin's definition (the exceptional set is part of it); the non-vanishing of `f` off
the exceptional set for large `|z|` is made explicit because `Real.log 0 = 0`. A Tau Ceti module.

## References

* B. Ja. Levin, *Distribution of zeros of entire functions*, Ch. I–III.
-/

@[expose] public section

namespace K3Atoms.DetTwoRay

open Complex Filter Topology Set
open scoped ENNReal NNReal

/-! ### Growth indicator, `C₀`-sets, completely regular growth -/

/-- **The growth indicator** `h_f(θ) = limsup_{r → ∞} log |f(r e^{iθ})| / r^ρ` (Levin, Ch. I §15),
in `EReal`, with `log 0 = −∞`.

v3: lem:det-tworay, l. 5470 -/
noncomputable def indicator (f : ℂ → ℂ) (ρ θ : ℝ) : EReal :=
  limsup (fun r : ℝ ↦
    if f (r * exp (θ * I)) = 0 then (⊥ : EReal)
    else ((Real.log ‖f (r * exp (θ * I))‖ / r ^ ρ : ℝ) : EReal)) atTop

/-- **`C₀`-sets** (Levin, Ch. II §1): sets covered by countably many discs `B(c_k, s_k)` of zero
linear density, `(1/R) ∑_{|c_k| < R} s_k → 0`.

v3: lem:det-tworay, l. 5470 -/
def IsC0Set (E : Set ℂ) : Prop :=
  ∃ (c : ℕ → ℂ) (s : ℕ → ℝ≥0), E ⊆ ⋃ k, Metric.ball (c k) (s k) ∧
    Tendsto (fun R : ℝ ↦ (∑' k, if ‖c k‖ < R then (s k : ℝ≥0∞) else 0) / ENNReal.ofReal R)
      atTop (𝓝 0)

/-- **Completely regular growth** (Levin, Ch. III §1) with respect to the order `ρ`: `h` is the
indicator of `f`, and `log |f(z)| / |z|^ρ → h(arg z)` as `|z| → ∞` outside a `C₀`-set, uniformly
in `arg z` (with `f(z) ≠ 0` there).

This asks slightly more than Levin's definition, which requires only the convergence outside a
`C₀`-set: here the identity "indicator = `h`" on every ray is part of the definition. It is the
stronger statement, so proving `IsCRG` proves Levin's notion.

v3: lem:det-tworay, l. 5470 -/
def IsCRG (f : ℂ → ℂ) (ρ : ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ θ, indicator f ρ θ = h θ) ∧
  ∃ E, IsC0Set E ∧ ∀ ε > 0, ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ E →
    f z ≠ 0 ∧ |Real.log ‖f z‖ / ‖z‖ ^ ρ - h (arg z)| < ε

/-- The indicator of a function of completely regular growth is determined by the function. -/
theorem IsCRG.unique {f : ℂ → ℂ} {ρ : ℝ} {h₁ h₂ : ℝ → ℝ} (h₁f : IsCRG f ρ h₁)
    (h₂f : IsCRG f ρ h₂) : h₁ = h₂ := by
  funext θ
  have := (h₁f.1 θ).symm.trans (h₂f.1 θ)
  exact_mod_cast this

/-- The empty set is a `C₀`-set. -/
theorem isC0Set_empty : IsC0Set ∅ :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, empty_subset _, by simp⟩

/-- **Consistency**: a nonzero constant has completely regular growth with indicator `0` (for any
`ρ > 0`), consistent with the product theorem `K3Atoms.LevinProduct.isCRG_mul` on constants.

v3: beyond (cf. lem:det-tworay, l. 5470) -/
theorem isCRG_const {w : ℂ} (hw : ‖w‖ = 1) {ρ : ℝ} : IsCRG (fun _ ↦ w) ρ 0 := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  refine ⟨fun θ ↦ ?_, ∅, isC0Set_empty, fun ε hε ↦ ⟨0, fun z _ _ ↦ ⟨hw0, ?_⟩⟩⟩
  · simp [indicator, hw0, hw]
  · simpa [hw] using hε

/-- **Consistency**: `1` has completely regular growth with indicator `0`.

v3: beyond (cf. lem:det-tworay, l. 5470) -/
theorem isCRG_one {ρ : ℝ} : IsCRG 1 ρ 0 := isCRG_const (w := 1) (by simp)

/-! ### Zeros on a ray -/

/-- The counting function `n(r) = #{k | t k ≤ r}`. -/
noncomputable def count (t : ℕ → ℝ) (r : ℝ) : ℕ := {k | t k ≤ r}.ncard

/-- **Regular density on a ray**: the moduli `t k` of the zeros are positive, nondecreasing, tend
to `∞`, and `n(r) = c r^ρ (1 + o(1))` (for `c > 0`; `n(r) = o(r^ρ)` for `c = 0`).

v3: lem:det-tworay, l. 5470 -/
structure RegularDensity (ρ c : ℝ) (t : ℕ → ℝ) : Prop where
  pos : ∀ k, 0 < t k
  mono : Monotone t
  tendsto : Tendsto t atTop atTop
  density : Tendsto (fun r : ℝ ↦ (count t r : ℝ) / r ^ ρ) atTop (𝓝 c)

/-- The genus-one canonical product `∏' k, E₁(z / (t k e^{iψ}))` with zeros on the ray
`arg a = ψ`.

v3: lem:det-tworay, l. 5470 -/
noncomputable def rayProduct (t : ℕ → ℝ) (ψ : ℝ) (z : ℂ) : ℂ :=
  ∏' k, weierstrassFactor 1 (z / (t k * exp (ψ * I)))

theorem count_finite {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (r : ℝ) :
    {k | t k ≤ r}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop r))
  refine (finite_lt_nat N).subset fun k hk ↦ ?_
  by_contra h
  exact absurd (hN k (not_lt.1 h)) (not_lt.2 hk)

theorem succ_le_count {t : ℕ → ℝ} (hm : Monotone t) (ht : Tendsto t atTop atTop) (k : ℕ) :
    k + 1 ≤ count t (t k) := by
  have hsub : (↑(Finset.range (k + 1)) : Set ℕ) ⊆ {j | t j ≤ t k} := fun j hj ↦
    hm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  simpa [count] using Set.ncard_le_ncard hsub (count_finite ht _)

/-- **Convergence exponent**: regular density of order `ρ < 2` makes `∑ t_k^{-2}` converge, so
the genus-one product converges.

v3: beyond (cf. lem:det-tworay, l. 5470) -/
theorem RegularDensity.summable_inv_sq {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t)
    (hρ0 : 0 < ρ) (hρ2 : ρ < 2) : Summable fun k ↦ (t k)⁻¹ ^ 2 := by
  have hev : ∀ᶠ k in atTop, (count t (t k) : ℝ) / t k ^ ρ < c + 1 :=
    h.tendsto.eventually (h.density.eventually (gt_mem_nhds (lt_add_one c)))
  have hsum : Summable fun k : ℕ ↦ (c + 1) ^ (2 / ρ) * (((k + 1 : ℕ) : ℝ) ^ (2 / ρ))⁻¹ :=
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 (by
      rw [lt_div_iff₀ hρ0]; linarith))).mul_left _
  refine hsum.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with k hk
  have htk := h.pos k
  have htρ : 0 < t k ^ ρ := Real.rpow_pos_of_pos htk ρ
  have hk1 : ((k + 1 : ℕ) : ℝ) < (c + 1) * t k ^ ρ := by
    have := (div_lt_iff₀ htρ).1 hk
    exact lt_of_le_of_lt (by exact_mod_cast succ_le_count h.mono h.tendsto k) this
  have hc : 0 < c + 1 := by
    by_contra hc; push Not at hc
    have : (c + 1) * t k ^ ρ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc htρ.le
    have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 : (t k)⁻¹ ^ 2 = (t k ^ ρ) ^ (-(2 / ρ)) := by
    rw [← Real.rpow_mul htk.le, show ρ * -(2 / ρ) = -(2 : ℕ) by field_simp; norm_num,
      Real.rpow_neg htk.le, Real.rpow_natCast, inv_pow]
  have h3 : (t k ^ ρ) ^ (-(2 / ρ)) ≤ (((k + 1 : ℕ) : ℝ) / (c + 1)) ^ (-(2 / ρ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) ((div_le_iff₀' hc).2 hk1.le)
      (by have := div_pos two_pos hρ0; linarith)
  rw [h2]
  refine h3.trans (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) hc.le, Real.rpow_neg (by positivity),
    Real.rpow_neg hc.le, div_inv_eq_mul, mul_comm]

theorem norm_inv_mul_exp {s ψ : ℝ} (hs : 0 < s) : ‖((s : ℂ) * exp (ψ * I))⁻¹‖ = s⁻¹ := by
  rw [norm_inv, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hs.le]

theorem rayProduct_eq (t : ℕ → ℝ) (ψ : ℝ) :
    rayProduct t ψ = fun z ↦ ∏' k, weierstrassFactor 1 ((t k * exp (ψ * I))⁻¹ * z) := by
  funext z; simp only [rayProduct, div_eq_inv_mul]

theorem summable_slopes {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t) (hρ0 : 0 < ρ)
    (hρ2 : ρ < 2) (ψ : ℝ) : Summable fun k ↦ ‖((t k : ℂ) * exp (ψ * I))⁻¹‖ ^ 2 := by
  simpa only [norm_inv_mul_exp (h.pos _)] using h.summable_inv_sq hρ0 hρ2

/-- The single-ray product is entire (Tau Ceti's genus-one canonical products).

v3: beyond (cf. lem:det-tworay, l. 5470) -/
theorem differentiable_rayProduct {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t)
    (hρ0 : 0 < ρ) (hρ2 : ρ < 2) (ψ : ℝ) : Differentiable ℂ (rayProduct t ψ) := by
  rw [rayProduct_eq]
  exact differentiable_tprod_weierstrassFactor_one _ (summable_slopes h hρ0 hρ2 ψ)

theorem multipliable_rayProduct {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t)
    (hρ0 : 0 < ρ) (hρ2 : ρ < 2) (ψ : ℝ) (z : ℂ) :
    Multipliable fun k ↦ weierstrassFactor 1 (z / (t k * exp (ψ * I))) := by
  have := summable_norm_weierstrassFactor_one_sub_one _ (summable_slopes h hρ0 hρ2 ψ) z
  simpa [div_eq_inv_mul] using multipliable_one_add_of_summable this

/-! ### The single-ray indicator -/

/-- **Levin's single-ray indicator** `h_ψ(θ) = (πc / sin πρ) cos ρ(θ − ψ − π)` for
`ψ ≤ θ < ψ + 2π`, extended `2π`-periodically.

v3: lem:det-tworay, l. 5470; l. 5493–5501 -/
noncomputable def rayIndicator (ρ c ψ θ : ℝ) : ℝ :=
  Real.pi * c / Real.sin (Real.pi * ρ) *
    Real.cos (ρ * (toIcoMod Real.two_pi_pos ψ θ - ψ - Real.pi))

/-- The formula holds on the closed arc `ψ ≤ θ ≤ ψ + 2π`. -/
theorem rayIndicator_of_mem_Icc {ρ c ψ θ : ℝ} (hθ : θ ∈ Icc ψ (ψ + 2 * Real.pi)) :
    rayIndicator ρ c ψ θ =
      Real.pi * c / Real.sin (Real.pi * ρ) * Real.cos (ρ * (θ - ψ - Real.pi)) := by
  rcases eq_or_lt_of_le hθ.2 with h | h
  · subst h
    have : toIcoMod Real.two_pi_pos ψ (ψ + 2 * Real.pi) = ψ := by
      rw [toIcoMod_add_right, toIcoMod_eq_self]
      exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    rw [rayIndicator, this, show ρ * (ψ - ψ - Real.pi) =
      -(ρ * (ψ + 2 * Real.pi - ψ - Real.pi)) by ring, Real.cos_neg]
  · rw [rayIndicator, (toIcoMod_eq_self _).2 ⟨hθ.1, h⟩]

/-- The formula on the preceding arc `ψ − 2π ≤ θ ≤ ψ`, in the form `θ + 2π − ψ − π`. -/
theorem rayIndicator_of_mem_Icc_sub {ρ c ψ θ : ℝ} (hθ : θ ∈ Icc (ψ - 2 * Real.pi) ψ) :
    rayIndicator ρ c ψ θ =
      Real.pi * c / Real.sin (Real.pi * ρ) *
        Real.cos (ρ * (θ + 2 * Real.pi - ψ - Real.pi)) := by
  have h2 : rayIndicator ρ c ψ θ = rayIndicator ρ c ψ (θ + 2 * Real.pi) := by
    simp only [rayIndicator, toIcoMod_add_right]
  rw [h2, rayIndicator_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]

/-- `h_ψ` depends only on `θ mod 2π`. -/
theorem rayIndicator_toIcoMod (ρ c ψ θ : ℝ) :
    rayIndicator ρ c ψ (toIcoMod Real.two_pi_pos 0 θ) = rayIndicator ρ c ψ θ := by
  simp only [rayIndicator, toIcoMod_toIcoMod]

/-- **Levin's formula as a Mellin integral** (exact density): for `ψ < θ < ψ + 2π`,
`h_ψ(θ) = cρ ∫₀^∞ log ‖E₁(x e^{i(θ−ψ)})‖ x^{−ρ−1} dx`, the limit of `log |P(r e^{iθ})| / r^ρ` for
zeros of exact density `c t^ρ` (`K3Atoms.LevinIntegrals`); for density `c t^ρ (1 + o(1))` see
`K3Atoms.LevinSingleRay.tendsto_log_norm_rayProduct`.

v3: beyond (cf. lem:det-tworay, l. 5470; l. 5493–5501) -/
theorem rayIndicator_eq_mul_integral {ρ : ℝ} (hρ1 : 1 < ρ) (hρ2 : ρ < 2) (c ψ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo ψ (ψ + 2 * Real.pi)) :
    rayIndicator ρ c ψ θ = c * ρ * ∫ x in Ioi (0 : ℝ),
      Real.log ‖weierstrassFactor 1 (x * exp ((θ - ψ : ℝ) * I))‖ * x ^ (-ρ - 1) := by
  rw [LevinIntegrals.integral_log_norm_weierstrassFactor_one_mul_rpow hρ1 hρ2
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
    rayIndicator_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩]
  have : ρ ≠ 0 := by linarith
  field_simp

end K3Atoms.DetTwoRay
