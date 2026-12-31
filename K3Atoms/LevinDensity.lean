module

public import Mathlib
public import K3Atoms.DetTwoRay

/-!
# Regular density from Bohr–Sommerfeld quantization

The hypothesis of Lemma `lem:det-tworay` (v3: lem:det-tworay, l. 5470) of arXiv:2608.12191 on
each family of zeros is a counting function `n(r) = c r^ρ (1 + o(1))`, the structure
`K3Atoms.DetTwoRay.RegularDensity`. Route α of Appendix `app:det` obtains it from the
Bohr–Sommerfeld quantization of the resonance family, `β |a_n|^{5/4} = 2πħ (n + 1/2)`
(v3: app:det, l. 6709; l. 6740–6744). This file proves that step: quantized moduli have regular
density, and so the lemma applies to them.

## Main results

* `tendsto_of_density`: for `c ≠ 0` the field `tendsto` of `RegularDensity` follows from
  `density`; `RegularDensity.of_density` builds the structure without it;
* `RegularDensity.of_tendsto_div`: positive, nondecreasing moduli `t k → ∞` with
  `k / t_k^ρ → c` have regular density `c`;
* `RegularDensity.of_bohrSommerfeld`: moduli with `c t_k^ρ − k → μ` (Bohr–Sommerfeld with
  Maslov constant `μ`, up to `o(1)`) have regular density `c`;
* `regularDensity_quantized`: the exactly quantized moduli `t_k = ((k + μ) / c)^{1/ρ}`;
* `det_tworay_of_bohrSommerfeld`: Lemma `lem:det-tworay` for two Bohr–Sommerfeld families.
-/

@[expose] public section

namespace K3Atoms.DetTwoRay

open Filter Topology Set

/-- If `t k ≤ r` then at least `k + 1` moduli are at most `r`. -/
theorem succ_le_count_of_le {t : ℕ → ℝ} (hm : Monotone t) (ht : Tendsto t atTop atTop)
    {k : ℕ} {r : ℝ} (hk : t k ≤ r) : k + 1 ≤ count t r := by
  have hsub : (↑(Finset.range (k + 1)) : Set ℕ) ⊆ {j | t j ≤ r} := fun j hj ↦
    (hm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans hk
  simpa [count] using Set.ncard_le_ncard hsub (count_finite ht _)

/-- If `r < t k` then at most `k` moduli are at most `r`. -/
theorem count_le_of_lt {t : ℕ → ℝ} (hm : Monotone t) {k : ℕ} {r : ℝ} (hk : r < t k) :
    count t r ≤ k := by
  have hsub : {j | t j ≤ r} ⊆ (↑(Finset.range k) : Set ℕ) := fun j hj ↦ by
    by_contra h
    simp only [Finset.coe_range, mem_Iio, not_lt] at h
    exact absurd ((hk.trans_le (hm h)).trans_le hj) (lt_irrefl _)
  simpa [count] using Set.ncard_le_ncard hsub (Finset.finite_toSet _)

/-- **The field `tendsto` is redundant for `c ≠ 0`**: if `t k ↛ ∞`, infinitely many moduli lie
below some bound, the counting function is eventually `0` (`ncard` of an infinite set), and the
density is `0`.

v3: beyond (cf. lem:det-tworay, l. 5470) -/
theorem tendsto_of_density {ρ c : ℝ} {t : ℕ → ℝ} (hc : c ≠ 0)
    (hd : Tendsto (fun r : ℝ ↦ (count t r : ℝ) / r ^ ρ) atTop (𝓝 c)) :
    Tendsto t atTop atTop := by
  by_contra h
  obtain ⟨b, hb⟩ := not_forall.1 (mt tendsto_atTop.2 h)
  have hinf : {k | t k < b}.Infinite := by
    refine Nat.frequently_atTop_iff_infinite.1 ?_
    simpa [not_le] using not_eventually.1 hb
  have h0 : Tendsto (fun r : ℝ ↦ (count t r : ℝ) / r ^ ρ) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop b] with r hr
    have : {k | t k ≤ r}.Infinite := hinf.mono fun k hk ↦ (le_of_lt hk).trans hr
    simp [count, this.ncard]
  exact hc (tendsto_nhds_unique hd h0)

/-- `RegularDensity` without the field `tendsto`, for `c ≠ 0` (`tendsto_of_density`).

v3: beyond (cf. lem:det-tworay, l. 5470) -/
theorem RegularDensity.of_density {ρ c : ℝ} {t : ℕ → ℝ} (pos : ∀ k, 0 < t k) (mono : Monotone t)
    (hc : c ≠ 0) (density : Tendsto (fun r : ℝ ↦ (count t r : ℝ) / r ^ ρ) atTop (𝓝 c)) :
    RegularDensity ρ c t :=
  ⟨pos, mono, tendsto_of_density hc density, density⟩

/-- **Regular density from the moduli**: positive, nondecreasing moduli `t k → ∞` with
`k / t_k^ρ → c` have counting function `n(r) = c r^ρ (1 + o(1))`. With `N = n(r)`,
`t_{N−1} ≤ r < t_N`, so `N / t_N^ρ ≤ N / r^ρ ≤ N / t_{N−1}^ρ`, and both bounds tend to `c`.

v3: beyond (cf. lem:det-tworay, l. 5470; app:det, l. 6709) -/
theorem RegularDensity.of_tendsto_div {ρ c : ℝ} {t : ℕ → ℝ} (hρ : 0 < ρ) (pos : ∀ k, 0 < t k)
    (mono : Monotone t) (ht : Tendsto t atTop atTop)
    (hk : Tendsto (fun k : ℕ ↦ (k : ℝ) / t k ^ ρ) atTop (𝓝 c)) : RegularDensity ρ c t := by
  refine ⟨pos, mono, ht, ?_⟩
  -- `M(r) = n(r) − 1 → ∞`
  have hM : Tendsto (fun r ↦ count t r - 1) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun k ↦ ⟨t k, fun r hr ↦ ?_⟩
    have := succ_le_count_of_le mono ht hr
    omega
  have htρ : Tendsto (fun k ↦ t k ^ ρ) atTop atTop := (tendsto_rpow_atTop hρ).comp ht
  -- the upper bound `(k + 1) / t_k^ρ → c`
  have hb : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / t k ^ ρ) atTop (𝓝 c) := by
    have := hk.add htρ.inv_tendsto_atTop
    rw [add_zero] at this
    refine this.congr fun k ↦ ?_
    push_cast
    rw [add_div, one_div, Pi.inv_apply]
  have hlo := (hk.comp (tendsto_add_atTop_nat 1)).comp hM
  have hup := hb.comp hM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop (t 0)] with r hr
    have h1 : 1 ≤ count t r := by simpa using succ_le_count_of_le mono ht hr
    have hN : count t r - 1 + 1 = count t r := Nat.sub_add_cancel h1
    have hr0 : 0 < r := (pos 0).trans_le hr
    set M := count t r - 1
    have hlt : r < t (M + 1) := by
      by_contra h
      have := succ_le_count_of_le mono ht (not_lt.1 h)
      omega
    have hle : t M ≤ r := by
      by_contra h
      have := count_le_of_lt mono (not_le.1 h)
      omega
  · simp only [Function.comp_apply]
    rw [← hN]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow hr0.le hlt.le hρ.le)
  · simp only [Function.comp_apply]
    rw [← hN]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (pos M) ρ)
      (Real.rpow_le_rpow (pos M).le hle hρ.le)

/-- **Regular density from Bohr–Sommerfeld quantization**: positive, nondecreasing moduli with
`c t_k^ρ − k → μ` (the quantization condition `c t_k^ρ = k + μ` up to `o(1)`, `μ` the Maslov
constant) have counting function `n(r) = c r^ρ (1 + o(1))`. For the resonance family of
Appendix `app:det`, `ρ = 5/4`, `c = β / 2πħ` and `μ = 1/2`.

v3: app:det, l. 6709; l. 6740–6744 -/
theorem RegularDensity.of_bohrSommerfeld {ρ c μ : ℝ} {t : ℕ → ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (pos : ∀ k, 0 < t k) (mono : Monotone t)
    (hBS : Tendsto (fun k : ℕ ↦ c * t k ^ ρ - k) atTop (𝓝 μ)) : RegularDensity ρ c t := by
  have hN : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- `c t_k^ρ → ∞`, so `t_k → ∞`
  have hcT : Tendsto (fun k ↦ c * t k ^ ρ) atTop atTop :=
    (hN.atTop_add hBS).congr fun k ↦ by ring
  have hT : Tendsto (fun k ↦ t k ^ ρ) atTop atTop :=
    (hcT.atTop_div_const hc).congr fun k ↦ by field_simp
  have ht : Tendsto t atTop atTop := by
    refine ((tendsto_rpow_atTop (inv_pos.2 hρ)).comp hT).congr fun k ↦ ?_
    exact Real.rpow_rpow_inv (pos k).le hρ.ne'
  refine of_tendsto_div hρ pos mono ht ?_
  -- `k / t_k^ρ = c (1 + e_k / k)⁻¹` with `e_k = c t_k^ρ − k`, and `e_k / k → 0`
  have he := hBS.div_atTop hN
  have hlim : Tendsto (fun k : ℕ ↦ c * (1 + (c * t k ^ ρ - k) / k)⁻¹) atTop (𝓝 c) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add he).inv₀ (by norm_num)
    simpa using this.const_mul c
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hT0 : t k ^ ρ ≠ 0 := (Real.rpow_pos_of_pos (pos k) ρ).ne'
  have hc0 : c ≠ 0 := hc.ne'
  rw [show 1 + (c * t k ^ ρ - k) / k = c * t k ^ ρ / k by field_simp; ring]
  field_simp

/-- The exactly quantized moduli `t_k = ((k + μ) / c)^{1/ρ}`, i.e. `c t_k^ρ = k + μ`. -/
noncomputable def quantized (ρ c μ : ℝ) (k : ℕ) : ℝ := ((k + μ) / c) ^ ρ⁻¹

/-- **The exactly quantized moduli have regular density `c`** (for `ρ, c, μ > 0`); so
`RegularDensity` is satisfiable for every `c > 0`, and Lemma `lem:det-tworay` applies to the
quantized families.

v3: app:det, l. 6709; l. 6740–6744 -/
theorem regularDensity_quantized {ρ c μ : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hμ : 0 < μ) :
    RegularDensity ρ c (quantized ρ c μ) := by
  have hpos : ∀ k : ℕ, 0 < ((k : ℝ) + μ) / c := fun k ↦ by positivity
  refine RegularDensity.of_bohrSommerfeld (μ := μ) hρ hc (fun k ↦ ?_) (fun j k hjk ↦ ?_) ?_
  · exact Real.rpow_pos_of_pos (hpos k) _
  · refine Real.rpow_le_rpow (hpos j).le ?_ (inv_pos.2 hρ).le
    gcongr
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [quantized, Real.rpow_inv_rpow (hpos k).le hρ.ne']
    field_simp
    ring

/-- **Lemma `lem:det-tworay` for Bohr–Sommerfeld families**: if the moduli on the rays
`arg a = π` and `arg a = 3π/5` are positive, nondecreasing and satisfy
`c t_k^{5/4} − k → μᵢ`, the two-ray product has completely regular growth with the three-arc
indicator, `β = 2πc`; in particular `h(0) = −β/√2` and `h(π) = β`.

v3: lem:det-tworay, l. 5470; app:det, l. 6709; l. 6740–6744 -/
theorem det_tworay_of_bohrSommerfeld {c μ₁ μ₂ : ℝ} {t₁ t₂ : ℕ → ℝ} (hc : 0 < c)
    (pos₁ : ∀ k, 0 < t₁ k) (mono₁ : Monotone t₁)
    (hBS₁ : Tendsto (fun k : ℕ ↦ c * t₁ k ^ (5 / 4 : ℝ) - k) atTop (𝓝 μ₁))
    (pos₂ : ∀ k, 0 < t₂ k) (mono₂ : Monotone t₂)
    (hBS₂ : Tendsto (fun k : ℕ ↦ c * t₂ k ^ (5 / 4 : ℝ) - k) atTop (𝓝 μ₂)) :
    IsCRG (twoRayProduct t₁ t₂) (5 / 4) (threeArc (2 * Real.pi * c)) ∧
      indicator (twoRayProduct t₁ t₂) (5 / 4) 0 = ((-(2 * Real.pi * c / √2) : ℝ) : EReal) ∧
      indicator (twoRayProduct t₁ t₂) (5 / 4) Real.pi = ((2 * Real.pi * c : ℝ) : EReal) := by
  have h₁ := RegularDensity.of_bohrSommerfeld (by norm_num) hc pos₁ mono₁ hBS₁
  have h₂ := RegularDensity.of_bohrSommerfeld (by norm_num) hc pos₂ mono₂ hBS₂
  exact ⟨det_tworay h₁ h₂, det_tworay_values h₁ h₂⟩

end K3Atoms.DetTwoRay
