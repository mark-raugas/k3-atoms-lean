module

public import Mathlib
public import K3Atoms.DetTwoTerm
public import K3Atoms.DetLGVolterra

/-!
# The sector input `LGExt` from Theorem `thm:det-lg`(ii) and the reflection

Supports, in arXiv:2608.12191 (v3), step (a) of the proof of Theorem
`thm:det-twoterm`: from the order-`N` asymptotics of Theorem `thm:det-lg`(ii) on
`|arg a| < 2π/5` (eq. `eq:lg-allorders`) and Lemma `lem:det-reflection`,

* the coefficients satisfy eq. `eq:lg-Kreal`, `conj K_{2k} · e^{2πiν_k/5} = K_{2k}` for `k < N`
  (`LGOrder.ktil_eq`), equivalently `K_{2k} = P_k e^{iπν_k/5}` with `P_k` real
  (`LGOrder.exists_real`), by comparing the two expansions on the overlap
  `−2π/5 < arg b < 0` (only real parts are compared, so no branch of the logarithm and no
  integer constant enter);
* the expansion holds on the closed sector `S̄_N = {−4π/5 ≤ arg b ≤ 2π/5, |b| ≥ A}` with the
  same constants (`LGOrder.toLGExt`): on the open sector by the reflection, on the two boundary
  rays by continuity of `D` (the remainder of a limit point is chosen in the compact set
  `exp(closedBall 0 (C|b|^μ))`, so no continuous branch is needed).

Consequently Theorem `thm:det-twoterm`(i), (ii) and the quantisation condition of
Cor. `cor:det-bs`(a) rest on the paper's inputs: `twoterm_of_order`, `threeterm_of_order`,
`eq_zero_iff_of_order` (with `TSystem D` proved from Sibuya's Cauchy data in
`K3Atoms.DetTSystem`).

## The inputs

* `LGOrder D K N A C`: eq. `eq:lg-allorders` at order `N` on the open sector
  `|arg a| < 2π/5`, `|a| ≥ A`, with remainder `≤ C|a|^{ν_N}` (`ν_N = 5/4 − 5N/2`), stated
  through `exp` (branch-free). Formalized for `N = 1` from the Liouville normal form
  (`LGOrder.ofLiouville`, through `LiouvilleNormalForm.det_log` and `volterraLG`); for `N ≥ 2`
  it is a hypothesis: Theorem `thm:det-lg`(ii) at all orders (Dunster's order-`n` LG theorem in
  the paper) is not formalized.
* `Reflection D` and continuity of `D` (`D` is entire).
-/

@[expose] public section

open Complex ComplexConjugate K3Atoms.SpecialValues Finset Filter Topology
open scoped Real

namespace K3Atoms.DetTSystem

/-! ### Rotation by an arbitrary angle -/

theorem log_exp_mul (φ : ℝ) {b : ℂ} (hb : b ≠ 0) (h1 : -π < arg b + φ) (h2 : arg b + φ ≤ π) :
    log (exp (φ * I) * b) = log b + φ * I := by
  have hpos : (0 : ℝ) < ‖b‖ := norm_pos_iff.mpr hb
  have hrep : exp (φ * I) * b = (‖b‖ : ℂ) * exp (((arg b + φ : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I b]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hrep, log_ofReal_mul_exp hpos h1 h2]
  apply Complex.ext <;> simp [log_re, log_im]

theorem arg_exp_mul (φ : ℝ) {b : ℂ} (hb : b ≠ 0) (h1 : -π < arg b + φ) (h2 : arg b + φ ≤ π) :
    arg (exp (φ * I) * b) = arg b + φ := by
  rw [← log_im, log_exp_mul φ hb h1 h2]
  simp [log_im]

theorem cpow_exp_mul (φ : ℝ) {b : ℂ} (hb : b ≠ 0) (h1 : -π < arg b + φ) (h2 : arg b + φ ≤ π)
    (ν : ℂ) : (exp (φ * I) * b) ^ ν = exp (φ * I * ν) * b ^ ν := by
  rw [cpow_def_of_ne_zero (mul_ne_zero (exp_ne_zero _) hb), cpow_def_of_ne_zero hb,
    log_exp_mul φ hb h1 h2, ← Complex.exp_add]
  congr 1; ring

theorem omega_eq_exp : ω = exp (((2 * π / 5 : ℝ) : ℂ) * I) := by
  rw [ω]; congr 1; push_cast; ring

/-! ### The reflected coefficients -/

/-- `K̃_{2k} = conj K_{2k} · e^{2πiν_k/5}`: the coefficients of the expansion of `D` on the
mirror sector obtained from the reflection. Eq. `eq:lg-Kreal` is `K̃ = K`.

v3: beyond (cf. eq:lg-Kreal, l. 7666) -/
noncomputable def Ktil (K : ℕ → ℂ) (k : ℕ) : ℂ :=
  conj (K k) * exp (((2 * π / 5 : ℝ) : ℂ) * I * (nu k : ℂ))

/-- `conj Z_N(γ₋)(ω⁻¹ b̄) = Z_N(K̃)(b)` for `−π < arg b + 2π/5 < π`. -/
theorem conj_Zm_refl (K : ℕ → ℂ) (N : ℕ) {b : ℂ} (hb : b ≠ 0) (h1 : -π < arg b + 2 * π / 5)
    (h2 : arg b + 2 * π / 5 < π) :
    conj (Zm K N (ω⁻¹ * conj b)) = Zm (Ktil K) N b := by
  have hcω : conj ω = ω⁻¹ := by
    have := congrArg (starRingEnd ℂ) conj_omega_inv'
    rw [conj_conj] at this; exact this.symm
  have hωb : ω * b ≠ 0 := mul_ne_zero (by rw [omega_eq]; exact pow_ne_zero _ e10_ne_zero) hb
  have harg : arg (ω * b) = arg b + 2 * π / 5 := by
    rw [omega_eq_exp, arg_exp_mul _ hb (by linarith) h2.le]
  rw [Zm, map_sum, Zm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcp := cpow_conj (ω * b) (nu k : ℂ) (by rw [harg]; exact h2.ne)
  rw [conj_ofReal, map_mul, hcω] at hcp
  rw [map_mul, ← hcp, Ktil, omega_eq_exp, cpow_exp_mul _ hb (by linarith) h2.le]
  ring

/-! ### Uniqueness of real power expansions -/

theorem nu_sub_nu (j k : ℕ) : nu j - nu k = -(5 / 2 * ((j : ℝ) - k)) := by
  simp only [nu]; ring

theorem nu_lt_nu {j k : ℕ} (h : j < k) : nu k < nu j := by
  have : (j : ℝ) < k := by exact_mod_cast h
  simp only [nu]; linarith

/-- **Uniqueness of power expansions**: if `|∑_{k<N} c_k s^{ν_k}| ≤ C s^μ` for all large `s`,
with `μ < ν_k` for `k < N`, then every `c_k` vanishes.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem coeff_eq_zero_of_bound {N : ℕ} (c : ℕ → ℝ) {μ C A : ℝ} (hμ : ∀ k < N, μ < nu k)
    (h : ∀ s : ℝ, A ≤ s → 0 < s → |∑ k ∈ range N, c k * s ^ nu k| ≤ C * s ^ μ) :
    ∀ k < N, c k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  set g : ℝ → ℝ := fun s ↦ ∑ j ∈ range N, c j * s ^ (nu j - nu k) with hg
  have hlim : Tendsto g atTop (𝓝 (c k)) := by
    have hterm : ∀ j ∈ range N, Tendsto (fun s : ℝ ↦ c j * s ^ (nu j - nu k)) atTop
        (𝓝 (if j = k then c k else 0)) := by
      intro j hj
      rcases lt_trichotomy j k with hjk | rfl | hjk
      · rw [ih j hjk (lt_trans hjk hk)]; simp [hjk.ne]
      · simp
      · simp only [hjk.ne', ↓reduceIte]
        have hp : 0 < 5 / 2 * ((j : ℝ) - k) := by
          have : (k : ℝ) < j := by exact_mod_cast hjk
          linarith
        have := (tendsto_rpow_neg_atTop hp).const_mul (c j)
        rw [mul_zero] at this
        simpa only [nu_sub_nu] using this
    have := tendsto_finsetSum (range N) hterm
    simpa only [Finset.sum_ite_eq', mem_range.mpr hk, ↓reduceIte] using this
  have hzero : Tendsto g atTop (𝓝 0) := by
    have hp : 0 < nu k - μ := by linarith [hμ k hk]
    have hb : Tendsto (fun s : ℝ ↦ C * s ^ (-(nu k - μ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hp).const_mul C
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (max A 1)] with s hs
    have hs0 : 0 < s := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hs)
    have hsk : 0 < s ^ nu k := Real.rpow_pos_of_pos hs0 _
    have hgs : g s = (∑ j ∈ range N, c j * s ^ nu j) / s ^ nu k := by
      rw [hg, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.rpow_sub hs0]; ring
    rw [Real.norm_eq_abs, hgs, abs_div, abs_of_pos hsk, div_le_iff₀ hsk]
    calc |∑ j ∈ range N, c j * s ^ nu j| ≤ C * s ^ μ := h s (le_trans (le_max_left _ _) hs) hs0
      _ = C * s ^ (-(nu k - μ)) * s ^ nu k := by
        rw [mul_assoc, ← Real.rpow_add hs0]; congr 2; ring
  exact tendsto_nhds_unique hlim hzero

/-- If `Re(c e^{ix₁}) = Re(c e^{ix₂}) = 0` and `sin(x₂ − x₁) ≠ 0`, then `c = 0`. -/
theorem eq_zero_of_re_mul_exp {c : ℂ} {x₁ x₂ : ℝ} (h₁ : (c * exp (x₁ * I)).re = 0)
    (h₂ : (c * exp (x₂ * I)).re = 0) (hs : Real.sin (x₂ - x₁) ≠ 0) : c = 0 := by
  set z := c * exp (x₁ * I) with hz
  have h2' : (z * exp (((x₂ - x₁ : ℝ) : ℂ) * I)).re = 0 := by
    rw [hz, mul_assoc, ← Complex.exp_add]
    convert h₂ using 4; push_cast; ring
  rw [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, h₁, zero_mul, zero_sub, neg_eq_zero,
    mul_eq_zero] at h2'
  have him : z.im = 0 := h2'.resolve_right hs
  have hz0 : z = 0 := Complex.ext h₁ him
  rw [hz, mul_eq_zero] at hz0
  exact hz0.resolve_right (exp_ne_zero _)

/-! ### The order-`N` input -/

/-- **Theorem `thm:det-lg`(ii) at order `N`** (eq. `eq:lg-allorders`) on the open sector
`|arg a| < 2π/5`, `|a| ≥ A`: `D(a) = exp(κ₀ + Z_N(γ₋)(a) + r(a))` with `|r(a)| ≤ C|a|^{ν_N}`,
`ν_N = 5/4 − 5N/2`. Proved for `N = 1` (`LGOrder.ofLiouville`); a hypothesis for `N ≥ 2`.

v3: beyond (cf. thm:det-lg, l. 6978) -/
structure LGOrder (D : ℂ → ℂ) (K : ℕ → ℂ) (N : ℕ) (A C : ℝ) where
  /-- The remainder `r_N`. -/
  r : ℂ → ℂ
  /-- `D = exp(κ₀ + Z_N(γ₋) + r_N)` on the open sector. -/
  eq : ∀ a : ℂ, a ≠ 0 → |arg a| < 2 * π / 5 → A ≤ ‖a‖ → D a = exp (kappa0 + Zm K N a + r a)
  /-- `|r_N(a)| ≤ C|a|^{ν_N}`. -/
  bound : ∀ a : ℂ, a ≠ 0 → |arg a| < 2 * π / 5 → A ≤ ‖a‖ → ‖r a‖ ≤ C * ‖a‖ ^ nu N

namespace LGOrder

variable {D : ℂ → ℂ} {K : ℕ → ℂ} {N : ℕ} {A C : ℝ} (L : LGOrder D K N A C)

theorem neg_omega_cube_mul_exp_conj : -ω ^ 3 * exp (conj kappa0) = exp kappa0 := by
  rw [Complex.exp_conj, exp_kappa0, neg_omega_cube, map_mul, conj_e10, map_ofNat]
  linear_combination 2 * e10 * e10_pow_twenty

/-- **The mirror expansion**: for `−4π/5 < arg b < 0`, `|b| ≥ A`, the reflection gives
`D(b) = exp(κ₀ + Z_N(K̃)(b) + conj r(ω⁻¹ b̄))`.

v3: beyond (cf. thm:det-twoterm, l. 7622; lem:det-reflection, l. 5432) -/
theorem mirror_eq (hR : Reflection D) {b : ℂ} (hb : b ≠ 0) (h1 : -(4 * π / 5) < arg b)
    (h2 : arg b < 0) (hA : A ≤ ‖b‖) :
    D b = exp (kappa0 + Zm (Ktil K) N b + conj (L.r (ω⁻¹ * conj b))) := by
  have hπ := Real.pi_pos
  set a' := ω⁻¹ * conj b with ha'
  have ha'0 : a' ≠ 0 := ZetaReflection.lamRefl_ne_zero hb
  have harg : arg a' = -arg b - 2 * π / 5 :=
    ZetaReflection.arg_lamRefl hb (by linarith)
  have hnorm : ‖a'‖ = ‖b‖ := ZetaReflection.norm_lamRefl b
  have habs : |arg a'| < 2 * π / 5 := by rw [harg, abs_lt]; constructor <;> linarith
  have hback : ω⁻¹ * conj a' = b := by
    rw [ha', map_mul, conj_omega_inv', conj_conj, ← mul_assoc,
      inv_mul_cancel₀ (by rw [omega_eq]; exact pow_ne_zero _ e10_ne_zero), one_mul]
  have hD := hR a'
  rw [hback] at hD
  rw [hD, L.eq a' ha'0 habs (hnorm ▸ hA), ← Complex.exp_conj, map_add, map_add,
    conj_Zm_refl K N hb (by linarith) (by linarith), add_assoc, Complex.exp_add, ← mul_assoc,
    neg_omega_cube_mul_exp_conj, ← Complex.exp_add]
  congr 1; ring

/-- The reflected point `ω⁻¹ b̄` of `b` with `−4π/5 < arg b < 0` lies in the open sector. -/
theorem refl_mem {b : ℂ} (hb : b ≠ 0) (h1 : -(4 * π / 5) < arg b) (h2 : arg b < 0) :
    ω⁻¹ * conj b ≠ 0 ∧ |arg (ω⁻¹ * conj b)| < 2 * π / 5 ∧ ‖ω⁻¹ * conj b‖ = ‖b‖ := by
  have hπ := Real.pi_pos
  have harg : arg (ω⁻¹ * conj b) = -arg b - 2 * π / 5 :=
    ZetaReflection.arg_lamRefl hb (by linarith)
  refine ⟨ZetaReflection.lamRefl_ne_zero hb, ?_, ZetaReflection.norm_lamRefl b⟩
  rw [harg, abs_lt]; constructor <;> linarith

/-- Principal powers on a ray: `(s e^{iθ})^ν = s^ν e^{iθν}` for `s > 0`, `−π < θ ≤ π`, `ν` real. -/
theorem cpow_ray {s : ℝ} (hs : 0 < s) {θ : ℝ} (h1 : -π < θ) (h2 : θ ≤ π) (ν : ℝ) :
    ((s : ℂ) * exp (θ * I)) ^ (ν : ℂ) = ((s ^ ν : ℝ) : ℂ) * exp (((θ * ν : ℝ) : ℂ) * I) := by
  have hne : (s : ℂ) * exp (θ * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hs.ne') (exp_ne_zero _)
  rw [cpow_def_of_ne_zero hne, log_ofReal_mul_exp hs h1 h2, Real.rpow_def_of_pos hs, ofReal_exp,
    ← Complex.exp_add]
  congr 1; push_cast; ring

theorem sin_delta_ne_zero (k : ℕ) :
    Real.sin (π / (10 * (2 * k + 1)) * nu k) ≠ 0 := by
  have hπ := Real.pi_pos
  have hk : (0 : ℝ) < 2 * k + 1 := by positivity
  have hx : π / (10 * (2 * k + 1)) * nu k = π * (1 - 2 * k) / (8 * (2 * k + 1)) := by
    simp only [nu]; field_simp; ring
  rw [hx]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [show π * (1 - 2 * ((0 : ℕ) : ℝ)) / (8 * (2 * ((0 : ℕ) : ℝ) + 1)) = π / 8 by
      push_cast; ring]
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
  · have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hneg : π * (1 - 2 * k) / (8 * (2 * k + 1)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hπ (by linarith)) (by positivity)
    have hgt : -π < π * (1 - 2 * k) / (8 * (2 * k + 1)) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hgt).ne

include L in
/-- **Eq. `eq:lg-Kreal` from the reflection** (step (a) of the proof of Theorem
`thm:det-twoterm`): the order-`N` expansion on `|arg a| < 2π/5` and the reflection force
`conj K_{2k} · e^{2πiν_k/5} = K_{2k}` for every `k < N`.

v3: beyond (cf. eq:lg-Kreal, l. 7666; thm:det-twoterm, l. 7622) -/
theorem ktil_eq (hR : Reflection D) : ∀ k < N, Ktil K k = K k := by
  have hπ := Real.pi_pos
  -- the real parts of the coefficients vanish on every ray of the overlap
  have hray : ∀ θ : ℝ, -(2 * π / 5) < θ → θ < 0 → ∀ k < N,
      ((K k - Ktil K k) * exp (((θ * nu k : ℝ) : ℂ) * I)).re = 0 := by
    intro θ hθ1 hθ2
    refine coeff_eq_zero_of_bound (C := 2 * C) (A := A)
      (fun k ↦ ((K k - Ktil K k) * exp (((θ * nu k : ℝ) : ℂ) * I)).re)
      (fun k hk ↦ nu_lt_nu hk) fun s hsA hs ↦ ?_
    set b : ℂ := (s : ℂ) * exp (θ * I) with hbdef
    have hb : b ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hs.ne') (exp_ne_zero _)
    have hbarg : arg b = θ := by
      rw [← log_im, hbdef, log_ofReal_mul_exp hs (by linarith) (by linarith)]; simp
    have hbn : ‖b‖ = s := by
      rw [hbdef, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hs.le]
    have habs : |arg b| < 2 * π / 5 := by rw [hbarg, abs_lt]; constructor <;> linarith
    have e1 := L.eq b hb habs (hbn ▸ hsA)
    have e2 := L.mirror_eq hR hb (by rw [hbarg]; linarith) (by rw [hbarg]; exact hθ2)
      (hbn ▸ hsA)
    obtain ⟨ha0, haabs, han⟩ := refl_mem hb (by rw [hbarg]; linarith) (by rw [hbarg]; exact hθ2)
    have hb1 := L.bound b hb habs (hbn ▸ hsA)
    have hb2 := L.bound _ ha0 haabs (by rw [han, hbn]; exact hsA)
    rw [han, hbn] at hb2
    rw [hbn] at hb1
    -- compare moduli
    have hre : (kappa0 + Zm K N b + L.r b).re =
        (kappa0 + Zm (Ktil K) N b + conj (L.r (ω⁻¹ * conj b))).re := by
      have := congrArg (fun z : ℂ ↦ ‖z‖) (e1.symm.trans e2)
      simp only [Complex.norm_exp] at this
      exact Real.exp_injective this
    have hsum : (Zm K N b - Zm (Ktil K) N b).re =
        ∑ k ∈ range N, ((K k - Ktil K k) * exp (((θ * nu k : ℝ) : ℂ) * I)).re * s ^ nu k := by
      rw [Zm, Zm, ← Finset.sum_sub_distrib, re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← sub_mul, hbdef, cpow_ray hs (by linarith) (by linarith), mul_left_comm, re_ofReal_mul]
      ring
    rw [← hsum]
    have hdiff : (Zm K N b - Zm (Ktil K) N b).re =
        (conj (L.r (ω⁻¹ * conj b))).re - (L.r b).re := by
      simp only [add_re] at hre; rw [sub_re]; linarith
    rw [hdiff]
    calc |(conj (L.r (ω⁻¹ * conj b))).re - (L.r b).re|
        ≤ |(conj (L.r (ω⁻¹ * conj b))).re| + |(L.r b).re| := abs_sub _ _
      _ ≤ ‖L.r (ω⁻¹ * conj b)‖ + ‖L.r b‖ := by
        gcongr
        · rw [conj_re]; exact abs_re_le_norm _
        · exact abs_re_le_norm _
      _ ≤ C * s ^ nu N + C * s ^ nu N := add_le_add hb2 hb1
      _ = 2 * C * s ^ nu N := by ring
  intro k hk
  have hδ : (0 : ℝ) < π / (10 * (2 * k + 1)) := by positivity
  have hδ' : π / (10 * (2 * k + 1)) ≤ π / 10 :=
    div_le_div_of_nonneg_left hπ.le (by norm_num) (by nlinarith [(k.cast_nonneg : (0:ℝ) ≤ k)])
  have h1 := hray (-(π / 5)) (by linarith) (by linarith) k hk
  have h2 := hray (-(π / 5) + π / (10 * (2 * k + 1))) (by linarith) (by linarith) k hk
  have h0 := eq_zero_of_re_mul_exp h1 h2 (by
    convert sin_delta_ne_zero k using 2; ring)
  exact (sub_eq_zero.mp h0).symm

include L in
/-- `K_{2k} = P_k e^{iπν_k/5}` with `P_k` real, for `k < N` (eq. `eq:lg-Kreal`), the form of the
hypothesis `hK` of `sr_median_re`.

v3: beyond (cf. eq:lg-Kreal, l. 7666) -/
theorem exists_real (hR : Reflection D) :
    ∃ P : ℕ → ℝ, ∀ k < N, K k = P k * exp (π * I * nu k / 5) := by
  refine ⟨fun k ↦ (K k * exp (-(π * I * nu k / 5))).re, fun k hk ↦ ?_⟩
  have hk' := L.ktil_eq hR k hk
  set w := K k * exp (-(π * I * nu k / 5)) with hw
  have e1 : conj (exp (-(π * I * nu k / 5))) = exp (π * I * nu k / 5) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_neg, map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat]; ring
  have hconj : conj w = w := by
    rw [hw, map_mul, e1]
    conv_rhs => rw [← hk', Ktil]
    rw [mul_assoc (conj (K k)) (exp _) (exp _), ← Complex.exp_add]
    congr 2; push_cast; ring
  have hreal : (w.re : ℂ) = w := (conj_eq_iff_re.mp hconj)
  rw [hreal, hw, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

include L in
/-- The expansion on the open sector `−4π/5 < arg b < 2π/5` (directly, or by the reflection
with `K̃ = K`). -/
theorem exists_open (hR : Reflection D) {b : ℂ} (hb : b ≠ 0) (h1 : -(4 * π / 5) < arg b)
    (h2 : arg b < 2 * π / 5) (hA : A ≤ ‖b‖) :
    ∃ ρ : ℂ, ‖ρ‖ ≤ C * ‖b‖ ^ nu N ∧ D b = exp (kappa0 + Zm K N b + ρ) := by
  have hπ := Real.pi_pos
  by_cases h3 : -(2 * π / 5) < arg b
  · have habs : |arg b| < 2 * π / 5 := abs_lt.mpr ⟨h3, h2⟩
    exact ⟨L.r b, L.bound b hb habs hA, L.eq b hb habs hA⟩
  · replace h3 := not_lt.mp h3
    have h0 : arg b < 0 := by linarith
    obtain ⟨ha0, haabs, han⟩ := refl_mem hb h1 h0
    refine ⟨conj (L.r (ω⁻¹ * conj b)), ?_, ?_⟩
    · rw [Complex.norm_conj, ← han]; exact L.bound _ ha0 haabs (han ▸ hA)
    · rw [L.mirror_eq hR hb h1 h0 hA]
      congr 3
      exact Finset.sum_congr rfl fun k hk ↦ by rw [L.ktil_eq hR k (mem_range.mp hk)]

end LGOrder

/-- **Limits of expansions with a uniform remainder bound**: if `D` is continuous, `f` is
continuous at `b`, `u → b`, and `D(u_n) = exp(f(u_n) + ρ_n)` with `‖ρ_n‖ ≤ R`, then
`D(b) = exp(f(b) + ρ)` with `‖ρ‖ ≤ R`. -/
theorem exists_of_tendsto {D f : ℂ → ℂ} (hD : Continuous D) {b : ℂ} (hf : ContinuousAt f b)
    {R : ℝ} {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 b))
    (h : ∀ n, ∃ ρ : ℂ, ‖ρ‖ ≤ R ∧ D (u n) = exp (f (u n) + ρ)) :
    ∃ ρ : ℂ, ‖ρ‖ ≤ R ∧ D b = exp (f b + ρ) := by
  set S := exp '' Metric.closedBall (0 : ℂ) R
  have hS : IsClosed S := ((isCompact_closedBall 0 R).image continuous_exp).isClosed
  have hlim : Tendsto (fun n ↦ D (u n) * exp (-f (u n))) atTop (𝓝 (D b * exp (-f b))) :=
    ((hD.tendsto b).comp hu).mul ((continuous_exp.tendsto _).comp ((hf.tendsto.comp hu).neg))
  have hmem : ∀ n, D (u n) * exp (-f (u n)) ∈ S := by
    intro n
    obtain ⟨ρ, hρ, hρD⟩ := h n
    refine ⟨ρ, by simpa using hρ, ?_⟩
    rw [hρD, ← Complex.exp_add]; congr 1; ring
  obtain ⟨ρ, hρ, hρe⟩ := hS.mem_of_tendsto hlim (Eventually.of_forall hmem)
  refine ⟨ρ, by simpa using hρ, ?_⟩
  rw [Complex.exp_add, hρe, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    mul_one]

theorem continuousAt_Zm (K : ℕ → ℂ) (N : ℕ) {b : ℂ} (hb : b ∈ slitPlane) :
    ContinuousAt (Zm K N) b := by
  have : Tendsto (fun z ↦ ∑ k ∈ range N, K k * z ^ (nu k : ℂ)) (𝓝 b)
      (𝓝 (∑ k ∈ range N, K k * b ^ (nu k : ℂ))) :=
    tendsto_finsetSum _ fun k _ ↦ (continuousAt_const.mul (continuousAt_cpow_const hb)).tendsto
  exact this

namespace LGOrder

variable {D : ℂ → ℂ} {K : ℕ → ℂ} {N : ℕ} {A C : ℝ} (L : LGOrder D K N A C)

theorem tendsto_rot (σ : ℝ) (b : ℂ) :
    Tendsto (fun n : ℕ ↦ exp (((σ * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * I) * b) atTop (𝓝 b) := by
  set f : ℝ → ℂ := fun t ↦ exp (((σ * t : ℝ) : ℂ) * I) * b with hfdef
  have hc : Continuous f :=
    ((continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
      continuous_const).cexp.mul continuous_const
  have h0 : f 0 = b := by simp [hfdef]
  have := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [h0] at this
  exact this

include L in
/-- **The expansion on the closed sector** `S̄_N`: on the boundary rays `arg b = 2π/5` and
`arg b = −4π/5` by continuity of `D`, approaching along arcs of constant modulus. -/
theorem exists_closed (hR : Reflection D) (hD : Continuous D) {b : ℂ} (hb : b ≠ 0)
    (h1 : -(4 * π / 5) ≤ arg b) (h2 : arg b ≤ 2 * π / 5) (hA : A ≤ ‖b‖) :
    ∃ ρ : ℂ, ‖ρ‖ ≤ C * ‖b‖ ^ nu N ∧ D b = exp (kappa0 + Zm K N b + ρ) := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hslit : b ∈ slitPlane := mem_slitPlane_iff_arg.mpr ⟨by linarith, hb⟩
  have hf : ContinuousAt (fun z ↦ kappa0 + Zm K N z) b :=
    continuousAt_const.add (continuousAt_Zm K N hslit)
  have htn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]⟩
  have hnorm : ∀ (σ : ℝ) (n : ℕ),
      ‖exp (((σ * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * I) * b‖ = ‖b‖ := fun σ n ↦ by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have hrot : ∀ σ : ℝ, (∀ n : ℕ, -(4 * π / 5) < arg b + σ * (1 / ((n : ℝ) + 1)) ∧
      arg b + σ * (1 / ((n : ℝ) + 1)) < 2 * π / 5) →
      ∃ ρ : ℂ, ‖ρ‖ ≤ C * ‖b‖ ^ nu N ∧ D b = exp (kappa0 + Zm K N b + ρ) := by
    intro σ hσ
    refine exists_of_tendsto (f := fun z ↦ kappa0 + Zm K N z) hD hf (tendsto_rot σ b)
      fun n ↦ ?_
    obtain ⟨hl, hu⟩ := hσ n
    have harg := arg_exp_mul (σ * (1 / ((n : ℝ) + 1))) hb (by linarith) (by linarith)
    obtain ⟨ρ, hρ, hρD⟩ := L.exists_open hR (mul_ne_zero (exp_ne_zero _) hb)
      (by rw [harg]; exact hl) (by rw [harg]; exact hu) (by rw [hnorm]; exact hA)
    rw [hnorm] at hρ
    exact ⟨ρ, hρ, hρD⟩
  rcases h2.lt_or_eq with h2 | h2
  · rcases h1.lt_or_eq with h1 | h1
    · exact L.exists_open hR hb h1 h2 hA
    · refine hrot 1 fun n ↦ ⟨?_, ?_⟩ <;> linarith [htn n]
  · refine hrot (-1) fun n ↦ ⟨?_, ?_⟩ <;> linarith [htn n]

/-- **`LGExt` from the order-`N` expansion and the reflection** (step (a) of the proof of
Theorem `thm:det-twoterm`, eq. `eq:lg-ext`), with the same constants and `μ = ν_N`.

v3: beyond (cf. eq:lg-ext, l. 7674; thm:det-twoterm, l. 7622) -/
noncomputable def toLGExt (hR : Reflection D) (hD : Continuous D) : LGExt D K N A C (nu N) where
  r b := if h : b ≠ 0 ∧ -(4 * π / 5) ≤ arg b ∧ arg b ≤ 2 * π / 5 ∧ A ≤ ‖b‖ then
      Classical.choose (L.exists_closed hR hD h.1 h.2.1 h.2.2.1 h.2.2.2) else 0
  eq b hb h1 h2 hA := by
    rw [dite_eq_left_of_eq_true (eq_true ⟨hb, h1, h2, hA⟩)]
    exact (Classical.choose_spec (L.exists_closed hR hD hb h1 h2 hA)).2
  bound b hb h1 h2 hA := by
    rw [dite_eq_left_of_eq_true (eq_true ⟨hb, h1, h2, hA⟩)]
    exact (Classical.choose_spec (L.exists_closed hR hD hb h1 h2 hA)).1

end LGOrder

/-! ### Theorem `thm:det-twoterm` and Cor. `cor:det-bs`(a) from the paper's inputs -/

/-- **Theorem `thm:det-twoterm`(i) from the paper's inputs**: the `T`-system, the reflection,
continuity of `D` and Theorem `thm:det-lg`(ii) at order `N` (`LGOrder`).

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem twoterm_of_order {D : ℂ → ℂ} {K : ℕ → ℂ} {N : ℕ} {A C : ℝ} (hT : TSystem D)
    (hR : Reflection D) (hD : Continuous D) (L : LGOrder D K N A C) {a : ℂ} (ha : a ≠ 0)
    (h0 : 0 ≤ arg a) (h1 : arg a ≤ 4 * π / 5) (hA : A ≤ ‖a‖) :
    ∃ εm εp : ℂ, ‖εm‖ ≤ C * ‖a‖ ^ nu N ∧ ‖εp‖ ≤ C * ‖a‖ ^ nu N ∧
      D a = exp kappa0 * exp (Zm K N a + εm) * (1 + exp (Zp K N a + εp)) :=
  ⟨_, _, (twoterm_bounds (L.toLGExt hR hD) ha h0 h1 hA).1,
    (twoterm_bounds (L.toLGExt hR hD) ha h0 h1 hA).2, twoterm hT (L.toLGExt hR hD) ha h0 h1 hA⟩

/-- **Theorem `thm:det-twoterm`(ii) from the paper's inputs.**

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem threeterm_of_order {D : ℂ → ℂ} {K : ℕ → ℂ} {N : ℕ} {A C : ℝ} (hT : TSystem D)
    (hR : Reflection D) (hD : Continuous D) (L : LGOrder D K N A C) {a : ℂ} (ha : a ≠ 0)
    (h0 : 2 * π / 5 ≤ arg a) (hA : A ≤ ‖a‖) :
    ∃ r₂ r₃ : ℂ, ‖r₂‖ ≤ C * ‖a‖ ^ nu N ∧ ‖r₃‖ ≤ C * ‖a‖ ^ nu N ∧
      dn D a = exp (Zm K N a + -r₂) + exp (Zm K N a + Zp K N a + (-r₂ - r₃)) +
        exp (Zp K N a + -r₃) := by
  have hπ := Real.pi_pos
  have hpi := arg_le_pi a
  set E := L.toLGExt hR hD
  exact ⟨_, _, E.bound_rot 2 ha (by push_cast; linarith) (by push_cast; linarith) hA,
    E.bound_rot 3 ha (by push_cast; linarith) (by push_cast; linarith) hA,
    threeterm hT E ha h0 hA⟩

/-- **Cor. `cor:det-bs`(a) from the paper's inputs**: for `0 ≤ arg a ≤ 4π/5`, `|a| ≥ A`,
`D(a) = 0` iff `Z_N(γ₊)(a) + ε = (2m + 1)πi` for some `m ∈ ℤ`, where `ε = r_N(ω⁻¹a)`,
`|ε| ≤ C|a|^{ν_N}`, `D(ω⁻¹a) = exp(κ₀ + Z_N(γ₊)(a) + ε)`.

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem eq_zero_iff_of_order {D : ℂ → ℂ} {K : ℕ → ℂ} {N : ℕ} {A C : ℝ} (hT : TSystem D)
    (hR : Reflection D) (hD : Continuous D) (L : LGOrder D K N A C) {a : ℂ} (ha : a ≠ 0)
    (h0 : 0 ≤ arg a) (h1 : arg a ≤ 4 * π / 5) (hA : A ≤ ‖a‖) :
    ∃ ε : ℂ, ‖ε‖ ≤ C * ‖a‖ ^ nu N ∧ D (ω⁻¹ * a) = exp (kappa0 + (Zp K N a + ε)) ∧
      (D a = 0 ↔ ∃ m : ℤ, Zp K N a + ε = (2 * m + 1) * π * I) := by
  have hπ := Real.pi_pos
  set E := L.toLGExt hR hD
  exact ⟨E.r (ω⁻¹ * a), (twoterm_bounds E ha h0 h1 hA).2,
    calZp_spec E ha (by linarith) h1 hA, eq_zero_iff hT E ha h0 h1 hA⟩

/-! ### Order one from the Liouville normal form -/

/-- **`LGOrder` at `N = 1` from Theorem `thm:det-lg`(i)**: the Liouville normal form of `D`
(with Olver's theorem `volterraLG` proved) gives the order-one expansion with
`K_0 = −C_L` (the Liouville constant; `−C_L = e^{−3iπ/4}β` by `DetLGBeta`),
`A = (5V + 1)^{4/5}` and remainder constant `5V`.

v3: beyond (cf. thm:det-lg, l. 6978) -/
noncomputable def LGOrder.ofLiouville {D : ℂ → ℂ} (NF : DetLG.LiouvilleNormalForm D)
    {K : ℕ → ℂ} (hK : K 0 = -NF.C) :
    LGOrder D K 1 ((5 * NF.V + 1) ^ (4 / 5 : ℝ)) (5 * NF.V) where
  r a := log (1 + NF.rho a)
  eq a ha harg hA := by
    have hV := NF.V_nonneg
    have hlarge : 5 * NF.V < ‖a‖ ^ (5 / 4 : ℝ) := by
      have h1 : (5 * NF.V + 1) ≤ ‖a‖ ^ (5 / 4 : ℝ) := by
        calc 5 * NF.V + 1 = ((5 * NF.V + 1) ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) := by
              rw [← Real.rpow_mul (by linarith)]; norm_num
          _ ≤ ‖a‖ ^ (5 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hA (by norm_num)
      linarith
    obtain ⟨-, hD, -⟩ := NF.det_log DetLG.volterraLG ha harg hlarge
    rw [hD]
    congr 1
    simp only [Zm, Finset.sum_range_one, hK, nu, Nat.cast_zero, mul_zero, sub_zero, kappa0,
      DetLG.LiouvilleNormalForm.wLG]
    push_cast; ring
  bound a ha harg hA := by
    have hV := NF.V_nonneg
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hlarge : 5 * NF.V < ‖a‖ ^ (5 / 4 : ℝ) := by
      have h1 : (5 * NF.V + 1) ≤ ‖a‖ ^ (5 / 4 : ℝ) := by
        calc 5 * NF.V + 1 = ((5 * NF.V + 1) ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) := by
              rw [← Real.rpow_mul (by linarith)]; norm_num
          _ ≤ ‖a‖ ^ (5 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hA (by norm_num)
      linarith
    obtain ⟨-, -, hb⟩ := NF.det_log DetLG.volterraLG ha harg hlarge
    have hnu : nu 1 = -(5 / 4 : ℝ) := by simp only [nu]; norm_num
    rw [hnu, Real.rpow_neg hpos.le, ← div_eq_mul_inv]
    exact hb

end K3Atoms.DetTSystem
