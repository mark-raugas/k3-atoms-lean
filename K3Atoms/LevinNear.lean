module

public import Mathlib
public import K3Atoms.LevinCartan
public import K3Atoms.LevinIndicator

/-!
# Levin's single-ray theorem near the zero ray

Part of the Levin growth theory (Levin, Ch. II–III): Levin's lower bound for the
genus-one canonical product with zeros on one ray outside a `C₀`-set, and with it the part of
Levin's single-ray theorem near the zero ray, used by `K3Atoms.DetTwoRay.single_ray`
(v3: lem:det-tworay, l. 5470).

Let `P = rayProduct t ψ` have zeros `t_k e^{iψ}` of regular density `c r^ρ`, `1 < ρ < 2`, and
`h_ψ = rayIndicator ρ c ψ`.

## Main results

* `log_norm_sub_ge`: for one factor, `log |E₁(x e^{is})| − log |E₁(x e^{iα})| ≥
  −2x² (cos s − cos α) / |1 − x e^{is}|²` when `cos α ≤ cos s`;
* `exists_tsum_min_le`: `∑_k min (1, (s/t_k)²) = O(s^ρ)` (dyadic shells);
* `exists_count_sub_le`: at most `(63c + 65) η a^ρ` zeros in `(a, (1 + η)³ a]` for large `a`;
* `le_log_norm_rayProduct`: **the lower bound in one window** `(1 + η)^n ≤ |z| < (1 + η)^{n+1}`:
  outside the Boutroux–Cartan discs of the zeros of the window and its neighbours,
  `log |P(z)| ≥ log |P(|z| e^{i(ψ + α)})| − (near loss) − (far loss)`, where the near loss is
  `O(η log (1/(ση))) |z|^ρ` and the far loss `O(η^{−2} (1 − cos α)) |z|^ρ`;
* `exists_exceptional`: these discs, over all windows, have disc density at most `32σ`;
* `exists_norm_rayProduct_le`: the uniform upper bound
  `|P(r e^{i(ψ + s)})| ≤ C exp (r^ρ (b / cos ρα) cos ρs)` for `|s| ≤ α`, `b > h_ψ(ψ ± α)`
  (sector Phragmén–Lindelöf, `K3Atoms.LevinIndicator.exists_norm_le_of_indicator_lt`);
* `hnear_rayProduct`: **the estimate near the zero ray for one accuracy** `ε`: outside a set of
  disc density at most `ε`, `|log |P(z)| / |z|^ρ − h_ψ(arg z)| < ε` near the ray for large
  `|z|`, with `P(z) ≠ 0` — the hypothesis `hnear` of
  `K3Atoms.LevinCartan.single_ray_near_of_hasDiscDensityLE`;
* `single_ray_near`: **the single-ray theorem near the zero ray**, one
  `C₀`-set for all accuracies (diagonal merge of `K3Atoms.LevinCartan`).

## Implementation notes

The lower bound compares `P(z)`, `z = r e^{i(ψ+s)}`, with `P` at the off-ray point
`r e^{i(ψ+α)}` at the same modulus, where the proved limit (`K3Atoms.LevinSingleRay`) applies.
Since `log |E₁(x e^{is})|` depends on `s` only through `cos s`, the far factors cost
`O(D min (1, x²) / η²)`, `D = cos s − cos α`, summed by the tail bound; the near factors (zeros
with `q^{n−1} < t_k ≤ q^{n+2}`, `q = 1 + η`) are handled by the Boutroux–Cartan lemma with
`H = σ η q^n`. The parameters are chosen in the order `σ` (density), `η` (near loss),
`α` (far loss and continuity of `h_ψ`). The upper bound comes from
the indicator at `ψ ± α` and the sector Phragmén–Lindelöf principle, not from the factors.

The general lemmas carry no paper tag; this module does not import `K3Atoms.DetTwoRay`.

## References

* B. Ja. Levin, *Distribution of zeros of entire functions*, Ch. I §7, Ch. II §1, Ch. III.
-/

@[expose] public section

namespace K3Atoms.LevinNear

open Real Set Filter Topology Metric
open Complex (I exp weierstrassFactor)
open K3Atoms.DetTwoRay

/-! ### One factor -/

section Factor

/-- `log ‖E₁(u)‖ = log ‖1 − u‖ + Re u`. -/
theorem log_norm_weierstrassFactor_one {u : ℂ} (hu : u ≠ 1) :
    Real.log ‖weierstrassFactor 1 u‖ = Real.log ‖1 - u‖ + u.re := by
  have h1 : ‖1 - u‖ ≠ 0 := by rw [norm_ne_zero_iff, sub_ne_zero]; exact Ne.symm hu
  rw [Complex.weierstrassFactor_one_left, norm_mul, Complex.norm_exp,
    Real.log_mul h1 (Real.exp_pos _).ne', Real.log_exp]

/-- `‖1 − x e^{is}‖² = 1 − 2 x cos s + x²`. -/
theorem sq_norm_one_sub_ofReal_mul_exp (x s : ℝ) :
    ‖1 - (x : ℂ) * exp (s * I)‖ ^ 2 = 1 - 2 * x * Real.cos s + x ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero, zero_sub]
  nlinarith [Real.sin_sq_add_cos_sq s]

/-- `Re (x e^{is}) = x cos s`. -/
theorem re_ofReal_mul_exp (x s : ℝ) : ((x : ℂ) * exp (s * I)).re = x * Real.cos s := by
  simp [Complex.exp_ofReal_mul_I_re]

/-- `|1 − x| ≤ ‖1 − x e^{is}‖`. -/
theorem abs_one_sub_le_norm {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    |1 - x| ≤ ‖1 - (x : ℂ) * exp (s * I)‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, sq_norm_one_sub_ofReal_mul_exp]
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one s) hx]

/-- **Angular comparison of one factor**: for `x ≥ 0` and `cos α ≤ cos s`, with
`D = cos s − cos α`,
`log ‖E₁(x e^{is})‖ − log ‖E₁(x e^{iα})‖ ≥ −2 x² D / ‖1 − x e^{is}‖²`. -/
theorem log_norm_sub_ge {x s α : ℝ} (hx : 0 ≤ x) (hD : Real.cos α ≤ Real.cos s)
    (hne : (x : ℂ) * exp (s * I) ≠ 1) :
    -(2 * x ^ 2 * (Real.cos s - Real.cos α) / ‖1 - (x : ℂ) * exp (s * I)‖ ^ 2) ≤
      Real.log ‖weierstrassFactor 1 ((x : ℂ) * exp (s * I))‖ -
        Real.log ‖weierstrassFactor 1 ((x : ℂ) * exp (α * I))‖ := by
  set B := ‖1 - (x : ℂ) * exp (s * I)‖ ^ 2 with hBdef
  set B' := ‖1 - (x : ℂ) * exp (α * I)‖ ^ 2 with hB'def
  set D := Real.cos s - Real.cos α with hDdef
  have hD0 : 0 ≤ D := by rw [hDdef]; linarith
  have hB : B = 1 - 2 * x * Real.cos s + x ^ 2 := sq_norm_one_sub_ofReal_mul_exp x s
  have hB' : B' = B + 2 * x * D := by
    rw [hB'def, sq_norm_one_sub_ofReal_mul_exp, hB, hDdef]; ring
  have hBpos : 0 < B := by
    rw [hBdef]
    have : ‖1 - (x : ℂ) * exp (s * I)‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]; exact Ne.symm hne
    positivity
  have hB'pos : 0 < B' := by rw [hB']; positivity
  have hlog : ∀ w : ℂ, Real.log ‖w‖ = Real.log (‖w‖ ^ 2) / 2 := fun w ↦ by
    rw [Real.log_pow]; ring
  have hne' : (x : ℂ) * exp (α * I) ≠ 1 := by
    intro h1
    have : B' = 0 := by rw [hB'def, h1, sub_self, norm_zero]; ring
    linarith
  rw [log_norm_weierstrassFactor_one hne, log_norm_weierstrassFactor_one hne', re_ofReal_mul_exp,
    re_ofReal_mul_exp, hlog (1 - _), hlog (1 - (x : ℂ) * exp (α * I)), ← hBdef, ← hB'def]
  have hle : Real.log B' - Real.log B ≤ 2 * x * D / B := by
    rw [← Real.log_div hB'pos.ne' hBpos.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hB'pos hBpos)).trans_eq ?_
    rw [hB']; field_simp; ring
  have key : 0 ≤ x * D * (x * (x + 2 * (1 - Real.cos s))) / B := by
    have := Real.cos_le_one s
    positivity
  have hid : x * D * (x * (x + 2 * (1 - Real.cos s))) / B =
      -(x * D / B) + x * D + 2 * x ^ 2 * D / B := by
    field_simp; rw [hB]; ring
  have h2 : 2 * x * D / B = 2 * (x * D / B) := by ring
  rw [hid] at key
  rw [hDdef] at *
  nlinarith

/-- **The far factors**: for `0 ≤ x`, `0 < η ≤ 1` and `η x ≤ 4 |1 − x|`,
`2 x² / ‖1 − x e^{is}‖² ≤ (32 / η²) min (1, 4 x²)`. -/
theorem two_mul_sq_div_le {x η : ℝ} (s : ℝ) (hx : 0 ≤ x) (hη : 0 < η) (hη1 : η ≤ 1)
    (hfar : η * x ≤ 4 * |1 - x|) :
    2 * x ^ 2 / ‖1 - (x : ℂ) * exp (s * I)‖ ^ 2 ≤ 32 / η ^ 2 * min 1 (4 * x ^ 2) := by
  have hB := abs_one_sub_le_norm hx s
  have hB2 : (1 - x) ^ 2 ≤ ‖1 - (x : ℂ) * exp (s * I)‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  have hη2 : 0 < η ^ 2 := by positivity
  have h32 : 1 ≤ 32 / η ^ 2 := by
    rw [le_div_iff₀ hη2]; nlinarith
  rcases le_or_gt x (1 / 2) with hx2 | hx2
  · have hq : 1 / 4 ≤ (1 - x) ^ 2 := by nlinarith
    have hBq : 1 / 4 ≤ ‖1 - (x : ℂ) * exp (s * I)‖ ^ 2 := hq.trans hB2
    have hmin : min 1 (4 * x ^ 2) = 4 * x ^ 2 := min_eq_right (by nlinarith)
    rw [hmin, div_le_iff₀ (by linarith)]
    have h1 : x ^ 2 ≤ 4 * x ^ 2 * ‖1 - (x : ℂ) * exp (s * I)‖ ^ 2 := by nlinarith
    have h32' : 2 ≤ 32 / η ^ 2 := by rw [le_div_iff₀ hη2]; nlinarith
    have h2 : 4 * x ^ 2 * ‖1 - (x : ℂ) * exp (s * I)‖ ^ 2 * 2 ≤
        4 * x ^ 2 * ‖1 - (x : ℂ) * exp (s * I)‖ ^ 2 * (32 / η ^ 2) :=
      mul_le_mul_of_nonneg_left h32' (by positivity)
    nlinarith [sq_nonneg x]
  · have hmin : min 1 (4 * x ^ 2) = 1 := min_eq_left (by nlinarith)
    rw [hmin, mul_one]
    have hx0 : 0 < x := by linarith
    have hq : η ^ 2 * x ^ 2 / 16 ≤ ‖1 - (x : ℂ) * exp (s * I)‖ ^ 2 := by
      refine le_trans ?_ hB2
      rw [← sq_abs (1 - x)]
      have : η * x / 4 ≤ |1 - x| := by linarith
      have h0 : 0 ≤ η * x / 4 := by positivity
      nlinarith [pow_le_pow_left₀ h0 this 2]
    have hpos : 0 < η ^ 2 * x ^ 2 / 16 := by positivity
    rw [div_le_div_iff₀ (hpos.trans_le hq) hη2]
    nlinarith
end Factor

/-! ### Counting the zeros -/

section Count

/-- A finite sum of indicators `t_k ≤ x` is at most the counting function `n(x)`. -/
theorem sum_ite_le_count {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (F : Finset ℕ) (x : ℝ) :
    ∑ k ∈ F, (if t k ≤ x then (1 : ℝ) else 0) ≤ count t x := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((F.filter fun k ↦ t k ≤ x).card : ℝ) ≤ (count t x : ℝ) := by
    rw [count, ← Set.ncard_coe_finset]
    exact_mod_cast Set.ncard_le_ncard (fun k hk ↦ (Finset.mem_filter.1 hk).2)
      (count_finite ht x)
  exact this

/-- The dyadic majorant: `min (1, (s/τ)²) ≤ ∑_j 4 · 4^{−j} · 1[τ ≤ 2^j s]` for `s, τ > 0`. -/
theorem min_le_tsum_dyadic {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) :
    Summable (fun j : ℕ ↦ 4 * (1 / 4 : ℝ) ^ j * (if τ ≤ 2 ^ j * s then 1 else 0)) ∧
      min 1 ((s / τ) ^ 2) ≤
        ∑' j : ℕ, 4 * (1 / 4 : ℝ) ^ j * (if τ ≤ 2 ^ j * s then 1 else 0) := by
  set f : ℕ → ℝ := fun j ↦ 4 * (1 / 4 : ℝ) ^ j * (if τ ≤ 2 ^ j * s then 1 else 0)
  have hf0 : ∀ j, 0 ≤ f j := fun j ↦ by simp only [f]; split_ifs <;> positivity
  have hsum : Summable f := by
    refine Summable.of_nonneg_of_le hf0 (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)).mul_left 4)
    simp only [f]; split_ifs
    · simp
    · simp only [mul_zero]; positivity
  refine ⟨hsum, ?_⟩
  rcases le_or_gt τ s with hτs | hτs
  · refine le_trans ?_ (hsum.le_tsum 0 fun j _ ↦ hf0 j)
    simp only [f, pow_zero, one_mul, mul_one, hτs, ↓reduceIte]
    exact (min_le_left _ _).trans (by norm_num)
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := τ / s) (y := (2 : ℝ))
      (by rw [le_div_iff₀ hs]; linarith) (by norm_num)
    refine le_trans ?_ (hsum.le_tsum (n + 1) fun j _ ↦ hf0 j)
    have h1 : τ ≤ 2 ^ (n + 1) * s := by rw [div_lt_iff₀ hs] at hn2; linarith
    simp only [f, h1, ↓reduceIte, mul_one]
    refine (min_le_right _ _).trans ?_
    have h2 : 2 ^ n * s ≤ τ := by rw [le_div_iff₀ hs] at hn1; linarith
    have h3 : s / τ ≤ (1 / 2) ^ n := by
      rw [div_le_iff₀ hτ, one_div_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith
    calc (s / τ) ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h3 2
      _ = 4 * (1 / 4) ^ (n + 1) := by
          rw [← pow_mul, pow_succ, mul_comm n 2, pow_mul]; ring

/-- **A tail bound from regular density**: for `0 < ρ < 2` there is `C ≥ 0` with
`∑_k min (1, (s/t_k)²) ≤ C s^ρ` for all `s > 0` (the series converges). -/
theorem exists_tsum_min_le {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t) (hρ0 : 0 < ρ)
    (hρ2 : ρ < 2) : ∃ C, 0 ≤ C ∧ ∀ s, 0 < s →
      Summable (fun k ↦ min 1 ((s / t k) ^ 2)) ∧ ∑' k, min 1 ((s / t k) ^ 2) ≤ C * s ^ ρ := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound hρ0
  set q : ℝ := 2 ^ ρ / 4 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by norm_num)]
    have := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hρ2
    norm_num at this; exact this
  have hq1' : 0 < 1 - q := by linarith
  refine ⟨4 * M * (1 - q)⁻¹, by positivity, fun s hs ↦ ?_⟩
  have hnn : 0 ≤ fun k ↦ min 1 ((s / t k) ^ 2) := fun k ↦ le_min zero_le_one (sq_nonneg _)
  have hbound : ∀ F : Finset ℕ, ∑ k ∈ F, min 1 ((s / t k) ^ 2) ≤ 4 * M * (1 - q)⁻¹ * s ^ ρ := by
    intro F
    set f : ℕ → ℕ → ℝ := fun k j ↦ 4 * (1 / 4 : ℝ) ^ j * (if t k ≤ 2 ^ j * s then 1 else 0)
    have hfs : ∀ k, Summable (f k) := fun k ↦ (min_le_tsum_dyadic hs (h.pos k)).1
    have hgeo := summable_geometric_of_lt_one hq0 hq1
    calc ∑ k ∈ F, min 1 ((s / t k) ^ 2) ≤ ∑ k ∈ F, ∑' j, f k j :=
          Finset.sum_le_sum fun k _ ↦ (min_le_tsum_dyadic hs (h.pos k)).2
      _ = ∑' j, ∑ k ∈ F, f k j := (Summable.tsum_finsetSum fun k _ ↦ hfs k).symm
      _ ≤ ∑' j : ℕ, 4 * M * s ^ ρ * q ^ j := by
          refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_sum fun k _ ↦ hfs k)
            (hgeo.mul_left _)
          have hc := sum_ite_le_count h.tendsto F (2 ^ j * s)
          have hcM : (count t (2 ^ j * s) : ℝ) ≤ M * (2 ^ j * s) ^ ρ := by
            have := hM (2 ^ j * s) (by positivity)
            rwa [div_le_iff₀ (by positivity)] at this
          have hpow : (2 ^ j * s : ℝ) ^ ρ = (2 ^ ρ) ^ j * s ^ ρ := by
            rw [Real.mul_rpow (by positivity) hs.le, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ) ρ, Real.rpow_mul (by norm_num),
              Real.rpow_natCast]
          have hqj : q ^ j = (2 ^ ρ) ^ j * (1 / 4) ^ j := by rw [hq, ← mul_pow]; ring
          calc ∑ k ∈ F, f k j
              = 4 * (1 / 4 : ℝ) ^ j * ∑ k ∈ F, (if t k ≤ 2 ^ j * s then (1 : ℝ) else 0) := by
                rw [Finset.mul_sum]
            _ ≤ 4 * (1 / 4 : ℝ) ^ j * (M * (2 ^ j * s) ^ ρ) := by
                gcongr; exact hc.trans hcM
            _ = 4 * M * s ^ ρ * q ^ j := by rw [hpow, hqj]; ring
      _ = 4 * M * (1 - q)⁻¹ * s ^ ρ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]; ring
  exact ⟨summable_of_sum_le hnn hbound, tsum_le_of_sum_le hnn hbound⟩


/-- `(1 + η)^6 − 1 ≤ 63 η` for `0 ≤ η ≤ 1`. -/
theorem one_add_pow_six_sub_one_le {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    (1 + η) ^ 6 - 1 ≤ 63 * η := by
  have e : (1 + η) ^ 6 - 1 = 6 * η + 15 * η ^ 2 + 20 * η ^ 3 + 15 * η ^ 4 + 6 * η ^ 5 + η ^ 6 := by
    ring
  rw [e]
  linarith [pow_le_of_le_one hη hη1 (show 2 ≠ 0 by norm_num),
    pow_le_of_le_one hη hη1 (show 3 ≠ 0 by norm_num),
    pow_le_of_le_one hη hη1 (show 4 ≠ 0 by norm_num),
    pow_le_of_le_one hη hη1 (show 5 ≠ 0 by norm_num),
    pow_le_of_le_one hη hη1 (show 6 ≠ 0 by norm_num)]

/-- The density `c` of a regular distribution is nonnegative. -/
theorem _root_.K3Atoms.DetTwoRay.RegularDensity.density_nonneg {ρ c : ℝ} {t : ℕ → ℝ}
    (h : RegularDensity ρ c t) : 0 ≤ c :=
  ge_of_tendsto h.density ((eventually_gt_atTop 0).mono fun x hx ↦ by positivity)

/-- **Zeros in a short window**: for `0 < η ≤ 1` and large `a`, the number of moduli in
`(a, (1 + η)³ a]` is at most `(63 c + 65) η a^ρ` (for `0 < ρ ≤ 2`). -/
theorem exists_count_sub_le {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t)
    (hρ2 : ρ ≤ 2) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ X, 0 < X ∧ ∀ a, X ≤ a →
      (count t ((1 + η) ^ 3 * a) : ℝ) - count t a ≤ (63 * c + 65) * η * a ^ ρ := by
  have hc := h.density_nonneg
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (h.density.eventually
    (Ioo_mem_nhds (show c - η < c by linarith) (show c < c + η by linarith)))
  refine ⟨max X₀ 1, by positivity, fun a ha ↦ ?_⟩
  have ha1 : 1 ≤ a := (le_max_right _ _).trans ha
  have ha0 : 0 < a := by linarith
  set q : ℝ := (1 + η) ^ 3 with hq
  have hq1 : 1 ≤ q := one_le_pow₀ (by linarith)
  have hb : X₀ ≤ q * a := (le_max_left _ _).trans (ha.trans (le_mul_of_one_le_left ha0.le hq1))
  have h1 := (hX₀ (q * a) hb).2
  have h2 := (hX₀ a ((le_max_left _ _).trans ha)).1
  have hqa : 0 < (q * a) ^ ρ := by positivity
  have haρ : 0 < a ^ ρ := by positivity
  rw [div_lt_iff₀ hqa] at h1
  rw [lt_div_iff₀ haρ] at h2
  have hpow : (q * a) ^ ρ ≤ (1 + η) ^ 6 * a ^ ρ := by
    rw [Real.mul_rpow (by positivity) ha0.le]
    gcongr
    calc q ^ ρ ≤ q ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 hρ2
      _ = (1 + η) ^ 6 := by rw [Real.rpow_two, hq, ← pow_mul]
  have h6 := one_add_pow_six_sub_one_le hη.le hη1
  have h6' : (1 + η) ^ 6 ≤ 64 := by nlinarith
  have hcη : 0 ≤ c + η := by linarith
  calc (count t (q * a) : ℝ) - count t a ≤ (c + η) * (q * a) ^ ρ - (c - η) * a ^ ρ := by
        linarith
    _ ≤ (c + η) * ((1 + η) ^ 6 * a ^ ρ) - (c - η) * a ^ ρ := by gcongr
    _ = (c * ((1 + η) ^ 6 - 1) + η * ((1 + η) ^ 6 + 1)) * a ^ ρ := by ring
    _ ≤ (c * (63 * η) + η * 65) * a ^ ρ := by gcongr; linarith
    _ = (63 * c + 65) * η * a ^ ρ := by ring

/-- The zeros with `a < t_k ≤ b`, as a finite set. -/
noncomputable def window (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) (a b : ℝ) : Finset ℕ :=
  (count_finite ht b).toFinset.filter fun k ↦ a < t k

/-- Membership in `window t ht a b`: `a < t_k ≤ b`. -/
theorem mem_window {t : ℕ → ℝ} {ht : Tendsto t atTop atTop} {a b : ℝ} {k : ℕ} :
    k ∈ window t ht a b ↔ a < t k ∧ t k ≤ b := by
  simp [window, and_comm]

/-- `#{k | a < t_k ≤ b} ≤ n(b) − n(a)`. -/
theorem card_window_le {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {a b : ℝ} (hab : a ≤ b) :
    ((window t ht a b).card : ℝ) ≤ count t b - count t a := by
  classical
  have hdisj : Disjoint (↑(window t ht a b) : Set ℕ) {k | t k ≤ a} := by
    rw [Set.disjoint_left]
    intro k hk hk'
    exact absurd (mem_window.1 hk).1 (not_lt.2 hk')
  have hsub : (↑(window t ht a b) : Set ℕ) ∪ {k | t k ≤ a} ⊆ {k | t k ≤ b} := by
    refine Set.union_subset (fun k hk ↦ (mem_window.1 hk).2) fun k (hk : t k ≤ a) ↦
      show t k ≤ b from hk.trans hab
  have := Set.ncard_le_ncard hsub (count_finite ht b)
  rw [Set.ncard_union_eq hdisj (Finset.finite_toSet _) (count_finite ht a),
    Set.ncard_coe_finset] at this
  have : ((window t ht a b).card : ℝ) + count t a ≤ count t b := by
    rw [count, count]; exact_mod_cast this
  linarith

end Count

/-! ### Boutroux–Cartan discs and their density -/

section Discs

open LevinCartan
open scoped NNReal ENNReal

/-- **Boutroux–Cartan, logarithmic form with non-vanishing**: for nonzero points `a_k`, `k ∈ s`,
of modulus at most `B` and `H > 0`, there are closed discs with radii summing to at most `2H`
(each within half its radius of some `a_k`) such that outside them `w ≠ a_k` and
`#s · log (H / (e B)) ≤ ∑ₖ log |1 − w / a_k|`. -/
theorem exists_discs_log {ι : Type*} (a : ι → ℂ) (s : Finset ι) {H B : ℝ} (hH : 0 < H)
    (ha0 : ∀ k ∈ s, a k ≠ 0) (haB : ∀ k ∈ s, ‖a k‖ ≤ B) :
    ∃ D : List (ℂ × ℝ), (D.map Prod.snd).sum ≤ 2 * H ∧
      (∀ p ∈ D, 0 < p.2 ∧ ∃ k ∈ s, dist (a k) p.1 ≤ p.2 / 2) ∧
      ∀ w : ℂ, (∀ p ∈ D, w ∉ closedBall p.1 p.2) → (∀ k ∈ s, w ≠ a k) ∧
        s.card * Real.log (H / (Real.exp 1 * B)) ≤ ∑ k ∈ s, Real.log ‖1 - w / a k‖ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨[], by simp; linarith, by simp, fun w _ ↦ by simp⟩
  obtain ⟨D, -, hDsum, hDmem, hD⟩ := boutroux_cartan a hs hH
  refine ⟨D, hDsum, hDmem, fun w hw ↦ ?_⟩
  have hprod := hD w hw
  obtain ⟨k₀, hk₀⟩ := hs
  have hB : 0 < B := (norm_pos_iff.2 (ha0 k₀ hk₀)).trans_le (haB k₀ hk₀)
  have hne : ∀ k ∈ s, ‖w - a k‖ ≠ 0 := by
    intro k hk h0
    have : ∏ k ∈ s, ‖w - a k‖ = 0 := Finset.prod_eq_zero hk h0
    rw [this] at hprod
    exact absurd hprod (not_lt.2 (by positivity))
  refine ⟨fun k hk hwk ↦ hne k hk (by rw [hwk, sub_self, norm_zero]), ?_⟩
  have hlog : (s.card : ℝ) * Real.log (H / Real.exp 1) < ∑ k ∈ s, Real.log ‖w - a k‖ := by
    rw [← Real.log_prod hne, ← Real.log_pow]
    exact Real.log_lt_log (by positivity) hprod
  have hlogB : ∑ k ∈ s, Real.log ‖a k‖ ≤ s.card * Real.log B := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk ↦
      Real.log_le_log (norm_pos_iff.2 (ha0 k hk)) (haB k hk)
  have heq : ∑ k ∈ s, Real.log ‖1 - w / a k‖ =
      ∑ k ∈ s, Real.log ‖w - a k‖ - ∑ k ∈ s, Real.log ‖a k‖ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h0 := ha0 k hk
    rw [show (1 : ℂ) - w / a k = (a k - w) / a k by field_simp, norm_div, norm_sub_rev,
      Real.log_div (hne k hk) (norm_ne_zero_iff.2 h0)]
  rw [Real.log_div hH.ne' (Real.exp_pos 1).ne'] at hlog
  rw [heq, Real.log_div hH.ne' (by positivity), Real.log_mul (Real.exp_pos 1).ne' hB.ne']
  nlinarith

/-- Disc families of small density may be indexed by any countable type. -/
theorem hasDiscDensityLE_of_countable {B : Set ℂ} {κ : Type*} [Countable κ] (c : κ → ℂ)
    (s : κ → ℝ≥0) (hB : B ⊆ ⋃ k, ball (c k) (s k)) {d : ℝ}
    (hs : ∀ᶠ R in atTop, discSum c s R ≤ ENNReal.ofReal (d * R)) : HasDiscDensityLE B d := by
  classical
  let := Encodable.ofCountable κ
  set g : κ → ℕ := Encodable.encode
  have hg : Function.Injective g := Encodable.encode_injective
  refine ⟨Function.extend g c 0, Function.extend g s 0, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hB hz)
    exact mem_iUnion.2 ⟨g k, by rwa [hg.extend_apply, hg.extend_apply]⟩
  · refine hs.mono fun R hR ↦ le_of_eq_of_le ?_ hR
    rw [discSum, discSum, ← hg.tsum_eq]
    · simp only [hg.extend_apply]
    · intro n hn
      by_contra hr
      have hr' : ¬∃ a, g a = n := hr
      rw [Function.mem_support, Function.extend_apply' _ _ _ hr',
        Function.extend_apply' _ _ _ hr'] at hn
      simp at hn

/-- **Density of a sequence of finite disc families**: if the `n`-th family `D n` of closed discs
(positive radii) has centers of modulus at least `T n`, and for large `R` the families with
`T n < R` are among the first `N` and have `2 ∑_{n < N} (radii of D n) ≤ d R`, then the union of
all the discs has disc density at most `d`. -/
theorem hasDiscDensityLE_of_lists {B : Set ℂ} (D : ℕ → List (ℂ × ℝ))
    (hpos : ∀ n, ∀ p ∈ D n, 0 < p.2) (hB : B ⊆ ⋃ n, ⋃ p ∈ D n, closedBall p.1 p.2)
    {T : ℕ → ℝ} (hcen : ∀ n, ∀ p ∈ D n, T n ≤ ‖p.1‖) {d : ℝ}
    (hd : ∀ᶠ R in atTop, ∃ N : ℕ, (∀ n, N ≤ n → R ≤ T n) ∧
      2 * ∑ n ∈ Finset.range N, ((D n).map Prod.snd).sum ≤ d * R) :
    HasDiscDensityLE B d := by
  classical
  set σ : ℕ → ℝ := fun n ↦ ((D n).map Prod.snd).sum with hσ
  have hσ0 : ∀ n, 0 ≤ σ n := fun n ↦ List.sum_nonneg fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (hpos n p hp).le
  let κ := Σ n : ℕ, Fin (D n).length
  let c : κ → ℂ := fun q ↦ ((D q.1)[q.2.val]).1
  let s : κ → ℝ≥0 := fun q ↦ (2 * ((D q.1)[q.2.val]).2).toNNReal
  refine hasDiscDensityLE_of_countable c s (fun z hz ↦ ?_) ?_
  · obtain ⟨n, hn⟩ := mem_iUnion.1 (hB hz)
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hn
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    refine mem_iUnion.2 ⟨⟨n, ⟨i, hi⟩⟩, ?_⟩
    have h0 := hpos n _ hp
    simp only [c, s, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 2 * (D n)[i].2)]
    exact closedBall_subset_ball (by linarith) hzp
  refine hd.mono fun R ⟨N, hN, hsum⟩ ↦ ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hsum)
  rw [discSum, tsum_sigma', tsum_eq_sum (s := Finset.range N), Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by linarith [hσ0 n]]
  · refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [tsum_fintype]
    calc ∑ i : Fin (D n).length, (if ‖c ⟨n, i⟩‖ < R then (s ⟨n, i⟩ : ℝ≥0∞) else 0)
        ≤ ∑ i : Fin (D n).length, ENNReal.ofReal (2 * ((D n)[i.val]).2) :=
          Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp [s, ENNReal.ofReal]
      _ = ENNReal.ofReal (2 * σ n) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
            linarith [hpos n _ (List.getElem_mem (l := D n) i.isLt)]]
          congr 1
          rw [Fin.sum_univ_fun_getElem (D n) (fun p ↦ 2 * p.2), List.sum_map_mul_left]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    refine tsum_eq_zero_iff.2 fun i ↦ ite_eq_right_iff.2 fun hlt ↦ False.elim ?_
    have h1 := hcen n _ (List.getElem_mem (l := D n) i.isLt)
    have h2 := hN n hn
    simp only [c] at hlt
    linarith

end Discs

/-! ### The ray product as a sum over its zeros -/

section Sum

/-- **`log |P|` as a sum over the zeros, anywhere off the zeros**: if no factor vanishes, then
`P(r e^{i(ψ + s)}) ≠ 0` and `log |P(r e^{i(ψ + s)})| = ∑_k log |E₁((r / t_k) e^{is})|`, a
convergent series. -/
theorem log_norm_rayProduct_eq_tsum {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t)
    (hρ0 : 0 < ρ) (hρ2 : ρ < 2) (ψ s r : ℝ)
    (hne : ∀ k, ((r / t k : ℝ) : ℂ) * exp (s * I) ≠ 1) :
    rayProduct t ψ (r * exp ((ψ + s : ℝ) * I)) ≠ 0 ∧
      Summable (fun k ↦ Real.log ‖weierstrassFactor 1 ((r / t k : ℝ) * exp (s * I))‖) ∧
      Real.log ‖rayProduct t ψ (r * exp ((ψ + s : ℝ) * I))‖ =
        ∑' k, Real.log ‖weierstrassFactor 1 ((r / t k : ℝ) * exp (s * I))‖ := by
  set z : ℂ := r * exp ((ψ + s : ℝ) * I)
  have hfac : ∀ k, z / (t k * exp (ψ * I)) = ((r / t k : ℝ) : ℂ) * exp (s * I) :=
    fun k ↦ LevinAbel.div_eq_ofReal_mul_exp (h.pos k) ψ s r
  have hsum : Summable fun k ↦ ‖weierstrassFactor 1 (z / (t k * exp (ψ * I))) - 1‖ := by
    simpa [div_eq_inv_mul] using
      Complex.summable_norm_weierstrassFactor_one_sub_one _ (summable_slopes h hρ0 hρ2 ψ) z
  have hpos : ∀ k, 0 < ‖weierstrassFactor 1 (z / (t k * exp (ψ * I)))‖ := by
    intro k
    rw [hfac, norm_pos_iff, Ne, Complex.weierstrassFactor_eq_zero_iff]
    exact hne k
  have hlog : Summable fun k ↦ Real.log ‖weierstrassFactor 1 (z / (t k * exp (ψ * I)))‖ := by
    simpa using hsum.summable_log_norm_one_add
  have hnorm : ‖rayProduct t ψ z‖ =
      Real.exp (∑' k, Real.log ‖weierstrassFactor 1 (z / (t k * exp (ψ * I)))‖) := by
    rw [rayProduct, (multipliable_rayProduct h hρ0 hρ2 ψ z).norm_tprod,
      Real.rexp_tsum_eq_tprod hpos hlog]
  refine ⟨fun h0 ↦ ?_, by simpa only [hfac] using hlog, ?_⟩
  · rw [h0, norm_zero] at hnorm
    exact (Real.exp_pos _).ne' hnorm.symm
  · rw [hnorm, Real.log_exp]
    simp only [hfac]

end Sum

/-! ### The lower bound near the zero ray -/

section Lower

/-- `log ‖E₁(u)‖ ≤ 2 ‖u‖²`. -/
theorem log_norm_weierstrassFactor_one_le (u : ℂ) :
    Real.log ‖weierstrassFactor 1 u‖ ≤ 2 * ‖u‖ ^ 2 := by
  by_cases hu : weierstrassFactor 1 u = 0
  · rw [hu, norm_zero, Real.log_zero]; positivity
  rw [Real.log_le_iff_le_exp (norm_pos_iff.2 hu)]
  simpa [one_add_one_eq_two] using Complex.norm_weierstrassFactor_le_exp 1 u

/-- **The lower bound in one window** (Levin's estimate outside Boutroux–Cartan discs): let
`q = 1 + η`, `0 < η ≤ 1`, `σ > 0`, `q^n ≤ r < q^{n+1}`, `cos α ≤ cos s`, `0 ≤ cos s`, and let
`S` be the zeros with `q^{n−1} < t_k ≤ q^{n+2}`. If `z = r e^{i(ψ+s)}` satisfies the
Boutroux–Cartan conclusion for `S` with `H = σ η q^n`, `B = q^{n+2}`, then `P(z) ≠ 0` and
`log |P(z)| ≥ log |P(r e^{i(ψ+α)})| − #S (log (4e/(ση)) + 32)
  − (32/η²)(cos s − cos α) ∑_k min (1, (2r/t_k)²)`. -/
theorem le_log_norm_rayProduct {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t) (hρ0 : 0 < ρ)
    (hρ2 : ρ < 2) (ψ : ℝ) {η σ α s r : ℝ} {n : ℕ} (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ)
    (hα : α ∈ Ioo 0 Real.pi) (hr1 : (1 + η) ^ n ≤ r) (hr2 : r < (1 + η) ^ (n + 1))
    (hs : Real.cos α ≤ Real.cos s) (hs0 : 0 ≤ Real.cos s)
    (hmin : Summable fun k ↦ min 1 ((2 * r / t k) ^ 2))
    (hBC : (∀ k ∈ window t h.tendsto ((1 + η) ^ n / (1 + η)) ((1 + η) ^ (n + 2)),
        (r : ℂ) * exp ((ψ + s : ℝ) * I) ≠ t k * exp (ψ * I)) ∧
      ((window t h.tendsto ((1 + η) ^ n / (1 + η)) ((1 + η) ^ (n + 2))).card : ℝ) *
          Real.log (σ * η * (1 + η) ^ n / (Real.exp 1 * (1 + η) ^ (n + 2))) ≤
        ∑ k ∈ window t h.tendsto ((1 + η) ^ n / (1 + η)) ((1 + η) ^ (n + 2)),
          Real.log ‖1 - (r : ℂ) * exp ((ψ + s : ℝ) * I) / (t k * exp (ψ * I))‖) :
    rayProduct t ψ (r * exp ((ψ + s : ℝ) * I)) ≠ 0 ∧
      Real.log ‖rayProduct t ψ (r * exp ((ψ + α : ℝ) * I))‖ -
          ((window t h.tendsto ((1 + η) ^ n / (1 + η)) ((1 + η) ^ (n + 2))).card : ℝ) *
            (Real.log (4 * Real.exp 1 / (σ * η)) + 32) -
          32 / η ^ 2 * (Real.cos s - Real.cos α) * ∑' k, min 1 ((2 * r / t k) ^ 2) ≤
        Real.log ‖rayProduct t ψ (r * exp ((ψ + s : ℝ) * I))‖ := by
  set q := 1 + η with hq
  set S := window t h.tendsto (q ^ n / q) (q ^ (n + 2)) with hS
  set x : ℕ → ℝ := fun k ↦ r / t k with hx
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hqn : 0 < q ^ n := pow_pos hq0 n
  have hr0 : 0 < r := hqn.trans_le hr1
  have hx0 : ∀ k, 0 < x k := fun k ↦ div_pos hr0 (h.pos k)
  have hfac : ∀ k, (r : ℂ) * exp ((ψ + s : ℝ) * I) / (t k * exp (ψ * I)) =
      ((x k : ℝ) : ℂ) * exp (s * I) := fun k ↦ LevinAbel.div_eq_ofReal_mul_exp (h.pos k) ψ s r
  have hq2 : q ^ (n + 1) ≤ 4 * (q ^ n / q) := by
    have hqq : q * q ≤ 4 := by nlinarith
    rw [pow_succ, mul_div_assoc', le_div_iff₀ hq0]
    nlinarith [mul_le_mul_of_nonneg_left hqq hqn.le]
  -- the far zeros
  have hfar : ∀ k ∉ S, η * x k ≤ 4 * |1 - x k| := by
    intro k hk
    have htk := h.pos k
    have hxk : x k = r / t k := rfl
    have h1 : |1 - x k| = |t k - r| / t k := by
      rw [hxk, one_sub_div htk.ne', abs_div, abs_of_pos htk]
    rw [h1, hxk, mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right htk]
    rw [hS, mem_window, not_and_or, not_lt, not_le] at hk
    rcases hk with hk | hk
    · -- `t_k ≤ q^{n−1}`
      have hqd : q ^ n / q * η ≤ r - t k := by
        have : q ^ n = q ^ n / q * q := by field_simp
        nlinarith
      rw [abs_of_nonpos (by nlinarith [div_pos hqn hq0])]
      nlinarith
    · -- `t_k > q^{n+2}`
      have : q ^ (n + 2) = q ^ (n + 1) * q := pow_succ _ _
      rw [abs_of_pos (by nlinarith)]
      nlinarith
  have hne : ∀ k, ((x k : ℝ) : ℂ) * exp (s * I) ≠ 1 := by
    intro k
    by_cases hk : k ∈ S
    · rw [← hfac]
      intro h1
      refine hBC.1 k hk ?_
      have hk0 : (t k : ℂ) * exp (ψ * I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (h.pos k).ne') (Complex.exp_ne_zero _)
      rw [div_eq_one_iff_eq hk0] at h1
      exact h1
    · intro h1
      have hn := congrArg norm h1
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_one,
        Complex.norm_of_nonneg (hx0 k).le] at hn
      have := hfar k hk
      rw [hn, sub_self, abs_zero] at this
      linarith
  obtain ⟨hP0, hsumz, hz⟩ := log_norm_rayProduct_eq_tsum h hρ0 hρ2 ψ s r hne
  obtain ⟨-, hsumα, hzα⟩ := log_norm_rayProduct_eq_tsum h hρ0 hρ2 ψ α r fun k ↦
    LevinAbel.ofReal_mul_exp_ne_one ⟨hα.1, by linarith [hα.2, Real.pi_pos]⟩ (hx0 k).le
  refine ⟨hP0, ?_⟩
  set gs : ℕ → ℝ := fun k ↦ Real.log ‖weierstrassFactor 1 ((x k : ℂ) * exp (s * I))‖ with hgs
  set ga : ℕ → ℝ := fun k ↦ Real.log ‖weierstrassFactor 1 ((x k : ℂ) * exp (α * I))‖ with hga
  set m : ℕ → ℝ := fun k ↦ min 1 ((2 * r / t k) ^ 2) with hm
  set D := Real.cos s - Real.cos α with hD
  set cst := 32 / η ^ 2 * D with hcst
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hcst0 : 0 ≤ cst := by positivity
  have hm0 : ∀ k, 0 ≤ m k := fun k ↦ le_min zero_le_one (sq_nonneg _)
  have hmx : ∀ k, m k = min 1 (4 * x k ^ 2) := fun k ↦ by
    simp only [hm, hx]; congr 1; ring
  -- far factors
  have hdfar : ∀ k ∉ S, -(cst * m k) ≤ gs k - ga k := by
    intro k hk
    refine le_trans ?_ (log_norm_sub_ge (hx0 k).le hs (hne k))
    have h2 := two_mul_sq_div_le s (hx0 k).le hη hη1 (hfar k hk)
    rw [neg_le_neg_iff, hcst, hmx]
    calc 2 * x k ^ 2 * D / ‖1 - (x k : ℂ) * exp (s * I)‖ ^ 2
        = 2 * x k ^ 2 / ‖1 - (x k : ℂ) * exp (s * I)‖ ^ 2 * D := by ring
      _ ≤ 32 / η ^ 2 * min 1 (4 * x k ^ 2) * D := mul_le_mul_of_nonneg_right h2 hD0
      _ = _ := by ring
  set L : ℕ → ℝ := fun k ↦ if k ∈ S then gs k - ga k + cst * m k else 0 with hL
  have hLsum : Summable L := summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hL, hk]
  have hLtsum : ∑' k, L k = ∑ k ∈ S, (gs k - ga k + cst * m k) := by
    rw [tsum_eq_sum (s := S) fun k hk ↦ by simp [hL, hk]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hL, hk]
  have hdiff : ∀ k, L k - cst * m k ≤ gs k - ga k := by
    intro k
    by_cases hk : k ∈ S
    · simp [hL, hk]
    · simp only [hL, hk, ite_false, zero_sub]; exact hdfar k hk
  have hsumz' : Summable gs := hsumz
  have hsumα' : Summable ga := hsumα
  have htsum : ∑' k, L k - cst * ∑' k, m k ≤ ∑' k, gs k - ∑' k, ga k := by
    rw [← hsumz'.tsum_sub hsumα', ← hmin.tsum_mul_left, ← hLsum.tsum_sub (hmin.mul_left cst)]
    exact Summable.tsum_le_tsum hdiff (hLsum.sub (hmin.mul_left cst)) (hsumz'.sub hsumα')
  -- near factors
  have hxS : ∀ k ∈ S, x k ≤ 4 := by
    intro k hk
    have h1 := (mem_window.1 hk).1
    have htk := h.pos k
    rw [hx, div_le_iff₀ htk]
    nlinarith
  have hnearα : ∑ k ∈ S, ga k ≤ S.card * 32 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk ↦ (log_norm_weierstrassFactor_one_le _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (hx0 k).le]
    nlinarith [hxS k hk, hx0 k]
  have hnears : ∑ k ∈ S, Real.log ‖1 - (r : ℂ) * exp ((ψ + s : ℝ) * I) / (t k * exp (ψ * I))‖ ≤
      ∑ k ∈ S, gs k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hfac]
    show _ ≤ Real.log ‖weierstrassFactor 1 ((x k : ℂ) * exp (s * I))‖
    rw [log_norm_weierstrassFactor_one (hne k), re_ofReal_mul_exp]
    have := mul_nonneg (hx0 k).le hs0
    linarith
  have hlogH : -Real.log (4 * Real.exp 1 / (σ * η)) ≤
      Real.log (σ * η * q ^ n / (Real.exp 1 * q ^ (n + 2))) := by
    rw [← Real.log_inv, inv_div]
    refine Real.log_le_log (by positivity) ?_
    have hqq : q ^ (n + 2) = q ^ n * (q * q) := by ring
    rw [hqq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hq4 : q * q ≤ 4 := by nlinarith
    have : 0 ≤ σ * η * q ^ n * Real.exp 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hq4 this]
  have hcard0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hBC2 := hBC.2
  have hmS : 0 ≤ ∑ k ∈ S, cst * m k := Finset.sum_nonneg fun k _ ↦ mul_nonneg hcst0 (hm0 k)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hLtsum
  have hz' : Real.log ‖rayProduct t ψ (r * exp ((ψ + s : ℝ) * I))‖ = ∑' k, gs k := hz
  have hzα' : Real.log ‖rayProduct t ψ (r * exp ((ψ + α : ℝ) * I))‖ = ∑' k, ga k := hzα
  rw [hz', hzα']
  nlinarith [mul_le_mul_of_nonneg_left hlogH hcard0]

end Lower

/-! ### The exceptional discs -/

section Exceptional

open LevinCartan

/-- **The exceptional set for one accuracy**: for `0 < η ≤ 1` and `0 < σ ≤ 1/4`, the
Boutroux–Cartan discs of the windows `q^{n−1} < t_k ≤ q^{n+2}` (`q = 1 + η`, `H = σ η q^n`,
`B = q^{n+2}`), over all `n`, form a set of disc density at most `32 σ`, outside which the
Boutroux–Cartan conclusion holds in every window. -/
theorem exists_exceptional {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t) (ψ : ℝ)
    {η σ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 4) :
    ∃ E : Set ℂ, HasDiscDensityLE E (32 * σ) ∧ ∀ n : ℕ, ∀ w ∉ E,
      (∀ k ∈ window t h.tendsto ((1 + η) ^ n / (1 + η)) ((1 + η) ^ (n + 2)),
        w ≠ t k * exp (ψ * I)) ∧
      ((window t h.tendsto ((1 + η) ^ n / (1 + η)) ((1 + η) ^ (n + 2))).card : ℝ) *
          Real.log (σ * η * (1 + η) ^ n / (Real.exp 1 * (1 + η) ^ (n + 2))) ≤
        ∑ k ∈ window t h.tendsto ((1 + η) ^ n / (1 + η)) ((1 + η) ^ (n + 2)),
          Real.log ‖1 - w / (t k * exp (ψ * I))‖ := by
  set q := 1 + η with hq
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  set S : ℕ → Finset ℕ := fun n ↦ window t h.tendsto (q ^ n / q) (q ^ (n + 2)) with hS
  set a : ℕ → ℂ := fun k ↦ t k * exp (ψ * I) with ha
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦
    mul_ne_zero (by exact_mod_cast (h.pos k).ne') (Complex.exp_ne_zero _)
  have hanorm : ∀ k, ‖a k‖ = t k := fun k ↦ by
    simp only [ha, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg (h.pos k).le]
  have hex : ∀ n, ∃ D : List (ℂ × ℝ), (D.map Prod.snd).sum ≤ 2 * (σ * η * q ^ n) ∧
      (∀ p ∈ D, 0 < p.2 ∧ ∃ k ∈ S n, dist (a k) p.1 ≤ p.2 / 2) ∧
      ∀ w : ℂ, (∀ p ∈ D, w ∉ closedBall p.1 p.2) → (∀ k ∈ S n, w ≠ a k) ∧
        (S n).card * Real.log (σ * η * q ^ n / (Real.exp 1 * q ^ (n + 2))) ≤
          ∑ k ∈ S n, Real.log ‖1 - w / a k‖ := fun n ↦
    exists_discs_log a (S n) (by positivity) (fun k _ ↦ ha0 k)
      (fun k hk ↦ (hanorm k).le.trans (mem_window.1 hk).2)
  choose D hDsum hDmem hD using hex
  refine ⟨⋃ n, ⋃ p ∈ D n, closedBall p.1 p.2, ?_, fun n w hw ↦ hD n w fun p hp hwp ↦
    hw (mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨p, hp, hwp⟩⟩)⟩
  have hσ_nonneg : ∀ n, 0 ≤ ((D n).map Prod.snd).sum := fun n ↦ List.sum_nonneg fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (hDmem n p hp).1.le
  refine hasDiscDensityLE_of_lists D (fun n p hp ↦ (hDmem n p hp).1) subset_rfl
    (T := fun n ↦ q ^ n / 4) (fun n p hp ↦ ?_) ?_
  · obtain ⟨hp0, k, hk, hdist⟩ := hDmem n p hp
    have hle : p.2 ≤ 2 * (σ * η * q ^ n) := by
      refine le_trans ?_ (hDsum n)
      exact List.single_le_sum (l := (D n).map Prod.snd) (fun x hx ↦ by
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hx
        exact (hDmem n p' hp').1.le) _ (List.mem_map_of_mem hp)
    have htk := (mem_window.1 hk).1
    have h1 : ‖a k‖ - dist (a k) p.1 ≤ ‖p.1‖ := by
      have := norm_sub_norm_le (a k) p.1
      rw [dist_eq_norm]; linarith
    rw [hanorm] at h1
    have hqn : 0 < q ^ n := pow_pos hq0 n
    have h2 : q ^ n / 2 ≤ q ^ n / q := div_le_div_of_nonneg_left hqn.le hq0 (by linarith)
    have h3 : σ * η * q ^ n ≤ q ^ n / 4 := by
      have : σ * η ≤ 1 / 4 := by nlinarith
      nlinarith
    show q ^ n / 4 ≤ ‖p.1‖
    linarith
  · filter_upwards [eventually_ge_atTop (1 / 4 : ℝ)] with R hR
    obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (x := 4 * R) (y := q) (by linarith) hq1
    refine ⟨m + 1, fun n hn ↦ ?_, ?_⟩
    · show R ≤ q ^ n / 4
      have := pow_le_pow_right₀ hq1.le hn
      linarith
    · have hgeom : (∑ n ∈ Finset.range (m + 1), q ^ n) * η = q ^ (m + 1) - 1 := by
        rw [show η = q - 1 by rw [hq]; ring]; exact geom_sum_mul q (m + 1)
      have hsum : ∑ n ∈ Finset.range (m + 1), ((D n).map Prod.snd).sum ≤
          2 * σ * ((∑ n ∈ Finset.range (m + 1), q ^ n) * η) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_le_sum fun n _ ↦ (hDsum n).trans_eq (by ring)
      rw [hgeom] at hsum
      have hqm : q ^ (m + 1) ≤ 8 * R := by
        rw [pow_succ]; nlinarith [pow_pos hq0 m]
      nlinarith

end Exceptional

/-! ### The upper bound near the zero ray -/

section Upper

open LevinSector LevinIndicator

/-- Levin's single-ray indicator as a function of the angle `s` to the zero ray:
`(πc / sin πρ) cos ρ(s − π)`. -/
noncomputable def angInd (ρ c s : ℝ) : ℝ := π * c / Real.sin (π * ρ) * Real.cos (ρ * (s - π))

/-- Near the zero ray, `h_ψ(ψ + s) = angInd(|s|)` (for `|s| ≤ π`). -/
theorem rayIndicator_add_eq (ρ c ψ : ℝ) {s : ℝ} (hs : |s| ≤ π) :
    rayIndicator ρ c ψ (ψ + s) = angInd ρ c |s| := by
  rcases le_or_gt 0 s with h0 | h0
  · rw [abs_of_nonneg h0, rayIndicator_of_mem_Icc ⟨by linarith, by
      linarith [le_abs_self s, Real.pi_pos]⟩, angInd]
    ring_nf
  · rw [abs_of_neg h0, rayIndicator_of_mem_Icc_sub ⟨by linarith [neg_abs_le s, Real.pi_pos],
      by linarith⟩, angInd, ← Real.cos_neg (ρ * (ψ + s + 2 * π - ψ - π))]
    ring_nf

/-- `Re (A e^{−iρψ} e^{iρθ}) = A cos ρ(θ − ψ)`. -/
theorem trigFun_ofReal_mul_exp (ρ A ψ θ : ℝ) :
    trigFun ρ ((A : ℂ) * exp ((-(ρ * ψ) : ℝ) * I)) θ = A * Real.cos (ρ * (θ - ψ)) := by
  rw [trigFun, mul_assoc, ← Complex.exp_add,
    show ((-(ρ * ψ) : ℝ) : ℂ) * I + ((ρ * θ : ℝ) : ℂ) * I = ((ρ * (θ - ψ) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- **Uniform upper bound near the zero ray** (sector Phragmén–Lindelöf): for `0 < α < π/8`
and `b > h_ψ(ψ ± α)`, there is `C > 0` with
`‖P(r e^{i(ψ+s)})‖ ≤ C exp (r^ρ (b / cos ρα) cos ρs)` for `r > 0`, `|s| ≤ α`. -/
theorem exists_norm_rayProduct_le {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t)
    (hρ1 : 1 < ρ) (hρ2 : ρ < 2) (ψ : ℝ) {α b : ℝ} (hα0 : 0 < α) (hα : α < π / 8)
    (hb : angInd ρ c α < b) :
    ∃ C, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ s ∈ Icc (-α) α,
      ‖rayProduct t ψ (r * exp ((ψ + s : ℝ) * I))‖ ≤
        C * Real.exp (r ^ ρ * (b / Real.cos (ρ * α) * Real.cos (ρ * s))) := by
  have hρ0 : 0 < ρ := by linarith
  have hπ := Real.pi_pos
  obtain ⟨K, hK⟩ := norm_rayProduct_le h hρ0 hρ2 ψ
  have hf := differentiable_rayProduct h hρ0 hρ2 ψ
  have hcos : 0 < Real.cos (ρ * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  set Λ : ℂ := ((b / Real.cos (ρ * α) : ℝ) : ℂ) * exp ((-(ρ * ψ) : ℝ) * I) with hΛ
  have hT : ∀ θ, trigFun ρ Λ θ = b / Real.cos (ρ * α) * Real.cos (ρ * (θ - ψ)) := fun θ ↦
    trigFun_ofReal_mul_exp ρ _ ψ θ
  have hind : ∀ u : ℝ, |u| = α → indicator (rayProduct t ψ) ρ (ψ + u) < trigFun ρ Λ (ψ + u) := by
    intro u hu
    have hsin : Real.sin ((ψ + u - ψ) / 2) ≠ 0 := by
      rw [show (ψ + u - ψ) / 2 = u / 2 by ring]
      have hpos : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rcases (abs_eq hα0.le).1 hu with rfl | rfl
      · exact hpos.ne'
      · rw [neg_div, Real.sin_neg]; exact neg_ne_zero.2 hpos.ne'
    rw [LevinSingleRay.indicator_rayProduct h hρ1 hρ2 hsin,
      rayIndicator_add_eq ρ c ψ (by rw [hu]; linarith), hu, hT,
      show ψ + u - ψ = u by ring, EReal.coe_lt_coe_iff]
    have hcu : Real.cos (ρ * u) = Real.cos (ρ * α) := by
      rw [← Real.cos_abs, abs_mul, abs_of_pos hρ0, hu]
    rw [hcu, div_mul_cancel₀ _ hcos.ne']
    exact hb
  have h₁ := hind (-α) (by rw [abs_neg, abs_of_pos hα0])
  have h₂ := hind α (abs_of_pos hα0)
  rw [← sub_eq_add_neg] at h₁
  obtain ⟨C, hC, hbound⟩ := exists_norm_le_of_indicator_lt hf (θ₁ := ψ - α) (θ₂ := ψ + α)
    (σ := 2) (by linarith) (by norm_num) (by linarith) hρ0 (by nlinarith) hK h₁ h₂
  refine ⟨C, hC, fun r hr s hs ↦ ?_⟩
  have := hbound r hr (ψ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rwa [hT, show ψ + s - ψ = s by ring] at this

end Upper

/-! ### The estimate near the zero ray -/

section Near

open LevinCartan

/-- Disc density bounds are monotone in the density. -/
theorem _root_.K3Atoms.LevinCartan.HasDiscDensityLE.mono {B : Set ℂ} {d d' : ℝ}
    (hB : HasDiscDensityLE B d) (hd : d ≤ d') : HasDiscDensityLE B d' := by
  obtain ⟨c, s, hc, hs⟩ := hB
  refine ⟨c, s, hc, ?_⟩
  filter_upwards [hs, eventually_ge_atTop 0] with R hR hR0
  exact hR.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hd hR0))

/-- **Angles near the zero ray**: if `|sin ((arg z − ψ)/2)| < sin (α/2)`, `0 < α ≤ π`, then
`z = |z| e^{i(ψ + s)}` with `|s| < α`, and `h_ψ(arg z) = angInd(|s|)`. -/
theorem exists_angle (ρ c ψ : ℝ) (z : ℂ) {α : ℝ} (hα0 : 0 < α) (hα : α ≤ π)
    (hz : |Real.sin ((Complex.arg z - ψ) / 2)| < Real.sin (α / 2)) :
    ∃ s, |s| < α ∧ z = ‖z‖ * exp ((ψ + s : ℝ) * I) ∧
      rayIndicator ρ c ψ (Complex.arg z) = angInd ρ c |s| := by
  have hπ := Real.pi_pos
  set θ := toIocMod Real.two_pi_pos (ψ - π) (Complex.arg z) with hθ
  set n := toIocDiv Real.two_pi_pos (ψ - π) (Complex.arg z)
  have harg : Complex.arg z = θ + n * (2 * π) := by
    have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (ψ - π) (Complex.arg z)
    rw [zsmul_eq_mul] at this; linarith
  have hmem := toIocMod_mem_Ioc Real.two_pi_pos (ψ - π) (Complex.arg z)
  rw [← hθ] at hmem
  set s := θ - ψ with hs
  have hs1 : -π < s := by rw [hs]; linarith [hmem.1]
  have hs2 : s ≤ π := by rw [hs]; linarith [hmem.2]
  have hsin : |Real.sin (s / 2)| = |Real.sin ((Complex.arg z - ψ) / 2)| := by
    rw [harg, show (θ + n * (2 * π) - ψ) / 2 = s / 2 + n * π by rw [hs]; ring,
      Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hslt : |s| < α := by
    by_contra hge
    push Not at hge
    have hs' : |s| / 2 ≤ π / 2 := by
      have := abs_le.2 ⟨hs1.le, hs2⟩; linarith
    have h1 : Real.sin (α / 2) ≤ Real.sin (|s| / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hs' (by linarith)
    have h2 : |Real.sin (s / 2)| = Real.sin (|s| / 2) := by
      rcases le_or_gt 0 s with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith))]
      · rw [abs_of_neg h0, neg_div, Real.sin_neg, abs_of_nonpos]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    linarith
  refine ⟨s, hslt, ?_, ?_⟩
  · conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    congr 1
    rw [harg, show θ = ψ + s by rw [hs]; ring,
      show ((ψ + s + n * (2 * π) : ℝ) : ℂ) * I = (ψ + s : ℝ) * I + n * (2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [← rayIndicator_add_eq ρ c ψ (abs_le.2 ⟨hs1.le, hs2⟩), harg, ← zsmul_eq_mul]
    simp only [rayIndicator, toIcoMod_add_zsmul]
    rw [hs]; ring_nf

/-- `b y / x ≤ b + d` for `0 < x ≤ y ≤ 1`, `|b| ≤ M` and `M (1/x − 1) < d`. -/
theorem div_mul_le_add {b M x y d : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy1 : y ≤ 1) (hb : |b| ≤ M)
    (hM : M * (1 / x - 1) < d) : b / x * y ≤ b + d := by
  have hy0 : 0 ≤ y / x - 1 := by rw [sub_nonneg, le_div_iff₀ hx, one_mul]; exact hxy
  have hy1' : y / x - 1 ≤ 1 / x - 1 := by gcongr
  have : b / x * y = b + b * (y / x - 1) := by field_simp; ring
  rw [this]
  have h1 : b * (y / x - 1) ≤ |b| * (y / x - 1) := mul_le_mul_of_nonneg_right (le_abs_self b) hy0
  have h2 : |b| * (y / x - 1) ≤ M * (1 / x - 1) := by
    have hb0 : 0 ≤ |b| := abs_nonneg b
    exact mul_le_mul hb hy1' hy0 (hb0.trans hb)
  linarith

/-- Choice of the window width: `η log (1/η) → 0`. -/
theorem exists_eta (CS : ℝ) {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d) :
    ∃ η, 0 < η ∧ η ≤ 1 ∧ CS * η * (Real.log (4 * Real.exp 1 / (σ * η)) + 32) < d := by
  set F : ℝ → ℝ := fun η ↦
    CS * (η * (Real.log (4 * Real.exp 1 / σ) + 32) - η * Real.log η) with hF
  have hFc : ContinuousAt F 0 := by
    have := Real.continuous_mul_log.continuousAt (x := 0)
    exact (continuousAt_const.mul ((continuousAt_id.mul continuousAt_const).sub this))
  have hF0 : F 0 < d := by
    simp only [hF, zero_mul, sub_self, mul_zero]; positivity
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), F η < d ∧ η ∈ Ioc 0 1 :=
    ((hFc.eventually_lt continuousAt_const hF0).filter_mono nhdsWithin_le_nhds).and
      (Ioc_mem_nhdsGT one_pos)
  obtain ⟨η, hηF, hη⟩ := hev.exists
  refine ⟨η, hη.1, hη.2, ?_⟩
  simp only [hF] at hηF
  rw [Real.log_div (by positivity) hσ.ne'] at hηF
  rw [Real.log_div (by positivity) (mul_pos hσ hη.1).ne', Real.log_mul hσ.ne' hη.1.ne']
  have : CS * η * (Real.log (4 * Real.exp 1) - (Real.log σ + Real.log η) + 32) =
      CS * (η * (Real.log (4 * Real.exp 1) - Real.log σ + 32) - η * Real.log η) := by ring
  rw [this]; exact hηF

/-- Choice of the comparison angle: `1 / cos (ρα) − 1 → 0` and `1 − cos α → 0`. -/
theorem exists_alpha (ρ M K : ℝ) {d₁ d₂ a : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ha : 0 < a) :
    ∃ α, M * (1 / Real.cos (ρ * α) - 1) < d₁ ∧ K * (1 - Real.cos α) < d₂ ∧ α ∈ Ioo 0 a ∧
      0 < α := by
  have h1 : ContinuousAt (fun α ↦ M * (1 / Real.cos (ρ * α) - 1)) 0 := by
    fun_prop (disch := simp)
  have h2 : ContinuousAt (fun α ↦ K * (1 - Real.cos α)) 0 := by
    fun_prop (disch := positivity)
  have e1 : (fun α ↦ M * (1 / Real.cos (ρ * α) - 1)) 0 < d₁ := by
    simp; positivity
  have e2 : (fun α ↦ K * (1 - Real.cos α)) 0 < d₂ := by
    simp; positivity
  have hev := ((h1.eventually_lt continuousAt_const e1).filter_mono nhdsWithin_le_nhds).and
    (((h2.eventually_lt continuousAt_const e2).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < a by positivity)))
  obtain ⟨α, h1, h2, h3⟩ := hev.exists
  exact ⟨α, h1, h2, h3, h3.1⟩

/-- **Levin's estimate near the zero ray, for one accuracy**: for `1 < ρ < 2`, zeros
`t_k e^{iψ}` of regular density and `ε > 0`, outside a set of disc density at most `ε`, near
the zero ray and for large `|z|`, `P(z) ≠ 0` and
`|log |P(z)| / |z|^ρ − h_ψ(arg z)| < ε`. This is the hypothesis `hnear` of
`K3Atoms.LevinCartan.single_ray_near_of_hasDiscDensityLE`. -/
theorem hnear_rayProduct {ρ c : ℝ} {t : ℕ → ℝ} (h : RegularDensity ρ c t) (hρ1 : 1 < ρ)
    (hρ2 : ρ < 2) (ψ : ℝ) :
    ∀ ε > 0, ∃ B, HasDiscDensityLE B ε ∧ ∃ δ > 0, ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ B →
      |Real.sin ((Complex.arg z - ψ) / 2)| < δ → rayProduct t ψ z ≠ 0 ∧
        |Real.log ‖rayProduct t ψ z‖ / ‖z‖ ^ ρ - rayIndicator ρ c ψ (Complex.arg z)| < ε := by
  intro ε hε
  have hρ0 : 0 < ρ := by linarith
  have hπ := Real.pi_pos
  set e := min ε 1 with he_def
  have he : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  have hc := h.density_nonneg
  set CS := 63 * c + 65 with hCS
  have hCS : 0 < CS := by positivity
  obtain ⟨CG, hCG0, hCG⟩ := exists_tsum_min_le h hρ0 hρ2
  set σ := e / 32 with hσ_def
  have hσ : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 / 4 := by rw [hσ_def]; linarith
  -- the window width `η`
  obtain ⟨η, hη, hη1, hηF⟩ := exists_eta CS hσ (show 0 < e / 8 by positivity)
  -- the comparison angle `α`
  set A0 := angInd ρ c 0 with hA0
  have hcontA : Continuous (angInd ρ c) := by unfold angInd; fun_prop
  obtain ⟨δ₀, hδ₀, hδ₀A⟩ := Metric.continuousAt_iff.1 (hcontA.continuousAt (x := 0)) (e / 8)
    (by positivity)
  obtain ⟨α, hαc, hαd, hαlt, hα0⟩ := exists_alpha ρ (|A0| + 1) (128 * CG / η ^ 2)
    (show 0 < e / 16 by positivity) (show 0 < e / 8 by positivity)
    (show (0 : ℝ) < min (π / 8) δ₀ by positivity)
  replace hαd : 128 * CG * (1 - Real.cos α) / η ^ 2 < e / 8 := by convert hαd using 1; ring
  have hα8 : α < π / 8 := hαlt.2.trans_le (min_le_left _ _)
  have hαδ : α < δ₀ := hαlt.2.trans_le (min_le_right _ _)
  have hA : ∀ u, |u| ≤ α → |angInd ρ c u - A0| < e / 8 := fun u hu ↦ by
    have := hδ₀A (x := u) (by rw [Real.dist_eq, sub_zero]; linarith)
    rwa [Real.dist_eq] at this
  have hρα : ρ * α < π / 4 := by nlinarith
  have hcosρα : 0 < Real.cos (ρ * α) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by linarith⟩
  -- the exceptional set
  obtain ⟨E, hE, hEprop⟩ := exists_exceptional h ψ hη hη1 hσ hσ1
  -- the upper bound
  set b := angInd ρ c α + e / 8 with hb
  obtain ⟨C, hC, hup⟩ := exists_norm_rayProduct_le h hρ1 hρ2 ψ hα0 hα8
    (b := b) (by rw [hb]; linarith)
  -- the off-ray limit at `ψ + α`
  have hsinα : Real.sin ((ψ + α - ψ) / 2) ≠ 0 := by
    rw [show (ψ + α - ψ) / 2 = α / 2 by ring]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hlimα := LevinSingleRay.tendsto_log_norm_rayProduct h hρ1 hρ2 hsinα
  rw [rayIndicator_add_eq ρ c ψ (by rw [abs_of_pos hα0]; linarith), abs_of_pos hα0] at hlimα
  have hlimC : Tendsto (fun r : ℝ ↦ Real.log C / r ^ ρ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hρ0)
  obtain ⟨X, hX0, hX⟩ := exists_count_sub_le h hρ2.le hη hη1
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 ((hlimα.eventually
    (lt_mem_nhds (show angInd ρ c α - e / 8 < angInd ρ c α by linarith))).and
    ((hlimC.eventually (gt_mem_nhds (show (0 : ℝ) < e / 8 by positivity))).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop (4 * X)))))
  refine ⟨E, hE.mono (by rw [hσ_def]; linarith), Real.sin (α / 2),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), R₀, fun z hz hzE hzδ ↦ ?_⟩
  obtain ⟨hRα, hRC, hR1, hRX⟩ := hR₀ ‖z‖ hz
  obtain ⟨s, hs, hzeq, hind⟩ := exists_angle ρ c ψ z hα0 (by linarith) hzδ
  set r := ‖z‖ with hr
  have hr0 : 0 < r := by linarith
  set q := 1 + η with hq
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := r) (y := q) hR1 hq1
  -- cosines
  have hsα : |s| ≤ α := hs.le
  have hcs : Real.cos α ≤ Real.cos s := by
    rw [← Real.cos_abs s]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) (by linarith) hsα
  have hcs0 : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have hcs1 : Real.cos s ≤ 1 := Real.cos_le_one s
  -- the lower bound
  have hBC := hEprop n z hzE
  rw [hzeq] at hBC
  obtain ⟨hP0, hlow⟩ := le_log_norm_rayProduct h hρ0 hρ2 ψ hη hη1 hσ ⟨hα0, by linarith⟩ hn1 hn2
    hcs hcs0 (hCG (2 * r) (by positivity)).1 hBC
  rw [← hzeq] at hP0 hlow
  set S := window t h.tendsto (q ^ n / q) (q ^ (n + 2)) with hS
  set Lg := Real.log (4 * Real.exp 1 / (σ * η)) with hLg
  have hLg0 : 0 ≤ Lg := by
    have hση : σ * η ≤ 1 / 4 := by
      have := mul_le_mul hσ1 hη1 hη.le (by norm_num); linarith
    have he1' := Real.add_one_le_exp (1 : ℝ)
    exact Real.log_nonneg ((one_le_div (by positivity)).2 (by linarith))
  have hrρ : 0 < r ^ ρ := by positivity
  -- the number of near zeros
  have hcard : (S.card : ℝ) ≤ CS * η * r ^ ρ := by
    have hqn : 0 < q ^ n := pow_pos hq0 n
    have hab : q ^ n / q ≤ q ^ (n + 2) :=
      (div_le_self hqn.le hq1.le).trans (pow_le_pow_right₀ hq1.le (by omega))
    have h1 := card_window_le h.tendsto hab
    have hq3 : q ^ (n + 2) = (1 + η) ^ 3 * (q ^ n / q) := by
      rw [← hq]; field_simp; ring
    have hXa : X ≤ q ^ n / q := by
      have : r < q ^ 2 * (q ^ n / q) := by
        rw [show q ^ 2 * (q ^ n / q) = q ^ (n + 1) by field_simp; ring]; exact hn2
      have hq4 : q ^ 2 ≤ 4 := by
        have := pow_le_pow_left₀ hq0.le (show q ≤ 2 by linarith) 2
        norm_num at this; exact this
      have := mul_le_mul_of_nonneg_right hq4 (div_pos hqn hq0).le
      linarith
    have h2 := hX (q ^ n / q) hXa
    rw [← hq3] at h2
    have h3 : (q ^ n / q) ^ ρ ≤ r ^ ρ := Real.rpow_le_rpow (by positivity)
      ((div_le_self hqn.le hq1.le).trans hn1) hρ0.le
    exact h1.trans (h2.trans (by gcongr))
  have hnear_loss : (S.card : ℝ) * (Lg + 32) ≤ e / 8 * r ^ ρ := by
    calc (S.card : ℝ) * (Lg + 32) ≤ CS * η * r ^ ρ * (Lg + 32) := by gcongr
      _ = CS * η * (Lg + 32) * r ^ ρ := by ring
      _ ≤ e / 8 * r ^ ρ := by gcongr
  have hfar_loss : 32 / η ^ 2 * (Real.cos s - Real.cos α) *
      ∑' k, min 1 ((2 * r / t k) ^ 2) ≤ e / 8 * r ^ ρ := by
    have h1 := (hCG (2 * r) (by positivity)).2
    have h2 : (2 * r) ^ ρ ≤ 4 * r ^ ρ := by
      rw [Real.mul_rpow (by norm_num) hr0.le]
      have : (2 : ℝ) ^ ρ ≤ 4 := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hρ2.le
        norm_num at this; exact this
      exact mul_le_mul_of_nonneg_right this hrρ.le
    have hm0 : 0 ≤ ∑' k, min 1 ((2 * r / t k) ^ 2) :=
      tsum_nonneg fun k ↦ le_min zero_le_one (sq_nonneg _)
    have hη2 : 0 < η ^ 2 := by positivity
    calc 32 / η ^ 2 * (Real.cos s - Real.cos α) * ∑' k, min 1 ((2 * r / t k) ^ 2)
        ≤ 32 / η ^ 2 * (1 - Real.cos α) * (CG * (4 * r ^ ρ)) := by
          have hca := Real.cos_le_one α
          have hfac : 0 ≤ 32 / η ^ 2 * (1 - Real.cos α) := by
            have : 0 ≤ 1 - Real.cos α := by linarith
            positivity
          calc 32 / η ^ 2 * (Real.cos s - Real.cos α) * ∑' k, min 1 ((2 * r / t k) ^ 2)
              ≤ 32 / η ^ 2 * (1 - Real.cos α) * ∑' k, min 1 ((2 * r / t k) ^ 2) := by
                gcongr
            _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hCG0))
                hfac
      _ = 128 * CG * (1 - Real.cos α) / η ^ 2 * r ^ ρ := by field_simp; ring
      _ ≤ e / 8 * r ^ ρ := by gcongr
  have hzα : (angInd ρ c α - e / 8) * r ^ ρ <
      Real.log ‖rayProduct t ψ (r * exp ((ψ + α : ℝ) * I))‖ := by
    rwa [lt_div_iff₀ hrρ] at hRα
  have hlower : (angInd ρ c α - 3 * e / 8) * r ^ ρ < Real.log ‖rayProduct t ψ z‖ := by
    linarith
  -- the upper bound
  have hupz := hup r hr0 s ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  rw [← hzeq] at hupz
  have hlogup : Real.log ‖rayProduct t ψ z‖ ≤
      Real.log C + r ^ ρ * (b / Real.cos (ρ * α) * Real.cos (ρ * s)) := by
    have := Real.log_le_log (norm_pos_iff.2 hP0) hupz
    rwa [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hcosρs : Real.cos (ρ * α) ≤ Real.cos (ρ * s) := by
    rw [← Real.cos_abs (ρ * s), abs_mul, abs_of_pos hρ0]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
      (mul_le_mul_of_nonneg_left hsα hρ0.le)
  have hb_abs : |b| ≤ |A0| + 1 := by
    have := hA α (abs_of_pos hα0).le
    rw [hb]
    calc |angInd ρ c α + e / 8| ≤ |angInd ρ c α| + e / 8 := by
          refine (abs_add_le _ _).trans ?_; rw [abs_of_pos (by positivity : 0 < e / 8)]
      _ ≤ |A0| + 1 := by
          have := abs_sub_abs_le_abs_sub (angInd ρ c α) A0
          linarith
  have hratio : b / Real.cos (ρ * α) * Real.cos (ρ * s) ≤ b + e / 16 :=
    div_mul_le_add hcosρα hcosρs (Real.cos_le_one _) hb_abs hαc
  have hlogC : Real.log C < e / 8 * r ^ ρ := by rwa [div_lt_iff₀ hrρ] at hRC
  have hupper : Real.log ‖rayProduct t ψ z‖ < (angInd ρ c α + 5 * e / 16) * r ^ ρ := by
    have := mul_le_mul_of_nonneg_left hratio hrρ.le
    rw [hb] at this
    linarith
  -- conclusion
  refine ⟨hP0, ?_⟩
  rw [hind, abs_sub_lt_iff]
  have hAs := hA |s| (by rw [abs_abs]; exact hsα)
  have hAα := hA α (abs_of_pos hα0).le
  rw [abs_lt] at hAs hAα
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hrρ]
    have := mul_le_mul_of_nonneg_right
      (show angInd ρ c α + 5 * e / 16 ≤ angInd ρ c |s| + ε by linarith) hrρ.le
    linarith
  · rw [sub_lt_comm, lt_div_iff₀ hrρ]
    have := mul_le_mul_of_nonneg_right
      (show angInd ρ c |s| - ε ≤ angInd ρ c α - 3 * e / 8 by linarith) hrρ.le
    linarith

end Near

/-! ### The field `single_ray_near` -/

/-- **Levin's single-ray theorem near the zero ray** (Levin, Ch. II–III: the lower bound for
canonical products outside a `C₀`-set, from the Boutroux–Cartan lemma): for `1 < ρ < 2` and zeros
`t_k e^{iψ}` of regular density `c r^ρ`, there is one `C₀`-set `E` such that near the zero ray
`log |P(z)| / |z|^ρ − h_ψ(arg z) → 0` as `|z| → ∞` outside `E` (with `P(z) ≠ 0` there). It was
the last cited input of `K3Atoms.DetTwoRay.single_ray`.

v3: lem:det-tworay, l. 5470; l. 5493–5499 -/
theorem single_ray_near : ∀ {ρ c : ℝ} {t : ℕ → ℝ}, 1 < ρ → ρ < 2 → RegularDensity ρ c t →
    ∀ ψ : ℝ, ∃ E, IsC0Set E ∧ ∀ ε > 0, ∃ δ > 0, ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ E →
      |Real.sin ((Complex.arg z - ψ) / 2)| < δ → rayProduct t ψ z ≠ 0 ∧
        |Real.log ‖rayProduct t ψ z‖ / ‖z‖ ^ ρ - rayIndicator ρ c ψ (Complex.arg z)| < ε :=
  fun hρ1 hρ2 h ψ ↦
    LevinCartan.single_ray_near_of_hasDiscDensityLE hρ1 hρ2 h ψ (hnear_rayProduct h hρ1 hρ2 ψ)

section Check

open Complex

/-- The statement in the form `K3Atoms.DetTwoRay.single_ray` uses (with the opens of
`K3Atoms.DetTwoRay`). -/
example : ∀ {ρ c : ℝ} {t : ℕ → ℝ}, 1 < ρ → ρ < 2 → RegularDensity ρ c t → ∀ ψ : ℝ,
    ∃ E, IsC0Set E ∧ ∀ ε > 0, ∃ δ > 0, ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ E →
      |Real.sin ((arg z - ψ) / 2)| < δ → rayProduct t ψ z ≠ 0 ∧
        |Real.log ‖rayProduct t ψ z‖ / ‖z‖ ^ ρ - rayIndicator ρ c ψ (arg z)| < ε :=
  single_ray_near

end Check


end K3Atoms.LevinNear
