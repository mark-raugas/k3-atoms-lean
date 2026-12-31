module

public import Mathlib
public import K3Atoms.DetLG

/-!
# The Liouville–Green theorem on a line (Volterra equation and Olver's bounds)

Proves `K3Atoms.DetLG.VolterraLG`, the first-order Liouville–Green theorem with reference
points at `±∞` used in Step 3 of the proof of Theorem `thm:det-lg` (v3,
App. `app:det-lg`), which supports the leading-order form of `(H_WKB)` behind
Prop. `prop:det-log2` and Cor. `cor:det-golden` of arXiv:2608.12191 (v3).

For `ψ : ℝ → ℂ` continuous and integrable and `Re u > 0`, the equation
`𝒲'' = (u² + ψ)𝒲` has solutions `W₀ = e^{−ut}(1 + ε₀)` and `W₂ = e^{ut}(1 + ε₂)` with
`|ε₀|, |u|^{−1}|ε₀′| ≤ e^{V₊(t)/|u|} − 1` and `|ε₂|, |u|^{−1}|ε₂′| ≤ e^{V₋(t)/|u|} − 1`
(Olver, *Asymptotics and Special Functions*, Ch. 6, Thm. 2.1 and §11).

## Proof

* **Abstract Volterra lemma** (`exists_volterra_fixed`): for a continuous kernel `k(t, s)`
  bounded by `κ` and vanishing for `s ≤ t`, the Neumann series `Σ yₙ` of
  `y = 1 + ∫ k(t, s)ψ(s)y(s) ds` converges, with `|yₙ(t)| ≤ (κV₊(t))ⁿ/n!`
  (`norm_neumann_le`, from `∫_t^∞ |ψ| V₊ⁿ = V₊(t)^{n+1}/(n+1)`); so `ε = y − 1` is a continuous
  fixed point with `|ε| ≤ e^{κV₊} − 1`.
* **The Liouville–Green kernel** `k(t, s) = (2u)^{−1}(1 − e^{−2u(s−t)⁺})`, bounded by
  `|u|^{−1}` when `Re u > 0` (`isVolterraKernel_lgKernel`). Splitting the integral,
  `ε(t) = (2u)^{−1}(∫_t^∞ g − e^{2ut}∫_t^∞ e^{−2us}g)` with `g = ψ(1 + ε)`, so
  `ε′ = −∫_t^∞ e^{−2u(s−t)}g` and `ε″ = 2uε′ + g`: `W₀ = e^{−ut}(1 + ε)` solves the equation,
  and `|ε′| ≤ ∫_t^∞ |ψ|e^{V₊/|u|} = |u|(e^{V₊(t)/|u|} − 1)` (`exists_lgHalf`).
* **Reflection** `t ↦ −t` gives `W₂` (`volterraLG`).

## Main results

* `exists_volterra_fixed`: the abstract Volterra lemma on `[t, ∞)` with the Picard bound;
* `exists_lgHalf`: the solution recessive at `+∞` with Olver's bounds;
* `volterraLG`: `VolterraLG` holds.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 6, Thm. 2.1, §§10–11
* arXiv:2608.12191 (v3), Prop. `prop:det-log2`; App. `app:det-lg`
-/

@[expose] public section

namespace K3Atoms.DetLG

open Complex Filter Topology MeasureTheory Set

/-! ### The tail `V₊` of the error-control function -/

section Tail

variable {ψ : ℝ → ℂ}

theorem tailR_eq (hψ : Integrable ψ) (t : ℝ) :
    tailR ψ t = totalVar ψ - tailL ψ 0 - ∫ s in (0 : ℝ)..t, ‖ψ s‖ := by
  have h1 := tailL_add_tailR hψ t
  have h2 : tailL ψ t - tailL ψ 0 = ∫ s in (0 : ℝ)..t, ‖ψ s‖ :=
    intervalIntegral.integral_Iic_sub_Iic hψ.norm.integrableOn hψ.norm.integrableOn
  linarith

theorem tailR_le_totalVar (hψ : Integrable ψ) (t : ℝ) : tailR ψ t ≤ totalVar ψ := by
  have := tailL_add_tailR hψ t
  have := tailL_nonneg ψ t
  linarith

/-- `V₊′ = −|ψ|`. -/
theorem hasDerivAt_tailR (hψc : Continuous ψ) (hψ : Integrable ψ) (t : ℝ) :
    HasDerivAt (tailR ψ) (-‖ψ t‖) t := by
  have h := intervalIntegral.integral_hasDerivAt_right (f := fun s ↦ ‖ψ s‖) (a := 0) (b := t)
    (hψc.norm.intervalIntegrable _ _) (hψc.norm.stronglyMeasurableAtFilter _ _)
    hψc.norm.continuousAt
  have e : tailR ψ = fun t ↦ totalVar ψ - tailL ψ 0 - ∫ s in (0 : ℝ)..t, ‖ψ s‖ :=
    funext (tailR_eq hψ)
  rw [e]
  exact h.const_sub _

theorem continuous_tailR (hψc : Continuous ψ) (hψ : Integrable ψ) : Continuous (tailR ψ) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_tailR hψc hψ t).continuousAt

/-- `V₊(t) → 0` as `t → +∞`. -/
theorem tendsto_tailR (hψ : Integrable ψ) : Tendsto (tailR ψ) atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi (f := fun s ↦ ‖ψ s‖) 0 hψ.norm.integrableOn
    tendsto_id
  have h0 := tailL_add_tailR hψ 0
  have e : tailR ψ = fun t ↦ totalVar ψ - tailL ψ 0 - ∫ s in (0 : ℝ)..t, ‖ψ s‖ :=
    funext (tailR_eq hψ)
  have h0' : totalVar ψ - tailL ψ 0 - tailR ψ 0 = 0 := by linarith
  have h' : Tendsto (fun t ↦ totalVar ψ - tailL ψ 0 - ∫ s in (0 : ℝ)..t, ‖ψ s‖) atTop
      (𝓝 (totalVar ψ - tailL ψ 0 - tailR ψ 0)) := tendsto_const_nhds.sub h
  rw [h0'] at h'
  rw [e]
  exact h'

theorem integrable_norm_mul_comp_tailR (hψc : Continuous ψ) (hψ : Integrable ψ) {g : ℝ → ℝ}
    (hg : Continuous g) : Integrable fun s ↦ ‖ψ s‖ * g (tailR ψ s) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := totalVar ψ)).exists_bound_of_continuousOn
    hg.continuousOn
  refine hψ.norm.mul_bdd (hg.comp (continuous_tailR hψc hψ)).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ hM _ ⟨tailR_nonneg ψ s, tailR_le_totalVar hψ s⟩)

/-- **Integration against `|ψ|` through `V₊`**: if `G′ = g`, then
`∫_t^∞ |ψ(s)| g(V₊(s)) ds = G(V₊(t)) − G(0)`. -/
theorem integral_Ioi_norm_mul_comp_tailR (hψc : Continuous ψ) (hψ : Integrable ψ)
    {G g : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (g x) x) (hg : Continuous g) (t : ℝ) :
    ∫ s in Ioi t, ‖ψ s‖ * g (tailR ψ s) = G (tailR ψ t) - G 0 := by
  have hd : ∀ x, HasDerivAt (fun s ↦ -G (tailR ψ s)) (‖ψ x‖ * g (tailR ψ x)) x := by
    intro x
    exact ((hG (tailR ψ x)).comp x (hasDerivAt_tailR hψc hψ x)).neg.congr_deriv (by ring)
  have hc : Continuous fun s ↦ -G (tailR ψ s) :=
    continuous_iff_continuousAt.2 fun x ↦ (hd x).continuousAt
  have hlim : Tendsto (fun s ↦ -G (tailR ψ s)) atTop (𝓝 (-G 0)) :=
    ((hG 0).continuousAt.tendsto.comp (tendsto_tailR hψ)).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt (fun x _ ↦ hd x)
    (integrable_norm_mul_comp_tailR hψc hψ hg).integrableOn hlim]
  ring

end Tail

/-! ### The abstract Volterra lemma on `[t, ∞)` -/

section Volterra

/-- A Volterra kernel on `ℝ` with bound `κ`: continuous, `|k(t, s)| ≤ κ`, and `k(t, s) = 0`
for `s ≤ t` (so that `∫_ℝ k(t, s) f(s) ds = ∫_t^∞ k(t, s) f(s) ds`). -/
structure IsVolterraKernel (k : ℝ → ℝ → ℂ) (κ : ℝ) : Prop where
  cont : Continuous (Function.uncurry k)
  bound : ∀ t s, ‖k t s‖ ≤ κ
  vanish : ∀ t s, s ≤ t → k t s = 0

/-- The Volterra operator `(Tg)(t) = ∫ k(t, s)ψ(s)g(s) ds`. -/
noncomputable def volterraOp (k : ℝ → ℝ → ℂ) (ψ : ℝ → ℂ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s, k t s * (ψ s * g s)

/-- The terms of the Neumann series: `y₀ = 1`, `y_{n+1} = T yₙ`. -/
noncomputable def neumann (k : ℝ → ℝ → ℂ) (ψ : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ ↦ 1
  | n + 1 => volterraOp k ψ (neumann k ψ n)

variable {k : ℝ → ℝ → ℂ} {κ : ℝ} {ψ : ℝ → ℂ}

theorem IsVolterraKernel.nonneg (hk : IsVolterraKernel k κ) : 0 ≤ κ :=
  (norm_nonneg _).trans (hk.bound 0 0)

theorem IsVolterraKernel.continuous_left (hk : IsVolterraKernel k κ) (s : ℝ) :
    Continuous fun t ↦ k t s :=
  hk.cont.comp (continuous_id.prodMk continuous_const)

theorem IsVolterraKernel.continuous_right (hk : IsVolterraKernel k κ) (t : ℝ) :
    Continuous fun s ↦ k t s :=
  hk.cont.comp (continuous_const.prodMk continuous_id)

theorem IsVolterraKernel.aestronglyMeasurable (hk : IsVolterraKernel k κ) (hψ : Integrable ψ)
    {g : ℝ → ℂ} (hg : Continuous g) (t : ℝ) :
    AEStronglyMeasurable (fun s ↦ k t s * (ψ s * g s)) volume :=
  (hk.continuous_right t).aestronglyMeasurable.mul
    (hψ.aestronglyMeasurable.mul hg.aestronglyMeasurable)

theorem IsVolterraKernel.norm_le (hk : IsVolterraKernel k κ) {g : ℝ → ℂ} {B : ℝ}
    (hgb : ∀ s, ‖g s‖ ≤ B) (t s : ℝ) : ‖k t s * (ψ s * g s)‖ ≤ κ * (‖ψ s‖ * B) := by
  rw [norm_mul, norm_mul]
  gcongr
  · exact hk.nonneg
  · exact hk.bound t s
  · exact hgb s

theorem IsVolterraKernel.integrable (hk : IsVolterraKernel k κ) (hψ : Integrable ψ)
    {g : ℝ → ℂ} (hg : Continuous g) {B : ℝ} (hgb : ∀ s, ‖g s‖ ≤ B) (t : ℝ) :
    Integrable fun s ↦ k t s * (ψ s * g s) :=
  Integrable.mono' ((hψ.norm.mul_const B).const_mul κ) (hk.aestronglyMeasurable hψ hg t)
    (Eventually.of_forall (hk.norm_le hgb t))

/-- The Volterra operator maps bounded continuous functions to continuous functions. -/
theorem IsVolterraKernel.continuous_volterraOp (hk : IsVolterraKernel k κ) (hψ : Integrable ψ)
    {g : ℝ → ℂ} (hg : Continuous g) {B : ℝ} (hgb : ∀ s, ‖g s‖ ≤ B) :
    Continuous (volterraOp k ψ g) :=
  continuous_of_dominated (fun t ↦ hk.aestronglyMeasurable hψ hg t)
    (fun t ↦ Eventually.of_forall (hk.norm_le hgb t)) ((hψ.norm.mul_const B).const_mul κ)
    (Eventually.of_forall fun s ↦ (hk.continuous_left s).mul continuous_const)

/-- `∫_ℝ k(t, s) f(s) ds = ∫_t^∞ k(t, s) f(s) ds`. -/
theorem IsVolterraKernel.volterraOp_eq (hk : IsVolterraKernel k κ) (g : ℝ → ℂ) (t : ℝ) :
    volterraOp k ψ g t = ∫ s in Ioi t, k t s * (ψ s * g s) := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_).symm
  rw [hk.vanish t s (not_lt.1 hs), zero_mul]

/-- The Picard step: if `|g| ≤ c · φ(V₊)` with `φ = G′`, then
`|Tg(t)| ≤ κc(G(V₊(t)) − G(0))`. -/
theorem IsVolterraKernel.norm_volterraOp_le (hk : IsVolterraKernel k κ) (hψc : Continuous ψ)
    (hψ : Integrable ψ) {g : ℝ → ℂ} {G φ : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (φ x) x)
    (hφ : Continuous φ) (hgb : ∀ s, ‖g s‖ ≤ φ (tailR ψ s)) (t : ℝ) :
    ‖volterraOp k ψ g t‖ ≤ κ * (G (tailR ψ t) - G 0) := by
  rw [hk.volterraOp_eq, ← integral_Ioi_norm_mul_comp_tailR hψc hψ hG hφ, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrable_norm_mul_comp_tailR hψc hψ hφ).integrableOn.const_mul κ)
    (Eventually.of_forall fun s ↦ ?_)
  rw [norm_mul, norm_mul]
  gcongr
  · exact hk.nonneg
  · exact hk.bound t s
  · exact hgb s

theorem hasDerivAt_pow_succ_div_factorial (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c ^ n * x ^ (n + 1) / (n + 1).factorial)
      ((c * x) ^ n / n.factorial) x := by
  refine (((hasDerivAt_pow (n + 1) x).const_mul (c ^ n)).div_const
    ((n + 1).factorial : ℝ)).congr_deriv ?_
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- **The Picard bound**: `yₙ` is continuous and `|yₙ(t)| ≤ (κV₊(t))ⁿ/n!`. -/
theorem IsVolterraKernel.neumann_spec (hk : IsVolterraKernel k κ) (hψc : Continuous ψ)
    (hψ : Integrable ψ) (n : ℕ) :
    Continuous (neumann k ψ n) ∧
      ∀ t, ‖neumann k ψ n t‖ ≤ (κ * tailR ψ t) ^ n / n.factorial := by
  induction n with
  | zero => exact ⟨continuous_const, fun t ↦ by simp [neumann]⟩
  | succ n ih =>
    obtain ⟨hc, hb⟩ := ih
    have hB : ∀ s, ‖neumann k ψ n s‖ ≤ (κ * totalVar ψ) ^ n / n.factorial := fun s ↦
      (hb s).trans (by
        gcongr
        · exact mul_nonneg hk.nonneg (tailR_nonneg ψ s)
        · exact hk.nonneg
        · exact tailR_le_totalVar hψ s)
    refine ⟨hk.continuous_volterraOp hψ hc hB, fun t ↦ ?_⟩
    have h := hk.norm_volterraOp_le hψc hψ (g := neumann k ψ n)
      (hasDerivAt_pow_succ_div_factorial κ n) (by fun_prop) hb t
    simp only [neumann]
    refine h.trans (le_of_eq ?_)
    simp only [zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, sub_zero]
    ring

theorem hasSum_pow_div_factorial_exp (x : ℝ) :
    HasSum (fun n ↦ x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial x).hasSum

theorem hasSum_pow_succ_div_factorial_exp (x : ℝ) :
    HasSum (fun n ↦ x ^ (n + 1) / (n + 1).factorial) (Real.exp x - 1) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_pow_div_factorial_exp x)
  simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using h

/-- **The abstract Volterra lemma on `[t, ∞)`** (Olver, Ch. 6, Thm. 10.1, in the form used in
Step 3 of the proof of Theorem `thm:det-lg`, v3, App. `app:det-lg`): for a Volterra
kernel bounded by `κ` and `ψ` continuous and integrable, the equation
`ε(t) = ∫_t^∞ k(t, s)ψ(s)(1 + ε(s)) ds` has a continuous solution with
`|ε(t)| ≤ e^{κV₊(t)} − 1`, given by the Neumann series.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem IsVolterraKernel.exists_fixed (hk : IsVolterraKernel k κ) (hψc : Continuous ψ)
    (hψ : Integrable ψ) :
    ∃ ε : ℝ → ℂ, Continuous ε ∧ (∀ t, ε t = volterraOp k ψ (fun s ↦ 1 + ε s) t) ∧
      ∀ t, ‖ε t‖ ≤ Real.exp (κ * tailR ψ t) - 1 := by
  have hspec := hk.neumann_spec hψc hψ
  have hB : ∀ n s, ‖neumann k ψ n s‖ ≤ (κ * totalVar ψ) ^ n / n.factorial := fun n s ↦
    ((hspec n).2 s).trans (by
      gcongr
      · exact mul_nonneg hk.nonneg (tailR_nonneg ψ s)
      · exact hk.nonneg
      · exact tailR_le_totalVar hψ s)
  have hsumm := Real.summable_pow_div_factorial (κ * totalVar ψ)
  have hs : ∀ t, ∃ y, HasSum (fun n ↦ neumann k ψ n t) y := fun t ↦
    ⟨_, (Summable.of_norm_bounded hsumm (fun n ↦ hB n t)).hasSum⟩
  choose Y hY using hs
  have hYc : Continuous Y := by
    have : Y = fun t ↦ ∑' n, neumann k ψ n t := funext fun t ↦ (hY t).tsum_eq.symm
    rw [this]
    exact continuous_tsum (fun n ↦ (hspec n).1) hsumm hB
  have hT : ∀ t, HasSum (fun n ↦ neumann k ψ (n + 1) t) (volterraOp k ψ Y t) := by
    intro t
    exact hasSum_integral_of_dominated_convergence
      (fun n s ↦ κ * (‖ψ s‖ * ((κ * totalVar ψ) ^ n / n.factorial)))
      (fun n ↦ hk.aestronglyMeasurable hψ (hspec n).1 t)
      (fun n ↦ Eventually.of_forall (hk.norm_le (hB n) t))
      (Eventually.of_forall fun s ↦ (hsumm.mul_left _).mul_left _)
      (by simp_rw [tsum_mul_left]; exact (hψ.norm.mul_const _).const_mul _)
      (Eventually.of_forall fun s ↦ by simpa [mul_assoc] using (hY s).mul_left (k t s * ψ s))
  have hY1 : ∀ t, HasSum (fun n ↦ neumann k ψ (n + 1) t) (Y t - 1) := fun t ↦ by
    have := (hasSum_nat_add_iff' 1).2 (hY t)
    simpa [neumann] using this
  refine ⟨fun t ↦ Y t - 1, hYc.sub continuous_const, fun t ↦ ?_, fun t ↦ ?_⟩
  · have : (fun s ↦ 1 + (Y s - 1)) = Y := by funext s; ring
    simp only [this]
    exact (hY1 t).unique (hT t)
  · exact (hY1 t).norm_le_of_bounded (hasSum_pow_succ_div_factorial_exp _)
      (fun n ↦ (hspec (n + 1)).2 t)

end Volterra

/-! ### The Liouville–Green kernel -/

section Kernel

/-- The Liouville–Green kernel `k(t, s) = (2u)^{−1}(1 − e^{−2u(s−t)⁺})`; for `s > t` it is the
kernel `(2u)^{−1}(1 − e^{−2u(s−t)})` of Step 3 of the proof of Theorem `thm:det-lg` (v3, App.
`app:det-lg`), and it vanishes for `s ≤ t`.

v3: beyond (cf. thm:det-lg, l. 6978) -/
noncomputable def lgKernel (u : ℂ) (t s : ℝ) : ℂ :=
  (1 - exp (-(2 * u) * ((max (s - t) 0 : ℝ) : ℂ))) / (2 * u)

theorem norm_exp_neg_two_mul_le {u : ℂ} (hu : 0 < u.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖exp (-(2 * u) * (x : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [neg_mul, neg_re, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero,
    sub_zero, zero_mul]
  nlinarith

/-- **`|k| ≤ |u|^{−1}` for `Re u > 0`**: the Liouville–Green kernel is a Volterra kernel. -/
theorem isVolterraKernel_lgKernel {u : ℂ} (hu : 0 < u.re) :
    IsVolterraKernel (lgKernel u) ‖u‖⁻¹ where
  cont := by
    show Continuous fun p : ℝ × ℝ ↦ lgKernel u p.1 p.2
    unfold lgKernel
    fun_prop
  bound t s := by
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
    have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
    unfold lgKernel
    rw [norm_div, norm_mul, Complex.norm_two, div_le_iff₀ (by positivity)]
    calc ‖1 - exp (-(2 * u) * ((max (s - t) 0 : ℝ) : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖exp (-(2 * u) * ((max (s - t) 0 : ℝ) : ℂ))‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          rw [norm_one]
          gcongr
          exact norm_exp_neg_two_mul_le hu (le_max_right _ _)
      _ = ‖u‖⁻¹ * (2 * ‖u‖) := by field_simp; ring
  vanish t s h := by
    unfold lgKernel
    rw [max_eq_right (by linarith)]
    simp

end Kernel

/-! ### The solution recessive at `+∞` -/

section Half

/-- **Half of a Liouville–Green pair**: a solution `W = e^{−ut}(1 + ε)` of
`𝒲'' = (u² + ψ)𝒲`, recessive at `+∞`, with `ε → 0` at `+∞` and Olver's bounds
`|ε|, |u|^{−1}|ε′| ≤ e^{V₊/|u|} − 1`, where `ε′ = (W′ + uW)e^{ut}`. -/
structure LGHalf (ψ : ℝ → ℂ) (u : ℂ) where
  /-- The solution. -/
  W : ℝ → ℂ
  /-- Its derivative. -/
  W' : ℝ → ℂ
  hasDerivAt_W : ∀ t, HasDerivAt W (W' t) t
  hasDerivAt_W' : ∀ t, HasDerivAt W' ((u ^ 2 + ψ t) * W t) t
  tendsto : Tendsto (fun t : ℝ ↦ W t * exp (u * t) - 1) atTop (𝓝 0)
  bound : ∀ t : ℝ, ‖W t * exp (u * t) - 1‖ ≤ Real.exp (tailR ψ t / ‖u‖) - 1
  bound' : ∀ t : ℝ,
    ‖(W' t + u * W t) * exp (u * t)‖ ≤ ‖u‖ * (Real.exp (tailR ψ t / ‖u‖) - 1)

/-- FTC for a tail integral: `d/dt ∫_t^∞ h = −h(t)`. -/
theorem hasDerivAt_integral_Ioi {h : ℝ → ℂ} (hc : Continuous h)
    (hi : ∀ a, IntegrableOn h (Ioi a)) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in Ioi x, h s) (-h t) t := by
  have e : (fun x ↦ ∫ s in Ioi x, h s) =
      fun x ↦ (∫ s in Ioi 0, h s) - ∫ s in (0 : ℝ)..x, h s := by
    funext x
    rw [← intervalIntegral.integral_interval_add_Ioi (hi 0) (hi x)]
    ring
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_sub _

theorem hasDerivAt_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ exp (c * x)) (exp (c * t) * c) t := by
  have := ((hasDerivAt_id (t : ℂ)).const_mul c).comp_ofReal (z := t)
  simpa using this.cexp

/-- **The solution recessive at `+∞`** (Olver, Ch. 6, Thm. 2.1 and §11, with the reference point
at `+∞`; Step 3 of the proof of Theorem `thm:det-lg`, v3, App. `app:det-lg`):
`W = e^{−ut}(1 + ε)` with `ε` the fixed point of the Volterra equation with the
Liouville–Green kernel, `ε′ = −∫_t^∞ e^{−2u(s−t)}ψ(1 + ε)`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem exists_lgHalf {ψ : ℝ → ℂ} (hψc : Continuous ψ) (hψ : Integrable ψ) {u : ℂ}
    (hu : 0 < u.re) : Nonempty (LGHalf ψ u) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hk := isVolterraKernel_lgKernel hu
  obtain ⟨ε, hεc, hεeq, hεb⟩ := hk.exists_fixed hψc hψ
  have hεb' : ∀ t, ‖ε t‖ ≤ Real.exp (tailR ψ t / ‖u‖) - 1 := fun t ↦ by
    rw [div_eq_inv_mul]; exact hεb t
  have h1ε : ∀ s, ‖1 + ε s‖ ≤ Real.exp (tailR ψ s / ‖u‖) := fun s ↦
    (norm_add_le _ _).trans (by rw [norm_one]; linarith [hεb' s])
  have h1εB : ∀ s, ‖1 + ε s‖ ≤ Real.exp (totalVar ψ / ‖u‖) := fun s ↦
    (h1ε s).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (tailR_le_totalVar hψ s)
      hu'.le))
  set g : ℝ → ℂ := fun s ↦ ψ s * (1 + ε s) with hg
  have hgc : Continuous g := hψc.mul (continuous_const.add hεc)
  have hgi : Integrable g :=
    hψ.mul_bdd (continuous_const.add hεc).aestronglyMeasurable (Eventually.of_forall h1εB)
  have hEc : Continuous fun s : ℝ ↦ exp (-(2 * u) * s) * g s := by fun_prop
  have hEi : ∀ a, IntegrableOn (fun s : ℝ ↦ exp (-(2 * u) * s) * g s) (Ioi a) := by
    intro a
    refine Integrable.bdd_mul (c := Real.exp (-(2 * u.re) * a)) hgi.integrableOn
      (by fun_prop : Continuous fun s : ℝ ↦ exp (-(2 * u) * s)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [neg_mul, neg_re, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero,
      sub_zero, zero_mul]
    have : a < s := hs
    nlinarith
  set A : ℝ → ℂ := fun t ↦ ∫ s in Ioi t, g s with hA
  set C : ℝ → ℂ := fun t ↦ ∫ s in Ioi t, exp (-(2 * u) * s) * g s with hC
  have hform : ∀ t, ε t = (2 * u)⁻¹ * (A t - exp (2 * u * t) * C t) := by
    intro t
    rw [hεeq t, hk.volterraOp_eq]
    have heq : EqOn (fun s ↦ lgKernel u t s * (ψ s * (1 + ε s)))
        (fun s ↦ (2 * u)⁻¹ * (g s - exp (2 * u * t) * (exp (-(2 * u) * s) * g s))) (Ioi t) := by
      intro s hs
      have hts : t < s := hs
      simp only [lgKernel, hg]
      rw [max_eq_left (by linarith)]
      have he : exp (-(2 * u) * ((s - t : ℝ) : ℂ)) = exp (2 * u * t) * exp (-(2 * u) * s) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_sub hgi.integrableOn ((hEi t).const_mul _), integral_const_mul]
  have hAd : ∀ t, HasDerivAt A (-g t) t := hasDerivAt_integral_Ioi hgc fun _ ↦ hgi.integrableOn
  have hCd : ∀ t : ℝ, HasDerivAt C (-(exp (-(2 * u) * t) * g t)) t :=
    hasDerivAt_integral_Ioi hEc hEi
  have hE : ∀ t : ℝ, exp (2 * u * t) * exp (-(2 * u) * t) = 1 := fun t ↦ by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hinv : 2 * u * (2 * u)⁻¹ = 1 := mul_inv_cancel₀ (by simpa using hu0)
  set εd : ℝ → ℂ := fun t ↦ -(exp (2 * u * t) * C t) with hεd
  have hε' : ∀ t, HasDerivAt ε (εd t) t := by
    intro t
    have e : ε = fun t ↦ (2 * u)⁻¹ * (A t - exp (2 * u * t) * C t) := funext hform
    rw [e]
    refine (((hAd t).sub ((hasDerivAt_cexp_mul (2 * u) t).mul (hCd t))).const_mul
      (2 * u)⁻¹).congr_deriv ?_
    simp only [hεd]
    linear_combination (-(exp (2 * u * t) * C t)) * hinv + ((2 * u)⁻¹ * g t) * hE t
  have hεd' : ∀ t, HasDerivAt εd (2 * u * εd t + g t) t := by
    intro t
    refine ((hasDerivAt_cexp_mul (2 * u) t).mul (hCd t)).neg.congr_deriv ?_
    simp only [hεd]
    linear_combination (g t) * hE t
  have hEm : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ exp (-(u * x))) (exp (-(u * t)) * (-u)) t := by
    intro t
    have := (((hasDerivAt_id (t : ℂ)).const_mul u).neg).comp_ofReal (z := t)
    simpa using this.cexp
  have hEu : ∀ t : ℝ, exp (-(u * t)) * exp (u * t) = 1 := fun t ↦ by
    rw [← Complex.exp_add]; simp
  have hlim : Tendsto ε atTop (𝓝 0) := by
    refine squeeze_zero_norm hεb' ?_
    have h0 : Tendsto (fun t ↦ tailR ψ t / ‖u‖) atTop (𝓝 0) := by
      simpa using (tendsto_tailR hψ).div_const ‖u‖
    have := ((Real.continuous_exp.tendsto 0).comp h0).sub_const 1
    simpa using this
  have hεdb : ∀ t, ‖εd t‖ ≤ ‖u‖ * (Real.exp (tailR ψ t / ‖u‖) - 1) := by
    intro t
    have hGd : ∀ x, HasDerivAt (fun x ↦ ‖u‖ * Real.exp (x / ‖u‖)) (Real.exp (x / ‖u‖)) x := by
      intro x
      refine (((hasDerivAt_id x).div_const ‖u‖).exp.const_mul ‖u‖).congr_deriv ?_
      simp only [id]
      field_simp
    have hI := integral_Ioi_norm_mul_comp_tailR hψc hψ hGd (by fun_prop) t
    simp only [zero_div, Real.exp_zero, mul_one] at hI
    have e : εd t = -∫ s in Ioi t, exp (2 * u * t) * (exp (-(2 * u) * s) * g s) := by
      rw [integral_const_mul]
    rw [e, norm_neg, mul_sub, mul_one, ← hI]
    refine norm_integral_le_of_norm_le
      (integrable_norm_mul_comp_tailR hψc hψ (g := fun x ↦ Real.exp (x / ‖u‖))
        (by fun_prop)).integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have hts : t < s := hs
    have he : exp (2 * u * t) * exp (-(2 * u) * s) = exp (-(2 * u) * ((s - t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← mul_assoc, he, norm_mul, hg]
    simp only
    rw [norm_mul]
    calc ‖exp (-(2 * u) * ((s - t : ℝ) : ℂ))‖ * (‖ψ s‖ * ‖1 + ε s‖)
        ≤ 1 * (‖ψ s‖ * Real.exp (tailR ψ s / ‖u‖)) := by
          gcongr
          · exact norm_exp_neg_two_mul_le hu (by linarith)
          · exact h1ε s
      _ = ‖ψ s‖ * Real.exp (tailR ψ s / ‖u‖) := one_mul _
  refine ⟨{
    W := fun t ↦ exp (-(u * t)) * (1 + ε t)
    W' := fun t ↦ exp (-(u * t)) * (εd t - u * (1 + ε t))
    hasDerivAt_W := fun t ↦ ((hEm t).mul ((hε' t).const_add 1)).congr_deriv (by ring)
    hasDerivAt_W' := fun t ↦ ((hEm t).mul ((hεd' t).sub
      (((hε' t).const_add 1).const_mul u))).congr_deriv (by simp only [hg, Pi.sub_apply]; ring)
    tendsto := ?_
    bound := ?_
    bound' := ?_ }⟩
  · have e : (fun t : ℝ ↦ exp (-(u * t)) * (1 + ε t) * exp (u * t) - 1) = ε := by
      funext t
      linear_combination (1 + ε t) * hEu t
    rw [e]
    exact hlim
  · intro t
    have e : exp (-(u * t)) * (1 + ε t) * exp (u * t) - 1 = ε t := by
      linear_combination (1 + ε t) * hEu t
    rw [e]
    exact hεb' t
  · intro t
    have e : (exp (-(u * t)) * (εd t - u * (1 + ε t)) + u * (exp (-(u * t)) * (1 + ε t))) *
        exp (u * t) = εd t := by
      linear_combination (εd t) * hEu t
    rw [e]
    exact hεdb t

end Half

/-! ### The theorem -/

/-- **The first-order Liouville–Green theorem on a line** (Olver, *Asymptotics and Special
Functions*, Ch. 6, Thm. 2.1 and §11; Step 3 of the proof of Theorem `thm:det-lg`, v3, App.
`app:det-lg`): `VolterraLG` holds. The solution recessive at `−∞` is obtained from `exists_lgHalf`
for `ψ(−t)` by the reflection `t ↦ −t`, which maps `V₊` to `V₋`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem volterraLG : VolterraLG := by
  intro ψ hψc hψ u hu
  obtain ⟨P⟩ := exists_lgHalf hψc hψ hu
  obtain ⟨Q⟩ := exists_lgHalf (ψ := fun t ↦ ψ (-t)) (hψc.comp continuous_neg) hψ.comp_neg hu
  have htail : ∀ t, tailR (fun t ↦ ψ (-t)) (-t) = tailL ψ t := fun t ↦ by
    unfold tailR tailL
    rw [integral_comp_neg_Ioi (-t) (fun s ↦ ‖ψ s‖), neg_neg]
  have hexp : ∀ t : ℝ, exp (u * ((-t : ℝ) : ℂ)) = exp (-(u * t)) := fun t ↦ by
    congr 1; push_cast; ring
  have hd : ∀ t, HasDerivAt (fun x ↦ Q.W (-x)) (-Q.W' (-t)) t := fun t ↦
    ((Q.hasDerivAt_W (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
  have hd' : ∀ t, HasDerivAt (fun x ↦ -Q.W' (-x)) ((u ^ 2 + ψ t) * Q.W (-t)) t := fun t ↦
    ((Q.hasDerivAt_W' (-t)).scomp t (hasDerivAt_neg t)).neg.congr_deriv (by simp)
  refine ⟨{
    W₀ := P.W
    W₀' := P.W'
    W₂ := fun t ↦ Q.W (-t)
    W₂' := fun t ↦ -Q.W' (-t)
    hasDerivAt_W₀ := P.hasDerivAt_W
    hasDerivAt_W₀' := P.hasDerivAt_W'
    hasDerivAt_W₂ := hd
    hasDerivAt_W₂' := hd'
    tendsto₀ := P.tendsto
    tendsto₂ := ?_
    bound₀ := P.bound
    bound₀' := P.bound'
    bound₂ := fun t ↦ ?_
    bound₂' := fun t ↦ ?_ }⟩
  · have := Q.tendsto.comp tendsto_neg_atBot_atTop
    refine this.congr fun t ↦ ?_
    simp only [Function.comp, hexp]
  · have := Q.bound (-t)
    rwa [htail, hexp] at this
  · have := Q.bound' (-t)
    rw [htail, hexp] at this
    calc ‖(-Q.W' (-t) - u * Q.W (-t)) * exp (-(u * t))‖
        = ‖(Q.W' (-t) + u * Q.W (-t)) * exp (-(u * t))‖ := by
          rw [← norm_neg]; congr 1; ring
      _ ≤ _ := this

end K3Atoms.DetLG
