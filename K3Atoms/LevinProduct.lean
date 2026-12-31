module

public import Mathlib
public import K3Atoms.LevinCartan
public import K3Atoms.LevinIndicator

/-!
# The product theorem for completely regular growth

Levin, *Distribution of zeros of entire functions*, Ch. III §3: if `f` and `g` have completely
regular growth (`K3Atoms.DetTwoRay.IsCRG`) with respect to the same order `ρ`, with indicators
`h₁` and `h₂`, then `f * g` has completely regular growth with indicator `h₁ + h₂` (Levin, Ch. III
§3; used by `K3Atoms.DetTwoRay.det_tworay`).

## Main results

* `indicator_mul_le`: subadditivity `h_{fg}(θ) ≤ h_f(θ) + h_g(θ)` of the indicator (in `EReal`,
  whenever the sum is defined).
* `le_indicator_of_forall_lt`: if `log |f(z)| / |z|^ρ − h(arg z) → 0` as `|z| → ∞` outside a
  `C₀`-set, then `h(θ) ≤ h_f(θ)` on every ray: a `C₀`-set misses circles `|z| = r` of arbitrarily
  large radius (`IsC0Set.eventually_exists_radius`), and along those radii the `limsup` defining
  the indicator is at least `h(θ) − ε`.
* `isCRG_mul`: **the product theorem** (no `0 < ρ` or differentiability needed).
* `isCRG_const_of_ne_zero`, `IsCRG.const_mul`, `IsCRG.pow`: nonzero constants (for `ρ > 0`),
  constant multiples and powers.
* `IsCRG.periodic`, `IsCRG.apply_arg`: the indicator of a CRG function is `2π`-periodic.
* `IsCRG.continuous`: for an entire CRG function of finite type the indicator is continuous
  (`K3Atoms.LevinIndicator`).

## Implementation notes

With the repository's definition of `IsCRG` (indicator identity on every ray plus uniform
convergence outside a `C₀`-set) the convergence for `f * g` holds outside the union of the two
exceptional sets, and the indicator identity follows from subadditivity (`≤`) and circle
avoidance (`≥`); neither `0 < ρ` nor differentiability is needed for the product theorem itself.
-/

@[expose] public section

namespace K3Atoms.LevinProduct

open Complex Filter Topology
open K3Atoms.DetTwoRay

/-! ### The indicator along a ray depends only on the direction -/

/-- The indicator depends on `θ` only through `e^{iθ}`. -/
theorem indicator_congr_exp {f : ℂ → ℂ} {ρ θ φ : ℝ} (h : exp (θ * I) = exp (φ * I)) :
    indicator f ρ θ = indicator f ρ φ := by
  simp only [indicator, h]

theorem exp_arg_ofReal_mul_exp {r θ : ℝ} (hr : 0 < r) :
    exp (arg (r * exp (θ * I)) * I) = exp (θ * I) := by
  rw [arg_ofReal_mul hr]
  have := norm_mul_exp_arg_mul_I (exp (θ * I))
  rwa [norm_exp_ofReal_mul_I, ofReal_one, one_mul] at this

theorem norm_ofReal_mul_exp {r θ : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ) * exp (θ * I)‖ = r := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr]

/-- The indicator of a function of completely regular growth takes the same value at `θ` and at
the argument of any point `r e^{iθ}`, `r > 0`. -/
theorem _root_.K3Atoms.DetTwoRay.IsCRG.apply_arg {f : ℂ → ℂ} {ρ : ℝ} {h : ℝ → ℝ}
    (hf : IsCRG f ρ h) {r : ℝ} (hr : 0 < r) (θ : ℝ) : h (arg (r * exp (θ * I))) = h θ := by
  have h1 := hf.1 (arg (r * exp (θ * I)))
  rw [indicator_congr_exp (exp_arg_ofReal_mul_exp hr), hf.1 θ] at h1
  exact_mod_cast h1.symm

/-- The indicator of a function of completely regular growth is `2π`-periodic. -/
theorem _root_.K3Atoms.DetTwoRay.IsCRG.periodic {f : ℂ → ℂ} {ρ : ℝ} {h : ℝ → ℝ} (hf : IsCRG f ρ h) :
    Function.Periodic h (2 * Real.pi) := fun θ ↦ by
  have h1 := hf.1 (θ + 2 * Real.pi)
  rw [indicator_congr_exp (φ := θ) (by
    rw [ofReal_add, add_mul, exp_add, ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I, mul_one]),
    hf.1 θ] at h1
  exact_mod_cast h1.symm

/-! ### Subadditivity and the lower bound off a `C₀`-set -/

/-- **Subadditivity of the indicator**: `h_{fg}(θ) ≤ h_f(θ) + h_g(θ)` whenever the sum on the right
is not of the form `⊥ + ⊤`. -/
theorem indicator_mul_le {f g : ℂ → ℂ} {ρ θ : ℝ}
    (h₁ : indicator f ρ θ ≠ ⊥ ∨ indicator g ρ θ ≠ ⊤)
    (h₂ : indicator f ρ θ ≠ ⊤ ∨ indicator g ρ θ ≠ ⊥) :
    indicator (f * g) ρ θ ≤ indicator f ρ θ + indicator g ρ θ := by
  refine (limsup_le_limsup (Eventually.of_forall fun r ↦ ?_)).trans (EReal.limsup_add_le h₁ h₂)
  simp only [Pi.add_apply, Pi.mul_apply]
  by_cases hfg : f (r * exp (θ * I)) * g (r * exp (θ * I)) = 0
  · simp only [hfg, ↓reduceIte, bot_le]
  · obtain ⟨hf, hg⟩ := mul_ne_zero_iff.1 hfg
    simp only [hfg, hf, hg, ↓reduceIte]
    rw [norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 hf) (norm_ne_zero_iff.2 hg), add_div, EReal.coe_add]

/-- **The lower bound from convergence off a `C₀`-set**: if `f(z) ≠ 0` and
`|log |f(z)| / |z|^ρ − h(arg z)| < ε` for all large `|z|` outside a `C₀`-set `E`, and `h` takes the
value `h(θ)` at the arguments of the points of the ray `arg z = θ`, then `h(θ) ≤ h_f(θ)`. The
`C₀`-set misses circles `|z| = r` of arbitrarily large radius, and along those radii the values
whose `limsup` defines `h_f(θ)` are at least `h(θ) − ε`. -/
theorem le_indicator_of_forall_lt {f : ℂ → ℂ} {ρ θ : ℝ} {h : ℝ → ℝ} {E : Set ℂ}
    (hE : IsC0Set E)
    (hconv : ∀ ε > 0, ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ E →
      f z ≠ 0 ∧ |Real.log ‖f z‖ / ‖z‖ ^ ρ - h (arg z)| < ε)
    (harg : ∀ r : ℝ, 0 < r → h (arg (r * exp (θ * I))) = h θ) :
    (h θ : EReal) ≤ indicator f ρ θ := by
  by_contra hlt
  obtain ⟨x, hcx, hx⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
  refine not_le.2 hcx ?_
  have hε : 0 < h θ - x := sub_pos.2 (EReal.coe_lt_coe_iff.1 hx)
  obtain ⟨R₀, hR₀⟩ := hconv _ hε
  obtain ⟨R₁, hR₁⟩ := ((hE.eventually_exists_radius one_pos).and
    (eventually_ge_atTop (max R₀ 1))).exists_forall_of_atTop
  unfold indicator
  refine le_limsup_of_frequently_le (frequently_atTop.2 fun a ↦ ?_)
  obtain ⟨⟨r, hr, hrE⟩, hR⟩ := hR₁ (max a R₁) (le_max_right _ _)
  refine ⟨r, (le_max_left _ _).trans hr.1, ?_⟩
  have hRr : max R₀ 1 ≤ r := hR.trans hr.1
  have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_right _ _).trans hRr)
  have hz := norm_ofReal_mul_exp (θ := θ) hr0.le
  have hRz : R₀ ≤ ‖(r : ℂ) * exp (θ * I)‖ := by rw [hz]; exact (le_max_left _ _).trans hRr
  obtain ⟨hf0, hlt⟩ := hR₀ _ hRz fun hzE ↦ hrE _ hzE hz
  rw [hz, harg r hr0] at hlt
  simp only [hf0, ↓reduceIte, EReal.coe_le_coe_iff]
  linarith [(abs_lt.1 hlt).1]

/-! ### The product theorem -/

/-- **The product theorem for completely regular growth** (Levin, Ch. III §3): if `f` and `g` have
completely regular growth with indicators `h₁` and `h₂`, then `f * g` has completely regular
growth with indicator `h₁ + h₂`. The exceptional set is the union of the two `C₀`-sets; the
indicator identity is subadditivity (`≤`) and `le_indicator_of_forall_lt` (`≥`).

v3: lem:det-tworay, l. 5470; l. 5493–5501 -/
theorem isCRG_mul {f g : ℂ → ℂ} {ρ : ℝ} {h₁ h₂ : ℝ → ℝ} (hf : IsCRG f ρ h₁)
    (hg : IsCRG g ρ h₂) : IsCRG (f * g) ρ (h₁ + h₂) := by
  obtain ⟨E₁, hE₁, hc₁⟩ := hf.2
  obtain ⟨E₂, hE₂, hc₂⟩ := hg.2
  have hconv : ∀ ε > 0, ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ E₁ ∪ E₂ → (f * g) z ≠ 0 ∧
      |Real.log ‖(f * g) z‖ / ‖z‖ ^ ρ - (h₁ + h₂) (arg z)| < ε := by
    intro ε hε
    obtain ⟨R₁, hR₁⟩ := hc₁ (ε / 2) (half_pos hε)
    obtain ⟨R₂, hR₂⟩ := hc₂ (ε / 2) (half_pos hε)
    refine ⟨max R₁ R₂, fun z hz hzE ↦ ?_⟩
    rw [Set.mem_union, not_or] at hzE
    obtain ⟨hf0, hf1⟩ := hR₁ z ((le_max_left _ _).trans hz) hzE.1
    obtain ⟨hg0, hg1⟩ := hR₂ z ((le_max_right _ _).trans hz) hzE.2
    refine ⟨mul_ne_zero hf0 hg0, ?_⟩
    rw [Pi.mul_apply, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hf0) (norm_ne_zero_iff.2 hg0),
      add_div, Pi.add_apply]
    calc _ = |(Real.log ‖f z‖ / ‖z‖ ^ ρ - h₁ (arg z)) +
          (Real.log ‖g z‖ / ‖z‖ ^ ρ - h₂ (arg z))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ < ε := by linarith
  refine ⟨fun θ ↦ le_antisymm ?_ ?_, E₁ ∪ E₂, hE₁.union hE₂, hconv⟩
  · have h := indicator_mul_le (f := f) (g := g) (ρ := ρ) (θ := θ)
      (.inl (by rw [hf.1 θ]; exact EReal.coe_ne_bot _))
      (.inl (by rw [hf.1 θ]; exact EReal.coe_ne_top _))
    rwa [hf.1 θ, hg.1 θ, ← EReal.coe_add] at h
  · exact le_indicator_of_forall_lt (hE₁.union hE₂) hconv fun r hr ↦ by
      simp only [Pi.add_apply, hf.apply_arg hr, hg.apply_arg hr]


/-! ### Constants, constant multiples, powers -/

/-- A nonzero constant has completely regular growth with indicator `0` for every order
`ρ > 0`. -/
theorem isCRG_const_of_ne_zero {w : ℂ} (hw : w ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    IsCRG (fun _ ↦ w) ρ 0 := by
  have ht : Tendsto (fun r : ℝ ↦ Real.log ‖w‖ / r ^ ρ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hρ)
  refine ⟨fun θ ↦ ?_, ∅, isC0Set_empty, fun ε hε ↦ ?_⟩
  · simp only [DetTwoRay.indicator, hw, ↓reduceIte, Pi.zero_apply, EReal.coe_zero]
    exact ((continuous_coe_real_ereal.tendsto 0).comp ht).limsup_eq
  · obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (ht.eventually (Metric.ball_mem_nhds 0 hε))
    refine ⟨R₀, fun z hz _ ↦ ⟨hw, ?_⟩⟩
    have := hR₀ _ hz
    rw [Real.dist_eq] at this
    simpa using this

/-- A nonzero constant multiple of a function of completely regular growth (order `ρ > 0`) has
completely regular growth with the same indicator. -/
theorem _root_.K3Atoms.DetTwoRay.IsCRG.const_mul {f : ℂ → ℂ} {ρ : ℝ} {h : ℝ → ℝ}
    (hf : IsCRG f ρ h) {w : ℂ} (hw : w ≠ 0) (hρ : 0 < ρ) : IsCRG (fun z ↦ w * f z) ρ h := by
  have := isCRG_mul (isCRG_const_of_ne_zero hw hρ) hf
  rwa [zero_add] at this

/-- Powers: `f^n` has completely regular growth with indicator `n h`. -/
theorem _root_.K3Atoms.DetTwoRay.IsCRG.pow {f : ℂ → ℂ} {ρ : ℝ} {h : ℝ → ℝ}
    (hf : IsCRG f ρ h) (n : ℕ) :
    IsCRG (f ^ n) ρ (n • h) := by
  induction n with
  | zero => simpa using isCRG_one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isCRG_mul ih hf

/-! ### Continuity of the indicator -/

/-- A function of completely regular growth is not identically zero. -/
theorem _root_.K3Atoms.DetTwoRay.IsCRG.ne_zero {f : ℂ → ℂ} {ρ : ℝ} {h : ℝ → ℝ}
    (hf : IsCRG f ρ h) : f ≠ 0 := by
  obtain ⟨E, hE, hc⟩ := hf.2
  obtain ⟨R₀, hR₀⟩ := hc 1 one_pos
  obtain ⟨R, hR⟩ := ((hE.eventually_exists_radius one_pos).and
    (eventually_ge_atTop (max R₀ 0))).exists
  obtain ⟨⟨r, hr, hrE⟩, hR'⟩ := hR
  have hr0 : 0 ≤ r := ((le_max_right _ _).trans hR').trans hr.1
  have hz := norm_ofReal_mul_exp (θ := 0) hr0
  have hRz : R₀ ≤ ‖(r : ℂ) * exp ((0 : ℝ) * I)‖ := by
    rw [hz]; exact ((le_max_left _ _).trans hR').trans hr.1
  intro h0
  exact (hR₀ _ hRz fun hzE ↦ hrE _ hzE hz).1 (by simp [h0])

/-- **The indicator of an entire CRG function of finite type is continuous** (L1:
`K3Atoms.LevinIndicator.continuous_toReal_indicator_of_ne_zero`). -/
theorem _root_.K3Atoms.DetTwoRay.IsCRG.continuous {f : ℂ → ℂ} {ρ K : ℝ} {h : ℝ → ℝ}
    (hf : IsCRG f ρ h) (hd : Differentiable ℂ f) (hρ : 0 < ρ)
    (hK : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ ρ))) :
    Continuous h := by
  have := (LevinIndicator.continuous_toReal_indicator_of_ne_zero hd hρ hK hf.ne_zero).2
  simpa only [hf.1, EReal.toReal_coe] using this

end K3Atoms.LevinProduct
