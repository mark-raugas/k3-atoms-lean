module

public import Mathlib
public import K3Atoms.DetLGLiouville
public import K3Atoms.DetLGBeta
public import K3Atoms.DetLGMain

/-!
# The geometric input of Theorem `thm:det-lg`, reduced

`RecessiveNormalForm D` (`K3Atoms.DetLGUnique`) is the input of Theorem `thm:det-lg` (v3, App.
`app:det-lg`) that remains once Olver's Liouville–Green theorem is proved (`volterraLG`): the
Liouville normal form of `D` for one recessive pair on the line. Here it is **derived** from a
strictly smaller input, `LiouvilleData D`, which keeps only the genuinely geometric statements of
the v3 proof:

* Step 2: the strip `Σ`, a branch `g` of `f^{−1/4}`, the Liouville variable `Φ` and one
  trajectory `γ` (`Φ(γ t) = t + ic`), with `V = ∫|ψ(γ t)| dt < ∞`;
* Steps 2 and 4: the behaviour of `arg γ`, `g`, `g′` and `Φ ∓ G` at the two ends (including the
  factor `i` of eq. `eq:lg-quarter` and the definition of `C`);
* Step 5: the contour identity `−C = 2∫₀¹ e^{−iπ/4} √(t(1 − t²)) (−i) dt`;
* Step 6: Sibuya's solutions, `D = W[y₀, y₂]`, and their asymptotics (eq. `eq:lg-sibuya`) along
  the scaled trajectory.

Proved here from it (with `K3Atoms.DetLGLiouville`): the trajectory ODE `γ′ = g(γ)²`; that the
scaled Sibuya solutions `𝒲(t) = κ a^{3/8} y(a^{1/2}γ(t))/g(γ(t))` solve `𝒲″ = (u² + ψ(γ t))𝒲`
(scaling + Liouville transformation + Schwarzian); the constancy of `W[y₀, y₂]`; the Wronskian
identity `W_t = κ₀κ₂ u W_x`; the matching of Step 6 at both ends (the recessive normalisation,
from Sibuya's asymptotics, the branch identities `(a^{1/2}ξ)^s = a^{s/2}ξ^s`,
`E(a^{1/2}ξ, a) = uG(ξ)`, and `e^{3iπ/5}/i = e^{iπ/10}`); and Step 5's value
`−C = e^{−3iπ/4}β`, so that the `WKBLead` built from the data has `Z₀ = −βe^{iπ/4}`, the
coefficient of eq. `eq:det-singlecycle`.

## Main definitions

* `lgF`, `lgPsi`: `f = ξ³ + ξ` and its Schwarzian potential `ψ = (4ff″ − 5f′²)/(16f³)`;
* `LiouvilleData D`: the reduced geometric input;
* `LiouvilleData.lineSol`, `LiouvilleData.lineSol'`: the scaled solutions on the line.

## Main results

* `LiouvilleData.lineSol_hasDerivAt`: Steps 1 and 2 for solutions;
* `LiouvilleData.isRecessiveTop`, `LiouvilleData.isRecessiveBot`: Step 6;
* `LiouvilleData.toRecessiveNormalForm`: `LiouvilleData D → RecessiveNormalForm D`;
* `LiouvilleData.neg_C_eq`, `LiouvilleData.neg_mul_C`, `LiouvilleData.ofLG_Z₀`: Step 5;
* `det_log2_golden_of_liouvilleData`: Prop. `prop:det-log2` and Cor. `cor:det-golden` from
  `LiouvilleData D`.

## References

* arXiv:2608.12191 (v3), Lemma `lem:det-strip`, Prop. `prop:det-log2`, Cor. `cor:det-golden`,
  eqs. `eq:beta-period`, `eq:det-singlecycle`; App. `app:det-lg`
  (Theorem `thm:det-lg`)
* Y. Sibuya, *Global theory of a second order linear ordinary differential equation with a
  polynomial coefficient*, Thm. 6.1
* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 6, Ch. 10
-/

@[expose] public section

namespace K3Atoms.DetLG

open Complex Filter Topology MeasureTheory Set SpecialValues K3Atoms.HWKB
  K3Atoms.ZetaReflection

/-! ### Matching at the two ends (Step 6) -/

/-- The pointwise identity behind the matching of Step 6. -/
theorem match_identity {Y Y' gg gg' p pm x34 xm34 ρ c₁ u κ e E lam : ℂ} (hp : p ≠ 0)
    (hg : gg ≠ 0) (hρ : ρ ≠ 0) (hx : x34 = ρ * p) (hxm : xm34 * ρ = pm)
    (hpm : pm * p = 1) (hρc : ρ ^ 2 * c₁ = u) :
    κ * ρ * (Y / gg) * e = Y * x34 * exp E / (gg * p) * (κ * e * exp (-E)) ∧
      (κ * ρ * (c₁ * Y' * gg - Y * gg') + lam * (κ * ρ * (Y / gg))) * e =
        κ * e * exp (-E) * (u * (Y' * xm34 * exp E) * (gg * p) -
          Y * x34 * exp E * (gg' * pm) + lam * (Y * x34 * exp E / (gg * p))) := by
  subst hx hxm hρc
  have hE := Complex.exp_ne_zero E
  rw [Complex.exp_neg]
  constructor
  · field_simp
  · field_simp
    linear_combination (κ * gg * Y * gg' * e - κ * gg ^ 2 * c₁ * Y' * e) * hpm

/-- The limits behind the matching of Step 6. -/
theorem end_limits {l : Filter ℝ} {w w' S R B B' H e : ℝ → ℂ} {σ β h u lam : ℂ}
    (hS : Tendsto S l (𝓝 σ)) (hR : Tendsto R l (𝓝 (-σ))) (hB : Tendsto B l (𝓝 β))
    (hβ : β ≠ 0) (hB' : Tendsto B' l (𝓝 0)) (hH : Tendsto H l (𝓝 h)) (hlam : lam = u * β ^ 2)
    (h1 : ∀ᶠ t in l, w t * e t = S t / B t * H t)
    (h2 : ∀ᶠ t in l, (w' t + lam * w t) * e t =
      H t * (u * R t * B t - S t * B' t + lam * (S t / B t))) :
    Tendsto (fun t ↦ w t * e t) l (𝓝 (σ / β * h)) ∧
      IsBoundedUnder (· ≤ ·) l fun t ↦ ‖(w' t + lam * w t) * e t‖ := by
  constructor
  · exact (((hS.div hB hβ).mul hH)).congr' (h1.mono fun t ht ↦ ht.symm)
  · have hlim : Tendsto (fun t ↦ H t * (u * R t * B t - S t * B' t + lam * (S t / B t))) l
        (𝓝 (h * (u * -σ * β - σ * 0 + lam * (σ / β)))) :=
      hH.mul ((((tendsto_const_nhds.mul hR).mul hB).sub (hS.mul hB')).add
        (tendsto_const_nhds.mul (hS.div hB hβ)))
    have h0 : h * (u * -σ * β - σ * 0 + lam * (σ / β)) = 0 := by
      subst hlam; field_simp; ring
    rw [h0] at hlim
    exact (hlim.congr' (h2.mono fun t ht ↦ ht.symm)).norm.isBoundedUnder_le

/-! ### The potential `ψ` for `f = ξ³ + ξ` -/

/-- `f(ξ) = ξ³ + ξ`, the scaled potential of Step 1. -/
def lgF (ξ : ℂ) : ℂ := ξ ^ 3 + ξ

/-- The Schwarzian potential `ψ = (4ff″ − 5f′²)/(16f³)` of eq. `eq:lg-liouville` (v3) for `f = ξ³ +
ξ`, as a function of `ξ`.

v3: beyond (cf. lem:det-strip, l. 5717) -/
noncomputable def lgPsi (ξ : ℂ) : ℂ :=
  (4 * lgF ξ * (6 * ξ) - 5 * (3 * ξ ^ 2 + 1) ^ 2) / (16 * lgF ξ ^ 3)

/-- `ψ = −(21ξ⁴ + 6ξ² + 5)/(16(ξ³ + ξ)³) = −(21/16) ξ^{−5}(1 + O(ξ^{−2}))`. -/
theorem lgPsi_eq (ξ : ℂ) :
    lgPsi ξ = -(21 * ξ ^ 4 + 6 * ξ ^ 2 + 5) / (16 * (ξ ^ 3 + ξ) ^ 3) := by
  rw [lgPsi, lgF]; congr 1; ring

theorem hasDerivAt_lgF (ξ : ℂ) : HasDerivAt lgF (3 * ξ ^ 2 + 1) ξ := by
  exact ((hasDerivAt_pow 3 ξ).add (hasDerivAt_id' ξ)).congr_deriv (by norm_num)

theorem hasDerivAt_lgF' (ξ : ℂ) : HasDerivAt (fun η : ℂ ↦ 3 * η ^ 2 + 1) (6 * ξ) ξ := by
  exact (((hasDerivAt_pow 2 ξ).const_mul 3).add_const 1).congr_deriv (by norm_num; ring)

/-! ### The geometric input -/

/-- **The geometric input of Theorem `thm:det-lg`, reduced** (v3, App.
`app:det-lg`, Steps 2, 4, 5 and 6): what remains of `RecessiveNormalForm D` once the scaling
(Step 1), the Liouville transformation (Step 2), the Wronskian algebra and the matching
algebra of Step 6 are proved. With `f = ξ³ + ξ`, `G = (2/5)ξ^{5/2} + ξ^{1/2}`,
`E(x, a) = (2/5)x^{5/2} + ax^{1/2}` (principal powers):

* **Step 2 (strip, Liouville variable, trajectory):** an open set `strip` (the strip `Σ` of
  Lemma `lem:det-strip` for `a = 1`), a branch `g` of `f^{−1/4}` on it (`g⁴ f = 1`) with its
  first two derivatives, the Liouville variable `Φ` (`Φ′ = g^{−2} = √f_Σ`), and a
  differentiable trajectory `γ : ℝ → strip` with `Φ(γ t) = t + ic` (the preimage of the line
  `ℓ_c`); the potential `ψ(γ t)` is integrable (`V < ∞`, eq. `eq:lg-V`);
* **the two ends (Steps 2 and 4):** `arg γ → 0` at `+∞` (the `S₀` end) and `→ 4π/5` at `−∞`
  (the `S₂` end); `g = ξ^{−3/4}(1 + o(1))` at the `S₀` end (the normalisation of the branch)
  and `g = i ξ^{−3/4}(1 + o(1))` at the `S₂` end (eq. `eq:lg-quarter`, the winding argument
  of Step 4); `g′ ξ^{−3/4} → 0` at both ends (`g′ = O(ξ^{−7/4})`); `Φ − G → 0` at the `S₀` end
  (the normalisation of `Φ`) and `Φ + G → C` at the `S₂` end (the definition of `C`);
* **Step 5:** the contour identity `−C = 2∫₀¹ e^{−iπ/4} √(t(1 − t²)) (−i) dt` (shrinking the
  closed-up trajectory onto `[−i, 0]`); the integral is evaluated in `contour_beta`;
* **Step 6 (Sibuya):** Sibuya's solutions `y₀, y₂` of `y″ = (x³ + ax)y`, with
  `D(a) = W[y₀, y₂]`, and their asymptotics `y₀ = x^{−3/4}(1 + o(1))e^{−E}`,
  `y₀′ = −x^{3/4}(1 + o(1))e^{−E}` (eq. `eq:lg-sibuya`) along the image `x = a^{1/2}γ(t)` of the
  trajectory as `t → +∞`, and `y₂ = e^{3iπ/5}x^{−3/4}(1 + o(1))e^{−E}`,
  `y₂′ = −e^{3iπ/5}x^{3/4}(1 + o(1))e^{−E}` as `t → −∞` (from those of `y₀` by the rotation
  `y₂(x, a) = y₀(ω^{−2}x, ω^{−4}a)`, as in Step 6), for `a ≠ 0`, `|arg a| < 2π/5`.

Each field is a statement of the v3 proof: the strip and the conformality of `Φ` come
from the trajectory structure of `(ξ³ + ξ)dξ²` [BS], the ends from the asymptotics of `Φ` and
of the branch of `f^{−1/4}`, the last fields from [Sib, Thm. 6.1] (along `x = a^{1/2}γ(t)`,
`|x| → ∞` with `arg x → ½ arg a ∈ (−π/5, π/5)` at the `S₀` end and
`arg x → 4π/5 + ½ arg a ∈ (3π/5, π)` at the `S₂` end, inside the respective sectors of
validity). Not formalized: trajectory structure of quadratic differentials, contour
deformation with branch cuts, and Sibuya's theorem are not in Mathlib.

v3: beyond (cf. lem:det-strip, l. 5717; eq:beta-period, l. 4305; prop:det-log2, l. 5791) -/
structure LiouvilleData (D : ℂ → ℂ) where
  /-- The strip `Σ` (Lemma `lem:det-strip`, `a = 1`). -/
  strip : Set ℂ
  isOpen_strip : IsOpen strip
  /-- The branch `f_Σ^{−1/4}` and its derivatives. -/
  g : ℂ → ℂ
  g' : ℂ → ℂ
  g'' : ℂ → ℂ
  hasDerivAt_g : ∀ ξ ∈ strip, HasDerivAt g (g' ξ) ξ
  hasDerivAt_g' : ∀ ξ ∈ strip, HasDerivAt g' (g'' ξ) ξ
  g_pow : ∀ ξ ∈ strip, g ξ ^ 4 * lgF ξ = 1
  /-- The Liouville variable `ζ = Φ(ξ)`, `Φ′ = √f_Σ = g^{−2}`. -/
  Φ : ℂ → ℂ
  hasDerivAt_Φ : ∀ ξ ∈ strip, HasDerivAt Φ ((g ξ ^ 2)⁻¹) ξ
  /-- The trajectory `Φ⁻¹(ℓ_c)`, parametrised by `Re ζ`. -/
  c : ℝ
  γ : ℝ → ℂ
  differentiable_γ : Differentiable ℝ γ
  γ_mem : ∀ t, γ t ∈ strip
  Φ_γ : ∀ t, Φ (γ t) = t + c * I
  /-- `V = ∫ |ψ(t + ic)| dt < ∞` (eq. `eq:lg-V`). -/
  integrable_psi : Integrable fun t ↦ lgPsi (γ t)
  /-- The ends of the trajectory lie in the directions of `S₀` and `S₂`. -/
  tendsto_arg_atTop : Tendsto (fun t ↦ arg (γ t)) atTop (𝓝 0)
  tendsto_arg_atBot : Tendsto (fun t ↦ arg (γ t)) atBot (𝓝 (4 * Real.pi / 5))
  /-- The branch of `f^{−1/4}` at the two ends (Step 4, eq. `eq:lg-quarter`). -/
  tendsto_g_atTop : Tendsto (fun t ↦ g (γ t) * γ t ^ (3 / 4 : ℂ)) atTop (𝓝 1)
  tendsto_g_atBot : Tendsto (fun t ↦ g (γ t) * γ t ^ (3 / 4 : ℂ)) atBot (𝓝 I)
  tendsto_g'_atTop : Tendsto (fun t ↦ g' (γ t) * γ t ^ (-(3 / 4) : ℂ)) atTop (𝓝 0)
  tendsto_g'_atBot : Tendsto (fun t ↦ g' (γ t) * γ t ^ (-(3 / 4) : ℂ)) atBot (𝓝 0)
  /-- `Φ = G + o(1)` at the `S₀` end, `Φ = C − G + o(1)` at the `S₂` end. -/
  tendsto_Φ_atTop : Tendsto (fun t ↦ Φ (γ t) - lgG (γ t)) atTop (𝓝 0)
  C : ℂ
  tendsto_Φ_atBot : Tendsto (fun t ↦ Φ (γ t) + lgG (γ t)) atBot (𝓝 C)
  /-- Step 5: the closed-up trajectory shrunk onto `[−i, 0]`. -/
  neg_C : -C = 2 * ∫ t in (0 : ℝ)..1, exp (-(Real.pi / 4) * I) * (√(t * (1 - t ^ 2)) : ℂ) * (-I)
  /-- Sibuya's solutions `y₀(·, a)`, `y₂(·, a)` and their derivatives. -/
  y₀ : ℂ → ℂ → ℂ
  y₀' : ℂ → ℂ → ℂ
  y₂ : ℂ → ℂ → ℂ
  y₂' : ℂ → ℂ → ℂ
  hasDerivAt_y₀ : ∀ a x, HasDerivAt (y₀ a) (y₀' a x) x
  hasDerivAt_y₀' : ∀ a x, HasDerivAt (y₀' a) ((x ^ 3 + a * x) * y₀ a x) x
  hasDerivAt_y₂ : ∀ a x, HasDerivAt (y₂ a) (y₂' a x) x
  hasDerivAt_y₂' : ∀ a x, HasDerivAt (y₂' a) ((x ^ 3 + a * x) * y₂ a x) x
  /-- `D(a) = W[y₀, y₂]`. -/
  det_eq : ∀ a, D a = y₀ a 0 * y₂' a 0 - y₀' a 0 * y₂ a 0
  /-- Sibuya's asymptotics (eq. `eq:lg-sibuya`) along the trajectory, at the `S₀` end. -/
  sibuya₀ : ∀ a : ℂ, a ≠ 0 → |arg a| < 2 * Real.pi / 5 →
    Tendsto (fun t : ℝ ↦ y₀ a (a ^ (1 / 2 : ℂ) * γ t) * (a ^ (1 / 2 : ℂ) * γ t) ^ (3 / 4 : ℂ) *
      exp (sibE (a ^ (1 / 2 : ℂ) * γ t) a)) atTop (𝓝 1)
  sibuya₀' : ∀ a : ℂ, a ≠ 0 → |arg a| < 2 * Real.pi / 5 →
    Tendsto (fun t : ℝ ↦ y₀' a (a ^ (1 / 2 : ℂ) * γ t) *
      (a ^ (1 / 2 : ℂ) * γ t) ^ (-(3 / 4) : ℂ) * exp (sibE (a ^ (1 / 2 : ℂ) * γ t) a)) atTop
      (𝓝 (-1))
  /-- Sibuya's asymptotics, rotated, at the `S₂` end. -/
  sibuya₂ : ∀ a : ℂ, a ≠ 0 → |arg a| < 2 * Real.pi / 5 →
    Tendsto (fun t : ℝ ↦ y₂ a (a ^ (1 / 2 : ℂ) * γ t) * (a ^ (1 / 2 : ℂ) * γ t) ^ (3 / 4 : ℂ) *
      exp (sibE (a ^ (1 / 2 : ℂ) * γ t) a)) atBot (𝓝 (exp (3 * Real.pi * I / 5)))
  sibuya₂' : ∀ a : ℂ, a ≠ 0 → |arg a| < 2 * Real.pi / 5 →
    Tendsto (fun t : ℝ ↦ y₂' a (a ^ (1 / 2 : ℂ) * γ t) *
      (a ^ (1 / 2 : ℂ) * γ t) ^ (-(3 / 4) : ℂ) * exp (sibE (a ^ (1 / 2 : ℂ) * γ t) a)) atBot
      (𝓝 (-exp (3 * Real.pi * I / 5)))

namespace LiouvilleData

variable {D : ℂ → ℂ} (L : LiouvilleData D)

theorem g_ne_zero {ξ : ℂ} (hξ : ξ ∈ L.strip) : L.g ξ ≠ 0 := by
  intro h; have := L.g_pow ξ hξ; rw [h] at this; simp at this

theorem lgF_ne_zero {ξ : ℂ} (hξ : ξ ∈ L.strip) : lgF ξ ≠ 0 := by
  intro h; have := L.g_pow ξ hξ; rw [h] at this; simp at this

theorem ne_zero_of_mem {ξ : ℂ} (hξ : ξ ∈ L.strip) : ξ ≠ 0 := by
  rintro rfl; exact L.lgF_ne_zero hξ (by simp [lgF])

/-- The trajectory solves `γ′ = g(γ)²`, from `Φ(γ t) = t + ic` and `Φ′ = g^{−2}`. -/
theorem hasDerivAt_γ (t : ℝ) : HasDerivAt L.γ (L.g (L.γ t) ^ 2) t := by
  have h1 := (L.hasDerivAt_Φ _ (L.γ_mem t)).comp t (L.differentiable_γ t).hasDerivAt
  have h2 : HasDerivAt (L.Φ ∘ L.γ) 1 t := by
    have : L.Φ ∘ L.γ = fun s : ℝ ↦ (s : ℂ) + L.c * I := funext L.Φ_γ
    rw [this]; exact ((hasDerivAt_id t).ofReal_comp).add_const _
  have h := h1.unique h2
  have hg := pow_ne_zero 2 (L.g_ne_zero (L.γ_mem t))
  rw [(inv_mul_eq_one₀ hg).1 h]; exact (L.differentiable_γ t).hasDerivAt

/-- On the strip, `−g³g″ = ψ` (`schwarzian_eq`). -/
theorem neg_g_cube_mul {ξ : ℂ} (hξ : ξ ∈ L.strip) : -(L.g ξ ^ 3 * L.g'' ξ) = lgPsi ξ :=
  schwarzian_eq L.isOpen_strip L.g_pow (fun η _ ↦ hasDerivAt_lgF η)
    (fun η _ ↦ hasDerivAt_lgF' η) L.hasDerivAt_g L.hasDerivAt_g' hξ

theorem continuous_psi : Continuous fun t ↦ lgPsi (L.γ t) := by
  have hγ : Continuous L.γ := L.differentiable_γ.continuous
  have h0 : ∀ t, 16 * lgF (L.γ t) ^ 3 ≠ 0 := fun t ↦
    mul_ne_zero (by norm_num) (pow_ne_zero 3 (L.lgF_ne_zero (L.γ_mem t)))
  have h1 : Continuous fun t ↦ lgF (L.γ t) := by unfold lgF; fun_prop
  have h2 : Continuous fun t ↦ 4 * lgF (L.γ t) * (6 * L.γ t) - 5 * (3 * L.γ t ^ 2 + 1) ^ 2 := by
    fun_prop
  have h3 : Continuous fun t ↦ 16 * lgF (L.γ t) ^ 3 := by fun_prop
  exact h2.div h3 h0

/-- The scaled solution `κ a^{3/8} y(a^{1/2}γ(t)) / g(γ(t))` on the line. -/
noncomputable def lineSol (κ : ℂ) (y : ℂ → ℂ → ℂ) (a : ℂ) (t : ℝ) : ℂ :=
  κ * a ^ (3 / 8 : ℂ) * (y a (a ^ (1 / 2 : ℂ) * L.γ t) / L.g (L.γ t))

/-- Its derivative. -/
noncomputable def lineSol' (κ : ℂ) (y y' : ℂ → ℂ → ℂ) (a : ℂ) (t : ℝ) : ℂ :=
  κ * a ^ (3 / 8 : ℂ) * (a ^ (1 / 2 : ℂ) * y' a (a ^ (1 / 2 : ℂ) * L.γ t) * L.g (L.γ t) -
    y a (a ^ (1 / 2 : ℂ) * L.γ t) * L.g' (L.γ t))

/-- **Steps 1 and 2 for solutions**: if `y″ = (x³ + ax)y`, then `lineSol κ y a` solves
`𝒲″ = (u² + ψ(γ t))𝒲` on the line, `u = a^{5/4}`, with derivative `lineSol' κ y y' a`.

v3: beyond (cf. lem:det-strip, l. 5717; prop:det-log2, l. 5791) -/
theorem lineSol_hasDerivAt {a : ℂ} (ha : a ≠ 0) {y y' : ℂ → ℂ → ℂ}
    (hy : ∀ x, HasDerivAt (y a) (y' a x) x)
    (hy' : ∀ x, HasDerivAt (y' a) ((x ^ 3 + a * x) * y a x) x) (κ : ℂ) (t : ℝ) :
    HasDerivAt (L.lineSol κ y a) (L.lineSol' κ y y' a t) t ∧
      HasDerivAt (L.lineSol' κ y y' a)
        (((a ^ (5 / 4 : ℂ)) ^ 2 + lgPsi (L.γ t)) * L.lineSol κ y a t) t := by
  have hsc := scale_hasDerivAt hy hy' (cpow_half_sq a) (cpow_scaling_sq ha)
  have hl := liouville_line (f := lgF) (u := a ^ (5 / 4 : ℂ))
    (Y := fun ξ ↦ y a (a ^ (1 / 2 : ℂ) * ξ))
    (Y' := fun ξ ↦ a ^ (1 / 2 : ℂ) * y' a (a ^ (1 / 2 : ℂ) * ξ)) L.hasDerivAt_γ
    (fun t ↦ L.hasDerivAt_g _ (L.γ_mem t)) (fun t ↦ L.hasDerivAt_g' _ (L.γ_mem t))
    (fun t ↦ L.g_pow _ (L.γ_mem t)) (fun t ↦ (hsc (L.γ t)).1) (fun t ↦ (hsc (L.γ t)).2) t
  constructor
  · exact hl.1.const_mul (κ * a ^ (3 / 8 : ℂ))
  · refine (hl.2.const_mul (κ * a ^ (3 / 8 : ℂ))).congr_deriv ?_
    rw [L.neg_g_cube_mul (L.γ_mem t), lineSol]
    ring

/-- The Wronskian of two solutions of `y″ = (x³ + ax)y` is constant. -/
theorem wronskian_const_x {a : ℂ} {y₀ y₀' y₂ y₂' : ℂ → ℂ → ℂ}
    (h₀ : ∀ x, HasDerivAt (y₀ a) (y₀' a x) x)
    (h₀' : ∀ x, HasDerivAt (y₀' a) ((x ^ 3 + a * x) * y₀ a x) x)
    (h₂ : ∀ x, HasDerivAt (y₂ a) (y₂' a x) x)
    (h₂' : ∀ x, HasDerivAt (y₂' a) ((x ^ 3 + a * x) * y₂ a x) x) (x : ℂ) :
    y₀ a x * y₂' a x - y₀' a x * y₂ a x = y₀ a 0 * y₂' a 0 - y₀' a 0 * y₂ a 0 := by
  have hW : ∀ z, HasDerivAt (fun z ↦ y₀ a z * y₂' a z - y₀' a z * y₂ a z) 0 z := fun z ↦
    (((h₀ z).mul (h₂' z)).sub ((h₀' z).mul (h₂ z))).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun z ↦ (hW z).differentiableAt) (fun z ↦ (hW z).deriv) x 0

/-- **Step 7 (Wronskians)**: `W_t[lineSol κ₀ y₀, lineSol κ₂ y₂] = κ₀ κ₂ u W_x[y₀, y₂]`. -/
theorem lineSol_wronskian {a : ℂ} (ha : a ≠ 0) (κ₀ κ₂ : ℂ) (y₀ y₀' y₂ y₂' : ℂ → ℂ → ℂ)
    (t : ℝ) :
    L.lineSol κ₀ y₀ a t * L.lineSol' κ₂ y₂ y₂' a t - L.lineSol' κ₀ y₀ y₀' a t *
      L.lineSol κ₂ y₂ a t = κ₀ * κ₂ * a ^ (5 / 4 : ℂ) *
        (y₀ a (a ^ (1 / 2 : ℂ) * L.γ t) * y₂' a (a ^ (1 / 2 : ℂ) * L.γ t) -
          y₀' a (a ^ (1 / 2 : ℂ) * L.γ t) * y₂ a (a ^ (1 / 2 : ℂ) * L.γ t)) := by
  have hg := L.g_ne_zero (L.γ_mem t)
  rw [lineSol, lineSol, lineSol', lineSol', ← cpow_three_eighths_scaling ha]
  field_simp
  ring

theorem cpow_ne_zero' {x : ℂ} (hx : x ≠ 0) (s : ℂ) : x ^ s ≠ 0 := by
  rw [cpow_def_of_ne_zero hx]; exact Complex.exp_ne_zero _

/-- The branch condition `½ arg a + arg γ(t) ∈ (−π, π]` holds eventually at an end where
`arg γ → θ` with `½ arg a + θ ∈ (−π, π)`. -/
theorem eventually_branch {l : Filter ℝ} {θ : ℝ} (h : Tendsto (fun t ↦ arg (L.γ t)) l (𝓝 θ))
    {a : ℂ} (hθ : arg a / 2 + θ ∈ Ioo (-Real.pi) Real.pi) :
    ∀ᶠ t in l, arg a / 2 + arg (L.γ t) ∈ Ioc (-Real.pi) Real.pi :=
  ((tendsto_const_nhds.add h).eventually (isOpen_Ioo.mem_nhds hθ)).mono
    fun _ ht ↦ Ioo_subset_Ioc_self ht

/-- **The matching algebra of Step 6**, eventually at an end of the trajectory. -/
theorem match_eventually {l : Filter ℝ} {a : ℂ} (ha : a ≠ 0)
    (hbr : ∀ᶠ t in l, arg a / 2 + arg (L.γ t) ∈ Ioc (-Real.pi) Real.pi) (κ lam : ℂ)
    (e : ℝ → ℂ) (y y' : ℂ → ℂ → ℂ) :
    (∀ᶠ t in l, L.lineSol κ y a t * e t =
      y a (a ^ (1 / 2 : ℂ) * L.γ t) * (a ^ (1 / 2 : ℂ) * L.γ t) ^ (3 / 4 : ℂ) *
        exp (sibE (a ^ (1 / 2 : ℂ) * L.γ t) a) / (L.g (L.γ t) * L.γ t ^ (3 / 4 : ℂ)) *
      (κ * e t * exp (-sibE (a ^ (1 / 2 : ℂ) * L.γ t) a))) ∧
    (∀ᶠ t in l, (L.lineSol' κ y y' a t + lam * L.lineSol κ y a t) * e t =
      κ * e t * exp (-sibE (a ^ (1 / 2 : ℂ) * L.γ t) a) *
        (a ^ (5 / 4 : ℂ) * (y' a (a ^ (1 / 2 : ℂ) * L.γ t) *
          (a ^ (1 / 2 : ℂ) * L.γ t) ^ (-(3 / 4) : ℂ) * exp (sibE (a ^ (1 / 2 : ℂ) * L.γ t) a)) *
          (L.g (L.γ t) * L.γ t ^ (3 / 4 : ℂ)) -
        y a (a ^ (1 / 2 : ℂ) * L.γ t) * (a ^ (1 / 2 : ℂ) * L.γ t) ^ (3 / 4 : ℂ) *
          exp (sibE (a ^ (1 / 2 : ℂ) * L.γ t) a) * (L.g' (L.γ t) * L.γ t ^ (-(3 / 4) : ℂ)) +
        lam * (y a (a ^ (1 / 2 : ℂ) * L.γ t) * (a ^ (1 / 2 : ℂ) * L.γ t) ^ (3 / 4 : ℂ) *
          exp (sibE (a ^ (1 / 2 : ℂ) * L.γ t) a) / (L.g (L.γ t) * L.γ t ^ (3 / 4 : ℂ))))) := by
  have key : ∀ t, arg a / 2 + arg (L.γ t) ∈ Ioc (-Real.pi) Real.pi → _ := fun t ht ↦
    match_identity (Y := y a (a ^ (1 / 2 : ℂ) * L.γ t)) (Y' := y' a (a ^ (1 / 2 : ℂ) * L.γ t))
      (gg := L.g (L.γ t)) (gg' := L.g' (L.γ t)) (p := L.γ t ^ (3 / 4 : ℂ))
      (pm := L.γ t ^ (-(3 / 4) : ℂ)) (x34 := (a ^ (1 / 2 : ℂ) * L.γ t) ^ (3 / 4 : ℂ))
      (xm34 := (a ^ (1 / 2 : ℂ) * L.γ t) ^ (-(3 / 4) : ℂ)) (ρ := a ^ (3 / 8 : ℂ))
      (c₁ := a ^ (1 / 2 : ℂ)) (u := a ^ (5 / 4 : ℂ)) (κ := κ) (e := e t) (lam := lam)
      (E := sibE (a ^ (1 / 2 : ℂ) * L.γ t) a)
      (cpow_ne_zero' (L.ne_zero_of_mem (L.γ_mem t)) _) (L.g_ne_zero (L.γ_mem t))
      (cpow_ne_zero' ha _) (by rw [mul_cpow_scale ht]; norm_num)
      (by rw [mul_cpow_scale ht, mul_comm, ← mul_assoc, ← cpow_add _ _ ha]; norm_num)
      (by rw [cpow_neg, inv_mul_cancel₀ (cpow_ne_zero' (L.ne_zero_of_mem (L.γ_mem t)) _)])
      (by rw [sq, cpow_three_eighths_scaling ha])
  exact ⟨hbr.mono fun t ht ↦ (key t ht).1, hbr.mono fun t ht ↦ (key t ht).2⟩

theorem half_arg_mem {a : ℂ} (harg : |arg a| < 2 * Real.pi / 5) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (4 * Real.pi / 5)) : arg a / 2 + θ ∈ Ioo (-Real.pi) Real.pi := by
  have := abs_lt.1 harg
  constructor <;> nlinarith [Real.pi_pos, hθ.1, hθ.2]

/-- The normalising constant of the solution recessive at the `S₀` end: `e^{iuc}`. -/
noncomputable def κ₀ (a : ℂ) : ℂ := exp (a ^ (5 / 4 : ℂ) * (L.c * I))

/-- The normalising constant of the solution recessive at the `S₂` end:
`e^{−iuc} e^{−iπ/10} e^{uC}`. -/
noncomputable def κ₂ (a : ℂ) : ℂ :=
  exp (-(a ^ (5 / 4 : ℂ) * (L.c * I))) * e10⁻¹ * exp (a ^ (5 / 4 : ℂ) * L.C)

/-- **Step 6 at the `S₀` end**: `y₀(a^{1/2}ξ, a) = a^{−3/8} Y₀(ξ)`, in the form: the scaled
Sibuya solution `lineSol (κ₀ a) y₀ a` is recessive at `+∞`, `𝒲 e^{ut} → 1`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem isRecessiveTop {a : ℂ} (ha : a ≠ 0) (harg : |arg a| < 2 * Real.pi / 5) :
    IsRecessiveTop (fun t ↦ lgPsi (L.γ t)) (a ^ (5 / 4 : ℂ)) (L.lineSol (L.κ₀ a) L.y₀ a)
      (L.lineSol' (L.κ₀ a) L.y₀ L.y₀' a) := by
  set u := a ^ (5 / 4 : ℂ) with hu
  have hd := L.lineSol_hasDerivAt ha (L.hasDerivAt_y₀ a) (L.hasDerivAt_y₀' a) (L.κ₀ a)
  have hbr := L.eventually_branch L.tendsto_arg_atTop
    (half_arg_mem harg ⟨le_rfl, by positivity⟩)
  obtain ⟨h1, h2⟩ := L.match_eventually ha hbr (L.κ₀ a) u (fun t ↦ exp (u * t)) L.y₀ L.y₀'
  have hH : Tendsto (fun t : ℝ ↦ L.κ₀ a * exp (u * t) *
      exp (-sibE (a ^ (1 / 2 : ℂ) * L.γ t) a)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun t ↦ exp (u * (L.Φ (L.γ t) - lgG (L.γ t)))) atTop (𝓝 1) := by
      simpa using (L.tendsto_Φ_atTop.const_mul u).cexp
    refine hlim.congr' (hbr.mono fun t ht ↦ ?_)
    dsimp only
    rw [scaleE ha ht, κ₀, L.Φ_γ, ← hu, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have := end_limits (L.sibuya₀ a ha harg) (L.sibuya₀' a ha harg) L.tendsto_g_atTop one_ne_zero
    L.tendsto_g'_atTop hH (lam := u) (by ring) h1 h2
  exact ⟨fun t ↦ (hd t).1, fun t ↦ (hd t).2, by simpa using this.1, this.2⟩

/-- **Step 6 at the `S₂` end**: `y₂(a^{1/2}ξ, a) = e^{iπ/10} e^{−uC} a^{−3/8} Y₂(ξ)`, in the
form: the scaled Sibuya solution `lineSol (κ₂ a) y₂ a` is recessive at `−∞`,
`𝒲 e^{−ut} → 1`; the phase is `e^{3iπ/5}/i = e^{iπ/10}` (`exp_three_pi_div_five_div_I`).

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem isRecessiveBot {a : ℂ} (ha : a ≠ 0) (harg : |arg a| < 2 * Real.pi / 5) :
    IsRecessiveBot (fun t ↦ lgPsi (L.γ t)) (a ^ (5 / 4 : ℂ)) (L.lineSol (L.κ₂ a) L.y₂ a)
      (L.lineSol' (L.κ₂ a) L.y₂ L.y₂' a) := by
  set u := a ^ (5 / 4 : ℂ) with hu
  have hd := L.lineSol_hasDerivAt ha (L.hasDerivAt_y₂ a) (L.hasDerivAt_y₂' a) (L.κ₂ a)
  have hbr := L.eventually_branch L.tendsto_arg_atBot
    (half_arg_mem harg ⟨by positivity, le_rfl⟩)
  obtain ⟨h1, h2⟩ := L.match_eventually ha hbr (L.κ₂ a) (-u) (fun t ↦ exp (-(u * t))) L.y₂
    L.y₂'
  have hH : Tendsto (fun t : ℝ ↦ L.κ₂ a * exp (-(u * t)) *
      exp (-sibE (a ^ (1 / 2 : ℂ) * L.γ t) a)) atBot (𝓝 e10⁻¹) := by
    have hlim : Tendsto (fun t ↦ e10⁻¹ * exp (u * (L.C - (L.Φ (L.γ t) + lgG (L.γ t))))) atBot
        (𝓝 e10⁻¹) := by
      have h := ((tendsto_const_nhds (x := L.C)).sub L.tendsto_Φ_atBot).const_mul u |>.cexp
      rw [sub_self, mul_zero, Complex.exp_zero] at h
      have h' := (tendsto_const_nhds (x := e10⁻¹)).mul h
      rwa [mul_one] at h'
    refine hlim.congr' (hbr.mono fun t ht ↦ ?_)
    dsimp only
    rw [scaleE ha ht, κ₂, L.Φ_γ, ← hu]
    have hX : exp (-(u * (L.c * I))) * exp (u * L.C) * exp (-(u * t)) *
        exp (-(u * lgG (L.γ t))) = exp (u * (L.C - (t + L.c * I + lgG (L.γ t)))) := by
      simp only [← Complex.exp_add]; congr 1; ring
    linear_combination (-e10⁻¹) * hX
  have := end_limits (L.sibuya₂ a ha harg) (L.sibuya₂' a ha harg) L.tendsto_g_atBot I_ne_zero
    L.tendsto_g'_atBot hH (lam := -u) (by rw [I_sq]; ring) h1 h2
  obtain ⟨hl, hb⟩ := this
  have he : exp (3 * Real.pi * I / 5) / I * e10⁻¹ = 1 := by
    rw [exp_three_pi_div_five_div_I, e10, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  rw [he] at hl
  have hf : (fun t : ℝ ↦ ‖(L.lineSol' (L.κ₂ a) L.y₂ L.y₂' a t - u * L.lineSol (L.κ₂ a) L.y₂ a t) *
      exp (-(u * t))‖) = fun t : ℝ ↦ ‖(L.lineSol' (L.κ₂ a) L.y₂ L.y₂' a t +
        -u * L.lineSol (L.κ₂ a) L.y₂ a t) * exp (-(u * t))‖ := by
    funext t; ring_nf
  refine ⟨fun t ↦ (hd t).1, fun t ↦ (hd t).2, hl, ?_⟩
  rw [hf]; exact hb

/-- **The Liouville normal form from the reduced geometric input** (Steps 1, 2, 6, 7 proved):
for `a ≠ 0`, `|arg a| < 2π/5`, the scaled Sibuya solutions `lineSol (κ₀ a) y₀ a`,
`lineSol (κ₂ a) y₂ a` are a recessive pair for `𝒲″ = (u² + ψ(γ t))𝒲`, and
`D(a) = W[y₀, y₂] = e^{iπ/10} e^{−uC} u^{−1} W_t[𝒲₀, 𝒲₂]`.

v3: beyond (cf. lem:det-strip, l. 5717; prop:det-log2, l. 5791) -/
noncomputable def toRecessiveNormalForm : RecessiveNormalForm D where
  ψ := fun t ↦ lgPsi (L.γ t)
  ψ_cont := L.continuous_psi
  ψ_int := L.integrable_psi
  C := L.C
  wronskian a ha harg := by
    refine ⟨_, _, _, _, L.isRecessiveTop ha harg, L.isRecessiveBot ha harg, ?_⟩
    rw [L.lineSol_wronskian ha, wronskian_const_x (L.hasDerivAt_y₀ a) (L.hasDerivAt_y₀' a)
      (L.hasDerivAt_y₂ a) (L.hasDerivAt_y₂' a), ← L.det_eq, κ₀, κ₂]
    have hu : a ^ (5 / 4 : ℂ) ≠ 0 := cpow_ne_zero' ha _
    have he : e10 ≠ 0 := Complex.exp_ne_zero _
    have h1 : exp (a ^ (5 / 4 : ℂ) * (L.c * I)) * exp (-(a ^ (5 / 4 : ℂ) * (L.c * I))) = 1 := by
      rw [← Complex.exp_add]; simp
    have h2 : exp (-(a ^ (5 / 4 : ℂ) * L.C)) * exp (a ^ (5 / 4 : ℂ) * L.C) = 1 := by
      rw [← Complex.exp_add]; simp
    calc D a = D a * (exp (a ^ (5 / 4 : ℂ) * (L.c * I)) * exp (-(a ^ (5 / 4 : ℂ) * (L.c * I)))) *
          (exp (-(a ^ (5 / 4 : ℂ) * L.C)) * exp (a ^ (5 / 4 : ℂ) * L.C)) * (e10 * e10⁻¹) *
          (a ^ (5 / 4 : ℂ) * (a ^ (5 / 4 : ℂ))⁻¹) := by
          rw [h1, h2, mul_inv_cancel₀ he, mul_inv_cancel₀ hu]; ring
      _ = _ := by ring

/-- **Step 5**: `−C = e^{−3iπ/4} β`, `β = B(3/4, 3/2)`, from the contour identity `neg_C` and
the Beta integral (`contour_beta`).

v3: beyond (cf. eq:beta-period, l. 4305; eq:det-singlecycle, l. 5339) -/
theorem neg_C_eq : -L.C = exp (-(3 * Real.pi / 4) * I) * betaIntegral (3 / 4) (3 / 2) :=
  L.neg_C.trans contour_beta

/-- **Step 5**: `−uC = Z₀(γ₋)(a) = −β e^{iπ/4} a^{5/4}` (eq. `eq:det-singlecycle`), `u = a^{5/4}`.

v3: beyond (cf. eq:det-singlecycle, l. 5339) -/
theorem neg_mul_C (a : ℂ) :
    -(a ^ (5 / 4 : ℂ) * L.C) = -(betaIntegral (3 / 4) (3 / 2) * exp (Real.pi / 4 * I)) *
      a ^ (5 / 4 : ℂ) := by
  rw [← exp_neg_three_pi_div_four_mul, ← L.neg_C_eq]; ring

/-- The Liouville normal form (with Olver's bounds quantified over all `LGPair`s). -/
noncomputable def toLiouvilleNormalForm : LiouvilleNormalForm D :=
  L.toRecessiveNormalForm.toLiouvilleNormalForm

/-- **The leading coefficient of `(H_WKB)` is `Z₀(γ₋)`**: the `WKBLead D` built from the
reduced geometric input has `Z₀ = −β e^{iπ/4}`, the printed coefficient of eq.
`eq:det-singlecycle` (there obtained numerically).

v3-note: the first upload of v3 read `Z₀(γ₋) = −βe^{iπ/4}a^{5/4}` off a numerical fit; here it
follows from the v3 proof of Theorem `thm:det-lg` (Step 5), given `LiouvilleData D`.

v3: beyond (cf. eq:det-singlecycle, l. 5339) -/
theorem ofLG_Z₀ (hDc : ContinuousOn (fun a : ℝ ↦ D a) (Ioi 0))
    (hD0 : ∀ a : ℝ, 0 < a → D a ≠ 0) :
    (WKBLead.ofLG L.toLiouvilleNormalForm volterraLG hDc hD0).Z₀ =
      -(betaIntegral (3 / 4) (3 / 2) * exp (Real.pi / 4 * I)) := by
  rw [WKBLead.ofLG_Z₀, ← exp_neg_three_pi_div_four_mul, ← L.neg_C_eq]; rfl

end LiouvilleData

/-- **Prop. `prop:det-log2` and Cor. `cor:det-golden` from the reduced geometric input**:
`det_log2_golden_of_recessive'` with `RecessiveNormalForm D` built from `LiouvilleData D`
(`LiouvilleData.toRecessiveNormalForm`), so that the scaling, the Liouville transformation,
the Liouville–Green theorem and the matching algebra are all proved, and only the geometric
statements of Steps 2, 4, 5 and Sibuya's asymptotics (Step 6) remain as input.

v3-note: the first upload of v3 assumed (H_WKB); here its leading-order content is derived from
`LiouvilleData D`, the geometric input of the v3 proof of Theorem `thm:det-lg`.

v3: eq:det-zeta0, l. 4994; prop:det-log2, l. 5791; cor:det-golden, l. 5824 -/
theorem det_log2_golden_of_liouvilleData {ι : Type*} (Z : ZeroData ι) (hσ : Z.σ₀ < 2)
    {D : ℂ → ℂ} (hD : Differentiable ℂ D) {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10))))
    (L : LiouvilleData D) :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation Z ζc),
      (∀ s : ℂ, -(5 / 4 : ℝ) < s.re → s ≠ 5 / 4 → s ∈ C.U) ∧
      ζc 0 = 0 ∧ DetHadamard.kappa1 D (ζc 1) = 0 ∧
      (DetHadamard.kappa0 D (deriv ζc 0)).re = Real.log 2 ∧
      (∀ a, ‖D a‖ = 2 * ‖DetHadamard.zetaDet Z.lam (deriv ζc 0) (ζc 1) a‖) ∧
      deriv ζc 0 = -(Real.log Real.goldenRatio : ℂ) ∧
      exp (DetHadamard.kappa0 D (deriv ζc 0)) = 2 * e10 ∧
      ∃ k : ℤ, DetHadamard.kappa0 D (deriv ζc 0) =
        Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) :=
  det_log2_golden_of_recessive' Z hσ hD hρ hDo hzeros hsib L.toRecessiveNormalForm

end K3Atoms.DetLG
