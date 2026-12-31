module

public import Mathlib
public import K3Atoms.DetLGExt
public import K3Atoms.DetLGUnique

/-!
# Theorem `thm:det-lg`(ii) at every order, from Dunster's theorem as a hypothesis

Supports arXiv:2608.12191v4: Theorem `thm:det-lg`(ii) (eq. `eq:lg-allorders`) and its proof
(Steps 8 and 9), with Lemma `lem:det-lg-coeff`, of App. `app:det-lg` (the same labels as in v3).

The proof combines three inputs:

* the Liouville normal form of `D` (`K3Atoms.DetLG.LiouvilleNormalForm`, the geometric
  Steps 1, 2, 4, 5 and 6, as for part (i)), with Olver's first-order theorem
  `K3Atoms.DetLG.volterraLG`, which is proved;
* **Dunster's order-`n` Liouville–Green theorem** on the line `ℓ_c`
  (T. M. Dunster, Thm. 1.1, with the error bounds (1.19)–(1.20)), as the hypothesis structure
  `DunsterLG`: the coefficients `F_m` of the exponential-form expansion, fixed by the Riccati
  recursion `F₁ = ψ/2`, `F_{m+1} = −(F_m′ + Σ_{j=1}^{m−1} F_j F_{m−j})/2`, their antiderivatives
  `E⁻_m` vanishing at `−∞`, the integrals `I_m = ∫_{ℓ_c} F_m`, and for every `n ≥ 1` and every
  `u` with `Re u > 0`, `|u| ≥ 1`, a pair of solutions
  `𝒲₀ = e^{A − ut}(1 + δ₀)`, `𝒲₂ = e^{B + ut}(1 + δ₂)` with
  `A = Σ_{m<n} (−1)^m E⁺_m u^{−m}`, `B = Σ_{m<n} E⁻_m u^{−m}` and the bounds
  `|δ₂|, ½|u^{−1}δ₂′| ≤ c_n |u|^{−n}`, `δ₀, δ₀′ → 0` at `+∞`, `δ₂ → 0` at `−∞`;
* the two period identities of Lemma `lem:det-lg-coeff`(b), (c), as the hypothesis structure
  `LGCoeffPeriods`: `I_{2j} = 0` for `j ≥ 1` and `I_{2k+1} = K_{2k+2}`, the coefficient of
  `Z_{2k+2}(γ₋)(a) = K_{2k+2} a^{ν_{k+1}}` (part (a) of the lemma is the recursion and the
  limits recorded in `DunsterLG`).

Everything else is proved here: the Wronskian of an exponential-form pair and its limit at
`+∞` (Step 9: `W = 2u e^{S}(1 + ϱ)` with `|ϱ| ≤ 2c_n|u|^{−n}`, `S = Σ_{m<n} I_m u^{−m}`), the
identification of the pair with the recessive solutions of the Liouville normal form
(uniqueness, `K3Atoms.DetLG.recessive_unique`), the reduction of `S` to
`Σ_{k=1}^{N−1} Z_{2k}(γ₋)(a)` for `n = 2N − 1`, the choice of `A_N` and `C_N`, and the branch:
the remainder is the principal `log(1 + ϱ)`, and the logarithm of eq. `eq:lg-allorders` is the
one of eq. `eq:lg-log` (continuity on the connected set `|arg a| < 2π/5`, `|a| ≥ A_N`, with
values in `2πiℤ`, and the limit `0` along the positive axis).

## Main definitions

* `ExpPair ψ u`: solutions of `𝒲″ = (u² + ψ)𝒲` on `ℝ` in exponential form.
* `DunsterPair`, `DunsterLG ψ`: Dunster's theorem on the line, as a hypothesis.
* `LGCoeffPeriods`: Lemma `lem:det-lg-coeff`(b), (c), as a hypothesis.
* `rhoN D K N a = D(a) e^{−κ₀ − Z_N(γ₋)(a)} − 1`: the relative remainder at order `N`.

## Main results

* `ExpPair.wronskian_eq_exp`, `ExpPair.wronskian_const`, `ExpPair.norm_rho_le_of_limits`:
  the Wronskian algebra and its limit at `+∞` (Step 9).
* `DunsterPair.isRecessiveTop`, `DunsterPair.isRecessiveBot`: the pair is recessive.
* `det_eq_dunster`: `D(a) = 2e^{iπ/10} e^{−uC + S}(1 + ϱ)`, `|ϱ| ≤ 2c_n|u|^{−n}`.
* `sum_periods`: `Σ_{m<2M+1} I_m u^{−m} = Σ_{k=1}^{M} K_{2k} a^{ν_k}`.
* `lgOrder_of_dunster`: **Theorem `thm:det-lg`(ii) at every order `N = M + 1`**, as
  `K3Atoms.DetTSystem.LGOrder D K N A C` (the form used downstream), with remainder
  `log(1 + rhoN)`.
* `det_lg_allorders`: the same with the branch of eq. `eq:lg-log`.
* `twoterm_of_dunster`, `eq_zero_iff_of_dunster`: Theorem `thm:det-twoterm`(i) and
  Cor. `cor:det-bs`(a) at every order, from these inputs, the `T`-system and the reflection.

## What is not formalized

Dunster's theorem itself (the Volterra equation of order `n` and its error-control functions
`χ_n`, `T_n`), part (a) of Lemma `lem:det-lg-coeff` beyond the recursion (the orders
`F_m = O(|ζ|^{−m−1})` at the ends of the strip and the parity), parts (b) and (c) (the total
derivatives `F_{2j} = P_{2j}′` and the contour argument identifying `∫_{ℓ_c} F_{2k+1}` with the
period of `s_{2k+2}` over `γ₋`), and the geometric input of `LiouvilleNormalForm`.

## References

* T. M. Dunster, Liouville–Green expansions of exponential form, with an application to
  modified Bessel functions, Proc. Roy. Soc. Edinburgh Sect. A 150 (2020), Thm. 1.1
* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 6 §§10–11
-/

@[expose] public section

open Complex Filter Topology K3Atoms.SpecialValues
open scoped Real

namespace K3Atoms.DetLGOrder

open K3Atoms.DetLG K3Atoms.DetTSystem

/-! ### Exponential-form pairs and their Wronskian (Step 9) -/

/-- **A pair of solutions of `𝒲″ = (u² + ψ(t))𝒲` on `ℝ` in exponential form**:
`𝒲₀ = e^{α − ut}(1 + δ₀)` and `𝒲₂ = e^{β + ut}(1 + δ₂)`, with derivatives
`𝒲₀′ = e^{α − ut}((α′ − u)(1 + δ₀) + δ₀′)` and `𝒲₂′ = e^{β + ut}((β′ + u)(1 + δ₂) + δ₂′)`. -/
structure ExpPair (ψ : ℝ → ℂ) (u : ℂ) where
  /-- The exponent `A` of `𝒲₀`. -/
  α : ℝ → ℂ
  /-- Its derivative. -/
  α' : ℝ → ℂ
  /-- The exponent `B` of `𝒲₂`. -/
  β : ℝ → ℂ
  /-- Its derivative. -/
  β' : ℝ → ℂ
  /-- The relative error of `𝒲₀`. -/
  δ₀ : ℝ → ℂ
  /-- Its derivative. -/
  δ₀' : ℝ → ℂ
  /-- The relative error of `𝒲₂`. -/
  δ₂ : ℝ → ℂ
  /-- Its derivative. -/
  δ₂' : ℝ → ℂ
  /-- The solution recessive at `+∞`. -/
  W₀ : ℝ → ℂ
  /-- Its derivative. -/
  W₀' : ℝ → ℂ
  /-- The solution recessive at `−∞`. -/
  W₂ : ℝ → ℂ
  /-- Its derivative. -/
  W₂' : ℝ → ℂ
  hasDerivAt_W₀ : ∀ t, HasDerivAt W₀ (W₀' t) t
  hasDerivAt_W₀' : ∀ t, HasDerivAt W₀' ((u ^ 2 + ψ t) * W₀ t) t
  hasDerivAt_W₂ : ∀ t, HasDerivAt W₂ (W₂' t) t
  hasDerivAt_W₂' : ∀ t, HasDerivAt W₂' ((u ^ 2 + ψ t) * W₂ t) t
  W₀_eq : ∀ t : ℝ, W₀ t = exp (α t - u * t) * (1 + δ₀ t)
  W₀'_eq : ∀ t : ℝ, W₀' t = exp (α t - u * t) * ((α' t - u) * (1 + δ₀ t) + δ₀' t)
  W₂_eq : ∀ t : ℝ, W₂ t = exp (β t + u * t) * (1 + δ₂ t)
  W₂'_eq : ∀ t : ℝ, W₂' t = exp (β t + u * t) * ((β' t + u) * (1 + δ₂ t) + δ₂' t)

namespace ExpPair

variable {ψ : ℝ → ℂ} {u : ℂ} (P : ExpPair ψ u)

/-- The Wronskian `W[𝒲₀, 𝒲₂](t) = 𝒲₀𝒲₂′ − 𝒲₀′𝒲₂`. -/
def wronskian (t : ℝ) : ℂ := P.W₀ t * P.W₂' t - P.W₀' t * P.W₂ t

/-- The Wronskian of the pair is constant. -/
theorem wronskian_const (t s : ℝ) : P.wronskian t = P.wronskian s := by
  have hd : ∀ x, HasDerivAt P.wronskian 0 x := by
    intro x
    have h := ((P.hasDerivAt_W₀ x).mul (P.hasDerivAt_W₂' x)).sub
      ((P.hasDerivAt_W₀' x).mul (P.hasDerivAt_W₂ x))
    convert h using 1
    · rfl
    · ring
  exact is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt) (fun x ↦ (hd x).deriv) t s

/-- The bracket `Q = (β′ − α′ + 2u)(1 + δ₀)(1 + δ₂) + (1 + δ₀)δ₂′ − δ₀′(1 + δ₂)` of Step 9. -/
def bracket (t : ℝ) : ℂ :=
  (P.β' t - P.α' t + 2 * u) * (1 + P.δ₀ t) * (1 + P.δ₂ t) + (1 + P.δ₀ t) * P.δ₂' t -
    P.δ₀' t * (1 + P.δ₂ t)

/-- **The Wronskian in exponential form** (Step 9):
`W = e^{α + β}[(β′ − α′ + 2u)(1 + δ₀)(1 + δ₂) + (1 + δ₀)δ₂′ − δ₀′(1 + δ₂)]`. -/
theorem wronskian_eq_exp (t : ℝ) : P.wronskian t = exp (P.α t + P.β t) * P.bracket t := by
  have h : exp (P.α t - u * t) * exp (P.β t + u * t) = exp (P.α t + P.β t) := by
    rw [← Complex.exp_add]; ring_nf
  rw [wronskian, P.W₀_eq, P.W₀'_eq, P.W₂_eq, P.W₂'_eq, bracket]
  linear_combination ((P.β' t - P.α' t + 2 * u) * (1 + P.δ₀ t) * (1 + P.δ₂ t) +
    (1 + P.δ₀ t) * P.δ₂' t - P.δ₀' t * (1 + P.δ₂ t)) * h

/-- The two decompositions behind the limit of Step 9: with `p = (β′ − α′)/(2u)`,
`e^{α + β − S}Q/(2u) − 1 − δ₂ − δ₂′/(2u)
 = (e^{α+β−S} − 1)Q/(2u) + (1 + δ₂)((1 + p)(1 + δ₀) − 1) + (δ₀δ₂′ − δ₀′(1 + δ₂))/(2u)`. -/
theorem bracket_decomp (hu : u ≠ 0) (t : ℝ) (e : ℂ) :
    e * (P.bracket t / (2 * u)) - 1 - P.δ₂ t - P.δ₂' t / (2 * u) =
      (e - 1) * (P.bracket t / (2 * u)) +
        ((1 + P.δ₂ t) * ((1 + (P.β' t - P.α' t) / (2 * u)) * (1 + P.δ₀ t) - 1) +
          (P.δ₀ t * P.δ₂' t - P.δ₀' t * (1 + P.δ₂ t)) / (2 * u)) := by
  simp only [bracket]
  field_simp
  ring

theorem bracket_div (hu : u ≠ 0) (t : ℝ) :
    P.bracket t / (2 * u) = (1 + (P.β' t - P.α' t) / (2 * u)) * (1 + P.δ₀ t) * (1 + P.δ₂ t) +
      ((1 + P.δ₀ t) * P.δ₂' t - P.δ₀' t * (1 + P.δ₂ t)) / (2 * u) := by
  simp only [bracket]
  field_simp
  ring

/-- **The limit of the Wronskian at `+∞`** (Step 9): if `α → 0`, `β → S`, `β′ − α′ → 0`,
`δ₀ → 0` and `δ₀′ → 0` at `+∞`, and `|δ₂| ≤ κ`, `|δ₂′| ≤ 2|u|κ` on the line, then
`W = 2u e^{S}(1 + ϱ)` with `|ϱ| ≤ 2κ`. -/
theorem norm_rho_le_of_limits (hu : u ≠ 0) {S : ℂ} {κ : ℝ}
    (hα : Tendsto P.α atTop (𝓝 0)) (hβ : Tendsto P.β atTop (𝓝 S))
    (hp : Tendsto (fun t ↦ P.β' t - P.α' t) atTop (𝓝 0))
    (h0 : Tendsto P.δ₀ atTop (𝓝 0)) (h0' : Tendsto P.δ₀' atTop (𝓝 0))
    (h2 : ∀ t, ‖P.δ₂ t‖ ≤ κ) (h2' : ∀ t, ‖P.δ₂' t‖ ≤ 2 * ‖u‖ * κ) :
    ‖P.wronskian 0 / (2 * u * exp S) - 1‖ ≤ 2 * κ := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hκ : 0 ≤ κ := (norm_nonneg _).trans (h2 0)
  have h2u : ‖(2 : ℂ) * u‖ = 2 * ‖u‖ := by rw [norm_mul, Complex.norm_two]
  set ϱ := P.wronskian 0 / (2 * u * exp S) - 1 with hϱ
  -- the error term `g` and its majorant `Φ`
  set e : ℝ → ℂ := fun t ↦ exp (P.α t + P.β t - S) with he
  set g : ℝ → ℂ := fun t ↦ e t * (P.bracket t / (2 * u)) - 1 - P.δ₂ t - P.δ₂' t / (2 * u)
    with hg
  have hϱg : ∀ t, ϱ = g t + P.δ₂ t + P.δ₂' t / (2 * u) := by
    intro t
    have hw : P.wronskian 0 = exp (P.α t + P.β t) * P.bracket t :=
      (P.wronskian_const 0 t).trans (P.wronskian_eq_exp t)
    simp only [hϱ, hg, he, hw, Complex.exp_sub]
    have := Complex.exp_ne_zero S
    field_simp
    ring
  set Φ : ℝ → ℝ := fun t ↦ ‖e t - 1‖ * ((1 + ‖(P.β' t - P.α' t) / (2 * u)‖) *
      (1 + ‖P.δ₀ t‖) * (1 + κ) + ((1 + ‖P.δ₀ t‖) * κ + ‖P.δ₀' t‖ * (1 + κ) / (2 * ‖u‖))) +
    ((1 + κ) * ‖(1 + (P.β' t - P.α' t) / (2 * u)) * (1 + P.δ₀ t) - 1‖ +
      (‖P.δ₀ t‖ * κ + ‖P.δ₀' t‖ * (1 + κ) / (2 * ‖u‖))) with hΦ
  have hn2 : ∀ t, ‖1 + P.δ₂ t‖ ≤ 1 + κ := fun t ↦
    (norm_add_le _ _).trans (by rw [norm_one]; linarith [h2 t])
  have hn0 : ∀ t, ‖1 + P.δ₀ t‖ ≤ 1 + ‖P.δ₀ t‖ := fun t ↦
    (norm_add_le _ _).trans (by rw [norm_one])
  have hgΦ : ∀ t, ‖g t‖ ≤ Φ t := by
    intro t
    have hQ : ‖P.bracket t / (2 * u)‖ ≤ (1 + ‖(P.β' t - P.α' t) / (2 * u)‖) *
        (1 + ‖P.δ₀ t‖) * (1 + κ) + ((1 + ‖P.δ₀ t‖) * κ + ‖P.δ₀' t‖ * (1 + κ) / (2 * ‖u‖)) := by
      rw [P.bracket_div hu]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul]
        have h1 : ‖1 + (P.β' t - P.α' t) / (2 * u)‖ ≤ 1 + ‖(P.β' t - P.α' t) / (2 * u)‖ :=
          (norm_add_le _ _).trans (by rw [norm_one])
        gcongr
        · exact hn0 t
        · exact hn2 t
      · rw [norm_div, h2u, div_le_iff₀ (by positivity)]
        have : ‖(1 + P.δ₀ t) * P.δ₂' t - P.δ₀' t * (1 + P.δ₂ t)‖ ≤
            (1 + ‖P.δ₀ t‖) * (2 * ‖u‖ * κ) + ‖P.δ₀' t‖ * (1 + κ) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          gcongr
          · exact hn0 t
          · exact h2' t
          · exact hn2 t
        calc _ ≤ _ := this
          _ = ((1 + ‖P.δ₀ t‖) * κ + ‖P.δ₀' t‖ * (1 + κ) / (2 * ‖u‖)) * (2 * ‖u‖) := by
            field_simp
    have hR : ‖(P.δ₀ t * P.δ₂' t - P.δ₀' t * (1 + P.δ₂ t)) / (2 * u)‖ ≤
        ‖P.δ₀ t‖ * κ + ‖P.δ₀' t‖ * (1 + κ) / (2 * ‖u‖) := by
      rw [norm_div, h2u, div_le_iff₀ (by positivity)]
      have : ‖P.δ₀ t * P.δ₂' t - P.δ₀' t * (1 + P.δ₂ t)‖ ≤
          ‖P.δ₀ t‖ * (2 * ‖u‖ * κ) + ‖P.δ₀' t‖ * (1 + κ) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        gcongr
        · exact h2' t
        · exact hn2 t
      calc _ ≤ _ := this
        _ = (‖P.δ₀ t‖ * κ + ‖P.δ₀' t‖ * (1 + κ) / (2 * ‖u‖)) * (2 * ‖u‖) := by
          field_simp
    simp only [hg]
    rw [P.bracket_decomp hu t (e t)]
    refine (norm_add_le _ _).trans ?_
    simp only [hΦ]
    refine add_le_add ?_ ?_
    · rw [norm_mul]; gcongr
    · refine (norm_add_le _ _).trans (add_le_add ?_ hR)
      rw [norm_mul]; gcongr; exact hn2 t
  -- `Φ → 0`
  have hpu : Tendsto (fun t ↦ (P.β' t - P.α' t) / (2 * u)) atTop (𝓝 0) := by
    simpa using hp.div_const (2 * u)
  have hE : Tendsto e atTop (𝓝 1) := by
    have := ((hα.add hβ).sub_const S).cexp
    rwa [show exp (0 + S - S) = 1 by simp] at this
  have hΦt : Tendsto Φ atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ ‖e t - 1‖) atTop (𝓝 0) := by
      have := (hE.sub_const 1).norm
      rwa [show ‖(1 : ℂ) - 1‖ = 0 by simp] at this
    have h3 : Tendsto (fun t ↦ ‖(1 + (P.β' t - P.α' t) / (2 * u)) * (1 + P.δ₀ t) - 1‖) atTop
        (𝓝 0) := by
      have := ((((tendsto_const_nhds (x := (1 : ℂ))).add hpu).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).add h0)).sub_const 1).norm
      rwa [show ‖(1 + 0) * (1 + 0) - (1 : ℂ)‖ = 0 by simp] at this
    have h4 : Tendsto (fun t ↦ ‖P.δ₀ t‖) atTop (𝓝 0) := by
      simpa using h0.norm
    have h5 : Tendsto (fun t ↦ ‖P.δ₀' t‖) atTop (𝓝 0) := by
      simpa using h0'.norm
    have hpn : Tendsto (fun t ↦ ‖(P.β' t - P.α' t) / (2 * u)‖) atTop (𝓝 0) := by
      simpa using hpu.norm
    have key : Tendsto Φ atTop (𝓝 (0 * ((1 + 0) * (1 + 0) * (1 + κ) +
        ((1 + 0) * κ + 0 * (1 + κ) / (2 * ‖u‖))) +
        ((1 + κ) * 0 + (0 * κ + 0 * (1 + κ) / (2 * ‖u‖))))) :=
      (h1.mul ((((tendsto_const_nhds.add hpn).mul (tendsto_const_nhds.add h4)).mul
        tendsto_const_nhds).add (((tendsto_const_nhds.add h4).mul tendsto_const_nhds).add
        ((h5.mul tendsto_const_nhds).div_const (2 * ‖u‖))))).add
      ((tendsto_const_nhds.mul h3).add ((h4.mul tendsto_const_nhds).add
        ((h5.mul tendsto_const_nhds).div_const (2 * ‖u‖))))
    have hL : (0 : ℝ) * ((1 + 0) * (1 + 0) * (1 + κ) +
        ((1 + 0) * κ + 0 * (1 + κ) / (2 * ‖u‖))) +
        ((1 + κ) * 0 + (0 * κ + 0 * (1 + κ) / (2 * ‖u‖))) = 0 := by ring
    rwa [hL] at key
  -- conclusion
  clear_value Φ g e ϱ
  have hbd : ∀ t, ‖ϱ‖ - 2 * κ ≤ Φ t := by
    intro t
    have h2u' : ‖P.δ₂' t / (2 * u)‖ ≤ κ := by
      rw [norm_div, h2u, div_le_iff₀ (by positivity)]
      linarith [h2' t]
    have h3 : ‖g t + P.δ₂ t + P.δ₂' t / (2 * u)‖ ≤ ‖g t‖ + ‖P.δ₂ t‖ + ‖P.δ₂' t / (2 * u)‖ :=
      norm_add₃_le
    rw [← hϱg t] at h3
    linarith [hgΦ t, h2 t]
  have := ge_of_tendsto' hΦt hbd
  linarith

end ExpPair

/-! ### Dunster's theorem on the line, as a hypothesis -/

/-- **The pair of Dunster's theorem at order `n`** (Dunster, Thm. 1.1, on the line `ℓ_c`
with reference points `±∞`): an exponential-form pair with
`A = Σ_{m=1}^{n−1} (−1)^m E⁺_m u^{−m}`, `E⁺_m = E⁻_m − I_m`, `B = Σ_{m=1}^{n−1} E⁻_m u^{−m}`,
and the error bounds (1.19)–(1.20) in the form used in Step 8 (v4, proof of
Theorem `thm:det-lg`(ii)): `δ₀, δ₀′ → 0` at `+∞`, `δ₂ → 0` at `−∞`, and
`|δ₂| ≤ κ`, `|δ₂′| ≤ 2|u|κ` on the whole line (`κ = κ₋`, bounded by `c_n|u|^{−n}`).

v3: beyond (cf. thm:det-lg, l. 6978) -/
structure DunsterPair (ψ : ℝ → ℂ) (F E : ℕ → ℝ → ℂ) (I : ℕ → ℂ) (u : ℂ) (n : ℕ) (κ : ℝ)
    extends ExpPair ψ u where
  α_eq : ∀ t, α t = ∑ m ∈ Finset.Ico 1 n, (-1) ^ m * (E m t - I m) / u ^ m
  α'_eq : ∀ t, α' t = ∑ m ∈ Finset.Ico 1 n, (-1) ^ m * F m t / u ^ m
  β_eq : ∀ t, β t = ∑ m ∈ Finset.Ico 1 n, E m t / u ^ m
  β'_eq : ∀ t, β' t = ∑ m ∈ Finset.Ico 1 n, F m t / u ^ m
  δ₀_atTop : Tendsto δ₀ atTop (𝓝 0)
  δ₀'_atTop : Tendsto δ₀' atTop (𝓝 0)
  δ₂_atBot : Tendsto δ₂ atBot (𝓝 0)
  δ₂_le : ∀ t, ‖δ₂ t‖ ≤ κ
  δ₂'_le : ∀ t, ‖δ₂' t‖ ≤ 2 * ‖u‖ * κ

/-- **Dunster's order-`n` Liouville–Green theorem on the line, as a hypothesis**, for the
equation `𝒲″ = (u² + ψ)𝒲` of the Liouville normal form (Step 8 of the proof of
Theorem `thm:det-lg`(ii), v4; Dunster, Thm. 1.1, (1.19)–(1.20) and Rem. 1).

* `F m` are the coefficients of the exponential-form expansion
  `𝒲 = exp(uζ + Σ_m E_m u^{−m})`, `E_m′ = F_m`, fixed by the Riccati recursion
  (`F_one`, `F_succ`; Dunster (1.9)–(1.12)); they tend to `0` at both ends (Lemma
  `lem:det-lg-coeff`(a)).
* `E m` is `E⁻_m(t) = ∫_{−∞}^t F_m`, `I m = ∫_{ℓ_c} F_m` its limit at `+∞`.
* `pair`: for every `n ≥ 1` and every `u` with `Re u > 0` (the line is progressive for every
  such `u`) and `|u| ≥ 1`, a Dunster pair with `κ₋ ≤ c_n |u|^{−n}`; `c_n` depends on `ψ` and
  `n` only.

TRUE for the potential `ψ` of the Liouville normal form of the spectral determinant: this is
Step 8 of the proof, with `c_n` computable by quadrature (Dunster, Rem. 2).

v3: beyond (cf. thm:det-lg, l. 6978; lem:det-lg-coeff, l. 7144) -/
structure DunsterLG (ψ : ℝ → ℂ) where
  /-- The coefficients `F_m` (`m ≥ 1`). -/
  F : ℕ → ℝ → ℂ
  /-- Their derivatives. -/
  F' : ℕ → ℝ → ℂ
  hasDerivAt_F : ∀ m t, HasDerivAt (F m) (F' m t) t
  F_one : ∀ t, F 1 t = ψ t / 2
  F_succ : ∀ m, 1 ≤ m → ∀ t,
    F (m + 1) t = -(F' m t + ∑ j ∈ Finset.Ico 1 m, F j t * F (m - j) t) / 2
  F_atTop : ∀ m, Tendsto (F m) atTop (𝓝 0)
  F_atBot : ∀ m, Tendsto (F m) atBot (𝓝 0)
  /-- `E⁻_m(t) = ∫_{−∞}^t F_m`. -/
  E : ℕ → ℝ → ℂ
  hasDerivAt_E : ∀ m t, HasDerivAt (E m) (F m t) t
  E_atBot : ∀ m, Tendsto (E m) atBot (𝓝 0)
  /-- `I_m = ∫_{ℓ_c} F_m`. -/
  I : ℕ → ℂ
  E_atTop : ∀ m, Tendsto (E m) atTop (𝓝 (I m))
  /-- Dunster's constants `c_n`. -/
  c : ℕ → ℝ
  pair : ∀ n, 1 ≤ n → ∀ u : ℂ, 0 < u.re → 1 ≤ ‖u‖ →
    Nonempty (DunsterPair ψ F E I u n (c n / ‖u‖ ^ n))

/-- **The period identities of Lemma `lem:det-lg-coeff`(b), (c), as a hypothesis**:
`∫_{ℓ_c} F_{2j} = 0` for `j ≥ 1`, and `∫_{ℓ_c} F_{2k+1} = K_{2k+2}`, where
`u^{−2k−1}∫_{ℓ_c} F_{2k+1} = Z_{2k+2}(γ₋)(a) = K_{2k+2} a^{ν_{k+1}}`. In the paper (b) follows
from the constancy of the Wronskian of the two formal solutions and (c) from closing the
trajectory by an arc and the weighted homogeneity of `s_k`.

v3: beyond (cf. lem:det-lg-coeff, l. 7144) -/
structure LGCoeffPeriods {ψ : ℝ → ℂ} (H : DunsterLG ψ) (K : ℕ → ℂ) : Prop where
  even : ∀ j, 1 ≤ j → H.I (2 * j) = 0
  odd : ∀ k, H.I (2 * k + 1) = K (k + 1)

namespace DunsterPair

variable {ψ : ℝ → ℂ} {H : DunsterLG ψ} {u : ℂ} {n : ℕ} {κ : ℝ}
  (P : DunsterPair ψ H.F H.E H.I u n κ)

include P in
theorem tendsto_α : Tendsto P.α atTop (𝓝 0) := by
  have : Tendsto (fun t ↦ ∑ m ∈ Finset.Ico 1 n, (-1) ^ m * (H.E m t - H.I m) / u ^ m) atTop
      (𝓝 (∑ m ∈ Finset.Ico 1 n, (-1) ^ m * (H.I m - H.I m) / u ^ m)) :=
    tendsto_finsetSum _ fun m _ ↦ ((((H.E_atTop m).sub_const _).const_mul _).div_const _)
  simp only [sub_self, mul_zero, zero_div, Finset.sum_const_zero] at this
  exact this.congr fun t ↦ (P.α_eq t).symm

include P in
theorem tendsto_β :
    Tendsto P.β atTop (𝓝 (∑ m ∈ Finset.Ico 1 n, H.I m / u ^ m)) :=
  (tendsto_finsetSum _ fun m _ ↦ ((H.E_atTop m).div_const _)).congr fun t ↦ (P.β_eq t).symm

include P in
theorem tendsto_β_atBot : Tendsto P.β atBot (𝓝 0) := by
  have : Tendsto (fun t ↦ ∑ m ∈ Finset.Ico 1 n, H.E m t / u ^ m) atBot
      (𝓝 (∑ m ∈ Finset.Ico 1 n, (0 : ℂ) / u ^ m)) :=
    tendsto_finsetSum _ fun m _ ↦ ((H.E_atBot m).div_const _)
  simp only [zero_div, Finset.sum_const_zero] at this
  exact this.congr fun t ↦ (P.β_eq t).symm

include P in
theorem tendsto_α' : Tendsto P.α' atTop (𝓝 0) := by
  have : Tendsto (fun t ↦ ∑ m ∈ Finset.Ico 1 n, (-1) ^ m * H.F m t / u ^ m) atTop
      (𝓝 (∑ m ∈ Finset.Ico 1 n, (-1) ^ m * (0 : ℂ) / u ^ m)) :=
    tendsto_finsetSum _ fun m _ ↦ (((H.F_atTop m).const_mul _).div_const _)
  simp only [mul_zero, zero_div, Finset.sum_const_zero] at this
  exact this.congr fun t ↦ (P.α'_eq t).symm

include P in
theorem tendsto_β' : Tendsto P.β' atTop (𝓝 0) := by
  have : Tendsto (fun t ↦ ∑ m ∈ Finset.Ico 1 n, H.F m t / u ^ m) atTop
      (𝓝 (∑ m ∈ Finset.Ico 1 n, (0 : ℂ) / u ^ m)) :=
    tendsto_finsetSum _ fun m _ ↦ ((H.F_atTop m).div_const _)
  simp only [zero_div, Finset.sum_const_zero] at this
  exact this.congr fun t ↦ (P.β'_eq t).symm

include P in
theorem tendsto_β'_atBot : Tendsto P.β' atBot (𝓝 0) := by
  have : Tendsto (fun t ↦ ∑ m ∈ Finset.Ico 1 n, H.F m t / u ^ m) atBot
      (𝓝 (∑ m ∈ Finset.Ico 1 n, (0 : ℂ) / u ^ m)) :=
    tendsto_finsetSum _ fun m _ ↦ ((H.F_atBot m).div_const _)
  simp only [zero_div, Finset.sum_const_zero] at this
  exact this.congr fun t ↦ (P.β'_eq t).symm

/-- **`𝒲₀` is the solution recessive at `+∞`**, normalised by `𝒲₀e^{ut} → 1`. -/
theorem isRecessiveTop : IsRecessiveTop ψ u P.W₀ P.W₀' := by
  refine ⟨P.hasDerivAt_W₀, P.hasDerivAt_W₀', ?_, ?_⟩
  · have e : ∀ t : ℝ, P.W₀ t * exp (u * t) = exp (P.α t) * (1 + P.δ₀ t) := by
      intro t
      rw [P.W₀_eq, mul_right_comm, ← Complex.exp_add, sub_add_cancel]
    have := (P.tendsto_α.cexp).mul ((tendsto_const_nhds (x := (1 : ℂ))).add P.δ₀_atTop)
    simp only [Complex.exp_zero, add_zero, mul_one] at this
    exact this.congr fun t ↦ (e t).symm
  · have e : ∀ t : ℝ, (P.W₀' t + u * P.W₀ t) * exp (u * t) =
        exp (P.α t) * (P.α' t * (1 + P.δ₀ t) + P.δ₀' t) := by
      intro t
      rw [P.W₀'_eq, P.W₀_eq]
      have : exp (P.α t - u * t) * exp (u * t) = exp (P.α t) := by
        rw [← Complex.exp_add, sub_add_cancel]
      linear_combination (P.α' t * (1 + P.δ₀ t) + P.δ₀' t) * this
    have := (P.tendsto_α.cexp).mul ((P.tendsto_α'.mul ((tendsto_const_nhds (x := (1 : ℂ))).add
      P.δ₀_atTop)).add P.δ₀'_atTop)
    simp only [Complex.exp_zero, zero_mul, add_zero, mul_zero] at this
    exact (this.congr fun t ↦ (e t).symm).norm.isBoundedUnder_le

/-- **`𝒲₂` is the solution recessive at `−∞`**, normalised by `𝒲₂e^{−ut} → 1`. -/
theorem isRecessiveBot : IsRecessiveBot ψ u P.W₂ P.W₂' := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans (P.δ₂_le 0)
  refine ⟨P.hasDerivAt_W₂, P.hasDerivAt_W₂', ?_, ?_⟩
  · have e : ∀ t : ℝ, P.W₂ t * exp (-(u * t)) = exp (P.β t) * (1 + P.δ₂ t) := by
      intro t
      rw [P.W₂_eq, mul_right_comm, ← Complex.exp_add, add_neg_cancel_right]
    have := (P.tendsto_β_atBot.cexp).mul ((tendsto_const_nhds (x := (1 : ℂ))).add P.δ₂_atBot)
    simp only [Complex.exp_zero, add_zero, mul_one] at this
    exact this.congr fun t ↦ (e t).symm
  · have e : ∀ t : ℝ, (P.W₂' t - u * P.W₂ t) * exp (-(u * t)) =
        exp (P.β t) * (P.β' t * (1 + P.δ₂ t) + P.δ₂' t) := by
      intro t
      rw [P.W₂'_eq, P.W₂_eq]
      have : exp (P.β t + u * t) * exp (-(u * t)) = exp (P.β t) := by
        rw [← Complex.exp_add, add_neg_cancel_right]
      linear_combination (P.β' t * (1 + P.δ₂ t) + P.δ₂' t) * this
    have hmaj : Tendsto (fun t ↦ ‖exp (P.β t)‖ * (‖P.β' t‖ * (1 + κ) + 2 * ‖u‖ * κ)) atBot
        (𝓝 (‖exp 0‖ * (‖(0 : ℂ)‖ * (1 + κ) + 2 * ‖u‖ * κ))) :=
      (P.tendsto_β_atBot.cexp.norm).mul ((P.tendsto_β'_atBot.norm.mul_const _).add_const _)
    refine hmaj.isBoundedUnder_le.mono_le (Eventually.of_forall fun t ↦ ?_)
    show ‖(P.W₂' t - u * P.W₂ t) * exp (-(u * t))‖ ≤
      ‖exp (P.β t)‖ * (‖P.β' t‖ * (1 + κ) + 2 * ‖u‖ * κ)
    rw [e t, norm_mul]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ?_ (P.δ₂'_le t))
    rw [norm_mul]
    gcongr
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith [P.δ₂_le t])

end DunsterPair

/-! ### The determinant at order `n` -/

/-- **`D` at order `n`** (Steps 8 and 9 of the proof of Theorem `thm:det-lg`(ii)): for
`|arg a| < 2π/5` and `|a| ≥ 1`, with `u = a^{5/4}`,
`D(a) = 2e^{iπ/10} exp(−uC + Σ_{m=1}^{n−1} I_m u^{−m})(1 + ϱ)` with `|ϱ| ≤ 2c_n|u|^{−n}`.

v3: beyond (cf. thm:det-lg, l. 6978) -/
theorem det_eq_dunster {D : ℂ → ℂ} (NF : LiouvilleNormalForm D) (H : DunsterLG NF.ψ) {n : ℕ}
    (hn : 1 ≤ n) {a : ℂ} (ha : a ≠ 0) (harg : |arg a| < 2 * π / 5) (h1 : 1 ≤ ‖a‖) :
    ∃ ϱ : ℂ, D a = 2 * e10 * exp (-(a ^ (5 / 4 : ℂ) * NF.C) +
        ∑ m ∈ Finset.Ico 1 n, H.I m / (a ^ (5 / 4 : ℂ)) ^ m) * (1 + ϱ) ∧
      ‖ϱ‖ ≤ 2 * (H.c n / ‖a ^ (5 / 4 : ℂ)‖ ^ n) := by
  set u := a ^ (5 / 4 : ℂ) with hu_def
  have hre := re_cpow_pos ha harg
  have hu0 : u ≠ 0 := fun h ↦ by rw [← hu_def, h, zero_re] at hre; exact lt_irrefl _ hre
  have hnorm : ‖u‖ = ‖a‖ ^ (5 / 4 : ℝ) := by
    rw [hu_def, show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
  have hu1 : 1 ≤ ‖u‖ := by rw [hnorm]; exact Real.one_le_rpow h1 (by norm_num)
  obtain ⟨P⟩ := H.pair n hn u hre hu1
  set R := NF.toRecessiveNormalForm volterraLG
  obtain ⟨y₀, y₀', y₂, y₂', h₀, h₂, hD⟩ := R.wronskian a ha harg
  have hq : Continuous fun t ↦ u ^ 2 + NF.ψ t := continuous_const.add NF.ψ_cont
  have T := P.isRecessiveTop
  have B := P.isRecessiveBot
  obtain ⟨e₀, e₀'⟩ := recessive_unique hq hre h₀.hasDerivAt h₀.hasDerivAt' T.hasDerivAt
    T.hasDerivAt' h₀.tendsto T.tendsto h₀.bounded T.bounded
  obtain ⟨e₂, e₂'⟩ := recessive_unique_atBot hq hre h₂.hasDerivAt h₂.hasDerivAt' B.hasDerivAt
    B.hasDerivAt' h₂.tendsto B.tendsto h₂.bounded B.bounded
  set S := ∑ m ∈ Finset.Ico 1 n, H.I m / u ^ m with hS
  have hp : Tendsto (fun t ↦ P.β' t - P.α' t) atTop (𝓝 0) := by
    simpa using P.tendsto_β'.sub P.tendsto_α'
  have hbound := P.toExpPair.norm_rho_le_of_limits hu0 P.tendsto_α P.tendsto_β hp
    P.δ₀_atTop P.δ₀'_atTop P.δ₂_le P.δ₂'_le
  refine ⟨P.toExpPair.wronskian 0 / (2 * u * exp S) - 1, ?_, hbound⟩
  have hW : y₀ 0 * y₂' 0 - y₀' 0 * y₂ 0 = P.toExpPair.wronskian 0 := by
    rw [e₀, e₀', e₂, e₂']; rfl
  have hD' : D a = e10 * exp (-(u * NF.C)) * u⁻¹ * P.toExpPair.wronskian 0 := by
    rw [hD, hW]; rfl
  rw [hD', Complex.exp_add]
  have := Complex.exp_ne_zero S
  field_simp
  ring

/-! ### The sum of the periods -/

theorem inv_cpow_pow {a : ℂ} (m : ℕ) :
    ((a ^ (5 / 4 : ℂ)) ^ m)⁻¹ = a ^ (-(5 / 4 * m : ℂ)) := by
  rw [← cpow_mul_nat, cpow_neg]

/-- **The exponent of Step 9 for `n = 2M + 1`** (with Lemma `lem:det-lg-coeff`(b), (c)):
`Σ_{m=1}^{2M} I_m u^{−m} = Σ_{k=1}^{M} K_{2k} a^{ν_k}`, `u = a^{5/4}`.

v3: beyond (cf. thm:det-lg, l. 6978; lem:det-lg-coeff, l. 7144) -/
theorem sum_periods {ψ : ℝ → ℂ} {H : DunsterLG ψ} {K : ℕ → ℂ} (hP : LGCoeffPeriods H K)
    (a : ℂ) (M : ℕ) :
    ∑ m ∈ Finset.Ico 1 (2 * M + 1), H.I m / (a ^ (5 / 4 : ℂ)) ^ m =
      ∑ k ∈ Finset.Ico 1 (M + 1), K k * a ^ (nu k : ℂ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = (2 * M + 1 + 1) + 1 by ring,
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1)]
    have h1 : H.I (2 * M + 1 + 1) = 0 := by
      rw [show 2 * M + 1 + 1 = 2 * (M + 1) by ring]; exact hP.even _ (by omega)
    rw [h1, zero_div, add_zero, hP.odd M, div_eq_mul_inv, inv_cpow_pow]
    congr 3
    simp only [nu]; push_cast; ring

/-- `Z_{M+1}(γ₋)(a) = K₀a^{5/4} + Σ_{k=1}^{M} K_{2k} a^{ν_k}`. -/
theorem Zm_succ_eq (K : ℕ → ℂ) (M : ℕ) (a : ℂ) :
    Zm K (M + 1) a = K 0 * a ^ (5 / 4 : ℂ) + ∑ k ∈ Finset.Ico 1 (M + 1), K k * a ^ (nu k : ℂ) := by
  rw [Zm, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  congr 3
  simp only [nu]; push_cast; ring

/-! ### Theorem `thm:det-lg`(ii) -/

/-- The relative remainder at order `N`: `ϱ_N(a) = D(a) e^{−κ₀ − Z_N(γ₋)(a)} − 1`. -/
noncomputable def rhoN (D : ℂ → ℂ) (K : ℕ → ℂ) (N : ℕ) (a : ℂ) : ℂ :=
  D a * exp (-(kappa0 + Zm K N a)) - 1

/-- The threshold `A_N = max(1, (4cp + 1)^{4/5})`, `cp = max(c_{2M+1}, 0)`. -/
noncomputable def thrA {ψ : ℝ → ℂ} (H : DunsterLG ψ) (M : ℕ) : ℝ :=
  max 1 ((4 * max (H.c (2 * M + 1)) 0 + 1) ^ (4 / 5 : ℝ))

theorem one_le_thrA {ψ : ℝ → ℂ} (H : DunsterLG ψ) (M : ℕ) : 1 ≤ thrA H M := le_max_left _ _

/-- The bound of Step 9 in the variable `a`: for `|a| ≥ A_N`, `|ϱ_N(a)| ≤ 2cp|a|^{ν_N} ≤ 1/2`,
`N = M + 1`. -/
theorem rhoN_bound {D : ℂ → ℂ} (NF : LiouvilleNormalForm D) (H : DunsterLG NF.ψ) {K : ℕ → ℂ}
    (hP : LGCoeffPeriods H K) (hK0 : K 0 = -NF.C) (M : ℕ) {a : ℂ} (ha : a ≠ 0)
    (harg : |arg a| < 2 * π / 5) (hA : thrA H M ≤ ‖a‖) :
    D a = exp (kappa0 + Zm K (M + 1) a) * (1 + rhoN D K (M + 1) a) ∧
      ‖rhoN D K (M + 1) a‖ ≤ 2 * max (H.c (2 * M + 1)) 0 * ‖a‖ ^ nu (M + 1) ∧
      ‖rhoN D K (M + 1) a‖ ≤ 1 / 2 := by
  set cp := max (H.c (2 * M + 1)) 0 with hcp
  have hc0 : 0 ≤ cp := le_max_right _ _
  have h1 : 1 ≤ ‖a‖ := (one_le_thrA H M).trans hA
  have hpos : 0 < ‖a‖ := by linarith
  obtain ⟨ϱ, hD, hϱ⟩ := det_eq_dunster NF H (n := 2 * M + 1) (by omega) ha harg h1
  -- the exponent
  have hexp : -(a ^ (5 / 4 : ℂ) * NF.C) +
      ∑ m ∈ Finset.Ico 1 (2 * M + 1), H.I m / (a ^ (5 / 4 : ℂ)) ^ m = Zm K (M + 1) a := by
    rw [sum_periods hP, Zm_succ_eq, hK0]; ring
  rw [hexp, ← exp_kappa0, ← Complex.exp_add] at hD
  have hρ : rhoN D K (M + 1) a = ϱ := by
    rw [rhoN, hD, mul_comm, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul, add_sub_cancel_left]
  -- the bound in `a`
  have hnorm : ‖a ^ (5 / 4 : ℂ)‖ = ‖a‖ ^ (5 / 4 : ℝ) := by
    rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
  have hpow : ‖a ^ (5 / 4 : ℂ)‖ ^ (2 * M + 1) = (‖a‖ ^ nu (M + 1))⁻¹ := by
    rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le]
    congr 1; simp only [nu]; push_cast; ring
  have hb1 : ‖ϱ‖ ≤ 2 * cp * ‖a‖ ^ nu (M + 1) := by
    refine hϱ.trans ?_
    rw [hpow, div_inv_eq_mul]
    have : H.c (2 * M + 1) ≤ cp := le_max_left _ _
    have : 0 ≤ ‖a‖ ^ nu (M + 1) := Real.rpow_nonneg hpos.le _
    nlinarith
  refine ⟨by rw [hρ]; exact hD, hρ ▸ hb1, ?_⟩
  rw [hρ]
  refine hb1.trans ?_
  -- `|a|^{ν_N} ≤ |a|^{−5/4} ≤ 1/(4cp + 1)`
  have hnu : nu (M + 1) ≤ -(5 / 4) := by simp only [nu]; push_cast; nlinarith
  have hle1 : ‖a‖ ^ nu (M + 1) ≤ ‖a‖ ^ (-(5 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le h1 hnu
  have hA' : (4 * cp + 1) ≤ ‖a‖ ^ (5 / 4 : ℝ) := by
    have : (4 * cp + 1) ^ (4 / 5 : ℝ) ≤ ‖a‖ := (le_max_right _ _).trans hA
    calc 4 * cp + 1 = ((4 * cp + 1) ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ ‖a‖ ^ (5 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
  have hle2 : ‖a‖ ^ (-(5 / 4 : ℝ)) ≤ (4 * cp + 1)⁻¹ := by
    rw [Real.rpow_neg hpos.le]
    exact inv_anti₀ (by positivity) hA'
  have h3 : 2 * cp * (4 * cp + 1)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  calc 2 * cp * ‖a‖ ^ nu (M + 1) ≤ 2 * cp * (4 * cp + 1)⁻¹ := by gcongr; exact hle1.trans hle2
    _ ≤ 1 / 2 := h3

/-- **Theorem `thm:det-lg`(ii) at order `N = M + 1`** (eq. `eq:lg-allorders`, in the
branch-free form `LGOrder` used by Theorem `thm:det-twoterm`): from the Liouville normal form,
Dunster's theorem on the line (`DunsterLG`) and Lemma `lem:det-lg-coeff`(b), (c)
(`LGCoeffPeriods`), with `K₀ = −C` the Liouville constant,
`D(a) = exp(κ₀ + Z_N(γ₋)(a) + r_N(a))` with `r_N = log(1 + ϱ_N)` (principal) and
`|r_N(a)| ≤ C_N|a|^{5/4 − 5N/2}` for `|arg a| < 2π/5`, `|a| ≥ A_N`, where
`A_N = max(1, (4cp + 1)^{4/5})`, `C_N = 3cp`, `cp = max(c_{2N−1}, 0)`.

v3-note: Dunster's theorem and Lemma `lem:det-lg-coeff`(b), (c) are hypotheses
(`DunsterLG`, `LGCoeffPeriods`), with the geometric input `LiouvilleNormalForm` as in part (i).

v3: thm:det-lg, l. 6978; eq:lg-allorders, l. 6997 -/
noncomputable def lgOrder_of_dunster {D : ℂ → ℂ} (NF : LiouvilleNormalForm D)
    (H : DunsterLG NF.ψ) {K : ℕ → ℂ} (hP : LGCoeffPeriods H K) (hK0 : K 0 = -NF.C) (M : ℕ) :
    LGOrder D K (M + 1) (thrA H M) (3 * max (H.c (2 * M + 1)) 0) where
  r a := log (1 + rhoN D K (M + 1) a)
  eq a ha harg hA := by
    obtain ⟨hD, -, hs⟩ := rhoN_bound NF H hP hK0 M ha harg hA
    have hne : 1 + rhoN D K (M + 1) a ≠ 0 := by
      intro h
      have : rhoN D K (M + 1) a = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at hs; norm_num at hs
    rw [Complex.exp_add, Complex.exp_log hne]
    exact hD
  bound a ha harg hA := by
    obtain ⟨-, hb, hs⟩ := rhoN_bound NF H hP hK0 M ha harg hA
    calc ‖log (1 + rhoN D K (M + 1) a)‖ ≤ 3 / 2 * ‖rhoN D K (M + 1) a‖ :=
          norm_log_one_add_half_le_self hs
      _ ≤ 3 / 2 * (2 * max (H.c (2 * M + 1)) 0 * ‖a‖ ^ nu (M + 1)) := by gcongr
      _ = 3 * max (H.c (2 * M + 1)) 0 * ‖a‖ ^ nu (M + 1) := by ring

/-! ### The branch of eq. `eq:lg-log` -/

theorem one_add_mem_slitPlane {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : 1 + z ∈ slitPlane := by
  refine mem_slitPlane_iff.mpr (Or.inl ?_)
  have := abs_re_le_norm z
  rw [add_re, one_re]
  linarith [abs_le.mp (this.trans h)]

theorem mem_slitPlane_of_sector {a : ℂ} (ha : a ≠ 0) (harg : |arg a| < 2 * π / 5) :
    a ∈ slitPlane := by
  refine mem_slitPlane_iff_arg.mpr ⟨fun h ↦ ?_, ha⟩
  rw [h, abs_of_pos Real.pi_pos] at harg
  linarith [Real.pi_pos]

theorem continuousOn_Zm (K : ℕ → ℂ) (N : ℕ) {S : Set ℂ} (hS : S ⊆ slitPlane) :
    ContinuousOn (Zm K N) S := by
  unfold Zm
  exact continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul fun a ha ↦
    (continuousAt_cpow_const (hS ha)).continuousWithinAt

/-- A continuous function on a preconnected set with `exp ∘ h = 1` is constant. -/
theorem eq_of_exp_eq_one_on {S : Set ℂ} (hS : IsPreconnected S) {h : ℂ → ℂ}
    (hc : ContinuousOn h S) (he : ∀ a ∈ S, exp (h a) = 1) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    h x = h y := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  set k : ℂ → ℝ := fun a ↦ (h a).im / (2 * π) with hk
  have hkn : ∀ a ∈ S, ∃ n : ℤ, k a = n ∧ h a = n * (2 * π * I) := by
    intro a ha
    obtain ⟨n, hn⟩ := exp_eq_one_iff.mp (he a ha)
    refine ⟨n, ?_, hn⟩
    simp only [hk, hn, mul_im, intCast_re, intCast_im, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      re_ofNat, im_ofNat]
    field_simp
    ring
  have hmaps : Set.MapsTo k S (Set.range ((↑) : ℤ → ℝ)) := by
    intro a ha
    obtain ⟨n, hn, -⟩ := hkn a ha
    exact ⟨n, hn.symm⟩
  have hdis : IsDiscrete (Set.range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range
  have hkc : ContinuousOn k S := (continuous_im.comp_continuousOn hc).div_const _
  have hxy := hS.constant_of_mapsTo hdis hkc hmaps hx hy
  obtain ⟨nx, hkx, hhx⟩ := hkn x hx
  obtain ⟨ny, hky, hhy⟩ := hkn y hy
  have : nx = ny := by exact_mod_cast hkx.symm.trans (hxy.trans hky)
  rw [hhx, hhy, this]

/-- The sector `{|arg a| < 2π/5, |a| ≥ A}` (`A > 0`) is preconnected. -/
theorem isPreconnected_sector {A : ℝ} (hA : 0 < A) :
    IsPreconnected {a : ℂ | a ≠ 0 ∧ |arg a| < 2 * π / 5 ∧ A ≤ ‖a‖} := by
  have hπ := Real.pi_pos
  have himg : {a : ℂ | a ≠ 0 ∧ |arg a| < 2 * π / 5 ∧ A ≤ ‖a‖} =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * exp (p.2 * I)) ''
        (Set.Ici A ×ˢ Set.Ioo (-(2 * π / 5)) (2 * π / 5)) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Ici, Set.mem_Ioo,
      Prod.exists]
    constructor
    · rintro ⟨-, harg, hA'⟩
      exact ⟨‖a‖, arg a, ⟨hA', (abs_lt.mp harg).1, (abs_lt.mp harg).2⟩,
        norm_mul_exp_arg_mul_I a⟩
    · rintro ⟨r, θ, ⟨hr, h1, h2⟩, rfl⟩
      have hr0 : 0 < r := hA.trans_le hr
      have harg : arg ((r : ℂ) * exp (θ * I)) = θ := by
        rw [← log_im, log_ofReal_mul_exp hr0 (by linarith) (by linarith)]
        simp
      refine ⟨mul_ne_zero (ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _), ?_, ?_⟩
      · rw [harg, abs_lt]; exact ⟨h1, h2⟩
      · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
        exact hr
  rw [himg]
  exact (isPreconnected_Ici.prod isPreconnected_Ioo).image _
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) * exp (p.2 * I)).continuousOn

/-- **Theorem `thm:det-lg`(ii) with the branch of eq. `eq:lg-log`**: for `N = M + 1`, on
`|arg a| < 2π/5`, `|a| ≥ A`, the logarithm `κ₀ + Z₀(γ₋)(a) + log(1 + ϱ(a))` of `D` of
part (i) (`K3Atoms.DetLG.LiouvilleNormalForm.det_log`) equals
`κ₀ + Z_N(γ₋)(a) + r_N(a)` with `r_N = log(1 + ϱ_N)` (principal) and
`|r_N(a)| ≤ 3c₊|a|^{5/4 − 5N/2}`. The difference of the two logarithms is continuous with values
in `2πiℤ` on the connected sector and tends to `0` along the positive axis, so it vanishes.

v3-note: Dunster's theorem and Lemma `lem:det-lg-coeff`(b), (c) are hypotheses
(`DunsterLG`, `LGCoeffPeriods`); `D` is continuous (it is entire).

v3: thm:det-lg, l. 6978; eq:lg-log, l. 6989; eq:lg-allorders, l. 6997 -/
theorem det_lg_allorders {D : ℂ → ℂ} (hDc : Continuous D) (NF : LiouvilleNormalForm D)
    (H : DunsterLG NF.ψ) {K : ℕ → ℂ} (hP : LGCoeffPeriods H K) (hK0 : K 0 = -NF.C) (M : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ a : ℂ, a ≠ 0 → |arg a| < 2 * π / 5 → A ≤ ‖a‖ →
      D a = exp (kappa0 + Zm K 1 a + log (1 + NF.rho a)) ∧
      kappa0 + Zm K 1 a + log (1 + NF.rho a) =
        kappa0 + Zm K (M + 1) a + log (1 + rhoN D K (M + 1) a) ∧
      ‖log (1 + rhoN D K (M + 1) a)‖ ≤ 3 * max (H.c (2 * M + 1)) 0 * ‖a‖ ^ nu (M + 1) := by
  have hπ := Real.pi_pos
  have hV := NF.V_nonneg
  set cp := max (H.c (2 * M + 1)) 0 with hcp
  have hcp0 : 0 ≤ cp := le_max_right _ _
  set A := max (thrA H M) ((5 * NF.V + 1) ^ (4 / 5 : ℝ)) with hA_def
  have hA1 : 1 ≤ A := (one_le_thrA H M).trans (le_max_left _ _)
  set L := lgOrder_of_dunster NF H hP hK0 M
  -- the estimates of parts (i) and (ii) on the sector
  have hlarge : ∀ a : ℂ, A ≤ ‖a‖ → 5 * NF.V < ‖a‖ ^ (5 / 4 : ℝ) := by
    intro a hA
    have h1 : (5 * NF.V + 1) ≤ ‖a‖ ^ (5 / 4 : ℝ) := by
      calc 5 * NF.V + 1 = ((5 * NF.V + 1) ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ ‖a‖ ^ (5 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hA) (by norm_num)
    linarith
  have hZ1 : ∀ a : ℂ, Zm K 1 a = -(a ^ (5 / 4 : ℂ) * NF.C) := by
    intro a; rw [Zm_succ_eq K 0 a, hK0]; simp; ring
  have hk : kappa0 = LiouvilleNormalForm.wLG := by
    simp only [kappa0, LiouvilleNormalForm.wLG]
  have hpart1 : ∀ a : ℂ, a ≠ 0 → |arg a| < 2 * π / 5 → A ≤ ‖a‖ →
      ‖NF.rho a‖ ≤ 1 / 2 ∧ D a = exp (kappa0 + Zm K 1 a + log (1 + NF.rho a)) ∧
        ‖log (1 + NF.rho a)‖ ≤ 5 * NF.V / ‖a‖ ^ (5 / 4 : ℝ) := by
    intro a ha harg hA
    obtain ⟨h1, h2, h3⟩ := NF.det_log volterraLG ha harg (hlarge a hA)
    refine ⟨h1, ?_, h3⟩
    rw [h2, hZ1, hk]; ring_nf
  have hpart2 : ∀ a : ℂ, a ≠ 0 → |arg a| < 2 * π / 5 → A ≤ ‖a‖ →
      ‖rhoN D K (M + 1) a‖ ≤ 1 / 2 ∧
        D a = exp (kappa0 + Zm K (M + 1) a + log (1 + rhoN D K (M + 1) a)) ∧
        ‖log (1 + rhoN D K (M + 1) a)‖ ≤ 3 * cp * ‖a‖ ^ nu (M + 1) := by
    intro a ha harg hA
    have hA' : thrA H M ≤ ‖a‖ := (le_max_left _ _).trans hA
    exact ⟨(rhoN_bound NF H hP hK0 M ha harg hA').2.2, L.eq a ha harg hA', L.bound a ha harg hA'⟩
  -- the difference of the two logarithms
  set S := {a : ℂ | a ≠ 0 ∧ |arg a| < 2 * π / 5 ∧ A ≤ ‖a‖} with hS
  set h : ℂ → ℂ := fun a ↦ (Zm K 1 a + log (1 + NF.rho a)) -
    (Zm K (M + 1) a + log (1 + rhoN D K (M + 1) a)) with hh
  have hSslit : S ⊆ slitPlane := fun a ha ↦ mem_slitPlane_of_sector ha.1 ha.2.1
  have hcpow : ContinuousOn (fun a : ℂ ↦ a ^ (5 / 4 : ℂ)) S := fun a ha ↦
    (continuousAt_cpow_const (hSslit ha)).continuousWithinAt
  have hρc : ContinuousOn NF.rho S := by
    have : ContinuousOn (fun a ↦ D a * exp (a ^ (5 / 4 : ℂ) * NF.C) / (2 * e10) - 1) S :=
      ((hDc.continuousOn.mul (hcpow.mul continuousOn_const).cexp).div_const _).sub
        continuousOn_const
    exact this.congr fun a _ ↦ rfl
  have hρNc : ContinuousOn (rhoN D K (M + 1)) S := by
    have : ContinuousOn (fun a ↦ D a * exp (-(kappa0 + Zm K (M + 1) a)) - 1) S :=
      (hDc.continuousOn.mul (continuousOn_const.add (continuousOn_Zm K _ hSslit)).neg.cexp).sub
        continuousOn_const
    exact this.congr fun a _ ↦ rfl
  have hhc : ContinuousOn h S :=
    ((continuousOn_Zm K 1 hSslit).add ((continuousOn_const.add hρc).clog fun a ha ↦
      one_add_mem_slitPlane (hpart1 a ha.1 ha.2.1 ha.2.2).1)).sub
    ((continuousOn_Zm K _ hSslit).add ((continuousOn_const.add hρNc).clog fun a ha ↦
      one_add_mem_slitPlane (hpart2 a ha.1 ha.2.1 ha.2.2).1))
  have he : ∀ a ∈ S, exp (h a) = 1 := by
    intro a ha
    have e1 := (hpart1 a ha.1 ha.2.1 ha.2.2).2.1
    have e2 := (hpart2 a ha.1 ha.2.1 ha.2.2).2.1
    have hD0 : D a ≠ 0 := by rw [e1]; exact Complex.exp_ne_zero _
    have : h a = (kappa0 + Zm K 1 a + log (1 + NF.rho a)) -
        (kappa0 + Zm K (M + 1) a + log (1 + rhoN D K (M + 1) a)) := by
      simp only [hh]; ring
    rw [this, Complex.exp_sub, ← e1, ← e2, div_self hD0]
  -- the value along the positive axis
  have hreal : ∀ r : ℝ, A ≤ r → (r : ℂ) ∈ S := by
    intro r hr
    have hr0 : 0 < r := by linarith
    refine ⟨ofReal_ne_zero.mpr hr0.ne', ?_, ?_⟩
    · rw [arg_ofReal_of_nonneg hr0.le, abs_zero]; positivity
    · rw [norm_real, Real.norm_of_nonneg hr0.le]; exact hr
  set B := ∑ k ∈ Finset.Ico 1 (M + 1), ‖K k‖ + 5 * NF.V + 3 * cp with hB
  have hbound : ∀ r : ℝ, A ≤ r → ‖h r‖ ≤ B * r ^ (-(5 / 4 : ℝ)) := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hr1 : 1 ≤ r := hA1.trans hr
    have hn : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg hr0.le]
    obtain ⟨-, -, b1⟩ := hpart1 r (hreal r hr).1 (hreal r hr).2.1 (hreal r hr).2.2
    obtain ⟨-, -, b2⟩ := hpart2 r (hreal r hr).1 (hreal r hr).2.1 (hreal r hr).2.2
    rw [hn] at b1 b2
    have hsum : Zm K 1 (r : ℂ) - Zm K (M + 1) (r : ℂ) =
        -∑ k ∈ Finset.Ico 1 (M + 1), K k * (r : ℂ) ^ (nu k : ℂ) := by
      rw [Zm_succ_eq K M, Zm_succ_eq K 0]; simp
    have hnu : ∀ k ∈ Finset.Ico 1 (M + 1), nu k ≤ -(5 / 4) := by
      intro k hk
      have : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      simp only [nu]; linarith
    have hs : ‖∑ k ∈ Finset.Ico 1 (M + 1), K k * (r : ℂ) ^ (nu k : ℂ)‖ ≤
        (∑ k ∈ Finset.Ico 1 (M + 1), ‖K k‖) * r ^ (-(5 / 4 : ℝ)) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [norm_mul, norm_cpow_real, hn]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (hnu k hk))
        (norm_nonneg _)
    have hb2 : ‖log (1 + rhoN D K (M + 1) r)‖ ≤ 3 * cp * r ^ (-(5 / 4 : ℝ)) := by
      refine b2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 ?_)
        (by positivity))
      have : (0 : ℝ) ≤ M := M.cast_nonneg
      simp only [nu]; push_cast; linarith
    have hb1 : ‖log (1 + NF.rho r)‖ ≤ 5 * NF.V * r ^ (-(5 / 4 : ℝ)) := by
      rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv]; exact b1
    have : h r = -∑ k ∈ Finset.Ico 1 (M + 1), K k * (r : ℂ) ^ (nu k : ℂ) +
        log (1 + NF.rho r) - log (1 + rhoN D K (M + 1) r) := by
      simp only [hh]; rw [← hsum]; ring
    rw [this]
    calc _ ≤ ‖-∑ k ∈ Finset.Ico 1 (M + 1), K k * (r : ℂ) ^ (nu k : ℂ)‖ +
          ‖log (1 + NF.rho r)‖ + ‖log (1 + rhoN D K (M + 1) r)‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ (∑ k ∈ Finset.Ico 1 (M + 1), ‖K k‖) * r ^ (-(5 / 4 : ℝ)) +
          5 * NF.V * r ^ (-(5 / 4 : ℝ)) + 3 * cp * r ^ (-(5 / 4 : ℝ)) := by
          rw [norm_neg]; gcongr
      _ = B * r ^ (-(5 / 4 : ℝ)) := by rw [hB]; ring
  have hconst : ∀ a ∈ S, h a = h A := fun a ha ↦
    eq_of_exp_eq_one_on (isPreconnected_sector (by linarith)) hhc he ha (hreal A le_rfl)
  have hzero : h A = 0 := by
    have hT : Tendsto (fun r : ℝ ↦ B * r ^ (-(5 / 4 : ℝ))) atTop (𝓝 (B * 0)) :=
      (tendsto_rpow_neg_atTop (by norm_num)).const_mul B
    rw [mul_zero] at hT
    have hle : ‖h A‖ ≤ 0 := ge_of_tendsto hT ((eventually_ge_atTop A).mono fun r hr ↦ by
      rw [← hconst r (hreal r hr)]; exact hbound r hr)
    exact norm_le_zero_iff.mp hle
  refine ⟨A, hA1, fun a ha harg hA ↦ ⟨(hpart1 a ha harg hA).2.1, ?_, (hpart2 a ha harg hA).2.2⟩⟩
  have := hconst a ⟨ha, harg, hA⟩
  rw [hzero] at this
  simp only [hh] at this
  linear_combination this

/-! ### Theorem `thm:det-twoterm` and Cor. `cor:det-bs`(a) at every order -/

/-- **Theorem `thm:det-twoterm`(i) at every order `N = M + 1`**, from the `T`-system, the
reflection, continuity of `D`, and the inputs of `lgOrder_of_dunster`.

v3-note: Dunster's theorem and Lemma `lem:det-lg-coeff`(b), (c) are hypotheses.

v3: beyond (cf. thm:det-twoterm, l. 7622) -/
theorem twoterm_of_dunster {D : ℂ → ℂ} (hT : TSystem D) (hR : Reflection D) (hD : Continuous D)
    (NF : LiouvilleNormalForm D) (H : DunsterLG NF.ψ) {K : ℕ → ℂ} (hP : LGCoeffPeriods H K)
    (hK0 : K 0 = -NF.C) (M : ℕ) {a : ℂ} (ha : a ≠ 0) (h0 : 0 ≤ arg a) (h1 : arg a ≤ 4 * π / 5)
    (hA : thrA H M ≤ ‖a‖) :
    ∃ εm εp : ℂ, ‖εm‖ ≤ 3 * max (H.c (2 * M + 1)) 0 * ‖a‖ ^ nu (M + 1) ∧
      ‖εp‖ ≤ 3 * max (H.c (2 * M + 1)) 0 * ‖a‖ ^ nu (M + 1) ∧
      D a = exp kappa0 * exp (Zm K (M + 1) a + εm) * (1 + exp (Zp K (M + 1) a + εp)) :=
  twoterm_of_order hT hR hD (lgOrder_of_dunster NF H hP hK0 M) ha h0 h1 hA

/-- **Cor. `cor:det-bs`(a) at every order `N = M + 1`**: for `0 ≤ arg a ≤ 4π/5`, `|a| ≥ A_N`,
`D(a) = 0` iff `Z_N(γ₊)(a) + ε = (2m + 1)πi` with `|ε| ≤ C_N|a|^{ν_N}`.

v3-note: Dunster's theorem and Lemma `lem:det-lg-coeff`(b), (c) are hypotheses.

v3: beyond (cf. cor:det-bs, l. 7785) -/
theorem eq_zero_iff_of_dunster {D : ℂ → ℂ} (hT : TSystem D) (hR : Reflection D)
    (hD : Continuous D) (NF : LiouvilleNormalForm D) (H : DunsterLG NF.ψ) {K : ℕ → ℂ}
    (hP : LGCoeffPeriods H K) (hK0 : K 0 = -NF.C) (M : ℕ) {a : ℂ} (ha : a ≠ 0)
    (h0 : 0 ≤ arg a) (h1 : arg a ≤ 4 * π / 5) (hA : thrA H M ≤ ‖a‖) :
    ∃ ε : ℂ, ‖ε‖ ≤ 3 * max (H.c (2 * M + 1)) 0 * ‖a‖ ^ nu (M + 1) ∧
      D (ω⁻¹ * a) = exp (kappa0 + (Zp K (M + 1) a + ε)) ∧
      (D a = 0 ↔ ∃ m : ℤ, Zp K (M + 1) a + ε = (2 * m + 1) * π * I) :=
  eq_zero_iff_of_order hT hR hD (lgOrder_of_dunster NF H hP hK0 M) ha h0 h1 hA

end K3Atoms.DetLGOrder
