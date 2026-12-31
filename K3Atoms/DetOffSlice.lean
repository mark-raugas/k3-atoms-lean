module

public import Mathlib
public import K3Atoms.DetLGExt

/-!
# Off the symmetric slice: the `T`-system for all `b`, the LG input, the region's rotation

Supports, in arXiv:2608.12191 (v3), §`subsec:lg-offslice`:

* `detWs_tsystem`, `SibuyaCauchyB.tsystem`: Remark `rem:det-b-scope`(a), the `T`-system
  `D(a,b) D(ω⁻²a, ω⁻³b) = 4e^{iπ/5} + 2e^{iπ/10} D(ω⁻¹a, ωb)` for all `(a,b)`, from the
  Plücker relation with the `b`-independent adjacent Wronskian; `SibuyaCauchyB.tsystem_slice`:
  its restriction to `b = 0` is the `T`-system of Lemma `lem:det-tsystem`;
* `LGOffSlice`: Theorem `thm:det-lg-b`(ii)/(iv) as a hypothesis structure with `b`-dependent
  periods, and `LGOffSlice.toLGOrder`: on `b = 0`, with `Z_{2k}(γ₋)(a,0) = K_{2k}a^{ν_k}`, it
  gives the slice input `LGOrder`;
* `hasDerivAt_arg`, `rotation_rate`: Lemma `lem:det-R`(c), the first-order motion
  `A₊(tς) = 3π/4 − t (B(1/4,1/2)/(2β)) Re ς + o(t)` of the argument of `Z₀(γ₊)(1, ς)`, from
  `∂_b Z₀(γ₊) = ½e^{iπ/4}B(1/4,1/2)` and `Z₀(γ₊)(1,0) = βe^{3iπ/4}`;
* `step6_ratio`, `wronskian_normalisation`: the universal normalisation algebra of the proof of
  Theorem `thm:det-lg-b` (Steps 6–7): `e^{3iπ/5}/i = e^{iπ/10}` and
  `e^{−iθ₀}·2u(1+ϱ) = 2ħ⁻¹(1+ϱ)` for `u = e^{iθ₀}/ħ`, so `κ₀ = log 2 + iπ/10` for every `b`.
-/

@[expose] public section

open Complex Finset ComplexConjugate K3Atoms.SpecialValues
open scoped Real

namespace K3Atoms.DetTSystem

/-! ### The Plücker relation over a parameter space -/

section PluckerGeneral

variable {P : Type*} (q : ℂ) (σ : P → P) (y v : P → ℂ)

/-- The adjacent Wronskian `[01](p)` from Cauchy data on a parameter space with the rotation
`σ` (`y₁(x; p) = y₀(qx; σp)`).

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
def adjWs (p : P) : ℂ := y p * (q * v (σ p)) - v p * y (σ p)

/-- The Wronskian `[02](p) = D(p)`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
def detWs (p : P) : ℂ := y p * (q ^ 2 * v (σ (σ p))) - v p * y (σ (σ p))

variable {q σ}

/-- **The `T`-system from the Plücker relation, over a parameter space**: for `q⁵ = 1`,
`σ⁵ = id` and a constant adjacent Wronskian `w`,
`D(p) D(σp) = q w² − q³ w D(σ³p)`.

v3: beyond (cf. rem:det-b-scope, l. 9130; lem:det-tsystem, l. 7579) -/
theorem detWs_tsystem (h5 : q ^ 5 = 1) (hσ : ∀ p, σ (σ (σ (σ (σ p)))) = p) {w : ℂ}
    (hw : ∀ p, adjWs q σ y v p = w) (p : P) :
    detWs q σ y v p * detWs q σ y v (σ p) = q * w ^ 2 - q ^ 3 * w * detWs q σ y v (σ (σ (σ p))) := by
  have ha := hw p
  have hb := hw (σ p)
  have hc := hw (σ (σ p))
  simp only [adjWs, detWs, hσ] at ha hb hc ⊢
  linear_combination q * (y (σ (σ p)) * (q * v (σ (σ (σ p)))) - v (σ (σ p)) * y (σ (σ (σ p)))) * ha
    + q * w * hc
    - q ^ 3 * (y (σ (σ (σ p))) * (q ^ 2 * v p) - v (σ (σ (σ p))) * y p) * hb
    + (y (σ p) * (q * v (σ (σ p))) - v (σ p) * y (σ (σ p))) * y (σ (σ (σ p))) * v p * h5

end PluckerGeneral

/-- The rotation `(a, b) ↦ (ω⁻²a, ω⁻³b)` (`y_k(x; a, b) = y₀(ω⁻ᵏx; ω⁻²ᵏa, ω⁻³ᵏb)`). -/
noncomputable def sig (p : ℂ × ℂ) : ℂ × ℂ := (ω⁻¹ ^ 2 * p.1, ω⁻¹ ^ 3 * p.2)

theorem sig_five (p : ℂ × ℂ) : sig (sig (sig (sig (sig p)))) = p := by
  have hq := SibuyaCauchy.omega_inv_pow_five
  ext <;> simp only [sig]
  · linear_combination p.1 * (ω⁻¹ ^ 5 + 1) * hq
  · linear_combination p.2 * (ω⁻¹ ^ 10 + ω⁻¹ ^ 5 + 1) * hq

theorem sig_three (p : ℂ × ℂ) : sig (sig (sig p)) = (ω⁻¹ * p.1, ω * p.2) := by
  have hq := SibuyaCauchy.omega_inv_pow_five
  have hω : ω ≠ 0 := by rw [omega_eq]; exact pow_ne_zero _ e10_ne_zero
  have hωq : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω
  ext <;> simp only [sig]
  · linear_combination p.1 * ω⁻¹ * hq
  · linear_combination p.2 * ω⁻¹ ^ 4 * hq + p.2 * ω * hq - p.2 * ω⁻¹ ^ 4 * hωq

/-- **Sibuya's solution off the slice through its Cauchy data at `x = 0`**: `y(a,b) = y₀(0;a,b)`,
`v(a,b) = ∂ₓy₀(0;a,b)`, with the adjacent Wronskian `2e^{3iπ/10}`, independent of `(a,b)`
(the normalisation `√Q₀ = x^{3/2} + (a/2)x^{−1/2} + (b/2)x^{−3/2} + …` has no `x^{−1}` term).

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
structure SibuyaCauchyB where
  /-- `y₀(0; a, b)`. -/
  y : ℂ × ℂ → ℂ
  /-- `∂ₓ y₀(0; a, b)`. -/
  v : ℂ × ℂ → ℂ
  /-- The adjacent Wronskian `W[y₀, y₁] = 2e₁₀³`, independent of `(a, b)`. -/
  adjacent : ∀ p, adjWs ω⁻¹ sig y v p = 2 * e10 ^ 3

namespace SibuyaCauchyB

variable (S : SibuyaCauchyB)

/-- `D(a, b) = W[y₀, y₂]`. -/
noncomputable def D (p : ℂ × ℂ) : ℂ := detWs ω⁻¹ sig S.y S.v p

/-- **Remark `rem:det-b-scope`(a)**: `D(a,b) D(ω⁻²a, ω⁻³b) = 4e^{iπ/5} + 2e^{iπ/10} D(ω⁻¹a, ωb)`.

v3: beyond (cf. rem:det-b-scope, l. 9130) -/
theorem tsystem (p : ℂ × ℂ) :
    S.D p * S.D (ω⁻¹ ^ 2 * p.1, ω⁻¹ ^ 3 * p.2) =
      4 * e10 ^ 2 + 2 * e10 * S.D (ω⁻¹ * p.1, ω * p.2) := by
  have h := detWs_tsystem S.y S.v SibuyaCauchy.omega_inv_pow_five sig_five S.adjacent p
  rw [sig_three] at h
  simp only [D]
  rw [show (ω⁻¹ ^ 2 * p.1, ω⁻¹ ^ 3 * p.2) = sig p from rfl, h, omega_inv_eq_e10]
  linear_combination 4 * e10 ^ 2 * e10_pow_twenty
    - 2 * e10 * detWs (e10 ^ 16) sig S.y S.v (e10 ^ 16 * p.1, ω * p.2) * e10 ^ 10 *
      (e10 ^ 20 + 1) * e10_pow_twenty
    - 2 * e10 * detWs (e10 ^ 16) sig S.y S.v (e10 ^ 16 * p.1, ω * p.2) * e10_pow_ten

/-- **On the slice** `b = 0` this is the `T`-system of Lemma `lem:det-tsystem`.

v3: beyond (cf. rem:det-b-scope, l. 9130; lem:det-tsystem, l. 7579) -/
theorem tsystem_slice : TSystem (fun a ↦ S.D (a, 0)) := by
  intro a
  have := S.tsystem (a, 0)
  simpa using this

end SibuyaCauchyB

/-! ### The LG input off the slice -/

/-- **Theorem `thm:det-lg-b`(iv) as a hypothesis**: on a parameter set `U ⊆ ℂ²`,
`log D(a,b) = κ₀ + ∑_{k<N} Z_{2k}(γ₋)(a,b) + r_N` with `|r_N| ≤ C|a|^{ν_N}`, the periods
`Z k (a,b)` depending on `b`. A true statement of the paper (for `U` a conic neighbourhood of a
closed subsector of `−π < arg a < 3π/5`, `|a|` large).

v3: beyond (cf. thm:det-lg-b, l. 9033) -/
structure LGOffSlice (D : ℂ × ℂ → ℂ) (Z : ℕ → ℂ × ℂ → ℂ) (N : ℕ) (U : Set (ℂ × ℂ))
    (C : ℝ) where
  /-- The remainder. -/
  r : ℂ × ℂ → ℂ
  eq : ∀ p ∈ U, D p = exp (kappa0 + ∑ k ∈ range N, Z k p + r p)
  bound : ∀ p ∈ U, ‖r p‖ ≤ C * ‖p.1‖ ^ nu N

/-- **On the slice**: if `U` contains `{(a,0) : a ≠ 0, |arg a| < 2π/5, |a| ≥ A}` and
`Z_{2k}(γ₋)(a,0) = K_{2k} a^{ν_k}`, the off-slice input restricts to `LGOrder`.

v3: beyond (cf. thm:det-lg-b, l. 9033) -/
noncomputable def LGOffSlice.toLGOrder {D : ℂ × ℂ → ℂ} {Z : ℕ → ℂ × ℂ → ℂ} {N : ℕ}
    {U : Set (ℂ × ℂ)} {C : ℝ} (L : LGOffSlice D Z N U C) {K : ℕ → ℂ} {A : ℝ}
    (hU : ∀ a : ℂ, a ≠ 0 → |arg a| < 2 * π / 5 → A ≤ ‖a‖ → (a, 0) ∈ U)
    (hZ : ∀ k a, Z k (a, 0) = K k * a ^ (nu k : ℂ)) :
    LGOrder (fun a ↦ D (a, 0)) K N A C where
  r a := L.r (a, 0)
  eq a ha h1 h2 := by
    rw [L.eq _ (hU a ha h1 h2), Zm]
    simp only [hZ]
  bound a ha h1 h2 := L.bound _ (hU a ha h1 h2)

/-- With homogeneous periods `Z_{2k}(γ₋)(a,b) = a^{ν_k} g_k(b a^{−3/2})`
(Theorem `thm:det-lg-b`(iv)), the slice coefficients are `K_{2k} = g_k(0)`.

v3: beyond (cf. thm:det-lg-b, l. 9033) -/
theorem homog_slice {Z : ℕ → ℂ × ℂ → ℂ} {g : ℕ → ℂ → ℂ}
    (hZ : ∀ k a b, Z k (a, b) = a ^ (nu k : ℂ) * g k (b * a ^ (-(3 / 2) : ℂ))) (k : ℕ) (a : ℂ) :
    Z k (a, 0) = g k 0 * a ^ (nu k : ℂ) := by
  rw [hZ]; simp [mul_comm]

/-! ### Lemma `lem:det-R`(c): the first-order rotation of the region -/

/-- The argument of a differentiable path through the slit plane has derivative
`Im(Z′/Z)`. -/
theorem hasDerivAt_arg {Z : ℝ → ℂ} {dZ : ℂ} {t : ℝ} (hZ : HasDerivAt Z dZ t)
    (hs : Z t ∈ slitPlane) : HasDerivAt (fun s ↦ arg (Z s)) (dZ / Z t).im t := by
  have hlog := hZ.clog_real hs
  have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog)
  simp only [Function.comp_def, imCLM_apply] at him
  convert him using 1
  funext s; rw [← log_im]

/-- **The rotation rate** (Lemma `lem:det-R`(c)): with `Z(0) = βe^{3iπ/4}` and
`Z′(0) = ς · ½e^{iπ/4}B`, `B, β > 0` real, `Im(Z′(0)/Z(0)) = −(B/(2β)) Re ς`.

v3: beyond (cf. lem:det-R, l. 8977) -/
theorem rotation_rate {β B : ℝ} (hβ : 0 < β) (ς : ℂ) :
    ((ς * (1 / 2 * cexp (π / 4 * I) * B)) / (β * cexp (3 * π / 4 * I))).im =
      -(B / (2 * β)) * ς.re := by
  have he : cexp (π / 4 * I) / cexp (3 * π / 4 * I) = -I := by
    rw [← Complex.exp_sub, show (π / 4 * I : ℂ) - 3 * π / 4 * I = -(π * I / 2) by ring,
      exp_neg_pi_div_two_mul_I]
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have h3 := exp_ne_zero (3 * π / 4 * I : ℂ)
  have : (ς * (1 / 2 * cexp (π / 4 * I) * B)) / (β * cexp (3 * π / 4 * I)) =
      ς * ((B / (2 * β) : ℝ) : ℂ) * (cexp (π / 4 * I) / cexp (3 * π / 4 * I)) := by
    push_cast; field_simp
  rw [this, he]
  simp only [mul_im, mul_re, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im]
  ring

/-- **Lemma `lem:det-R`(c)**: along `ς ↦ tς`, the argument `A₊(tς)` of `Z₀(γ₊)(1, tς)` has
derivative `−(B(1/4,1/2)/(2β)) Re ς` at `t = 0`, given `Z₀(γ₊)(1,0) = βe^{3iπ/4}` and
`∂_ς Z₀(γ₊)(1,0) = ½e^{iπ/4}B(1/4,1/2)` (inputs). The sector `−π/2 < 5α/4 + A₊ < 3π/2` thus
rotates by `(4/5)(B/(2β)) Re ς = (2B/(5β)) Re(b a^{−3/2})` to first order.

v3: beyond (cf. lem:det-R, l. 8977) -/
theorem hasDerivAt_Aplus {β B : ℝ} (hβ : 0 < β) {Z : ℝ → ℂ} {ς : ℂ}
    (hZ : HasDerivAt Z (ς * (1 / 2 * cexp (π / 4 * I) * B)) 0)
    (hZ0 : Z 0 = β * cexp (3 * π / 4 * I)) :
    HasDerivAt (fun t ↦ arg (Z t)) (-(B / (2 * β)) * ς.re) 0 := by
  have hs : Z 0 ∈ slitPlane := by
    rw [hZ0]
    refine mem_slitPlane_iff.mpr (Or.inr (ne_of_gt ?_))
    rw [im_ofReal_mul, show (3 * π / 4 * I : ℂ) = ((3 * π / 4 : ℝ) : ℂ) * I by push_cast; ring,
      exp_ofReal_mul_I_im]
    exact mul_pos hβ (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have h := hasDerivAt_arg hZ hs
  rwa [hZ0, rotation_rate hβ] at h

/-! ### The normalisation algebra (Steps 6–7 of the proof of Theorem `thm:det-lg-b`) -/

/-- `e^{3iπ/5}/i = e^{iπ/10}`: the universal ratio of Step 6.

v3: beyond (cf. thm:det-lg-b, l. 9033) -/
theorem step6_ratio : cexp (3 * π * I / 5) / I = e10 := by
  have hI : cexp (π * I / 2) = I := by
    rw [show (π * I / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have h : e10 * cexp (π * I / 2) = cexp (3 * π * I / 5) := by
    rw [e10, ← Complex.exp_add]; congr 1; ring
  rw [hI] at h
  rw [div_eq_iff I_ne_zero, ← h]

/-- Step 7: `e^{−iθ₀}·2u(1+ϱ) = 2ħ⁻¹(1+ϱ)` for `u = e^{iθ₀}/ħ`.

v3: beyond (cf. thm:det-lg-b, l. 9033) -/
theorem wronskian_normalisation {θ₀ : ℝ} {ħ ϱ : ℂ} (hħ : ħ ≠ 0) :
    cexp (-(θ₀ * I)) * (2 * (cexp (θ₀ * I) / ħ) * (1 + ϱ)) = 2 * ħ⁻¹ * (1 + ϱ) := by
  have := exp_ne_zero (θ₀ * I : ℂ)
  rw [Complex.exp_neg]; field_simp

end K3Atoms.DetTSystem
