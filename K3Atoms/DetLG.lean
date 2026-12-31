module

public import Mathlib
public import K3Atoms.HWKB
public import K3Atoms.HWKBVorosNoCont

/-!
# Leading-order Liouville–Green asymptotics of the lateral determinant

Supports, in arXiv:2608.12191 (v3), the leading-order form of `(H_WKB)` on which
§`subsec:det-zeta` rests (Prop. `prop:det-log2`, Cor. `cor:det-golden`; the strip of
Lemma `lem:det-strip`). In the first upload of v3 this was a hypothesis; v3 as replaced proves it
(v3, App. `app:det-lg`, Theorem `thm:det-lg`): on the open sector
`|arg a| < 2π/5`,
`D(a) = 2e^{iπ/10} e^{Z₀(γ₋)(a)} (1 + ϱ(a))` with `|ϱ(a)| ≤ 2(e^{V|a|^{−5/4}} − 1)`.
Here the structure `K3Atoms.HWKB.WKBLead`, so far a hypothesis, is **built** from that proof
(`WKBLead.ofLG`), with the proof split into two named inputs:

* `VolterraLG`: the first-order Liouville–Green theorem on a line with reference points at
  `±∞` (Step 3 of the v3 proof): for `𝒲'' = (u² + ψ)𝒲` with `ψ` continuous and
  integrable and `Re u > 0`, solutions `e^{∓ut}(1 + ε)` with Olver's error bounds
  `|ε|, |u|^{−1}|ε′| ≤ e^{V_±/|u|} − 1`. A statement about one linear ODE on `ℝ`, with no
  reference to the determinant; it is the narrowest analytic input, and the place where
  everything downstream becomes a proof.
* `LiouvilleNormalForm D`: the geometric part (Steps 1, 2, 4, 5, 6): after the scaling
  `x = a^{1/2}ξ`, `u = a^{5/4}`, and the Liouville transformation along a trajectory of the
  strip, `D(a) = e^{iπ/10} e^{−uC} u^{−1} W[𝒲₀, 𝒲₂]` for every normalised pair on the line.

Everything else is proved here: the Wronskian algebra and the bound
`|ϱ| ≤ 2(e^{V/|u|} − 1)` (Step 7), the zero-free region and the bound for `log D`, the
continuous logarithm of `D` on the positive axis with the leading-order remainder, and the
construction of `WKBLead`.

## Main definitions

* `LGPair ψ u`: a pair of solutions of `𝒲'' = (u² + ψ)𝒲` on `ℝ` with Olver's bounds.
* `VolterraLG`: existence of an `LGPair` (the Liouville–Green theorem on a line).
* `LiouvilleNormalForm D`: the Liouville normal form of the determinant.
* `LiouvilleNormalForm.rho`: the relative error `ϱ(a)` of the leading-order formula.

## Main results

* `LGPair.wronskian_eq_rho`, `norm_rhoOf_le`: `W = 2u(1 + ϱ)` with `|ϱ| ≤ 2(AB − 1)`;
* `LGPair.wronskian_const`: the Wronskian of the pair is constant;
* `wronskian_liouville`: the Liouville transformation preserves Wronskians;
* `LiouvilleNormalForm.det_lg`: the main bound of Theorem `thm:det-lg` on the sector;
* `LiouvilleNormalForm.det_ne_zero`: no zeros for `|a|^{5/4} > V / log(3/2)` in the sector;
* `LiouvilleNormalForm.det_log`: `D = e^{Z₀(γ₋) + log 2 + iπ/10 + r}`, `|r| ≤ 5V|a|^{−5/4}`;
* `LiouvilleNormalForm.exists_log_pos`: the continuous logarithm on the positive axis;
* `K3Atoms.HWKB.WKBLead.ofLG`: `WKBLead D` from the two inputs (`η = 5/4`, `Z₀ = −C`);
* `det_golden_re_lg`, `det_log2_golden_of_lg`: Prop. `prop:det-log2` and
  Cor. `cor:det-golden` with `WKBLead` replaced by the two inputs;
* `integral_sub_mul_rpow`, `cpow_scaling`, `exp_three_pi_div_five_div_I`: elementary
  identities of the v3 proof (Taylor kernel of the Mellin lemma, Steps 6 and 7).

## Implementation notes

The line `ℓ_c = {Im ζ = c}` is parametrised by `t = Re ζ`; the normalisations
`e^{∓uζ}(1 + ε)` of v3 differ from `e^{∓ut}(1 + ε)` by the constants
`e^{∓iuc}`, which cancel in the Wronskian. `LiouvilleNormalForm` quantifies over every
`LGPair`: by the uniqueness of the solution recessive at `+∞` (resp. `−∞`) every pair is the
pair of the v3 proof, which Step 6 matches with Sibuya's solutions. Since
`LiouvilleNormalForm` alone would be vacuous if no `LGPair` existed, the results here always
take `VolterraLG` as well.

On the positive axis the construction also uses that `D` is continuous and has no zeros on
`(0, ∞)` ([Nis, Prop. 5.1], cited in the paper); in `det_log2_golden_of_lg` both follow from
the other hypotheses.

## References

* arXiv:2608.12191 (v3), §`subsec:det-zeta`, Lemma `lem:det-strip`, Prop. `prop:det-log2`;
  App. `app:det-lg` (Theorem `thm:det-lg`, Lemma `lem:det-mellin`)
* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 6 §§10–11 and Ch. 10
* T. M. Dunster, Liouville–Green expansions of exponential form, Proc. Roy. Soc. Edinburgh
  Sect. A 150 (2020), Thm. 1.1
-/

@[expose] public section

namespace K3Atoms.DetLG

open Complex Filter Topology MeasureTheory Set SpecialValues Asymptotics

/-! ### The error-control function -/

/-- The right tail `V₊(t) = ∫_t^∞ |ψ|` of the error-control function. -/
noncomputable def tailR (ψ : ℝ → ℂ) (t : ℝ) : ℝ := ∫ s in Ioi t, ‖ψ s‖

/-- The left tail `V₋(t) = ∫_{−∞}^t |ψ|` of the error-control function. -/
noncomputable def tailL (ψ : ℝ → ℂ) (t : ℝ) : ℝ := ∫ s in Iic t, ‖ψ s‖

/-- The total variation `V = ∫_ℝ |ψ|` (eq. `eq:lg-V` of v3).

v3: eq:lg-V, l. 7041 -/
noncomputable def totalVar (ψ : ℝ → ℂ) : ℝ := ∫ s, ‖ψ s‖

theorem tailR_nonneg (ψ : ℝ → ℂ) (t : ℝ) : 0 ≤ tailR ψ t :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _

theorem tailL_nonneg (ψ : ℝ → ℂ) (t : ℝ) : 0 ≤ tailL ψ t :=
  setIntegral_nonneg measurableSet_Iic fun _ _ ↦ norm_nonneg _

theorem totalVar_nonneg (ψ : ℝ → ℂ) : 0 ≤ totalVar ψ :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- `V₋(t) + V₊(t) = V`. -/
theorem tailL_add_tailR {ψ : ℝ → ℂ} (hψ : Integrable ψ) (t : ℝ) :
    tailL ψ t + tailR ψ t = totalVar ψ :=
  intervalIntegral.integral_Iic_add_Ioi hψ.norm.integrableOn hψ.norm.integrableOn

/-! ### Liouville–Green pairs on a line -/

/-- **A Liouville–Green pair** for `𝒲'' = (u² + ψ(t))𝒲` on `ℝ`: solutions
`W₀ = e^{−ut}(1 + ε₀)`, recessive at `+∞`, and `W₂ = e^{ut}(1 + ε₂)`, recessive at `−∞`, with
`ε₀ → 0` at `+∞`, `ε₂ → 0` at `−∞`, and Olver's bounds (eq. `eq:lg-bounds` of v3) `|ε₀|,
|u|^{−1}|ε₀′| ≤ e^{V₊/|u|} − 1` and `|ε₂|, |u|^{−1}|ε₂′| ≤ e^{V₋/|u|} − 1`, where `ε₀′ = (W₀′ +
uW₀)e^{ut}` and `ε₂′ = (W₂′ − uW₂)e^{−ut}`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
structure LGPair (ψ : ℝ → ℂ) (u : ℂ) where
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
  /-- `ε₀ → 0` at `+∞`. -/
  tendsto₀ : Tendsto (fun t : ℝ ↦ W₀ t * exp (u * t) - 1) atTop (𝓝 0)
  /-- `ε₂ → 0` at `−∞`. -/
  tendsto₂ : Tendsto (fun t : ℝ ↦ W₂ t * exp (-(u * t)) - 1) atBot (𝓝 0)
  bound₀ : ∀ t : ℝ, ‖W₀ t * exp (u * t) - 1‖ ≤ Real.exp (tailR ψ t / ‖u‖) - 1
  bound₀' : ∀ t : ℝ,
    ‖(W₀' t + u * W₀ t) * exp (u * t)‖ ≤ ‖u‖ * (Real.exp (tailR ψ t / ‖u‖) - 1)
  bound₂ : ∀ t : ℝ, ‖W₂ t * exp (-(u * t)) - 1‖ ≤ Real.exp (tailL ψ t / ‖u‖) - 1
  bound₂' : ∀ t : ℝ,
    ‖(W₂' t - u * W₂ t) * exp (-(u * t))‖ ≤ ‖u‖ * (Real.exp (tailL ψ t / ‖u‖) - 1)

/-- **The first-order Liouville–Green theorem on a line with reference points at `±∞`**
(Olver, *Asymptotics and Special Functions*, Ch. 6 §§10–11, in the complex form of Ch. 10;
Dunster, Thm. 1.1 with `n = 1`): for every continuous integrable `ψ : ℝ → ℂ` and every `u` with
`Re u > 0` there is an `LGPair ψ u`.

v3 proves it in Step 3 of the proof of Theorem `thm:det-lg` (v3,
App. `app:det-lg`): `ε₀` is the fixed point of the Volterra equation
`ε₀(t) = ∫_t^∞ (2u)^{−1}(1 − e^{−2u(s−t)}) ψ(s)(1 + ε₀(s)) ds`, whose kernel is bounded by
`|u|^{−1}` when `Re u > 0`; the Picard iterates are bounded by `(V₊/|u|)^k/k!`, and
differentiating under the integral gives the bound for `ε₀′`; `W₂` is symmetric. Proved as
`volterraLG` in `K3Atoms.DetLGVolterra` (Neumann series of the Volterra operator); it is the only
analytic input of `WKBLead.ofLG`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
def VolterraLG : Prop :=
  ∀ ψ : ℝ → ℂ, Continuous ψ → Integrable ψ → ∀ u : ℂ, 0 < u.re → Nonempty (LGPair ψ u)

namespace LGPair

variable {ψ : ℝ → ℂ} {u : ℂ} (P : LGPair ψ u)

/-- The Wronskian `W[W₀, W₂](t) = W₀W₂′ − W₀′W₂`. -/
def wronskian (t : ℝ) : ℂ := P.W₀ t * P.W₂' t - P.W₀' t * P.W₂ t

/-- `ε₀(t) = W₀(t)e^{ut} − 1`. -/
noncomputable def ε₀ (t : ℝ) : ℂ := P.W₀ t * exp (u * t) - 1

/-- `ε₀′(t) = (W₀′(t) + uW₀(t))e^{ut}`. -/
noncomputable def ε₀' (t : ℝ) : ℂ := (P.W₀' t + u * P.W₀ t) * exp (u * t)

/-- `ε₂(t) = W₂(t)e^{−ut} − 1`. -/
noncomputable def ε₂ (t : ℝ) : ℂ := P.W₂ t * exp (-(u * t)) - 1

/-- `ε₂′(t) = (W₂′(t) − uW₂(t))e^{−ut}`. -/
noncomputable def ε₂' (t : ℝ) : ℂ := (P.W₂' t - u * P.W₂ t) * exp (-(u * t))

/-- `ε₀′` is the derivative of `ε₀`. -/
theorem hasDerivAt_ε₀ (t : ℝ) : HasDerivAt P.ε₀ (P.ε₀' t) t := by
  have he : HasDerivAt (fun s : ℝ ↦ exp (u * s)) (exp (u * t) * u) t := by
    have := ((hasDerivAt_id (t : ℂ)).const_mul u).comp_ofReal (z := t)
    simpa using this.cexp
  have h := ((P.hasDerivAt_W₀ t).mul he).sub_const 1
  have e : P.ε₀' t = P.W₀' t * exp (u * t) + P.W₀ t * (exp (u * t) * u) := by
    simp only [ε₀']; ring
  rw [e]; exact h

/-- `ε₂′` is the derivative of `ε₂`. -/
theorem hasDerivAt_ε₂ (t : ℝ) : HasDerivAt P.ε₂ (P.ε₂' t) t := by
  have he : HasDerivAt (fun s : ℝ ↦ exp (-(u * s))) (exp (-(u * t)) * (-u)) t := by
    have := (((hasDerivAt_id (t : ℂ)).const_mul u).neg).comp_ofReal (z := t)
    simpa using this.cexp
  have h := ((P.hasDerivAt_W₂ t).mul he).sub_const 1
  have e : P.ε₂' t = P.W₂' t * exp (-(u * t)) + P.W₂ t * (exp (-(u * t)) * (-u)) := by
    simp only [ε₂']; ring
  rw [e]; exact h

/-- **The Wronskian of a Liouville–Green pair is constant** (Abel's identity for an equation
without first-order term). -/
theorem wronskian_const (t s : ℝ) : P.wronskian t = P.wronskian s := by
  have hd : ∀ x, HasDerivAt P.wronskian 0 x := by
    intro x
    have h := ((P.hasDerivAt_W₀ x).mul (P.hasDerivAt_W₂' x)).sub
      ((P.hasDerivAt_W₀' x).mul (P.hasDerivAt_W₂ x))
    convert h using 1
    · rfl
    · ring
  exact is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt) (fun x ↦ (hd x).deriv) t s

end LGPair

/-! ### The Wronskian algebra (Step 7) -/

/-- The relative error of the Wronskian,
`ϱ = ε₀ + ε₂ + ε₀ε₂ + ((1 + ε₀)ε₂′ − ε₀′(1 + ε₂))/(2u)` (Step 7 of the v3 proof). -/
noncomputable def rhoOf (u e₀ e₀' e₂ e₂' : ℂ) : ℂ :=
  e₀ + e₂ + e₀ * e₂ + ((1 + e₀) * e₂' - e₀' * (1 + e₂)) / (2 * u)

theorem two_mul_one_add_rhoOf {u : ℂ} (hu : u ≠ 0) (e₀ e₀' e₂ e₂' : ℂ) :
    2 * u * (1 + rhoOf u e₀ e₀' e₂ e₂') =
      2 * u * (1 + e₀) * (1 + e₂) + ((1 + e₀) * e₂' - e₀' * (1 + e₂)) := by
  unfold rhoOf
  field_simp
  ring

/-- **`W[W₀, W₂] = 2u(1 + ϱ)`** at every point of the line (Step 7 of the v3 proof).

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem LGPair.wronskian_eq_rho {ψ : ℝ → ℂ} {u : ℂ} (P : LGPair ψ u) (hu : u ≠ 0) (t : ℝ) :
    P.wronskian t = 2 * u * (1 + rhoOf u (P.ε₀ t) (P.ε₀' t) (P.ε₂ t) (P.ε₂' t)) := by
  rw [two_mul_one_add_rhoOf hu]
  have hE : exp (u * t) * exp (-(u * t)) = 1 := by rw [← Complex.exp_add]; simp
  simp only [LGPair.wronskian, LGPair.ε₀, LGPair.ε₀', LGPair.ε₂, LGPair.ε₂']
  linear_combination (-(P.W₀ t * P.W₂' t - P.W₀' t * P.W₂ t)) * hE

/-- **The bound for `ϱ`** (Step 7 of the v3 proof): if `|ε₀| ≤ A − 1`,
`|ε₀′| ≤ |u|(A − 1)`, `|ε₂| ≤ B − 1`, `|ε₂′| ≤ |u|(B − 1)` with `A, B ≥ 1`, then
`|ϱ| ≤ (AB − 1) + ½[A(B − 1) + (A − 1)B] ≤ 2(AB − 1)`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem norm_rhoOf_le {u e₀ e₀' e₂ e₂' : ℂ} (hu : u ≠ 0) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h₀ : ‖e₀‖ ≤ A - 1) (h₀' : ‖e₀'‖ ≤ ‖u‖ * (A - 1)) (h₂ : ‖e₂‖ ≤ B - 1)
    (h₂' : ‖e₂'‖ ≤ ‖u‖ * (B - 1)) :
    ‖rhoOf u e₀ e₀' e₂ e₂'‖ ≤ 2 * (A * B - 1) := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have n1 : ‖e₀ + e₂ + e₀ * e₂‖ ≤ A * B - 1 := by
    calc ‖e₀ + e₂ + e₀ * e₂‖ ≤ ‖e₀‖ + ‖e₂‖ + ‖e₀‖ * ‖e₂‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          gcongr
          exact norm_add_le _ _
      _ ≤ (A - 1) + (B - 1) + (A - 1) * (B - 1) := by
          gcongr
      _ = A * B - 1 := by ring
  have hn0 : ‖1 + e₀‖ ≤ A := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hn2 : ‖1 + e₂‖ ≤ B := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have n2 : ‖((1 + e₀) * e₂' - e₀' * (1 + e₂)) / (2 * u)‖ ≤
      (A * (B - 1) + (A - 1) * B) / 2 := by
    rw [norm_div, norm_mul, Complex.norm_two, div_le_iff₀ (by positivity)]
    calc ‖(1 + e₀) * e₂' - e₀' * (1 + e₂)‖ ≤ ‖1 + e₀‖ * ‖e₂'‖ + ‖e₀'‖ * ‖1 + e₂‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ A * (‖u‖ * (B - 1)) + ‖u‖ * (A - 1) * B := by
          have : 0 ≤ ‖u‖ * (B - 1) := mul_nonneg hu'.le (by linarith)
          gcongr
      _ = (A * (B - 1) + (A - 1) * B) / 2 * (2 * ‖u‖) := by ring
  calc ‖rhoOf u e₀ e₀' e₂ e₂'‖
      ≤ ‖e₀ + e₂ + e₀ * e₂‖ + ‖((1 + e₀) * e₂' - e₀' * (1 + e₂)) / (2 * u)‖ :=
        norm_add_le _ _
    _ ≤ (A * B - 1) + (A * (B - 1) + (A - 1) * B) / 2 := add_le_add n1 n2
    _ ≤ 2 * (A * B - 1) := by nlinarith

/-- **`|ϱ| ≤ 2(e^{V/|u|} − 1)` for a Liouville–Green pair**, at any point of the line
(Step 7 of the v3 proof, with `A = e^{V₊/|u|}`, `B = e^{V₋/|u|}`).

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem LGPair.norm_rho_le {ψ : ℝ → ℂ} (hψ : Integrable ψ) {u : ℂ} (P : LGPair ψ u)
    (hu : u ≠ 0) (t : ℝ) :
    ‖rhoOf u (P.ε₀ t) (P.ε₀' t) (P.ε₂ t) (P.ε₂' t)‖ ≤
      2 * (Real.exp (totalVar ψ / ‖u‖) - 1) := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h := norm_rhoOf_le hu (A := Real.exp (tailR ψ t / ‖u‖))
    (B := Real.exp (tailL ψ t / ‖u‖))
    (Real.one_le_exp (div_nonneg (tailR_nonneg ψ t) hu'.le))
    (Real.one_le_exp (div_nonneg (tailL_nonneg ψ t) hu'.le))
    (P.bound₀ t) (P.bound₀' t) (P.bound₂ t) (P.bound₂' t)
  rw [← Real.exp_add, ← add_div, add_comm (tailR ψ t), tailL_add_tailR hψ] at h
  exact h

/-! ### The Liouville transformation preserves Wronskians -/

/-- **The Liouville transformation preserves Wronskians** (Step 7 of the v3 proof,
`W_ξ[Y₀, Y₂] = W_ζ[𝒲₀, 𝒲₂]`): if `Yⱼ = g · (𝒲ⱼ ∘ Φ)` with `Φ′ = g^{−2}`, then
`Y₀Y₂′ − Y₀′Y₂ = (𝒲₀𝒲₂′ − 𝒲₀′𝒲₂) ∘ Φ`, pointwise.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem wronskian_liouville {g Φ g' A₀ A₂ A₀' A₂' : ℂ} (hg : g ≠ 0) (hΦ : Φ = (g ^ 2)⁻¹) :
    (g * A₀) * (g' * A₂ + g * (A₂' * Φ)) - (g' * A₀ + g * (A₀' * Φ)) * (g * A₂) =
      A₀ * A₂' - A₀' * A₂ := by
  subst hΦ
  field_simp
  ring

/-! ### Elementary identities of the v3 proof -/

/-- The phase of Step 6: `e^{3iπ/5}/i = e^{iπ/10}`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem exp_three_pi_div_five_div_I : exp (3 * Real.pi * I / 5) / I = e10 := by
  have h : exp (Real.pi * I / 10) * exp (Real.pi / 2 * I) = exp (3 * Real.pi * I / 5) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [Complex.exp_pi_div_two_mul_I] at h
  rw [e10, ← h, mul_div_assoc, div_self I_ne_zero, mul_one]

/-- The scaling of Step 7: `a^{−1/2} a^{−3/8} a^{−3/8} = (a^{5/4})^{−1}` for `a ≠ 0`, so that
`D = a^{−1/2} a^{−3/8} · e^{iπ/10} e^{−uC} a^{−3/8} · W_ξ = e^{iπ/10} e^{−uC} u^{−1} W_ξ`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem cpow_scaling {a : ℂ} (ha : a ≠ 0) :
    a ^ (-(1 / 2) : ℂ) * a ^ (-(3 / 8) : ℂ) * a ^ (-(3 / 8) : ℂ) = (a ^ (5 / 4 : ℂ))⁻¹ := by
  rw [← cpow_add _ _ ha, ← cpow_add _ _ ha, ← cpow_neg]
  norm_num

/-- The Taylor kernel of the Mellin lemma (v3, Lemma `lem:det-mellin`):
`∫₀^a (a − t) t^{μ−2} dt = a^μ / (μ(μ − 1))` for `μ > 1`, `a ≥ 0`.

v3: beyond (cf. eq:det-zeta0, l. 4994) -/
theorem integral_sub_mul_rpow {μ a : ℝ} (hμ : 1 < μ) (ha : 0 ≤ a) :
    ∫ t in (0 : ℝ)..a, (a - t) * t ^ (μ - 2) = a ^ μ / (μ * (μ - 1)) := by
  have h1 : -1 < μ - 2 := by linarith
  have h2 : -1 < μ - 1 := by linarith
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (μ - 2)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' h1
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (μ - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' h2
  have hcongr : EqOn (fun t : ℝ ↦ (a - t) * t ^ (μ - 2))
      (fun t ↦ a * t ^ (μ - 2) - t ^ (μ - 1)) (uIcc 0 a) := by
    intro t ht
    rw [uIcc_of_le ha] at ht
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      simp [Real.zero_rpow (by linarith : μ - 1 ≠ 0)]
    · have : t ^ (μ - 1) = t * t ^ (μ - 2) := by
        rw [show μ - 1 = (μ - 2) + 1 by ring, Real.rpow_add_one h0.ne']
        ring
      simp only [this]
      ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub (hi1.const_mul a) hi2,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl h1), integral_rpow (Or.inl h2),
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero,
    show μ - 2 + 1 = μ - 1 by ring, show μ - 1 + 1 = μ by ring]
  have hμ0 : μ ≠ 0 := by linarith
  have hμ1 : μ - 1 ≠ 0 := by linarith
  rcases ha.eq_or_lt with h0 | h0
  · subst h0
    simp [Real.zero_rpow hμ0, Real.zero_rpow hμ1]
  · rw [show a * (a ^ (μ - 1) / (μ - 1)) = a ^ μ / (μ - 1) by
      rw [← mul_div_assoc, ← Real.rpow_one_add' h0.le (by linarith)]
      ring_nf]
    field_simp
    ring

/-- `e^x − 1 ≤ (5/4)x` for `0 ≤ x ≤ 1/5`. -/
theorem exp_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 5) : Real.exp x - 1 ≤ 5 / 4 * x := by
  rcases hx0.eq_or_lt with h0 | h0
  · subst h0; simp
  have hb := Real.exp_bound_div_one_sub_of_interval' h0 (by linarith)
  have h1x : 0 < 1 - x := by linarith
  rw [lt_div_iff₀ h1x] at hb
  have he : Real.exp x < 5 / 4 := by nlinarith
  nlinarith [Real.add_one_le_exp x]

/-- On `|arg a| < 2π/5`, `Re a^{5/4} > 0`: the line is progressive for every such `a`. -/
theorem re_cpow_pos {a : ℂ} (ha : a ≠ 0) (harg : |arg a| < 2 * Real.pi / 5) :
    0 < (a ^ (5 / 4 : ℂ)).re := by
  rw [cpow_def_of_ne_zero ha, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : (log a * (5 / 4 : ℂ)).im = arg a * (5 / 4) := by
    rw [mul_im, log_im, log_re]
    norm_num
  rw [him]
  constructor <;> nlinarith [abs_lt.mp harg, Real.pi_pos]

/-! ### The Liouville normal form of the determinant -/

/-- **The Liouville normal form of the determinant** (Steps 1, 2, 4, 5 and 6 of the proof of
Theorem `thm:det-lg`, v3, App. `app:det-lg`): there are a continuous integrable
`ψ : ℝ → ℂ` (the Schwarzian potential `ψ = (4ff″ − 5f′²)/(16f³)`, `f = ξ³ + ξ`, along a line
`ℓ_c` of the image strip of the Liouville variable `ζ = Φ(ξ)`, parametrised by `Re ζ`) and a
constant `C` (the limit of `Φ + G` at the `S₂` end) such that, for `a ≠ 0`,
`|arg a| < 2π/5` and `u = a^{5/4}`, every `LGPair ψ u` satisfies
`D(a) = e^{iπ/10} e^{−uC} u^{−1} W[W₀, W₂]`.

What v3 proves there: the scaling `x = a^{1/2}ξ` turns `y″ = (x³ + ax)y` into
`Y″ = u²(ξ³ + ξ)Y` (Step 1); the Liouville transformation on the strip `Σ` of
Lemma `lem:det-strip` gives `𝒲″ = (u² + ψ)𝒲` with `V = ∫|ψ| < ∞` on `ℓ_c` (Step 2); the
branch of `f^{−1/4}` at the `S₂` end is `i ξ^{−3/4}(1 + O(ξ^{−2}))` (Step 4); the recessive
solutions match Sibuya's, `y₀ = a^{−3/8} Y₀` and `y₂ = e^{iπ/10} e^{−uC} a^{−3/8} Y₂` (Step 6);
the Wronskians then combine (`wronskian_liouville`, `cpow_scaling`). Step 5 identifies
`−C = e^{−3iπ/4} β` (so `−uC = Z₀(γ₋)(a)`); that value is not needed here and not recorded.
Not formalized: it needs the conformal geometry of the strip (trajectories of the quadratic
differential `(ξ³ + ξ) dξ²`), branch tracking of `f^{−1/4}` along it, and Sibuya's asymptotics
of the subdominant solution, none of which is available in Mathlib.

v3: beyond (cf. lem:det-strip, l. 5717; prop:det-log2, l. 5791) -/
structure LiouvilleNormalForm (D : ℂ → ℂ) where
  /-- The potential on the line, `t ↦ ψ(t + ic)`. -/
  ψ : ℝ → ℂ
  ψ_cont : Continuous ψ
  ψ_int : Integrable ψ
  /-- The constant `C = lim (Φ + G)` at the `S₂` end; `−C` is the leading coefficient of
  `Z₀(γ₋)`. -/
  C : ℂ
  /-- `D(a) = e^{iπ/10} e^{−uC} u^{−1} W[W₀, W₂]` for every Liouville–Green pair. -/
  wronskian : ∀ a : ℂ, a ≠ 0 → |arg a| < 2 * Real.pi / 5 → ∀ P : LGPair ψ (a ^ (5 / 4 : ℂ)),
    D a = e10 * exp (-(a ^ (5 / 4 : ℂ) * C)) * (a ^ (5 / 4 : ℂ))⁻¹ * P.wronskian 0

namespace LiouvilleNormalForm

variable {D : ℂ → ℂ} (N : LiouvilleNormalForm D)

/-- The constant `V = ∫|ψ|` of eq. `eq:lg-V` (v3).

v3: eq:lg-V, l. 7041 -/
noncomputable def V : ℝ := totalVar N.ψ

theorem V_nonneg : 0 ≤ N.V := totalVar_nonneg _

/-- The relative error `ϱ(a) = D(a) e^{uC} / (2e^{iπ/10}) − 1` of the leading-order formula. -/
noncomputable def rho (a : ℂ) : ℂ := D a * exp (a ^ (5 / 4 : ℂ) * N.C) / (2 * e10) - 1

/-- `D(a) = 2e^{iπ/10} e^{−uC} (1 + ϱ(a))` (the definition of `ϱ`). -/
theorem det_eq (a : ℂ) :
    D a = 2 * e10 * exp (-(a ^ (5 / 4 : ℂ) * N.C)) * (1 + N.rho a) := by
  rw [rho, add_sub_cancel, Complex.exp_neg]
  have := e10_ne_zero
  have := Complex.exp_ne_zero (a ^ (5 / 4 : ℂ) * N.C)
  field_simp

/-- **Theorem `thm:det-lg`, eq. `eq:lg-main` (v3)**: on `|arg a| < 2π/5`,
`D(a) = 2e^{iπ/10} e^{−a^{5/4}C}(1 + ϱ(a))` with `|ϱ(a)| ≤ 2(e^{V|a|^{−5/4}} − 1)`, uniformly
in `arg a`, from the Liouville normal form and the Liouville–Green theorem on a line.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem det_lg (hV : VolterraLG) {a : ℂ} (ha : a ≠ 0) (harg : |arg a| < 2 * Real.pi / 5) :
    D a = 2 * e10 * exp (-(a ^ (5 / 4 : ℂ) * N.C)) * (1 + N.rho a) ∧
      ‖N.rho a‖ ≤ 2 * (Real.exp (N.V / ‖a‖ ^ (5 / 4 : ℝ)) - 1) := by
  refine ⟨N.det_eq a, ?_⟩
  set u := a ^ (5 / 4 : ℂ) with hu_def
  have hre := re_cpow_pos ha harg
  have hu : u ≠ 0 := fun h ↦ by rw [← hu_def, h, zero_re] at hre; exact lt_irrefl _ hre
  obtain ⟨P⟩ := hV N.ψ N.ψ_cont N.ψ_int u hre
  have hw := N.wronskian a ha harg P
  rw [P.wronskian_eq_rho hu 0] at hw
  rw [← hu_def] at hw
  set R := rhoOf u (P.ε₀ 0) (P.ε₀' 0) (P.ε₂ 0) (P.ε₂' 0) with hR
  have hD' : D a = 2 * e10 * exp (-(u * N.C)) * (1 + R) := by
    rw [hw]
    linear_combination (2 * e10 * exp (-(u * N.C)) * (1 + R)) * inv_mul_cancel₀ hu
  have hρ : N.rho a = R := by
    rw [rho, ← hu_def, hD']
    have h1 : exp (-(u * N.C)) * exp (u * N.C) = 1 := by rw [← Complex.exp_add]; simp
    have key : 2 * e10 * exp (-(u * N.C)) * (1 + R) * exp (u * N.C) / (2 * e10) =
        (1 + R) * (exp (-(u * N.C)) * exp (u * N.C)) := by
      rw [div_eq_iff (mul_ne_zero two_ne_zero e10_ne_zero)]
      ring
    rw [key, h1]
    ring
  have hnorm : ‖u‖ = ‖a‖ ^ (5 / 4 : ℝ) := by
    rw [hu_def, show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
  rw [hρ, V, ← hnorm]
  exact P.norm_rho_le N.ψ_int hu 0

/-- **No zeros in the sector for large `|a|`** (Theorem `thm:det-lg`, v3): if
`|arg a| < 2π/5` and `V < log(3/2) |a|^{5/4}`, then `D(a) ≠ 0`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem det_ne_zero (hV : VolterraLG) {a : ℂ} (ha : a ≠ 0) (harg : |arg a| < 2 * Real.pi / 5)
    (hlarge : N.V < Real.log (3 / 2) * ‖a‖ ^ (5 / 4 : ℝ)) : D a ≠ 0 := by
  obtain ⟨hD, hρ⟩ := N.det_lg hV ha harg
  have hpos : 0 < ‖a‖ ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _
  have hx : N.V / ‖a‖ ^ (5 / 4 : ℝ) < Real.log (3 / 2) := by rwa [div_lt_iff₀ hpos]
  have he : Real.exp (N.V / ‖a‖ ^ (5 / 4 : ℝ)) < 3 / 2 := by
    rwa [← Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : ‖N.rho a‖ < 1 := by linarith
  have h2 : 1 + N.rho a ≠ 0 := by
    intro h
    have : N.rho a = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at h1
    exact lt_irrefl _ h1
  rw [hD]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero e10_ne_zero) (Complex.exp_ne_zero _)) h2

/-- The constant `log 2 + iπ/10`, with `e^{log 2 + iπ/10} = 2e^{iπ/10}`. -/
noncomputable def wLG : ℂ := Real.log 2 + Real.pi * I / 10

theorem exp_wLG : exp wLG = 2 * e10 := by
  rw [wLG, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log two_pos, e10]
  push_cast
  ring_nf

/-- **Theorem `thm:det-lg`, eq. `eq:lg-log` (v3)**: if `|arg a| < 2π/5` and
`|a|^{5/4} > 5V`, then `|ϱ(a)| ≤ 1/2` and
`D(a) = exp(−a^{5/4}C + log 2 + iπ/10 + r(a))` with `r = log(1 + ϱ)` (principal) and
`|r(a)| ≤ 5V|a|^{−5/4}`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem det_log (hV : VolterraLG) {a : ℂ} (ha : a ≠ 0) (harg : |arg a| < 2 * Real.pi / 5)
    (hlarge : 5 * N.V < ‖a‖ ^ (5 / 4 : ℝ)) :
    ‖N.rho a‖ ≤ 1 / 2 ∧
      D a = exp (-(a ^ (5 / 4 : ℂ) * N.C) + wLG + log (1 + N.rho a)) ∧
      ‖log (1 + N.rho a)‖ ≤ 5 * N.V / ‖a‖ ^ (5 / 4 : ℝ) := by
  obtain ⟨hD, hρ⟩ := N.det_lg hV ha harg
  have hpos : 0 < ‖a‖ ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _
  set x := N.V / ‖a‖ ^ (5 / 4 : ℝ) with hx_def
  have hx0 : 0 ≤ x := div_nonneg N.V_nonneg hpos.le
  have hx5 : x ≤ 1 / 5 := by
    rw [hx_def, div_le_iff₀ hpos]; linarith
  have hρx : ‖N.rho a‖ ≤ 5 / 2 * x := by linarith [exp_sub_one_le hx0 hx5]
  have hhalf : ‖N.rho a‖ ≤ 1 / 2 := by linarith
  have h2 : 1 + N.rho a ≠ 0 := by
    intro h
    have : N.rho a = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hhalf
    norm_num at hhalf
  refine ⟨hhalf, ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_add, exp_wLG, Complex.exp_log h2, hD]
    ring
  · calc ‖log (1 + N.rho a)‖ ≤ 3 / 2 * ‖N.rho a‖ := norm_log_one_add_half_le_self hhalf
      _ ≤ 3 / 2 * (5 / 2 * x) := by gcongr
      _ ≤ 5 * x := by linarith
      _ = 5 * N.V / ‖a‖ ^ (5 / 4 : ℝ) := by rw [hx_def, mul_div_assoc]

/-! ### The positive axis -/

/-- On the positive axis, `(a : ℂ)^{5/4} = a^{5/4}` (real power). -/
theorem ofReal_cpow_five_fourths {a : ℝ} (ha : 0 ≤ a) :
    (a : ℂ) ^ (5 / 4 : ℂ) = ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) := by
  rw [ofReal_cpow ha]
  push_cast
  ring_nf

/-- The relative error on the positive axis, written with the real power `a^{5/4}`. -/
theorem rho_ofReal {a : ℝ} (ha : 0 ≤ a) :
    N.rho a = D a * exp (((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) * N.C) / (2 * e10) - 1 := by
  rw [rho, ofReal_cpow_five_fourths ha]

/-- `(H_WKB)` at leading order with the explicit remainder bound (Theorem `thm:det-lg`,
v3, on the positive axis): if `D` is continuous and zero-free on `(0, ∞)`, there
is a continuous `F` on `(0, ∞)` with `D(a) = e^{F(a) + log 2 + iπ/10}` and
`|F(a) + C a^{5/4}| ≤ 5V a^{−5/4}` whenever `a^{5/4} > 5V`.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem exists_log_pos (hV : VolterraLG) (hDc : ContinuousOn (fun a : ℝ ↦ D a) (Ioi 0))
    (hD0 : ∀ a : ℝ, 0 < a → D a ≠ 0) :
    ∃ F : ℝ → ℂ, ContinuousOn F (Ioi 0) ∧ (∀ a : ℝ, 0 < a → D a = exp (F a + wLG)) ∧
      ∀ a : ℝ, 0 < a → 5 * N.V < a ^ (5 / 4 : ℝ) →
        ‖F a - (-N.C) * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)‖ ≤ 5 * N.V * a ^ (-(5 / 4 : ℝ)) := by
  -- a continuous logarithm of `D` on `(0, ∞)`
  have hsc : IsSimplyConnected (Ioi (0 : ℝ)) := by
    have := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.mpr one_pos⟩
    exact (inferInstance : SimplyConnectedSpace (Ioi (0 : ℝ)))
  obtain ⟨L, hLc, hL⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_Ioi hDc
    (by rintro ⟨a, ha, h0⟩; exact hD0 a ha h0)
  -- the threshold `a₁ = (5V)^{4/5}`
  set a₁ : ℝ := (5 * N.V) ^ ((5 / 4 : ℝ)⁻¹) with ha₁
  have h5V : 0 ≤ 5 * N.V := by linarith [N.V_nonneg]
  have ha₁0 : 0 ≤ a₁ := Real.rpow_nonneg h5V _
  have hlt : ∀ a : ℝ, 0 < a → (a₁ < a ↔ 5 * N.V < a ^ (5 / 4 : ℝ)) := fun a ha ↦
    Real.rpow_inv_lt_iff_of_pos h5V ha.le (by norm_num)
  -- on `(a₁, ∞)`: the sector estimates
  have hlog : ∀ a : ℝ, a₁ < a → ‖N.rho a‖ ≤ 1 / 2 ∧
      D a = exp (-(((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) * N.C) + wLG + log (1 + N.rho a)) ∧
      ‖log (1 + N.rho a)‖ ≤ 5 * N.V * a ^ (-(5 / 4 : ℝ)) := by
    intro a ha
    have ha0 : 0 < a := ha₁0.trans_lt ha
    have hne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha0.ne'
    have harg : |arg (a : ℂ)| < 2 * Real.pi / 5 := by
      rw [arg_ofReal_of_nonneg ha0.le, abs_zero]; positivity
    have hn : ‖(a : ℂ)‖ = a := by rw [norm_real, Real.norm_of_nonneg ha0.le]
    obtain ⟨h1, h2, h3⟩ := N.det_log hV hne harg (by rw [hn]; exact (hlt a ha0).mp ha)
    refine ⟨h1, by rwa [ofReal_cpow_five_fourths ha0.le] at h2, ?_⟩
    rw [hn] at h3
    rwa [Real.rpow_neg ha0.le, ← div_eq_mul_inv]
  -- the correction `h = L − w − Z₀u − log(1 + ϱ)` is locally constant on `(a₁, ∞)`
  set ρr : ℝ → ℂ := fun a ↦ D a * exp (((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) * N.C) / (2 * e10) - 1
    with hρr
  have hρr_eq : ∀ a : ℝ, 0 < a → ρr a = N.rho a := fun a ha ↦ (N.rho_ofReal ha.le).symm
  have hpow : ContinuousOn (fun a : ℝ ↦ ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) (Ioi 0) :=
    continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hρc : ContinuousOn ρr (Ioi 0) :=
    ((hDc.mul ((hpow.mul continuousOn_const).cexp)).div_const _).sub continuousOn_const
  set h : ℝ → ℂ := fun a ↦
    L a - wLG - (-N.C) * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) - log (1 + ρr a) with hh
  have hsub : Ioi a₁ ⊆ Ioi 0 := Ioi_subset_Ioi ha₁0
  have hslit : ∀ a ∈ Ioi a₁, 1 + ρr a ∈ slitPlane := by
    intro a ha
    have ha0 : 0 < a := ha₁0.trans_lt ha
    rw [hρr_eq a ha0]
    have hb := (hlog a ha).1
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have := abs_re_le_norm (N.rho a)
    rw [add_re, one_re]
    linarith [abs_le.mp (this.trans hb)]
  have hhc : ContinuousOn h (Ioi a₁) :=
    (((hLc.mono hsub).sub continuousOn_const).sub
      (continuousOn_const.mul (hpow.mono hsub))).sub
      ((continuousOn_const.add (hρc.mono hsub)).clog hslit)
  have hexp : ∀ a : ℝ, a₁ < a → exp (h a) = 1 := by
    intro a ha
    have ha0 : 0 < a := ha₁0.trans_lt ha
    have hDa := (hlog a ha).2.1
    have hLa : exp (L a) = D a := hL (mem_Ioi.mpr ha0)
    simp only [hh, hρr_eq a ha0]
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, hLa, hDa, Complex.exp_add,
      Complex.exp_add]
    have := Complex.exp_ne_zero wLG
    have := Complex.exp_ne_zero (log (1 + N.rho a))
    have := Complex.exp_ne_zero (-(((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) * N.C))
    rw [show -N.C * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) = -(((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) * N.C) by ring]
    field_simp
  set k := h (a₁ + 1) with hk
  have hconst : ∀ a : ℝ, a₁ < a → h a = k := by
    intro a ha
    have hc' : ContinuousOn (fun s : ℝ ↦ h (s + a₁)) (Ioi 0) :=
      hhc.comp (continuousOn_id.add continuousOn_const) fun s hs ↦ by
        simp only [mem_Ioi] at hs ⊢; linarith
    have := HWKB.eq_of_exp_eq_one hc' (fun s hs ↦ hexp _ (by linarith))
      (by linarith : 0 < a - a₁) one_pos
    simp only [sub_add_cancel] at this
    rw [this, hk, add_comm]
  have hk1 : exp k = 1 := hexp _ (by linarith)
  refine ⟨fun a ↦ L a - wLG - k, (hLc.sub continuousOn_const).sub continuousOn_const, ?_, ?_⟩
  · intro a ha
    have hLa : exp (L a) = D a := hL (mem_Ioi.mpr ha)
    show D a = exp (L a - wLG - k + wLG)
    rw [show L a - wLG - k + wLG = L a - k by ring, Complex.exp_sub, hk1, div_one, hLa]
  · intro a ha hbig
    have ha₁a : a₁ < a := (hlt a ha).mpr hbig
    have hka := hconst a ha₁a
    simp only [hh, hρr_eq a ha] at hka
    have : L a - wLG - k - -N.C * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ) = log (1 + N.rho a) := by
      rw [← hka]; ring
    rw [this]
    exact (hlog a ha₁a).2.2

/-- The data of `WKBLead D` from the Liouville normal form and the Liouville–Green theorem. -/
theorem exists_wkbLead_data (hV : VolterraLG) (hDc : ContinuousOn (fun a : ℝ ↦ D a) (Ioi 0))
    (hD0 : ∀ a : ℝ, 0 < a → D a ≠ 0) :
    ∃ F : ℝ → ℂ, ContinuousOn F (Ioi 0) ∧ (∀ a : ℝ, 0 < a → D a = exp (F a + wLG)) ∧
      (fun a : ℝ ↦ F a - (-N.C) * ((a ^ (5 / 4 : ℝ) : ℝ) : ℂ)) =O[atTop]
        fun a : ℝ ↦ a ^ (-(5 / 4 : ℝ)) := by
  obtain ⟨F, hFc, hFs, hFb⟩ := N.exists_log_pos hV hDc hD0
  refine ⟨F, hFc, hFs, IsBigO.of_bound (5 * N.V) ?_⟩
  have hev : ∀ᶠ a : ℝ in atTop, 5 * N.V < a ^ (5 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 4)).eventually_gt_atTop _
  filter_upwards [hev, eventually_gt_atTop 0] with a hbig ha
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ha.le _)]
  exact hFb a ha hbig

end LiouvilleNormalForm

end K3Atoms.DetLG

namespace K3Atoms.HWKB

open Complex Filter Set SpecialValues K3Atoms.DetLG

/-- **`WKBLead D` from the paper's argument** (Theorem `thm:det-lg`, v3,
App. `app:det-lg`): the Liouville normal form of `D` (Steps 1, 2, 4–6), the Liouville–Green
theorem on a line (Step 3), and continuity and zero-freeness of `D` on `(0, ∞)` give
`(H_WKB)` at leading order, with `e^w = 2e^{iπ/10}`, `Z₀ = −C` and `η = 5/4`.

v3-note: replaces the hypothesis `WKBLead` ((H_WKB) of the first v3 upload, at leading order) by the
two inputs `VolterraLG` and `LiouvilleNormalForm`, which v3 proves.

v3: beyond (cf. prop:det-log2, l. 5791) -/
noncomputable def WKBLead.ofLG {D : ℂ → ℂ} (N : LiouvilleNormalForm D) (hV : VolterraLG)
    (hDc : ContinuousOn (fun a : ℝ ↦ D a) (Ioi 0)) (hD0 : ∀ a : ℝ, 0 < a → D a ≠ 0) :
    WKBLead D :=
  have h := N.exists_wkbLead_data hV hDc hD0
  WKBLead.ofExact LiouvilleNormalForm.wLG LiouvilleNormalForm.exp_wLG h.choose
    h.choose_spec.1 h.choose_spec.2.1 (-N.C) (by norm_num : (0 : ℝ) < 5 / 4) h.choose_spec.2.2

@[simp] theorem WKBLead.ofLG_Z₀ {D : ℂ → ℂ} (N : LiouvilleNormalForm D) (hV : VolterraLG)
    (hDc : ContinuousOn (fun a : ℝ ↦ D a) (Ioi 0)) (hD0 : ∀ a : ℝ, 0 < a → D a ≠ 0) :
    (WKBLead.ofLG N hV hDc hD0).Z₀ = -N.C := rfl

@[simp] theorem WKBLead.ofLG_η {D : ℂ → ℂ} (N : LiouvilleNormalForm D) (hV : VolterraLG)
    (hDc : ContinuousOn (fun a : ℝ ↦ D a) (Ioi 0)) (hD0 : ∀ a : ℝ, 0 < a → D a ≠ 0) :
    (WKBLead.ofLG N hV hDc hD0).η = 5 / 4 := rfl

theorem WKBLead.exp_ofLG_w {D : ℂ → ℂ} (N : LiouvilleNormalForm D) (hV : VolterraLG)
    (hDc : ContinuousOn (fun a : ℝ ↦ D a) (Ioi 0)) (hD0 : ∀ a : ℝ, 0 < a → D a ≠ 0) :
    exp (WKBLead.ofLG N hV hDc hD0).w = 2 * e10 := LiouvilleNormalForm.exp_wLG

end K3Atoms.HWKB

namespace K3Atoms.DetLG

open Complex Filter Set SpecialValues K3Atoms.HWKB K3Atoms.ZetaReflection

open scoped goldenRatio

/-- **Cor. `cor:det-golden`, part (i), from the Liouville–Green argument**: for
`Y : DetAsympCore` with `D` continuous and zero-free on `(0, ∞)`, the Liouville normal form of
`Y.D` and the Liouville–Green theorem on a line give `Re ζ_D′(0) = −log φ` and
`e^{κ₀ − ζ_D′(0)} = 2φ e^{iπ/10}` (`WKBLead.det_golden_re_wkb` for `WKBLead.ofLG`).

v3-note: `WKBLead` ((H_WKB) of the first v3 upload, at leading order) is replaced by `VolterraLG`
and `LiouvilleNormalForm`, as in v3.

v3: cor:det-golden, l. 5824 -/
theorem det_golden_re_lg (Y : DetAsympCore) (N : LiouvilleNormalForm Y.D) (hV : VolterraLG)
    (hDc : ContinuousOn (fun a : ℝ ↦ Y.D a) (Ioi 0)) (hD0 : ∀ a : ℝ, 0 < a → Y.D a ≠ 0) :
    Y.ζ'₀.re = -Real.log φ ∧ exp (Y.κ₀ - Y.ζ'₀) = 2 * φ * e10 ∧
      ∃ k : ℤ, Y.κ₀ - Y.ζ'₀ =
        Real.log 2 + Real.log φ + Real.pi * I / 10 + k * (2 * Real.pi * I) :=
  WKBLead.det_golden_re_wkb (WKBLead.ofLG N hV hDc hD0)

/-- No zeros of `D` on `(0, ∞)` from the zero family: if the zeros of `D` are the `−λ_i` and
`|arg λ_i| ≤ π − δ`, then `D(a) ≠ 0` for `a > 0`. -/
theorem ne_zero_of_zeros {ι : Type*} (Z : ZeroData ι) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞)) {a : ℝ}
    (ha : 0 < a) : D a ≠ 0 := by
  have hempty : {i | -Z.lam i = (a : ℂ)} = ∅ := by
    ext i
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hi
    have hl : Z.lam i = ((-a : ℝ) : ℂ) := by push_cast; linear_combination -hi
    have harg := hsec i
    rw [hl, arg_ofReal_of_neg (by linarith), abs_of_pos Real.pi_pos] at harg
    linarith
  have h0 := hzeros a
  rw [hempty, ncard_empty, Nat.cast_zero] at h0
  rcases analyticOrderAt_eq_zero.mp h0 with h | h
  · exact absurd (hD.analyticAt _) h
  · exact h

/-- **Prop. `prop:det-log2` and Cor. `cor:det-golden` from the Liouville–Green argument, with no
Voros, continuation or `(H_WKB)` input** (`det_log2_golden_of_lead` for `WKBLead.ofLG`): the
hypotheses of `det_log2_golden_of_lead` with `W : WKBLead D` replaced by the Liouville normal
form of `D` and the Liouville–Green theorem on a line. Continuity and zero-freeness of `D` on
`(0, ∞)` follow from `D` entire and the sector condition on the zeros. The continuation `ζc`
reaches `{Re s > −5/4} \ {5/4}`.

v3-note: `(H_WKB)` is replaced by `VolterraLG` and `LiouvilleNormalForm`, as in v3; the sector
hypothesis on the zeros is added, as in `det_log2_golden_of_lead`.

v3: eq:det-zeta0, l. 4994; prop:det-log2, l. 5791; cor:det-golden, l. 5824 -/
theorem det_log2_golden_of_lg {ι : Type*} (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {δ : ℝ}
    (hδ : 0 < δ) (hsec : ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ) {D : ℂ → ℂ}
    (hD : Differentiable ℂ D) {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10))))
    (N : LiouvilleNormalForm D) (hV : VolterraLG) :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation Z ζc),
      (∀ s : ℂ, -(5 / 4 : ℝ) < s.re → s ≠ 5 / 4 → s ∈ C.U) ∧
      ζc 0 = 0 ∧ DetHadamard.kappa1 D (ζc 1) = 0 ∧
      (DetHadamard.kappa0 D (deriv ζc 0)).re = Real.log 2 ∧
      (∀ a, ‖D a‖ = 2 * ‖DetHadamard.zetaDet Z.lam (deriv ζc 0) (ζc 1) a‖) ∧
      deriv ζc 0 = -(Real.log φ : ℂ) ∧ exp (DetHadamard.kappa0 D (deriv ζc 0)) = 2 * e10 ∧
      ∃ k : ℤ, DetHadamard.kappa0 D (deriv ζc 0) =
        Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) := by
  have hDc : ContinuousOn (fun a : ℝ ↦ D a) (Ioi 0) :=
    (hD.continuous.comp continuous_ofReal).continuousOn
  exact det_log2_golden_of_lead Z hσ hδ hsec hD hρ hDo hzeros hsib
    (WKBLead.ofLG N hV hDc fun a ha ↦ ne_zero_of_zeros Z hδ hsec hD hzeros ha)

end K3Atoms.DetLG
