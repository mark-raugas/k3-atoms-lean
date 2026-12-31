module

public import Mathlib

/-!
# Mirror Landau–Ginzburg models of `ℙ¹` and `ℙ¹ × ℙ¹`: the algebraic facts

## Main definitions

* `heartShift`: the shift putting a phase into `(0, 1]`;
* `Wu`, `dWu`, `W2`, `logHess`: the mirrors in log coordinates, their derivative and log-Hessian.

## Main results

Supports, in arXiv:2608.12191 (v3):

* §`sec:P1`, opening paragraph and Convention `conv:P1`: for `W(x) = x + q/x`, `m² = q`, the
  critical points are `±m`, with critical values `±2m` and `Hess_log W(±m) = ±2m`
  (`P1_critical`); the derivatives are computed in the log coordinate `x = eᵘ`,
  `W(u) = eᵘ + q e^{−u}`, `∂ᵤW = 0` and `∂ᵤ²W = W = ±2m` at `eᵘ = ±m` (`P1_crit_values`,
  `deriv_deriv_Wu`), and in `x` (`P1_deriv_x`);
* §`sec:product`: for `W(x,y) = x + q/x + y + q/y`, the critical values `2m(s₁ + s₂)` and
  `det Hess_log = 4s₁s₂m²` at `(s₁m, s₂m)`, and the swap symmetry when `q₁ = q₂`
  (`P1xP1_critical`, `P1xP1_swap`); with derivatives computed, `dW = 0`, `Hess_log W =
  diag(2s₁m, 2s₂m)` as iterated partials, `det = 4s₁s₂m²` (`P1xP1_crit_data`);
* eq. `eq:sdef` and eq. `eq:gap`: the leading phase slopes of `𝒪` and `𝒪(1)` differ by
  `s = 4m|sin θ|/π` (`phase_slope_gap`);
* eq. `eq:krz-path` / Thm `thm:entry`: the heart shift `k = 1 − ⌈φ⌉` is the unique integer
  with `φ + k ∈ (0, 1]` (`heartShift_spec`, `heartShift_unique`);
* App. `app:eps`, the two clocks: real and imaginary parts of
  `(2imε − mε²/2) e^{−iθ}` and the clock ratio `(ε/2)|cot θ|` (`clock_parts`, `clock_ratio`).

## References

* arXiv:2608.12191 (v3), §§`sec:P1`, `sec:product`, eqs. `eq:sdef`, `eq:gap`, `eq:krz-path`,
  Thm `thm:entry`, App. `app:eps`
-/

@[expose] public section

namespace K3Atoms.MirrorModels

open Complex

/-! ### Heart shifts -/

/-- `k(φ) = 1 − ⌈φ⌉`: the shift putting a stable object of phase `φ` into the heart.

v3: eq:krz-path, l. 2487; l. 2495–2498 -/
noncomputable def heartShift (φ : ℝ) : ℤ := 1 - ⌈φ⌉

/-- `k(φ)` puts the phase `φ` into `(0, 1]`.

v3: l. 2495–2498 -/
theorem heartShift_spec (φ : ℝ) : 0 < φ + heartShift φ ∧ φ + heartShift φ ≤ 1 := by
  have h1 := Int.ceil_lt_add_one φ
  have h2 := Int.le_ceil φ
  simp only [heartShift, Int.cast_sub, Int.cast_one]
  constructor <;> linarith

/-- `k(φ)` is the only such shift.

v3: l. 2495–2498 -/
theorem heartShift_unique (φ : ℝ) (k : ℤ) (h0 : 0 < φ + k) (h1 : φ + k ≤ 1) :
    k = heartShift φ := by
  simp only [heartShift]
  have : ⌈φ⌉ = 1 - k := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  omega

/-! ### Critical data of the mirrors -/

/-- `ℙ¹`: `W(x) = x + q/x` with `m² = q ≠ 0`. At `x = ±m`: `1 − q/x² = 0`, `W = ±2m`, and
`x + q/x = ±2m`. This is the algebra only (the expressions are written out, not computed as
derivatives); the derivative statements are `P1_deriv_x`, `P1_crit_values`, `deriv_deriv_Wu`.

v3-note: Algebra only (the expressions `1 − q/x²` and `x + q/x` are written out); the computed
derivatives are `P1_deriv_x`, `P1_crit_values`, `deriv_deriv_Wu`.

v3: l. 1408–1411; conv:P1, l. 1427 -/
theorem P1_critical {q m : ℂ} (hm : m ^ 2 = q) (hq : q ≠ 0) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    let x := s * m
    (1 - q / x ^ 2 = 0) ∧ x + q / x = 2 * s * m ∧ x + q / x = s * (2 * m) := by
  intro x
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hq hm.symm
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs2
  refine ⟨?_, ?_, ?_⟩
  · simp only [x]; rw [mul_pow, hs2, one_mul, hm, div_self hq, sub_self]
  · have hinv : s⁻¹ = s := by
      exact inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hs2)
    simp only [x]; rw [← hm, show m ^ 2 / (s * m) = m * s⁻¹ by field_simp, hinv]; ring
  · have hinv : s⁻¹ = s := by
      exact inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hs2)
    simp only [x]; rw [← hm, show m ^ 2 / (s * m) = m * s⁻¹ by field_simp, hinv]; ring

/-- Coefficient bookkeeping for the log-derivative operator: `(x d/dx)(x + q/x) = x − q/x` and
`(x d/dx)²(x + q/x) = x + q/x`, written with the weights `n` of `xⁿ` (a ring identity). The
genuine derivative statements are `hasDerivAt_Wu`, `deriv_deriv_Wu` (log coordinate `x = eᵘ`).

v3-note: Coefficient bookkeeping (a ring identity); the genuine log-Hessian is `deriv_deriv_Wu`.

v3: eq:app-hess, l. 6445; l. 6437–6443 -/
theorem P1_logHessian (q x : ℂ) :
    (1 : ℂ) * x + (-1 : ℂ) * (q / x) = x - q / x ∧
      (1 : ℂ) ^ 2 * x + (-1 : ℂ) ^ 2 * (q / x) = x + q / x := by
  constructor <;> ring

/-- `ℙ¹ × ℙ¹` at `q₁ = q₂ = q = m²`: at `(s₁m, s₂m)` the critical value is `2m(s₁ + s₂)`, and the
product of the two one-variable values is `4s₁s₂m²` (algebra only; the computed critical point,
log-Hessian and determinant are `P1xP1_crit_data`).

v3-note: Algebra only; the computed critical point, log-Hessian and determinant are
`P1xP1_crit_data`.

v3: l. 1720–1723; eq:app-hess, l. 6445 -/
theorem P1xP1_critical {q m : ℂ} (hm : m ^ 2 = q) (hq : q ≠ 0) (s₁ s₂ : ℂ)
    (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1) :
    (s₁ * m + q / (s₁ * m)) + (s₂ * m + q / (s₂ * m)) = 2 * m * (s₁ + s₂) ∧
      (s₁ * m + q / (s₁ * m)) * (s₂ * m + q / (s₂ * m)) = 4 * s₁ * s₂ * m ^ 2 := by
  have e₁ := (P1_critical hm hq s₁ h₁).2.1
  have e₂ := (P1_critical hm hq s₂ h₂).2.1
  rw [e₁, e₂]; constructor <;> ring

/-! #### Derivatives, computed -/

/-- The `ℙ¹` mirror in the log coordinate `x = eᵘ`: `W(u) = eᵘ + q e^{−u}`.

v3: l. 1408–1411 -/
noncomputable def Wu (q u : ℂ) : ℂ := exp u + q * exp (-u)
/-- `∂ᵤW = eᵘ − q e^{−u}`. -/
noncomputable def dWu (q u : ℂ) : ℂ := exp u - q * exp (-u)

/-- `∂ᵤW = eᵘ − q e^{−u}` (a genuine complex derivative). -/
theorem hasDerivAt_Wu (q u : ℂ) : HasDerivAt (Wu q) (dWu q u) u := by
  have h := ((hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).const_mul q
  have := (hasDerivAt_exp u).add h
  have e : Wu q = fun y ↦ exp y + q * (exp ∘ Neg.neg) y := funext fun y ↦ rfl
  rw [e]; convert this using 1; simp only [dWu]; ring

/-- `∂ᵤ²W = W`. -/
theorem hasDerivAt_dWu (q u : ℂ) : HasDerivAt (dWu q) (Wu q u) u := by
  have h := ((hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).const_mul q
  have := (hasDerivAt_exp u).sub h
  have e : dWu q = fun y ↦ exp y - q * (exp ∘ Neg.neg) y := funext fun y ↦ rfl
  rw [e]; convert this using 1; simp only [Wu]; ring

theorem deriv_Wu (q : ℂ) : deriv (Wu q) = dWu q := funext fun u ↦ (hasDerivAt_Wu q u).deriv
/-- **The log-Hessian of the `ℙ¹` mirror is `W` itself**: `deriv (deriv W) = W`.

v3: eq:app-hess, l. 6445; l. 6437–6443 -/
theorem deriv_deriv_Wu (q : ℂ) : deriv (deriv (Wu q)) = Wu q := by
  rw [deriv_Wu]; exact funext fun u ↦ (hasDerivAt_dWu q u).deriv

/-- **`ℙ¹` critical data, with derivatives computed**: at `eᵘ = sm` (`m² = q`, `s = ±1`),
`∂ᵤW = 0` and `W = ∂ᵤ²W = 2sm` (critical point, critical value and log-Hessian `±2m`).

v3: l. 1408–1411; conv:P1, l. 1427 -/
theorem P1_crit_values {q m s u : ℂ} (hm : m ^ 2 = q) (hs : s = 1 ∨ s = -1) (hu : exp u = s * m) :
    dWu q u = 0 ∧ Wu q u = 2 * s * m := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hne : exp u ≠ 0 := exp_ne_zero u
  have hinv : exp (-u) = s * m⁻¹ := by
    rw [exp_neg, hu, mul_inv]
    congr 1; exact inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hs2)
  have hm0 : m ≠ 0 := by rintro rfl; rw [hu] at hne; simp at hne
  constructor
  · simp only [dWu, hinv, hu, ← hm]; field_simp; ring
  · simp only [Wu, hinv, hu, ← hm]; field_simp; ring

/-- The `ℙ¹ × ℙ¹` mirror at `q₁ = q₂ = q` in log coordinates: `W(u, v) = W(u) + W(v)`.

v3: l. 1720–1723 -/
noncomputable def W2 (q : ℂ) (p : ℂ × ℂ) : ℂ := Wu q p.1 + Wu q p.2

/-- The (Fréchet) derivative of the `ℙ¹ × ℙ¹` mirror: `dW = ∂ᵤW du + ∂ᵥW dv`. -/
theorem hasFDerivAt_W2 (q : ℂ) (p : ℂ × ℂ) :
    HasFDerivAt (W2 q) (dWu q p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
      dWu q p.2 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  have h1 := (hasDerivAt_Wu q p.1).hasFDerivAt.comp p (hasFDerivAt_fst)
  have h2 := (hasDerivAt_Wu q p.2).hasFDerivAt.comp p (hasFDerivAt_snd)
  have e : W2 q = fun p ↦ (Wu q ∘ Prod.fst) p + (Wu q ∘ Prod.snd) p := funext fun p ↦ rfl
  rw [e]; convert h1.add h2 using 1
  ext <;> simp [mul_comm]

/-- **`ℙ¹ × ℙ¹` critical points**: `dW = 0` at `(eᵘ, eᵛ) = (s₁m, s₂m)`.

v3: l. 1720–1723 -/
theorem P1xP1_crit {q m s₁ s₂ u v : ℂ} (hm : m ^ 2 = q) (h₁ : s₁ = 1 ∨ s₁ = -1)
    (h₂ : s₂ = 1 ∨ s₂ = -1) (hu : exp u = s₁ * m) (hv : exp v = s₂ * m) :
    fderiv ℂ (W2 q) (u, v) = 0 := by
  rw [(hasFDerivAt_W2 q (u, v)).fderiv]
  rw [(P1_crit_values hm h₁ hu).1, (P1_crit_values hm h₂ hv).1, ]
  ext <;> simp

/-- The log-Hessian of `W(u, v)`, as the matrix of iterated partial derivatives
`∂ᵢ∂ⱼW` (each taken along a coordinate line).

v3: eq:app-hess, l. 6445 -/
noncomputable def logHess (q u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![deriv (fun u' ↦ deriv (fun u'' ↦ W2 q (u'', v)) u') u,
     deriv (fun v' ↦ deriv (fun u'' ↦ W2 q (u'', v')) u) v;
     deriv (fun u' ↦ deriv (fun v'' ↦ W2 q (u', v'')) v) u,
     deriv (fun v' ↦ deriv (fun v'' ↦ W2 q (u, v'')) v') v]

/-- `Hess_log W(u, v) = diag(W(u), W(v))` (the mixed partials vanish). -/
theorem logHess_eq (q u v : ℂ) : logHess q u v = !![Wu q u, 0; 0, Wu q v] := by
  have e1 : ∀ v, (fun u'' ↦ W2 q (u'', v)) = fun u'' ↦ Wu q u'' + Wu q v := fun _ ↦ rfl
  have e2 : ∀ u, (fun v'' ↦ W2 q (u, v'')) = fun v'' ↦ Wu q u + Wu q v'' := fun _ ↦ rfl
  have d1 : ∀ v u', deriv (fun u'' ↦ W2 q (u'', v)) u' = dWu q u' := fun v u' ↦ by
    rw [e1]; exact ((hasDerivAt_Wu q u').add_const _).deriv
  have d2 : ∀ u v', deriv (fun v'' ↦ W2 q (u, v'')) v' = dWu q v' := fun u v' ↦ by
    rw [e2]; exact ((hasDerivAt_Wu q v').const_add _).deriv
  simp only [logHess, d1, d2, deriv_const]
  rw [(hasDerivAt_dWu q u).deriv, (hasDerivAt_dWu q v).deriv]

/-- **`ℙ¹ × ℙ¹` critical data, with derivatives computed**: at `(eᵘ, eᵛ) = (s₁m, s₂m)` the
critical value is `2m(s₁ + s₂)`, the log-Hessian is `diag(2s₁m, 2s₂m)` and its determinant is
`4s₁s₂m²`.

v3: l. 1720–1723; eq:app-hess, l. 6445 -/
theorem P1xP1_crit_data {q m s₁ s₂ u v : ℂ} (hm : m ^ 2 = q) (h₁ : s₁ = 1 ∨ s₁ = -1)
    (h₂ : s₂ = 1 ∨ s₂ = -1) (hu : exp u = s₁ * m) (hv : exp v = s₂ * m) :
    fderiv ℂ (W2 q) (u, v) = 0 ∧ W2 q (u, v) = 2 * m * (s₁ + s₂) ∧
      logHess q u v = !![2 * s₁ * m, 0; 0, 2 * s₂ * m] ∧
      (logHess q u v).det = 4 * s₁ * s₂ * m ^ 2 := by
  have e₁ := (P1_crit_values hm h₁ hu).2
  have e₂ := (P1_crit_values hm h₂ hv).2
  refine ⟨P1xP1_crit hm h₁ h₂ hu hv, ?_, ?_, ?_⟩
  · simp only [W2, e₁, e₂]; ring
  · rw [logHess_eq, e₁, e₂]
  · rw [logHess_eq, e₁, e₂, Matrix.det_fin_two_of]; ring

/-- In the coordinate `x`: `W′(x) = 1 − q/x²` for `x ≠ 0`, so `W′(±m) = 0` when `m² = q ≠ 0`.

v3: l. 1408–1411 -/
theorem P1_deriv_x {q m s : ℂ} (hm : m ^ 2 = q) (hq : q ≠ 0) (hs : s = 1 ∨ s = -1) :
    HasDerivAt (fun x ↦ x + q / x) (1 - q / (s * m) ^ 2) (s * m) ∧
      deriv (fun x ↦ x + q / x) (s * m) = 0 := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hq hm.symm
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hx : s * m ≠ 0 := mul_ne_zero hs0 hm0
  have hd : HasDerivAt (fun x ↦ x + q / x) (1 - q / (s * m) ^ 2) (s * m) := by
    have h := ((hasDerivAt_inv hx).const_mul q)
    have := (hasDerivAt_id (s * m)).add h
    have e : (fun x : ℂ ↦ x + q / x) = fun x ↦ id x + q * x⁻¹ := by
      funext x; simp [div_eq_mul_inv]
    rw [e]; convert this using 1; simp [div_eq_mul_inv]; ring
  refine ⟨hd, ?_⟩
  rw [hd.deriv, (P1_critical hm hq s hs).1]

/-- Swap symmetry: `W(x,y) = W(y,x)` when `q₁ = q₂` (the first clause of Lemma `lem:swap`, "`τ`
preserves `W`", only; eq:locking is derived from eq:prodZ in
`ProdResonance.ProdPhaseData.locking`).

v3-note: Only the clause "`τ` preserves `W`" of `lem:swap`; eq:locking is
`ProdResonance.ProdPhaseData.locking` (from eq:prodZ); `Z_t(δ) ≡ 0` on `K₀` is not formalised.

v3: lem:swap, l. 1917 -/
theorem P1xP1_swap (q x y : ℂ) : (x + q / x) + (y + q / y) = (y + q / y) + (x + q / x) :=
  add_comm _ _

/-! ### Phase slopes -/

/-- **eq. `eq:sdef`.** For `m > 0` and `sin θ < 0`, the leading phase slopes
`−Im(u e^{−iθ})/π` of `𝒪 ↔ u₊ = 2m` and `𝒪(1) ↔ u₋ = −2m` differ by
`s = 4m|sin θ|/π > 0`.

v3: eq:sdef, l. 1432; eq:gap, l. 1448 -/
theorem phase_slope_gap (m θ : ℝ) (hm : 0 < m) (hθ : Real.sin θ < 0) :
    let slope : ℂ → ℝ := fun lam ↦ -(lam * exp (-(θ * I))).im / Real.pi
    slope (-2 * m) - slope (2 * m) = 4 * m * |Real.sin θ| / Real.pi ∧
      0 < 4 * m * |Real.sin θ| / Real.pi := by
  intro slope
  have him : ∀ r : ℝ, ((r : ℂ) * exp (-(θ * I))).im = -r * Real.sin θ := by
    intro r
    rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin]
    simp [Real.sin_neg, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  have habs : 0 < |Real.sin θ| := abs_pos.mpr hθ.ne
  refine ⟨?_, by have := Real.pi_pos; positivity⟩
  simp only [slope]
  rw [show (-2 * (m : ℂ)) = ((-2 * m : ℝ) : ℂ) by push_cast; ring,
    show (2 * (m : ℂ)) = ((2 * m : ℝ) : ℂ) by push_cast; ring, him, him,
    abs_of_neg hθ]
  ring

/-! ### The two clocks (App. `app:eps`) -/

/-- `Im((2imε − mε²/2)e^{−iθ}) = 2mε cos θ + (mε²/2) sin θ` and
`Re((2imε − mε²/2)e^{−iθ}) = 2mε sin θ − (mε²/2) cos θ`.

v3: l. 6654–6664 -/
theorem clock_parts (m ε θ : ℝ) :
    let z : ℂ := (2 * I * m * ε - m * ε ^ 2 / 2) * exp (-(θ * I))
    z.im = 2 * m * ε * Real.cos θ + m * ε ^ 2 / 2 * Real.sin θ ∧
      z.re = 2 * m * ε * Real.sin θ - m * ε ^ 2 / 2 * Real.cos θ := by
  intro z
  have he : exp (-(θ * I)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simp only [z, he]
  constructor <;> simp [sq, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

/-- The clock ratio: `(2mε|cos θ|/π) / (4m|sin θ|/π) = (ε/2)|cot θ|` for `m > 0`, `sin θ ≠ 0`
(leading order in `ε`, with `ε > 0` as in the paper; the `O(ε²)` term is not handled).

v3-note: Leading order in `ε` (`ε > 0`); the `O(ε²)` term is not handled.

v3: l. 2286–2288 -/
theorem clock_ratio (m ε θ : ℝ) (hm : 0 < m) (hθ : Real.sin θ ≠ 0) :
    (2 * m * ε * |Real.cos θ| / Real.pi) / (4 * m * |Real.sin θ| / Real.pi) =
      ε / 2 * |Real.cot θ| := by
  rw [Real.cot_eq_cos_div_sin, abs_div]
  have hs : |Real.sin θ| ≠ 0 := abs_ne_zero.mpr hθ
  have := Real.pi_pos
  field_simp
  ring

end K3Atoms.MirrorModels
