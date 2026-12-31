module

public import Mathlib
public import TauCeti.Analysis.Complex.Hadamard.FiniteOrder
public import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
public import TauCeti.Analysis.Normed.Group.SummableNormInvRpow
public import TauCeti.Analysis.Complex.CanonicalProduct.PrimaryProduct

/-!
# The ambiguity of the determinant: `F / G = exp (c₀ + c₁ a)`

Formalizes Lemma `lem:det-ambiguity` (v3: lem:det-ambiguity, l. 4949) of arXiv:2608.12191: entire
`F`, `G` on `ℂ²_{(a,b)}` with the same zero divisor, of order at most `5/4` in `a` at fixed `b`
and at most `5/6` in `b` at fixed `a`, satisfy `F / G = exp (c₀ + c₁ a)`.

This is the first K3Atoms module to import Tau Ceti; it uses Tau Ceti's one-variable Hadamard
theory and its order predicate `TauCeti.OrderLE` (`f = O(exp ‖s‖ ^ A')` for every `A' > A`).

## Main results

* `exists_hadamard`: Hadamard factorization at a prescribed genus `p > ρ - 1`, from Tau Ceti's
  `Differentiable.exists_eq_pow_mul_exp_mul_tprod_nonzero_weierstrassFactor_div_pow` and
  Hadamard's degree bound `TauCeti.OrderLE.exists_eq_polynomial_eval_of_eq_pow_mul_exp_mul_tprod`.
* `eq_exp_polynomial_of_mul`: the one-variable step (v3: l. 4840–4843). If `f = h g` with `h`
  zero-free and `f`, `g ≢ 0` of order `ρ < p + 1`, then `h = exp ∘ P` with `deg P ≤ p`.
* `det_ambiguity_quotient`: `H (a, b) = exp (c₀ + c₁ a)` when `G ≢ 0` (v3: l. 4839–4849).
* `det_ambiguity_of_lt`, `det_ambiguity`: `F = exp (c₀ + c₁ a) * G`.

## Implementation notes

### The model

* **Holomorphy on `ℂ²`** is complex differentiability, `Differentiable ℂ` on `ℂ × ℂ`.
* **Same zero divisor** is modelled as `F = H * G` with `H : ℂ × ℂ → ℂ` holomorphic and
  nowhere zero. For `G ≢ 0` this is equivalent to equality of the zero divisors: `F / G` is then
  meromorphic with trivial divisor, hence holomorphic and zero-free, because the local rings
  `𝒪_{ℂ², p}` are factorial (e.g. Grauert–Fritzsche, *From Holomorphic Functions to Complex
  Manifolds*, Ch. III). This equivalence is cited, not proved.
* **Order in each variable** is `TauCeti.OrderLE` of every slice `a ↦ F (a, b)`, `b ↦ F (a, b)`
  (and likewise for `G`).

### Route and strengthening

The printed proof (v3: l. 4839–4849) takes the same route, with no global logarithm: on a
slice where `G ≢ 0`, `F` and `G` have the same zeros with multiplicity, so their genus-`p`
Hadamard factorizations share the canonical product and `H = exp (P − Q)` on that slice. The
slices `b = b₀` (degree `≤ 1`, as `5/4 < 2`) and `a ∈ U`, `U = {a | G (a, b₀) ≠ 0}` open
(degree `0`, as `5/6 < 1`), give `H = exp (c₀ + c₁ a)` on `U × ℂ`, and the identity theorem in
`a` extends this to `ℂ²`. The statement holds as printed, with one strengthening: any orders
`ρ₁ < 2` in `a` and `ρ₂ < 1` in `b` suffice (`det_ambiguity_of_lt`).

Also, `F` need not be assumed holomorphic or `≢ 0` (it is `H * G`), and in the form
`F = exp (c₀ + c₁ a) * G` no hypothesis `G ≢ 0` is needed.

## References

* arXiv:2608.12191 (v3), Lemma `lem:det-ambiguity`
* Grauert–Fritzsche, *From Holomorphic Functions to Complex Manifolds*, Ch. III
-/

@[expose] public section

namespace K3Atoms.DetAmbiguity

open Complex Filter Topology TauCeti

/-- Hadamard factorization at a prescribed genus `p > ρ - 1`: an entire `f ≢ 0` of order at most
`ρ < p + 1` is `z ^ m₀ * exp (P z) * ∏' α, E_p(z / α) ^ m_α` with `deg P ≤ p`.

v3: beyond (cf. l. 4840–4843) -/
theorem exists_hadamard {f : ℂ → ℂ} {ρ : ℝ} (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0)
    (h : OrderLE f ρ) {p : ℕ} (hρp : ρ < p + 1) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ p ∧ ∀ z, f z = z ^ analyticOrderNatAt f 0 *
      cexp (P.eval z) *
        ∏' α : {a : ℂ // a ≠ 0}, weierstrassFactor p (z / α) ^ analyticOrderNatAt f α := by
  obtain ⟨s, hρs, hs0, hsp⟩ : ∃ s : ℝ, ρ < s ∧ 0 ≤ s ∧ s ≤ p + 1 := by
    have h0 : (0 : ℝ) ≤ max ρ 0 := le_max_right _ _
    have h1 : max ρ 0 < p + 1 := max_lt hρp (by positivity)
    exact ⟨(max ρ 0 + (p + 1)) / 2, by linarith [le_max_left ρ 0], by linarith, by linarith⟩
  have hsum := h.summable_analyticOrderNatAt_mul_norm_inv_rpow hf hρs
  have hm (R : ℝ) (_ : 0 < R) := hsum.natCast_mul_div_pow_succ hs0 (p := p) hsp R
  obtain ⟨g, hg, hfg⟩ :=
    hf.exists_eq_pow_mul_exp_mul_tprod_nonzero_weierstrassFactor_div_pow (p := fun _ ↦ p) hne hm
  obtain ⟨P, hP, rfl⟩ := h.exists_eq_polynomial_eval_of_eq_pow_mul_exp_mul_tprod hf hρp hg hfg
  exact ⟨P, hP, hfg⟩

/-- Equal analytic orders: if `f = h * g` with `h` analytic and zero-free, `f` and `g` have the
same analytic order at every point.

v3: beyond (cf. l. 4839–4841) -/
theorem analyticOrderNatAt_eq {f g h : ℂ → ℂ} (hh : Differentiable ℂ h) (hh0 : ∀ z, h z ≠ 0)
    (hg : Differentiable ℂ g) (hfg : ∀ z, f z = h z * g z) (z : ℂ) :
    analyticOrderNatAt f z = analyticOrderNatAt g z := by
  have hf : f = h * g := funext hfg
  have hha : AnalyticAt ℂ h z := hh.analyticAt z
  rw [hf, analyticOrderNatAt, analyticOrderAt_mul hha (hg.analyticAt z),
    hha.analyticOrderAt_eq_zero.mpr (hh0 z), zero_add, analyticOrderNatAt]

/-- **One-variable step** (v3: l. 4840–4843). Let `f = h * g` with `f`, `g` entire of order at
most `ρ < p + 1`, `g ≢ 0`, and `h` entire and zero-free. Then `h = exp ∘ P` for a polynomial `P`
of degree at most `p`. Both `f` and `g` have Hadamard factorizations of genus `p` with the same
canonical product (their zeros agree with multiplicity), so `f = exp (P - Q) * g`, and
`h = exp (P - Q)` by the identity theorem on the open set `g ≠ 0`.

v3: l. 4840–4843 -/
theorem eq_exp_polynomial_of_mul {f g h : ℂ → ℂ} {ρ : ℝ} {p : ℕ} (hρp : ρ < p + 1)
    (hh : Differentiable ℂ h) (hh0 : ∀ z, h z ≠ 0) (hg : Differentiable ℂ g)
    (hfg : ∀ z, f z = h z * g z) (hg0 : ∃ z, g z ≠ 0) (hfo : OrderLE f ρ) (hgo : OrderLE g ρ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ p ∧ ∀ z, h z = cexp (P.eval z) := by
  have hf : Differentiable ℂ f := by
    have : f = fun z ↦ h z * g z := funext hfg
    rw [this]; exact hh.mul hg
  obtain ⟨z₀, hz₀⟩ := hg0
  have hf0 : ∃ z, f z ≠ 0 := ⟨z₀, by rw [hfg]; exact mul_ne_zero (hh0 z₀) hz₀⟩
  obtain ⟨P, hP, hPf⟩ := exists_hadamard hf hf0 hfo hρp
  obtain ⟨Q, hQ, hQg⟩ := exists_hadamard hg ⟨z₀, hz₀⟩ hgo hρp
  have hord := analyticOrderNatAt_eq hh hh0 hg hfg
  -- `f = exp (P - Q) * g` everywhere.
  have hfq : ∀ z, f z = cexp ((P - Q).eval z) * g z := by
    intro z
    rw [hPf z, hQg z, Polynomial.eval_sub, Complex.exp_sub]
    simp only [hord]
    field_simp
  refine ⟨P - Q, (Polynomial.natDegree_sub_le _ _).trans (max_le hP hQ), ?_⟩
  -- Identity theorem from the neighbourhood of `z₀` where `g ≠ 0`.
  have hev : h =ᶠ[𝓝 z₀] fun z ↦ cexp ((P - Q).eval z) := by
    filter_upwards [hg.continuous.continuousAt.eventually_ne hz₀] with z hz
    exact mul_right_cancel₀ hz ((hfg z).symm.trans (hfq z))
  have hexp : Differentiable ℂ fun z ↦ cexp ((P - Q).eval z) :=
    (Polynomial.differentiable _).cexp
  have hha : AnalyticOnNhd ℂ h Set.univ := fun x _ ↦ hh.analyticAt x
  intro z
  exact (hha.eqOn_of_preconnected_of_eventuallyEq (fun x _ ↦ hexp.analyticAt x)
    isPreconnected_univ (Set.mem_univ z₀) hev) (Set.mem_univ z)

/-- `lem:det-ambiguity` in quotient form, for any orders `ρ₁ < 2` in `a` and `ρ₂ < 1` in `b`:
if `F = H * G` with `H` holomorphic and zero-free on `ℂ²` and `G ≢ 0`, then
`H (a, b) = exp (c₀ + c₁ a)`.

v3: l. 4839–4849 -/
theorem det_ambiguity_quotient {F G H : ℂ × ℂ → ℂ} {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ < 2) (hρ₂ : ρ₂ < 1)
    (hH : Differentiable ℂ H) (hH0 : ∀ x, H x ≠ 0) (hG : Differentiable ℂ G)
    (hFG : ∀ x, F x = H x * G x) (hG0 : ∃ x, G x ≠ 0)
    (hFa : ∀ b, OrderLE (fun a ↦ F (a, b)) ρ₁) (hGa : ∀ b, OrderLE (fun a ↦ G (a, b)) ρ₁)
    (hFb : ∀ a, OrderLE (fun b ↦ F (a, b)) ρ₂) (hGb : ∀ a, OrderLE (fun b ↦ G (a, b)) ρ₂) :
    ∃ c₀ c₁ : ℂ, ∀ a b, H (a, b) = cexp (c₀ + c₁ * a) := by
  obtain ⟨⟨a₀, b₀⟩, hx⟩ := hG0
  have hHa (b : ℂ) : Differentiable ℂ fun a ↦ H (a, b) := by fun_prop
  have hGa' (b : ℂ) : Differentiable ℂ fun a ↦ G (a, b) := by fun_prop
  have hHb (a : ℂ) : Differentiable ℂ fun b ↦ H (a, b) := by fun_prop
  have hGb' (a : ℂ) : Differentiable ℂ fun b ↦ G (a, b) := by fun_prop
  -- The slice `b = b₀` (v3: l. 4840–4843): `H (·, b₀) = exp (c₀ + c₁ a)`.
  obtain ⟨P, hP, hPH⟩ := eq_exp_polynomial_of_mul (p := 1) (by push_cast; linarith) (hHa b₀)
    (fun a ↦ hH0 _) (hGa' b₀) (fun a ↦ hFG _) ⟨a₀, hx⟩ (hFa b₀) (hGa b₀)
  refine ⟨P.coeff 0, P.coeff 1, fun a b ↦ ?_⟩
  have hPa (a : ℂ) : H (a, b₀) = cexp (P.coeff 0 + P.coeff 1 * a) := by
    rw [hPH a, Polynomial.eq_X_add_C_of_natDegree_le_one hP]
    simp [add_comm]
  -- The slices `a ∈ U` (v3: l. 4844–4848): order `ρ₂ < 1` makes `H (a, ·)` constant.
  set U : Set ℂ := {a | G (a, b₀) ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (hGa' b₀).continuous continuous_const
  have hconst : ∀ a ∈ U, ∀ b, H (a, b) = H (a, b₀) := by
    intro a ha b
    obtain ⟨Q, hQ, hQH⟩ := eq_exp_polynomial_of_mul (p := 0) (by push_cast; linarith) (hHb a)
      (fun b ↦ hH0 _) (hGb' a) (fun b ↦ hFG _) ⟨b₀, ha⟩ (hFb a) (hGb a)
    rw [hQH b, hQH b₀, Polynomial.eq_C_of_natDegree_le_zero hQ]
    simp
  -- Every slice: identity theorem in `a` from the open set `U ∋ a₀`.
  have hev : (fun a ↦ H (a, b)) =ᶠ[𝓝 a₀] fun a ↦ cexp (P.coeff 0 + P.coeff 1 * a) := by
    filter_upwards [hU.mem_nhds (show a₀ ∈ U from hx)] with a ha
    rw [hconst a ha b, hPa a]
  have hexp : Differentiable ℂ fun a : ℂ ↦ cexp (P.coeff 0 + P.coeff 1 * a) := by fun_prop
  have hha : AnalyticOnNhd ℂ (fun a ↦ H (a, b)) Set.univ := fun x _ ↦ (hHa b).analyticAt x
  exact (hha.eqOn_of_preconnected_of_eventuallyEq (fun x _ ↦ hexp.analyticAt x)
    isPreconnected_univ (Set.mem_univ a₀) hev) (Set.mem_univ a)

/-- `lem:det-ambiguity` for any orders `ρ₁ < 2` in `a` and `ρ₂ < 1` in `b`:
`F = exp (c₀ + c₁ a) * G`.
No hypothesis `G ≢ 0` is needed in this form (if `G ≡ 0` then `F ≡ 0`).

v3: beyond (cf. lem:det-ambiguity, l. 4949) -/
theorem det_ambiguity_of_lt {F G H : ℂ × ℂ → ℂ} {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ < 2) (hρ₂ : ρ₂ < 1)
    (hH : Differentiable ℂ H) (hH0 : ∀ x, H x ≠ 0) (hG : Differentiable ℂ G)
    (hFG : ∀ x, F x = H x * G x)
    (hFa : ∀ b, OrderLE (fun a ↦ F (a, b)) ρ₁) (hGa : ∀ b, OrderLE (fun a ↦ G (a, b)) ρ₁)
    (hFb : ∀ a, OrderLE (fun b ↦ F (a, b)) ρ₂) (hGb : ∀ a, OrderLE (fun b ↦ G (a, b)) ρ₂) :
    ∃ c₀ c₁ : ℂ, ∀ a b, F (a, b) = cexp (c₀ + c₁ * a) * G (a, b) := by
  by_cases hG0 : ∃ x, G x ≠ 0
  · obtain ⟨c₀, c₁, hc⟩ :=
      det_ambiguity_quotient hρ₁ hρ₂ hH hH0 hG hFG hG0 hFa hGa hFb hGb
    exact ⟨c₀, c₁, fun a b ↦ by rw [hFG, hc]⟩
  · push Not at hG0
    exact ⟨0, 0, fun a b ↦ by rw [hFG, hG0]; simp⟩

/-- **Lemma `lem:det-ambiguity`.** Entire `F`, `G` on `ℂ²_{(a,b)}` with the same zero divisor
(modelled as `F = H * G` with `H` holomorphic and zero-free), each of order at most `5/4` in `a`
at every fixed `b` and at most `5/6` in `b` at every fixed `a`, satisfy
`F = exp (c₀ + c₁ a) * G`.

v3-note: Same zero divisor is modelled as `F = H * G` with `H` holomorphic and zero-free on `ℂ²`
(equivalent for `G ≢ 0`; cited, not proved). The orders are those of the slices; "locally
uniformly in the other variable" is not used, and any orders `< 2` in `a`, `< 1` in `b` suffice
(`det_ambiguity_of_lt`).

v3: lem:det-ambiguity, l. 4949 -/
theorem det_ambiguity {F G H : ℂ × ℂ → ℂ}
    (hH : Differentiable ℂ H) (hH0 : ∀ x, H x ≠ 0) (hG : Differentiable ℂ G)
    (hFG : ∀ x, F x = H x * G x)
    (hFa : ∀ b, OrderLE (fun a ↦ F (a, b)) (5 / 4)) (hGa : ∀ b, OrderLE (fun a ↦ G (a, b)) (5 / 4))
    (hFb : ∀ a, OrderLE (fun b ↦ F (a, b)) (5 / 6))
    (hGb : ∀ a, OrderLE (fun b ↦ G (a, b)) (5 / 6)) :
    ∃ c₀ c₁ : ℂ, ∀ a b, F (a, b) = cexp (c₀ + c₁ * a) * G (a, b) :=
  det_ambiguity_of_lt (by norm_num) (by norm_num) hH hH0 hG hFG hFa hGa hFb hGb

/-- Consistency: the hypotheses of `det_ambiguity` are satisfiable (`F = G = H = 1`). -/
example : ∃ c₀ c₁ : ℂ, ∀ a _b : ℂ, (1 : ℂ) = cexp (c₀ + c₁ * a) * 1 :=
  det_ambiguity (F := fun _ ↦ 1) (G := fun _ ↦ 1) (H := fun _ ↦ 1) (differentiable_const _)
    (fun _ ↦ one_ne_zero) (differentiable_const _) (fun _ ↦ (one_mul _).symm)
    (fun _ ↦ orderLE_const _ _) (fun _ ↦ orderLE_const _ _) (fun _ ↦ orderLE_const _ _)
    (fun _ ↦ orderLE_const _ _)

end K3Atoms.DetAmbiguity
