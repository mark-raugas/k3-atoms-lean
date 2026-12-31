module

public import Mathlib
public import K3Atoms.LoopPeriodsCircle

/-!
# Periods of lifted loops lie in the lattice of the two pair cycles

Supports, in arXiv:2608.12191 (v3), App. `app:det`, "The symplectic constant" (v3: l. 6844–6891):
periods over arbitrary lifted loops (beyond the paper, which works with two cycles `γ_A`, `γ_B`).
For `y² = Q`, `Q` with distinct roots, and two pair cycles `D_A`, `D_B` with non-zero Legendre
combination (e.g. a period basis, `LegendreMonodromy.IsPeriodBasis`), there is a cut direction `μ`
such that the period vector `(∮ dz/y, ∮ z dz/y)` of every lifted loop admissible for the cuts in
direction `μ` is an integral combination of the period vectors of `D_A` and `D_B`.

## Main results

* `exists_unit_im_nonpos`, `exists_goodDir`: a direction good for both circles, with rotated roots
  of distinct real parts (a countable set of directions is excluded);
* `mem_span_of_shared`: two jump differences over distinct pairs span all jump differences;
* `exists_dir_periodVector`: **the headline**, every lifted-loop period vector lies in
  `ℤ P(D_A) + ℤ P(D_B)`.

## Implementation notes

Route: in a good direction the circles of `D_A`, `D_B` are lifted loops with two crossings, so
their period vectors are `±(J_i − J_j)` for two distinct pairs of roots (`pairCycle_period_eq`);
every lifted loop has period `a(J₀ − J₁) + b(J₁ − J₂)` (`LiftedLoopIn.exists_int_period`), and two
of the three differences of the jump vectors span the third. The loop class is the honest one of
`LoopPeriods`/`LoopPeriodsRotation`; reducing arbitrary loops in `ℂ ∖ {roots}` to loops in general
position with respect to one cut system is plane topology and is not formalised.

## References

* arXiv:2608.12191 (v3), App. `app:det`, eq. `eq:app-symp`
-/

@[expose] public section

namespace K3Atoms.LoopPeriods

open Complex Set Metric Filter Topology Polynomial
open K3Atoms.LegendreComplex K3Atoms.LegendreMonodromy K3Atoms.Periods
open scoped Real

/-! ### A good direction -/

theorem im_rot_exp (r ε x : ℝ) :
    ((r : ℂ) * (-(ε : ℂ) * I) * exp (x * I)).im = -(r * ε * Real.cos x) := by
  simp [Complex.mul_im, Complex.mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

theorem mul_rot_eq (v : ℂ) (ε φ : ℝ) :
    -(ε : ℂ) * I * exp (φ * I) * v = (‖v‖ : ℂ) * (-(ε : ℂ) * I) * exp ((φ + arg v : ℝ) * I) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I v]
  rw [ofReal_add, add_mul, exp_add]; ring

/-- A unit `μ` turning two vectors into the closed lower half-plane.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_unit_im_nonpos (vA vB : ℂ) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ (μ * vA).im ≤ 0 ∧ (μ * vB).im ≤ 0 := by
  set φ : ℝ := -(arg vA + arg vB) / 2
  set d : ℝ := (arg vA - arg vB) / 2
  have key : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → 0 ≤ ε * Real.cos d →
      ∃ μ : ℂ, ‖μ‖ = 1 ∧ (μ * vA).im ≤ 0 ∧ (μ * vB).im ≤ 0 := by
    intro ε hε hc
    refine ⟨-(ε : ℂ) * I * exp (φ * I), ?_, ?_, ?_⟩
    · rcases hε with rfl | rfl <;> simp [norm_exp_ofReal_mul_I]
    · rw [mul_rot_eq, im_rot_exp]
      have : φ + arg vA = d := by simp only [φ, d]; ring
      rw [this]; nlinarith [norm_nonneg vA]
    · rw [mul_rot_eq, im_rot_exp]
      have : φ + arg vB = -d := by simp only [φ, d]; ring
      rw [this, Real.cos_neg]; nlinarith [norm_nonneg vB]
  by_cases hc : 0 ≤ Real.cos d
  · exact key 1 (Or.inl rfl) (by simpa using hc)
  · exact key (-1) (Or.inr rfl) (by push Not at hc; linarith)

/-- **Existence of a good cut direction**: a unit `μ` good for two pair cycles (the rays of
their third roots miss their circles) with rotated roots of distinct real parts.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_goodDir {Q : ℂ[X]} {e : Fin 3 → ℂ} (he : Function.Injective e)
    (DA DB : PairCycle Q) {tA tB : ℂ} (hA : ‖DA.r‖ * rad DA.ρ < ‖tA - DA.c‖)
    (hB : ‖DB.r‖ * rad DB.ρ < ‖tB - DB.c‖) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ (Function.Injective fun i ↦ (rotRoots μ e i).re) ∧
      GoodDir μ DA tA ∧ GoodDir μ DB tB := by
  obtain ⟨μ₀, hn₀, hA₀, hB₀⟩ := exists_unit_im_nonpos (tA - DA.c) (tB - DB.c)
  have hpos : ∀ {x y : ℝ}, 0 ≤ x → x < y → 0 < √(y ^ 2 - x ^ 2) := fun hx hxy ↦
    Real.sqrt_pos.mpr (by nlinarith)
  have hrA : 0 ≤ ‖DA.r‖ * rad DA.ρ := by
    have := (one_lt_rad DA.ρ_lt).le; positivity
  have hrB : 0 ≤ ‖DB.r‖ * rad DB.ρ := by
    have := (one_lt_rad DB.ρ_lt).le; positivity
  set f : ℝ → ℂ := fun t ↦ μ₀ * exp (t * I) with hf
  set S : Set ℝ := {t | (f t * (tA - DA.c)).im < √(‖tA - DA.c‖ ^ 2 - (‖DA.r‖ * rad DA.ρ) ^ 2) ∧
    (f t * (tB - DB.c)).im < √(‖tB - DB.c‖ ^ 2 - (‖DB.r‖ * rad DB.ρ) ^ 2)} with hS
  have hfc : Continuous f := by fun_prop
  have hSo : IsOpen S :=
    (isOpen_lt (continuous_im.comp (hfc.mul continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_im.comp (hfc.mul continuous_const)) continuous_const)
  have hS0 : (0 : ℝ) ∈ S := by
    simp only [hS, hf, mem_ofPred_eq, ofReal_zero, zero_mul, exp_zero, mul_one]
    exact ⟨lt_of_le_of_lt hA₀ (hpos hrA hA), lt_of_le_of_lt hB₀ (hpos hrB hB)⟩
  set B : Set ℝ := ⋃ i : Fin 3, ⋃ j : Fin 3,
    range fun k : ℤ ↦ (2 * k + 1) * π / 2 - arg (μ₀ * (e i - e j)) with hB'
  have hBc : B.Countable :=
    countable_iUnion fun _ ↦ countable_iUnion fun _ ↦ countable_range _
  obtain ⟨t, htS, htB⟩ := (hBc.dense_compl ℝ).inter_open_nonempty S hSo ⟨0, hS0⟩
  have hft : ‖f t‖ = 1 := by simp [hf, hn₀, norm_exp_ofReal_mul_I]
  refine ⟨f t, hft, fun i j hij ↦ ?_, htS.1, htS.2⟩
  by_contra hne
  have hμ₀ : μ₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn₀; exact zero_ne_one hn₀
  set w := μ₀ * (e i - e j) with hw
  have hw0 : (‖w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr
    (mul_ne_zero hμ₀ (sub_ne_zero.mpr fun h ↦ hne (he h)))
  have h0 : (f t * (e i - e j)).re = 0 := by
    simp only [rotRoots] at hij
    rw [mul_sub, sub_re, hij, sub_self]
  have hfw : f t * (e i - e j) = (‖w‖ : ℂ) * exp ((t + arg w : ℝ) * I) := by
    have h := norm_mul_exp_arg_mul_I w
    rw [ofReal_add, add_mul, exp_add, mul_comm (exp _), ← mul_assoc, h, hf, hw]; ring
  rw [hfw, mul_comm, re_mul_ofReal, exp_ofReal_mul_I_re] at h0
  have hcos : Real.cos (t + arg w) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h hw0
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
  exact htB (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ⟨k, by rw [← hw]; linarith⟩⟩⟩)

/-! ### Two jump differences span all of them -/

theorem forall_sub_mem {M : Type*} [AddCommGroup M] {S : Submodule ℤ M} {V : Fin 3 → M}
    {r s s' : Fin 3} (hrs : r ≠ s) (hrs' : r ≠ s') (hss' : s ≠ s') (h1 : V s - V r ∈ S)
    (h2 : V s' - V r ∈ S) (i j : Fin 3) : V i - V j ∈ S := by
  have h : ∀ i, V i - V r ∈ S := fun i ↦ by
    rcases univ_three hrs hrs' hss' i with rfl | rfl | rfl
    · simp
    · exact h1
    · exact h2
  rw [show V i - V j = (V i - V r) - (V j - V r) by abel]
  exact S.sub_mem (h i) (h j)

theorem fin3_share : ∀ {p q p' q' : Fin 3}, p ≠ q → p' ≠ q' →
    p = p' ∨ p = q' ∨ q = p' ∨ q = q' := by
  decide

theorem fin3_third : ∀ p q : Fin 3, ∃ k, k ≠ p ∧ k ≠ q := by decide

/-- **Two jump differences over distinct pairs of roots span all jump differences.**

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem mem_span_of_shared {M : Type*} [AddCommGroup M] {S : Submodule ℤ M} (V : Fin 3 → M)
    {p q p' q' : Fin 3} (hpq : p ≠ q) (hpq' : p' ≠ q') (hd : ¬(p' = p ∧ q' = q))
    (hd' : ¬(p' = q ∧ q' = p)) (h1 : V p - V q ∈ S) (h2 : V p' - V q' ∈ S) (i j : Fin 3) :
    V i - V j ∈ S := by
  have h1' : V q - V p ∈ S := by rw [← neg_sub]; exact S.neg_mem h1
  have h2' : V q' - V p' ∈ S := by rw [← neg_sub]; exact S.neg_mem h2
  have hc := fin3_share hpq hpq'
  rcases hc with rfl | rfl | rfl | rfl
  · exact forall_sub_mem hpq (Ne.symm hpq' |>.symm) (fun h ↦ hd ⟨rfl, h.symm⟩) h1' h2' i j
  · exact forall_sub_mem hpq (Ne.symm hpq') (fun h ↦ hd' ⟨h.symm, rfl⟩) h1' h2 i j
  · exact forall_sub_mem (Ne.symm hpq) hpq' (fun h ↦ hd' ⟨rfl, h.symm⟩) h1 h2' i j
  · exact forall_sub_mem (Ne.symm hpq) (Ne.symm hpq') (fun h ↦ hd ⟨h.symm, rfl⟩) h1 h2 i j

/-! ### The headline -/

section Headline

variable {Q : ℂ[X]} {e : Fin 3 → ℂ} (hQ : ∀ z, Q.eval z = cubic e z)

include hQ in
theorem exists_pair_indices (D : PairCycle Q) :
    ∃ p q k : Fin 3, p ≠ q ∧ p ≠ k ∧ q ≠ k ∧ e p = D.c - D.r ∧ e q = D.c + D.r := by
  obtain ⟨ha, hb⟩ := D.eval_endpoints
  rw [hQ, cubic, Finset.prod_eq_zero_iff] at ha hb
  obtain ⟨p, -, hp⟩ := ha
  obtain ⟨q, -, hq⟩ := hb
  have hpq : p ≠ q := fun h ↦ D.r_ne (by subst h; linear_combination (hq - hp) / 2)
  obtain ⟨k, hkp, hkq⟩ := fin3_third p q
  exact ⟨p, q, k, hpq, Ne.symm hkp, Ne.symm hkq, by linear_combination -hp,
    by linear_combination -hq⟩

include hQ in
/-- **Periods of lifted loops lie in the lattice of two pair cycles.** Let `Q = ∏ (z − eᵢ)` have
distinct roots and let `D_A`, `D_B` be pair cycles with non-zero Legendre combination (for
instance a period basis: the combination is `−8πi`). There is a unit `μ`, with rotated roots of
distinct real parts, such that for every lifted loop admissible for the cuts in direction `μ`
the period vector `(∮ dz/y, ∮ z dz/y)` equals `a P(D_A) + b P(D_B)` with `a, b ∈ ℤ`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_dir_periodVector (he : Function.Injective e) (DA DB : PairCycle Q)
    (hL : legendreForm DA.periods DB.periods ≠ 0) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ (Function.Injective fun i ↦ (rotRoots μ e i).re) ∧
      ∀ {n : ℕ} (L : LiftedLoopIn e μ n), ∃ a b : ℤ,
        (L.period (fun _ ↦ 1), L.period id) = a • DA.periods + b • DB.periods := by
  obtain ⟨pA, qA, kA, hA1, hA2, hA3, hpA, hqA⟩ := exists_pair_indices hQ DA
  obtain ⟨pB, qB, kB, hB1, hB2, hB3, hpB, hqB⟩ := exists_pair_indices hQ DB
  have hroot : ∀ k, Q.eval (e k) = 0 := fun k ↦ by
    rw [hQ, cubic]; exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
  have farA := CircleArcs.lt_norm_third DA (hroot kA)
    (by rw [← hpA]; exact fun h ↦ hA2 (he h).symm) (by rw [← hqA]; exact fun h ↦ hA3 (he h).symm)
  have farB := CircleArcs.lt_norm_third DB (hroot kB)
    (by rw [← hpB]; exact fun h ↦ hB2 (he h).symm) (by rw [← hqB]; exact fun h ↦ hB3 (he h).symm)
  obtain ⟨μ, hμ, hre, gA, gB⟩ := exists_goodDir he DA DB farA farB
  refine ⟨μ, hμ, hre, fun {n} L ↦ ?_⟩
  obtain ⟨σA, hσA, hJA⟩ := pairCycle_period_eq hQ DA hA1 hA2 hA3 hpA hqA hμ hre gA
  obtain ⟨σB, hσB, hJB⟩ := pairCycle_period_eq hQ DB hB1 hB2 hB3 hpB hqB hμ hre gB
  have ePA := periods_eq_of DA σA hJA
  have ePB := periods_eq_of DB σB hJB
  set S := Submodule.span ℤ ({DA.periods, DB.periods} : Set (ℂ × ℂ))
  have memA : DA.periods ∈ S := Submodule.subset_span (Or.inl rfl)
  have memB : DB.periods ∈ S := Submodule.subset_span (Or.inr rfl)
  have hdiff : ∀ {D : PairCycle Q} {σ : ℂ} {p q : Fin 3}, D.periods ∈ S → (σ = 1 ∨ σ = -1) →
      D.periods = σ • (jumpVec e μ p - jumpVec e μ q) → jumpVec e μ p - jumpVec e μ q ∈ S := by
    intro D σ p q hm hσ hP
    rcases hσ with rfl | rfl
    · rw [one_smul] at hP; rwa [← hP]
    · rw [neg_smul, one_smul] at hP
      rw [← neg_neg (jumpVec e μ p - jumpVec e μ q), ← hP]; exact S.neg_mem hm
  have h1 := hdiff memA hσA ePA
  have h2 := hdiff memB hσB ePB
  have hsame : ∀ s : ℂ × ℂ, (DB.periods = s ∨ DB.periods = -s) → s = DA.periods →
      legendreForm DA.periods DB.periods = 0 := by
    rintro s (h | h) rfl
    · rw [h, legendreForm_self]
    · rw [h, legendreForm_neg_right, legendreForm_self, neg_zero]
  have hd : ¬(pB = pA ∧ qB = qA) := by
    rintro ⟨rfl, rfl⟩
    have hc : DB.c = DA.c := by
      linear_combination -(hpA.symm.trans hpB + hqA.symm.trans hqB) / 2
    have hr : DB.r = DA.r := by
      linear_combination -(hqA.symm.trans hqB - hpA.symm.trans hpB) / 2
    exact hL (hsame _ (DA.periods_eq_or_neg DB hc (Or.inl hr)) rfl)
  have hd' : ¬(pB = qA ∧ qB = pA) := by
    rintro ⟨rfl, rfl⟩
    have hc : DB.c = DA.c := by
      linear_combination -(hqA.symm.trans hpB + hpA.symm.trans hqB) / 2
    have hr : DB.r = -DA.r := by
      linear_combination -(hpA.symm.trans hqB - hqA.symm.trans hpB) / 2
    exact hL (hsame _ (DA.periods_eq_or_neg DB hc (Or.inr hr)) rfl)
  have hall := mem_span_of_shared (jumpVec e μ) hA1 hB1 hd hd' h1 h2
  have hμ0 : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hμ; exact zero_ne_one hμ
  obtain ⟨a, b, hab⟩ := L.exists_int_period hμ0 hre
  have hvec : (L.period (fun _ ↦ 1), L.period id) =
      a • (jumpVec e μ 0 - jumpVec e μ 1) + b • (jumpVec e μ 1 - jumpVec e μ 2) := by
    rw [hab _ (differentiable_const 1), hab _ differentiable_id]
    ext <;> simp [jumpVec, zsmul_eq_mul]
  have hmem : (L.period (fun _ ↦ 1), L.period id) ∈ S := by
    rw [hvec]; exact S.add_mem (S.smul_mem a (hall 0 1)) (S.smul_mem b (hall 1 2))
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hmem
  exact ⟨c, d, hcd.symm⟩

include hQ in
/-- **Non-vacuity**: for every pair cycle `D` there is a cut direction in which the circle of `D`
is a lifted loop made of two pieces, each crossing one cut once, transversally.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_liftedLoopIn_crossing (he : Function.Injective e) (D : PairCycle Q) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ (Function.Injective fun i ↦ (rotRoots μ e i).re) ∧
      ∃ L : LiftedLoopIn e μ 2, (∀ k, ∃ i, ((L.piece k).rot μ).CrossesOnce i) ∧
        ∀ h : ℂ → ℂ, Continuous h →
          L.period h = pathIntegral D.circle (fun z ↦ h z / D.branch.y z) := by
  obtain ⟨p, q, k, h1, h2, h3, hp, hq⟩ := exists_pair_indices hQ D
  have hroot : Q.eval (e k) = 0 := by
    rw [hQ, cubic]; exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
  have far := CircleArcs.lt_norm_third D hroot
    (by rw [← hp]; exact fun h ↦ h2 (he h).symm) (by rw [← hq]; exact fun h ↦ h3 (he h).symm)
  obtain ⟨μ, hμ, hre, g, -⟩ := exists_goodDir he D D far far
  exact ⟨μ, hμ, hre, pairCycle_liftedLoopIn hQ D h1 h2 h3 hp hq hμ hre g⟩

end Headline

/-- The roots `0, 1, 1 + 2i` of `examplePairA`. -/
def exampleRoots : Fin 3 → ℂ := ![0, 1, 1 + 2 * I]

/-- **A concrete lifted loop with genuine crossings**: the circle `examplePairA` around `[0, 1]`
for the roots `0, 1, 1 + 2i`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem example_liftedLoopIn :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ ∃ L : LiftedLoopIn exampleRoots μ 2,
      (∀ k, ∃ i, ((L.piece k).rot μ).CrossesOnce i) ∧ ∀ h : ℂ → ℂ, Continuous h →
        L.period h = pathIntegral examplePairA.circle
          (fun z ↦ h z / examplePairA.branch.y z) := by
  have hQ : ∀ z, (X * (X - 1) * (X - C (1 + 2 * I)) : ℂ[X]).eval z = cubic exampleRoots z := by
    intro z; simp [cubic, exampleRoots, Fin.prod_univ_three]
  have he : Function.Injective exampleRoots := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [exampleRoots, Complex.ext_iff]
  obtain ⟨μ, hμ, -, L, hL⟩ := exists_liftedLoopIn_crossing hQ he examplePairA
  exact ⟨μ, hμ, L, hL⟩

end K3Atoms.LoopPeriods
