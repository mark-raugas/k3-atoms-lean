module

public import Mathlib
public import K3Atoms.LegendreComplex
public import K3Atoms.Mathlib.CircleReflect
public import K3Atoms.Mathlib.PathTransport

/-!
# Legendre's relation: relabelling, the triangle relation and transport along paths

Supports, in arXiv:2608.12191 (v3), App. `app:det`, "The symplectic constant" (v3: l. 6844–6891),
completing `LegendreComplex` (which proves `B_A A_B − A_A B_B = −8πi` for the two circles of one
admissible labelling of the roots).

For a cubic `Q` with three distinct roots, a `PairCycle` is a circle around a pair of roots that
does not enclose the third root, with an explicit branch of `√Q` (`LegendreComplex.PairCycle`).
Its **period vector** is `(A, B) = (∮ dz/y, ∮ z dz/y)` (`PairCycle.periods`), and the Legendre
combination of two period vectors is the 2 × 2 determinant
`legendreForm u v = B_u A_v − A_u B_v`.

## Main definitions

* `PairCycle.periods`: the period vector of a pair cycle.
* `legendreForm`: the Legendre combination of two period vectors.
* `basisAct`: the action of `SL₂(ℤ)` on pairs of period vectors.
* `IsPeriodBasis`: period bases of a cubic.

## Main results

* `PairCycle.periods_eq_or_neg`: two pair cycles around the same pair of roots (either
  orientation label) have the same period vector up to sign (the branch sign).
* `legendreForm_trichotomy`: for **any** two pair cycles of `Q`, the Legendre combination is
  `0`, `−8πi` or `8πi` (the intersection numbers `0, ±1` of two vanishing cycles, at the level of
  periods). Two circles around adjacent pairs `{e_i, e_j}`, `{e_j, e_k}` force both angles at
  `e_i`, `e_k` of the root triangle to be acute, so they are the two circles of an admissible
  labelling and `LegendreComplex.legendre_periods_complex` applies.
* `exists_SL2_of_legendreForm`: if `(D_A, D_B)` and `(D_A′, D_B′)` are two pairs of pair cycles
  of `Q` with Legendre combination `−8πi`, then
  `(periods D_A′, periods D_B′) = M · (periods D_A, periods D_B)` for an `M ∈ SL₂(ℤ)` (Cramer's
  rule; the entries are Legendre combinations divided by `−8πi`, hence in `{0, ±1}`).
  `relabel_SL2`: this applies to **any two admissible labellings** of the roots, with any
  normalisations `σ`, `τ` of the branches; in particular, when the root triangle is acute, the
  circle around `[e₃, e₁]` has periods `±(A, B)(γ_A) ± (A, B)(γ_B)` (the triangle relation of the
  three vanishing cycles), obtained without any contour deformation.
* `legendreForm_basisAct`: the combination is invariant under `SL₂(ℤ)` (it is a determinant);
  flipping one branch (`det = −1`) flips its sign (`legendreForm_neg_left`).
* `transport`: for a continuous path `t ↦ (e₀(t), e₁(t), e₂(t))`, `t ∈ [0, 1]`, of distinct roots
  (and cubics `Q_t` with these roots), there is a **continuous** choice `t ↦ x(t)` of a period
  basis, starting at any given basis, such that each `x(t)` is an `SL₂(ℤ)`-image of the period
  vectors of two pair cycles of `Q_t` with combination `−8πi` (`IsPeriodBasis`); hence the
  Legendre combination of `x(t)` is `−8πi` for every `t`. The proof covers `[0, 1]` by the open
  sets where one labelling is admissible, chooses continuous square roots `σ(t)` of
  `e₂(t) − e₁(t)` by path lifting for the covering `z ↦ z²` of `ℂ*` (Mathlib's
  `IsCoveringMap.exists_path_lifts`), and glues the local period bases by the `SL₂(ℤ)` matrices of
  `exists_SL2_of_legendreForm` (`PathTransport.exists_continuous_section`).
* `transport_cubic`: the same for the paper's family `x³ + a(t)x + b(t)` along a path with
  `Δ ≠ 0`, given a continuous labelling of its roots; `example_loop`: a loop around `a = 0`
  (`b = 0`) along which the two outer roots are exchanged.

## Implementation notes

Not formalised: that pair cycles span `H₁(E)` (cited as classical).
Lifting a path in `{(a, b) : Δ ≠ 0}` to a continuous path of roots (the root map is a covering of
`{Δ ≠ 0}`) is not formalised: `transport_cubic` takes the root path as input. Uniqueness of the
transported basis (the period lattice is discrete), and the explicit monodromy matrices, are not
stated.

## References

* arXiv:2608.12191 (v3), App. `app:det`, "The symplectic constant"; eq. `eq:app-symp`
-/

@[expose] public section

namespace K3Atoms.LegendreMonodromy

open Complex Set Metric Filter Topology Polynomial Matrix
open K3Atoms.RealPeriods (psqrt psqrt_sq psqrt_ne_zero)
open K3Atoms.Periods K3Atoms.PeriodLink K3Atoms.LegendreComplex
open scoped Real MatrixGroups

/-! ### Symmetry of the normal-form integrals under `ρ ↦ −ρ` -/

theorem S_neg (w : ℂ) : S (-w) = S w := by simp only [S, neg_sq]

theorem T_neg (ρ w : ℂ) : T (-ρ) w = T ρ (-w) := by
  simp only [T]; congr 1; ring

theorem φ_neg (ρ w : ℂ) : φ (-ρ) w = -φ ρ (-w) := by
  simp only [φ, S_neg, T_neg]
  ring

theorem ψ_neg (ρ w : ℂ) : ψ (-ρ) w = ψ ρ (-w) := by
  simp only [ψ, S_neg, T_neg]

theorem rad_neg (ρ : ℂ) : rad (-ρ) = rad ρ := by simp only [rad, norm_neg]

/-- `F(−ρ) = F(ρ)` (the circle `|w| = s` is invariant under `w ↦ −w`).

v3: beyond (cf. l. 6844–6848) -/
theorem F_neg (ρ : ℂ) : F (-ρ) = F ρ := by
  simp only [F, Fs, rad_neg, φ_neg]
  rw [CircleReflect.integral_neg, CircleReflect.integral_comp_neg (φ ρ), neg_neg]

/-- `G(−ρ) = −G(ρ)`.

v3: beyond (cf. l. 6844–6848) -/
theorem G_neg (ρ : ℂ) : G (-ρ) = -G ρ := by
  simp only [G, Gs, rad_neg, ψ_neg]
  rw [CircleReflect.integral_comp_neg (ψ ρ)]

/-! ### Period vectors and the Legendre form -/

/-- The Legendre combination `B_u A_v − A_u B_v` of two period vectors `u = (A_u, B_u)`,
`v = (A_v, B_v)`: a 2 × 2 determinant.

v3: beyond (cf. eq:app-symp, l. 6849) -/
def legendreForm (u v : ℂ × ℂ) : ℂ := u.2 * v.1 - u.1 * v.2

/-- The Legendre combination is odd in its first argument. -/
theorem legendreForm_neg_left (u v : ℂ × ℂ) : legendreForm (-u) v = -legendreForm u v := by
  simp only [legendreForm, Prod.fst_neg, Prod.snd_neg]; ring

theorem legendreForm_neg_right (u v : ℂ × ℂ) : legendreForm u (-v) = -legendreForm u v := by
  simp only [legendreForm, Prod.fst_neg, Prod.snd_neg]; ring

theorem legendreForm_self (u : ℂ × ℂ) : legendreForm u u = 0 := by
  simp only [legendreForm]; ring

theorem legendreForm_swap (u v : ℂ × ℂ) : legendreForm v u = -legendreForm u v := by
  simp only [legendreForm]; ring

end K3Atoms.LegendreMonodromy

namespace K3Atoms.LegendreComplex.PairCycle

open Complex Set Metric Filter Topology Polynomial Matrix
open K3Atoms.RealPeriods (psqrt psqrt_sq psqrt_ne_zero)
open K3Atoms.Periods K3Atoms.PeriodLink K3Atoms.LegendreComplex
open scoped Real MatrixGroups
open K3Atoms.LegendreMonodromy

variable {Q : ℂ[X]}

/-- The period vector `(A, B) = (∮ dz/y, ∮ z dz/y)` of a pair cycle.

v3: beyond (cf. l. 6844–6848) -/
noncomputable def periods (D : PairCycle Q) : ℂ × ℂ :=
  (perA D.branch D.circle, perB D.branch D.circle)

theorem periods_eq (D : PairCycle Q) :
    D.periods = (F D.ρ / D.κ, (D.c * F D.ρ + D.r * G D.ρ) / D.κ) := by
  simp only [periods, PairCycle.perA_eq, PairCycle.perB_eq]

/-- **Two pair cycles around the same pair of roots** (same centre, `r′ = ±r`) have the same
period vector up to sign: the circles coincide as oriented curves and the branches differ by a
sign.

v3: beyond (cf. l. 6844–6848) -/
theorem periods_eq_or_neg (D D' : PairCycle Q) (hc : D'.c = D.c)
    (hr : D'.r = D.r ∨ D'.r = -D.r) : D'.periods = D.periods ∨ D'.periods = -D.periods := by
  have hr0 := D.r_ne
  have hκ0 := D.κ_ne
  have e0 := (D.factor D.c).symm.trans (D'.factor D.c)
  have e2 := (D.factor (D.c + 2 * D.r)).symm.trans (D'.factor (D.c + 2 * D.r))
  rw [hc] at e0 e2
  have hrr : D'.r ^ 2 = D.r ^ 2 := by rcases hr with h | h <;> rw [h]; ring
  have hκ : D'.κ ^ 2 = D.κ ^ 2 := by
    have : D.κ ^ 2 * D.r ^ 2 = D'.κ ^ 2 * D.r ^ 2 := by
      simp only [sub_self, zero_div, mul_zero, sub_zero, mul_one] at e0
      rw [hrr] at e0
      linear_combination -e0
    exact (mul_right_cancel₀ (pow_ne_zero 2 hr0) this).symm
  have hne : D.κ ^ 2 * ((D.c + 2 * D.r - D.c) ^ 2 - D.r ^ 2) ≠ 0 := by
    rw [show (D.c + 2 * D.r - D.c) ^ 2 - D.r ^ 2 = 3 * D.r ^ 2 by ring]
    exact mul_ne_zero (pow_ne_zero 2 hκ0) (mul_ne_zero three_ne_zero (pow_ne_zero 2 hr0))
  have h2 : (D.c + 2 * D.r - D.c) / D.r = 2 := by field_simp; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hκ with hk | hk
  all_goals rcases hr with hr | hr
  all_goals rw [hrr, hκ] at e2
  all_goals rw [hr] at e2
  all_goals
    first
    | (have hρ : D'.ρ = D.ρ := by
        rw [h2] at e2
        have := mul_left_cancel₀ hne e2
        linear_combination this / 2)
    | (have hρ : D'.ρ = -D.ρ := by
        rw [h2, show (D.c + 2 * D.r - D.c) / -D.r = -2 by
          rw [div_neg, h2]] at e2
        have := mul_left_cancel₀ hne e2
        linear_combination -this / 2)
  · left; rw [periods_eq, periods_eq, hc, hr, hρ, hk]
  · left; rw [periods_eq, periods_eq, hc, hr, hρ, hk, F_neg, G_neg]; congr 1; ring
  · right; rw [periods_eq, periods_eq, hc, hr, hρ, hk]
    ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> field_simp
  · right; rw [periods_eq, periods_eq, hc, hr, hρ, hk, F_neg, G_neg]
    ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> field_simp

/-- The third root of `Q` lies outside the closed disc of the pair: `|(t − c)/r| > 1`.

v3: beyond (cf. l. 6844–6848) -/
theorem one_lt_norm_of_root (D : PairCycle Q) {t : ℂ} (ht : Q.eval t = 0)
    (h1 : t ≠ D.c - D.r) (h2 : t ≠ D.c + D.r) : 1 < ‖(t - D.c) / D.r‖ := by
  have e := D.factor t
  rw [ht] at e
  have hq : (t - D.c) ^ 2 - D.r ^ 2 ≠ 0 := by
    rw [show (t - D.c) ^ 2 - D.r ^ 2 = (t - (D.c - D.r)) * (t - (D.c + D.r)) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)
  have hl : 1 - D.ρ * ((t - D.c) / D.r) = 0 := by
    rcases mul_eq_zero.mp e.symm with h | h
    · exact absurd h (mul_ne_zero (pow_ne_zero 2 D.κ_ne) hq)
    · exact h
  have hn : ‖D.ρ‖ * ‖(t - D.c) / D.r‖ = 1 := by
    rw [← norm_mul, show D.ρ * ((t - D.c) / D.r) = 1 by linear_combination -hl, norm_one]
  by_contra hc
  push Not at hc
  nlinarith [D.ρ_lt, norm_nonneg D.ρ]

/-- The endpoints `c ± r` of a pair cycle are roots of `Q`.

v3: beyond (cf. l. 6844–6848) -/
theorem eval_endpoints (D : PairCycle Q) :
    Q.eval (D.c - D.r) = 0 ∧ Q.eval (D.c + D.r) = 0 := by
  constructor <;> rw [D.factor] <;> ring

end K3Atoms.LegendreComplex.PairCycle

namespace K3Atoms.LegendreMonodromy

open Complex Set Metric Filter Topology Polynomial Matrix
open K3Atoms.RealPeriods (psqrt psqrt_sq psqrt_ne_zero)
open K3Atoms.Periods K3Atoms.PeriodLink K3Atoms.LegendreComplex K3Atoms.QuantumPeriods
open scoped Real MatrixGroups

/-! ### Any two pair cycles: the Legendre combination is `0` or `±8πi` -/

section Trichotomy

variable {Q : ℂ[X]}

theorem root_cases {e₁ e₂ e₃ x : ℂ} (h : (x - e₁) * (x - e₂) * (x - e₃) = 0) :
    x = e₁ ∨ x = e₂ ∨ x = e₃ := by
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))

/-- Two pair cycles around **adjacent** pairs `{i, j}`, `{j, k}` of the three roots: the angles of
the root triangle at `i` and `k` are acute, so the labelling `(i, j, k)` is admissible, and the
Legendre combination is `∓8πi` according to the branch signs.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem legendreForm_adjacent {i j k : ℂ}
    (hQ : ∀ z : ℂ, Q.eval z = (z - i) * (z - j) * (z - k)) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (D₁ D₂ : PairCycle Q) (hc₁ : D₁.c = (i + j) / 2)
    (hr₁ : D₁.r = (j - i) / 2 ∨ D₁.r = -((j - i) / 2)) (hc₂ : D₂.c = (j + k) / 2)
    (hr₂ : D₂.r = (k - j) / 2 ∨ D₂.r = -((k - j) / 2)) :
    legendreForm D₁.periods D₂.periods = -8 * π * I ∨
      legendreForm D₁.periods D₂.periods = 8 * π * I := by
  have hji : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
  have hkj : k - j ≠ 0 := sub_ne_zero.mpr hjk.symm
  set l := lamOf i j k with hl_def
  have hk : k = i + l * (j - i) := by rw [hl_def, lamOf]; field_simp; ring
  have hl1 : l - 1 ≠ 0 := fun h0 ↦ hjk (by rw [hk, show l = 1 by linear_combination h0]; ring)
  -- the third root `k` lies outside the disc on `[i, j]`
  have n1 : 1 < ‖(k - D₁.c) / D₁.r‖ := by
    apply D₁.one_lt_norm_of_root (by rw [hQ]; ring)
    all_goals rcases hr₁ with h | h <;> rw [hc₁, h] <;> intro h0
    all_goals first
      | exact hik (by linear_combination -h0)
      | exact hjk (by linear_combination -h0)
  -- the root `i` lies outside the disc on `[j, k]`
  have n2 : 1 < ‖(i - D₂.c) / D₂.r‖ := by
    apply D₂.one_lt_norm_of_root (by rw [hQ]; ring)
    all_goals rcases hr₂ with h | h <;> rw [hc₂, h] <;> intro h0
    all_goals first
      | exact hij (by linear_combination h0)
      | exact hik (by linear_combination h0)
  have e1 : ‖(k - D₁.c) / D₁.r‖ = 2 * ‖l - 1 / 2‖ := by
    have : (k - (i + j) / 2) / ((j - i) / 2) = 2 * (l - 1 / 2) := by
      rw [hk]; field_simp; ring
    rcases hr₁ with h | h <;> rw [hc₁, h]
    · rw [this, norm_mul]; norm_num
    · rw [div_neg, norm_neg, this, norm_mul]; norm_num
  have e2 : ‖(i - D₂.c) / D₂.r‖ = ‖1 + l‖ / ‖1 - l‖ := by
    have hl1' : 1 - l ≠ 0 := fun h0 ↦ hl1 (by linear_combination -h0)
    have : (i - (j + k) / 2) / ((k - j) / 2) = (1 + l) / (1 - l) := by
      rw [hk]
      have hden : (i + l * (j - i) - j) / 2 ≠ 0 := by
        rw [show i + l * (j - i) - j = (l - 1) * (j - i) by ring]
        exact div_ne_zero (mul_ne_zero hl1 hji) two_ne_zero
      rw [div_eq_div_iff hden hl1']
      ring
    rcases hr₂ with h | h <;> rw [hc₂, h]
    · rw [this, norm_div]
    · rw [div_neg, norm_neg, this, norm_div]
  have hdom : l ∈ domain := by
    refine ⟨?_, by rw [e1] at n1; linarith⟩
    rw [e2, lt_div_iff₀ (norm_pos_iff.mpr fun h0 ↦ hl1 (by linear_combination -h0)),
      one_mul] at n2
    have s1 := sq_norm_eq (1 + l)
    have s2 := sq_norm_eq (1 - l)
    simp only [add_re, add_im, sub_re, sub_im, one_re, one_im] at s1 s2
    have : ‖1 - l‖ ^ 2 < ‖1 + l‖ ^ 2 := by
      have := norm_nonneg (1 - l)
      nlinarith
    nlinarith
  -- compare with the circles of the admissible labelling `(i, j, k)`
  have hσ : psqrt (j - i) ^ 2 = j - i := psqrt_sq _
  have hA := PairCycle.periods_eq_or_neg (pairA hσ hdom hQ) D₁ hc₁ hr₁
  have hB := PairCycle.periods_eq_or_neg (pairB hσ hdom hQ) D₂ hc₂ hr₂
  have hL : legendreForm (pairA hσ hdom hQ).periods (pairB hσ hdom hQ).periods = -8 * π * I :=
    legendre_periods_complex hσ hdom hQ
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rw [hA, hB]
  · exact Or.inl hL
  · right; rw [legendreForm_neg_right, hL]; ring
  · right; rw [legendreForm_neg_left, hL]; ring
  · left; rw [legendreForm_neg_left, legendreForm_neg_right, hL]; ring

/-- Every pair cycle of `Q = (z − e₁)(z − e₂)(z − e₃)` (distinct roots) is a circle around two of
the roots: `c = (i + j)/2`, `r = (j − i)/2`, with `{i, j, k} = {e₁, e₂, e₃}`.

v3: beyond (cf. l. 6844–6848) -/
theorem exists_roots_of_pairCycle {e₁ e₂ e₃ : ℂ}
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃)
    (h23 : e₂ ≠ e₃) (D : PairCycle Q) :
    ∃ i j k : ℂ, (∀ z : ℂ, Q.eval z = (z - i) * (z - j) * (z - k)) ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      D.c = (i + j) / 2 ∧ D.r = (j - i) / 2 := by
  obtain ⟨ha, hb⟩ := D.eval_endpoints
  rw [hQ] at ha hb
  have hab : D.c - D.r ≠ D.c + D.r := fun h0 ↦ D.r_ne (by linear_combination -h0 / 2)
  have hc : D.c = ((D.c - D.r) + (D.c + D.r)) / 2 := by ring
  have hr : D.r = ((D.c + D.r) - (D.c - D.r)) / 2 := by ring
  rcases root_cases ha with ha | ha | ha <;> rcases root_cases hb with hb | hb | hb <;>
    rw [ha, hb] at hc hr hab
  · exact absurd rfl hab
  · exact ⟨e₁, e₂, e₃, hQ, h12, h13, h23, hc, hr⟩
  · exact ⟨e₁, e₃, e₂, fun z ↦ by rw [hQ]; ring, h13, h12, h23.symm, hc, hr⟩
  · exact ⟨e₂, e₁, e₃, fun z ↦ by rw [hQ]; ring, h12.symm, h23, h13, hc, hr⟩
  · exact absurd rfl hab
  · exact ⟨e₂, e₃, e₁, fun z ↦ by rw [hQ]; ring, h23, h12.symm, h13.symm, hc, hr⟩
  · exact ⟨e₃, e₁, e₂, fun z ↦ by rw [hQ]; ring, h13.symm, h23.symm, h12, hc, hr⟩
  · exact ⟨e₃, e₂, e₁, fun z ↦ by rw [hQ]; ring, h23.symm, h13.symm, h12.symm, hc, hr⟩
  · exact absurd rfl hab

/-- **The Legendre combination of any two pair cycles is `0`, `−8πi` or `8πi`**: `0` for two
circles around the same pair, `∓8πi` for adjacent pairs (the intersection numbers of vanishing
cycles, at the level of periods).

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem legendreForm_trichotomy {e₁ e₂ e₃ : ℂ}
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃)
    (h23 : e₂ ≠ e₃) (D₁ D₂ : PairCycle Q) :
    legendreForm D₁.periods D₂.periods = 0 ∨ legendreForm D₁.periods D₂.periods = -8 * π * I ∨
      legendreForm D₁.periods D₂.periods = 8 * π * I := by
  obtain ⟨i, j, k, hQ', hij, hik, hjk, hc₁, hr₁⟩ := exists_roots_of_pairCycle hQ h12 h13 h23 D₁
  obtain ⟨ha, hb⟩ := D₂.eval_endpoints
  rw [hQ'] at ha hb
  have hab : D₂.c - D₂.r ≠ D₂.c + D₂.r := fun h0 ↦ D₂.r_ne (by linear_combination -h0 / 2)
  have hc : D₂.c = ((D₂.c - D₂.r) + (D₂.c + D₂.r)) / 2 := by ring
  have hr : D₂.r = ((D₂.c + D₂.r) - (D₂.c - D₂.r)) / 2 := by ring
  rcases root_cases ha with ha | ha | ha <;> rcases root_cases hb with hb | hb | hb <;>
    rw [ha, hb] at hc hr hab
  · exact absurd rfl hab
  · -- same pair, same orientation
    left
    rcases D₁.periods_eq_or_neg D₂ (by rw [hc, hc₁]) (Or.inl (by rw [hr, hr₁])) with h | h <;>
      rw [h]
    · exact legendreForm_self _
    · rw [legendreForm_neg_right, legendreForm_self, neg_zero]
  · -- `{i, j}` and `{i, k}`: adjacent at `i`
    right
    exact legendreForm_adjacent (i := j) (j := i) (k := k) (fun z ↦ by rw [hQ']; ring)
      hij.symm hjk hik D₁ D₂ (by rw [hc₁]; ring) (Or.inr (by rw [hr₁]; ring)) hc (Or.inl hr)
  · -- same pair, opposite orientation
    left
    rcases D₁.periods_eq_or_neg D₂ (by rw [hc, hc₁]; ring) (Or.inr (by rw [hr, hr₁]; ring))
      with h | h <;> rw [h]
    · exact legendreForm_self _
    · rw [legendreForm_neg_right, legendreForm_self, neg_zero]
  · exact absurd rfl hab
  · right
    exact legendreForm_adjacent hQ' hij hik hjk D₁ D₂ hc₁ (Or.inl hr₁) hc (Or.inl hr)
  · right
    exact legendreForm_adjacent (i := j) (j := i) (k := k) (fun z ↦ by rw [hQ']; ring)
      hij.symm hjk hik D₁ D₂ (by rw [hc₁]; ring) (Or.inr (by rw [hr₁]; ring))
      (by rw [hc]; ring) (Or.inr (by rw [hr]; ring))
  · right
    exact legendreForm_adjacent hQ' hij hik hjk D₁ D₂ hc₁ (Or.inl hr₁) (by rw [hc]; ring)
      (Or.inr (by rw [hr]; ring))
  · exact absurd rfl hab

theorem exists_int_of_trichotomy {x : ℂ} (h : x = 0 ∨ x = -8 * π * I ∨ x = 8 * π * I) :
    ∃ m : ℤ, x = m * (-8 * π * I) := by
  rcases h with h | h | h
  · exact ⟨0, by rw [h]; simp⟩
  · exact ⟨1, by rw [h]; simp⟩
  · exact ⟨-1, by rw [h]; push_cast; ring⟩

end Trichotomy

/-! ### The `SL₂(ℤ)` action on pairs of period vectors -/

local notation:1024 "↑ₘ" A:1024 =>
  ((A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)

/-- `SL₂(ℤ)` acting on a pair `(u, v)` of period vectors: `(u, v) ↦ (m₀₀u + m₀₁v, m₁₀u + m₁₁v)`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
def basisAct (M : SL(2, ℤ)) (x : (ℂ × ℂ) × (ℂ × ℂ)) : (ℂ × ℂ) × (ℂ × ℂ) :=
  (((↑ₘM 0 0 : ℤ) : ℂ) • x.1 + ((↑ₘM 0 1 : ℤ) : ℂ) • x.2,
    ((↑ₘM 1 0 : ℤ) : ℂ) • x.1 + ((↑ₘM 1 1 : ℤ) : ℂ) • x.2)

theorem basisAct_one (x : (ℂ × ℂ) × (ℂ × ℂ)) : basisAct 1 x = x := by
  ext <;> simp [basisAct]

theorem basisAct_mul (M N : SL(2, ℤ)) (x : (ℂ × ℂ) × (ℂ × ℂ)) :
    basisAct (M * N) x = basisAct M (basisAct N x) := by
  ext <;> simp [basisAct, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    <;> ring

theorem basisAct_inv (M : SL(2, ℤ)) (x : (ℂ × ℂ) × (ℂ × ℂ)) : basisAct M⁻¹ (basisAct M x) = x := by
  rw [← basisAct_mul, inv_mul_cancel, basisAct_one]

theorem continuous_basisAct (M : SL(2, ℤ)) : Continuous (basisAct M) := by
  unfold basisAct; fun_prop

/-- **The Legendre combination is `SL₂(ℤ)`-invariant** (it is a determinant).

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem legendreForm_basisAct (M : SL(2, ℤ)) (x : (ℂ × ℂ) × (ℂ × ℂ)) :
    legendreForm (basisAct M x).1 (basisAct M x).2 = legendreForm x.1 x.2 := by
  have hdet := M.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hdet' : ((↑ₘM 0 0 : ℤ) : ℂ) * ((↑ₘM 1 1 : ℤ) : ℂ) - ((↑ₘM 0 1 : ℤ) : ℂ) * ((↑ₘM 1 0 : ℤ) : ℂ)
      = 1 := by exact_mod_cast hdet
  simp only [basisAct, legendreForm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  linear_combination (x.1.2 * x.2.1 - x.1.1 * x.2.2) * hdet'

/-- **Integral change of basis from Legendre combinations** (Cramer's rule in `ℂ²`): if
`ω(u, v) = ω(u′, v′) = L ≠ 0` and the four mixed combinations are integer multiples of `L`, then
`(u′, v′) = M · (u, v)` for some `M ∈ SL₂(ℤ)`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_SL2_of_int {u v u' v' : ℂ × ℂ} {L : ℂ} (hL : L ≠ 0) (h : legendreForm u v = L)
    (h' : legendreForm u' v' = L) {m₁ m₂ m₃ m₄ : ℤ} (h1 : legendreForm u' v = m₁ * L)
    (h2 : legendreForm u u' = m₂ * L) (h3 : legendreForm v' v = m₃ * L)
    (h4 : legendreForm u v' = m₄ * L) :
    ∃ M : SL(2, ℤ), (u', v') = basisAct M (u, v) := by
  simp only [legendreForm] at h h' h1 h2 h3 h4
  have eu1 : u'.1 = m₁ * u.1 + m₂ * v.1 :=
    mul_left_cancel₀ hL (by linear_combination (-u'.1) * h + u.1 * h1 + v.1 * h2)
  have eu2 : u'.2 = m₁ * u.2 + m₂ * v.2 :=
    mul_left_cancel₀ hL (by linear_combination (-u'.2) * h + u.2 * h1 + v.2 * h2)
  have ev1 : v'.1 = m₃ * u.1 + m₄ * v.1 :=
    mul_left_cancel₀ hL (by linear_combination (-v'.1) * h + u.1 * h3 + v.1 * h4)
  have ev2 : v'.2 = m₃ * u.2 + m₄ * v.2 :=
    mul_left_cancel₀ hL (by linear_combination (-v'.2) * h + u.2 * h3 + v.2 * h4)
  have hdetC : ((m₁ * m₄ - m₂ * m₃ : ℤ) : ℂ) = 1 := by
    have : L * ((m₁ * m₄ - m₂ * m₃ : ℤ) : ℂ) = L * 1 := by
      push_cast
      rw [eu1, eu2, ev1, ev2] at h'
      linear_combination h' - (m₁ * m₄ - m₂ * m₃ : ℂ) * h
    exact mul_left_cancel₀ hL this
  have hdet : Matrix.det !![m₁, m₂; m₃, m₄] = 1 := by
    rw [Matrix.det_fin_two_of]; exact_mod_cast hdetC
  refine ⟨⟨!![m₁, m₂; m₃, m₄], hdet⟩, ?_⟩
  ext <;> simp [basisAct, eu1, eu2, ev1, ev2]

/-- **Change of basis between two pairs of pair cycles**: if `(D_A, D_B)` and `(D_A′, D_B′)` are
pairs of pair cycles of `Q` (three distinct roots) with Legendre combination `−8πi`, their period
vectors are related by an element of `SL₂(ℤ)`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_SL2_of_legendreForm {Q : ℂ[X]} {e₁ e₂ e₃ : ℂ}
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃)
    (h23 : e₂ ≠ e₃) (DA DB DA' DB' : PairCycle Q)
    (h : legendreForm DA.periods DB.periods = -8 * π * I)
    (h' : legendreForm DA'.periods DB'.periods = -8 * π * I) :
    ∃ M : SL(2, ℤ), (DA'.periods, DB'.periods) = basisAct M (DA.periods, DB.periods) := by
  have hL : (-8 * π * I : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [this, I_ne_zero]
  obtain ⟨m₁, h1⟩ := exists_int_of_trichotomy (legendreForm_trichotomy hQ h12 h13 h23 DA' DB)
  obtain ⟨m₂, h2⟩ := exists_int_of_trichotomy (legendreForm_trichotomy hQ h12 h13 h23 DA DA')
  obtain ⟨m₃, h3⟩ := exists_int_of_trichotomy (legendreForm_trichotomy hQ h12 h13 h23 DB' DB)
  obtain ⟨m₄, h4⟩ := exists_int_of_trichotomy (legendreForm_trichotomy hQ h12 h13 h23 DA DB')
  exact exists_SL2_of_int hL h h' h1 h2 h3 h4

/-! ### Relabelling the roots -/

theorem distinct_of_domain {e₁ e₂ e₃ : ℂ} (hl : lamOf e₁ e₂ e₃ ∈ domain) :
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
  have h := sub_ne_of_domain hl
  refine ⟨fun h0 ↦ h (by rw [h0]; ring), fun h0 ↦ domain_ne_zero hl ?_,
    fun h0 ↦ domain_ne_one hl ?_⟩
  · rw [lamOf, ← h0, sub_self, zero_div]
  · rw [lamOf, ← h0, div_self h]

/-- **Relabelling invariance**: for two admissible labellings `(e₁, e₂, e₃)`, `(f₁, f₂, f₃)` of the
roots of the same `Q` (both with `λ ∈ domain`) and any normalisations `σ² = e₂ − e₁`,
`τ² = f₂ − f₁` of the branches, the period vectors of the cycles `(γ_A′, γ_B′)` of the second
labelling are `M · (periods γ_A, periods γ_B)` for some `M ∈ SL₂(ℤ)`. The Legendre combination is
the same for both (`legendreForm_basisAct`).

v3-note: At the level of periods of the explicit circles (not of homology classes); the matrix
entries are `0, ±1` (Legendre combinations divided by `−8πi`).

v3: beyond (cf. eq:app-symp, l. 6849; l. 6873–6875) -/
theorem relabel_SL2 {Q : ℂ[X]} {e₁ e₂ e₃ f₁ f₂ f₃ σ τ : ℂ} (hσ : σ ^ 2 = e₂ - e₁)
    (hl : lamOf e₁ e₂ e₃ ∈ domain) (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃))
    (hτ : τ ^ 2 = f₂ - f₁) (hl' : lamOf f₁ f₂ f₃ ∈ domain)
    (hQ' : ∀ z : ℂ, Q.eval z = (z - f₁) * (z - f₂) * (z - f₃)) :
    ∃ M : SL(2, ℤ), ((pairA hτ hl' hQ').periods, (pairB hτ hl' hQ').periods)
      = basisAct M ((pairA hσ hl hQ).periods, (pairB hσ hl hQ).periods) := by
  obtain ⟨h12, h13, h23⟩ := distinct_of_domain hl
  exact exists_SL2_of_legendreForm hQ h12 h13 h23 _ _ _ _ (legendre_periods_complex hσ hl hQ)
    (legendre_periods_complex hτ hl' hQ')


/-! ### Period bases and their transport along a path of roots -/

/-- `x = (u, v)` is a **period basis** of `Q`: an `SL₂(ℤ)`-image of the period vectors of two pair
cycles of `Q` with Legendre combination `−8πi`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
def IsPeriodBasis (Q : ℂ[X]) (x : (ℂ × ℂ) × (ℂ × ℂ)) : Prop :=
  ∃ (DA DB : PairCycle Q) (M : SL(2, ℤ)),
    legendreForm DA.periods DB.periods = -8 * π * I ∧ x = basisAct M (DA.periods, DB.periods)

/-- Every period basis has Legendre combination `−8πi`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem IsPeriodBasis.legendreForm_eq {Q : ℂ[X]} {x : (ℂ × ℂ) × (ℂ × ℂ)}
    (h : IsPeriodBasis Q x) : legendreForm x.1 x.2 = -8 * π * I := by
  obtain ⟨DA, DB, M, hL, rfl⟩ := h
  rw [legendreForm_basisAct]
  exact hL

/-- `SL₂(ℤ)` preserves period bases. -/
theorem IsPeriodBasis.basisAct {Q : ℂ[X]} {x : (ℂ × ℂ) × (ℂ × ℂ)} (h : IsPeriodBasis Q x)
    (g : SL(2, ℤ)) : IsPeriodBasis Q (LegendreMonodromy.basisAct g x) := by
  obtain ⟨DA, DB, M, hL, rfl⟩ := h
  exact ⟨DA, DB, g * M, hL, by rw [basisAct_mul]⟩

/-- Two period bases of the same `Q` differ by an element of `SL₂(ℤ)`.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem IsPeriodBasis.exists_eq_basisAct {Q : ℂ[X]} {e₁ e₂ e₃ : ℂ}
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃)
    (h23 : e₂ ≠ e₃) {x y : (ℂ × ℂ) × (ℂ × ℂ)} (hx : IsPeriodBasis Q x)
    (hy : IsPeriodBasis Q y) : ∃ g : SL(2, ℤ), x = LegendreMonodromy.basisAct g y := by
  obtain ⟨DA, DB, M, hL, rfl⟩ := hx
  obtain ⟨DA', DB', M', hL', rfl⟩ := hy
  obtain ⟨N, hN⟩ := exists_SL2_of_legendreForm hQ h12 h13 h23 DA DB DA' DB' hL hL'
  refine ⟨M * (M' * N)⁻¹, ?_⟩
  rw [hN]
  simp only [← basisAct_mul]
  congr 1
  group

/-- The period vectors of `pairA`, `pairB` as an explicit function of `(e₁, e₂, e₃, σ)`. -/
noncomputable def basisFormula (e₁ e₂ e₃ σ : ℂ) : (ℂ × ℂ) × (ℂ × ℂ) :=
  ((F (ρA (lamOf e₁ e₂ e₃)) / (σ * (I * psqrt (lamOf e₁ e₂ e₃ - 1 / 2))),
    ((e₁ + e₂) / 2 * F (ρA (lamOf e₁ e₂ e₃)) + (e₂ - e₁) / 2 * G (ρA (lamOf e₁ e₂ e₃)))
      / (σ * (I * psqrt (lamOf e₁ e₂ e₃ - 1 / 2)))),
   (F (ρB (lamOf e₁ e₂ e₃)) / (σ * psqrt ((1 + lamOf e₁ e₂ e₃) / 2)),
    ((e₂ + e₃) / 2 * F (ρB (lamOf e₁ e₂ e₃)) + (e₃ - e₂) / 2 * G (ρB (lamOf e₁ e₂ e₃)))
      / (σ * psqrt ((1 + lamOf e₁ e₂ e₃) / 2))))

theorem basisFormula_eq {Q : ℂ[X]} {e₁ e₂ e₃ σ : ℂ} (hσ : σ ^ 2 = e₂ - e₁)
    (hl : lamOf e₁ e₂ e₃ ∈ domain) (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) :
    basisFormula e₁ e₂ e₃ σ = ((pairA hσ hl hQ).periods, (pairB hσ hl hQ).periods) := by
  rw [PairCycle.periods_eq, PairCycle.periods_eq]
  rfl

/-- For an admissible labelling, the periods of its two circles form a period basis.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem isPeriodBasis_pair {Q : ℂ[X]} {e₁ e₂ e₃ σ : ℂ} (hσ : σ ^ 2 = e₂ - e₁)
    (hl : lamOf e₁ e₂ e₃ ∈ domain) (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) :
    IsPeriodBasis Q ((pairA hσ hl hQ).periods, (pairB hσ hl hQ).periods) :=
  ⟨_, _, 1, legendre_periods_complex hσ hl hQ, (basisAct_one _).symm⟩

/-- Every `Q` with three distinct roots has a period basis (`exists_labelling`).

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_isPeriodBasis {Q : ℂ[X]} {e₁ e₂ e₃ : ℂ}
    (hQ : ∀ z : ℂ, Q.eval z = (z - e₁) * (z - e₂) * (z - e₃)) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃)
    (h23 : e₂ ≠ e₃) : ∃ x, IsPeriodBasis Q x := by
  obtain ⟨f₁, f₂, f₃, hf, hl⟩ := exists_labelling h12 h13 h23
  have hQ' : ∀ z : ℂ, Q.eval z = (z - f₁) * (z - f₂) * (z - f₃) := fun z ↦ by rw [hQ, hf]
  exact ⟨_, isPeriodBasis_pair (psqrt_sq (f₂ - f₁)) hl hQ'⟩

theorem isOpen_domain : IsOpen domain := by
  change IsOpen ({l : ℂ | 0 < l.re} ∩ {l : ℂ | 1 / 2 < ‖l - 1 / 2‖})
  exact (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const (by fun_prop))

theorem continuousAt_lamOf {X : Type*} [TopologicalSpace X] {f₁ f₂ f₃ : X → ℂ} {t : X}
    (h₁ : ContinuousAt f₁ t) (h₂ : ContinuousAt f₂ t) (h₃ : ContinuousAt f₃ t)
    (hl : lamOf (f₁ t) (f₂ t) (f₃ t) ∈ domain) :
    ContinuousAt (fun x ↦ lamOf (f₁ x) (f₂ x) (f₃ x)) t :=
  (h₃.sub h₁).div (h₂.sub h₁) (sub_ne_of_domain hl)

theorem continuousAt_ρA {l : ℂ} (hl : l ∈ domain) : ContinuousAt ρA l := by
  have h2 := domain_two_mul_sub_one hl
  have h : ContinuousAt (fun l : ℂ ↦ 1 / (2 * l - 1)) l := by fun_prop (disch := exact h2)
  exact h

theorem continuousAt_ρB {l : ℂ} (hl : l ∈ domain) : ContinuousAt ρB l := by
  have h1 := domain_one_add hl
  have h : ContinuousAt (fun l : ℂ ↦ (1 - l) / (1 + l)) l := by fun_prop (disch := exact h1)
  exact h

/-- The period vectors of an admissible labelling depend continuously on the roots and on `σ`.

v3: beyond (cf. l. 6844–6848) -/
theorem continuousAt_basisFormula {X : Type*} [TopologicalSpace X] {f₁ f₂ f₃ s : X → ℂ} {t : X}
    (h₁ : ContinuousAt f₁ t) (h₂ : ContinuousAt f₂ t) (h₃ : ContinuousAt f₃ t)
    (hs : ContinuousAt s t) (hs0 : s t ≠ 0) (hl : lamOf (f₁ t) (f₂ t) (f₃ t) ∈ domain) :
    ContinuousAt (fun x ↦ basisFormula (f₁ x) (f₂ x) (f₃ x) (s x)) t := by
  have hL := continuousAt_lamOf h₁ h₂ h₃ hl
  have hρA : ContinuousAt (fun x ↦ ρA (lamOf (f₁ x) (f₂ x) (f₃ x))) t :=
    ContinuousAt.comp (g := ρA) (continuousAt_ρA hl) hL
  have hρB : ContinuousAt (fun x ↦ ρB (lamOf (f₁ x) (f₂ x) (f₃ x))) t :=
    ContinuousAt.comp (g := ρB) (continuousAt_ρB hl) hL
  have hFA : ContinuousAt (fun x ↦ F (ρA (lamOf (f₁ x) (f₂ x) (f₃ x)))) t :=
    ContinuousAt.comp (g := F) (hasDerivAt_F (domain_norm_ρA hl)).continuousAt hρA
  have hGA : ContinuousAt (fun x ↦ G (ρA (lamOf (f₁ x) (f₂ x) (f₃ x)))) t :=
    ContinuousAt.comp (g := G) (hasDerivAt_G (domain_norm_ρA hl)).continuousAt hρA
  have hFB : ContinuousAt (fun x ↦ F (ρB (lamOf (f₁ x) (f₂ x) (f₃ x)))) t :=
    ContinuousAt.comp (g := F) (hasDerivAt_F (domain_norm_ρB hl)).continuousAt hρB
  have hGB : ContinuousAt (fun x ↦ G (ρB (lamOf (f₁ x) (f₂ x) (f₃ x)))) t :=
    ContinuousAt.comp (g := G) (hasDerivAt_G (domain_norm_ρB hl)).continuousAt hρB
  have hPA : ContinuousAt (fun x ↦ psqrt (lamOf (f₁ x) (f₂ x) (f₃ x) - 1 / 2)) t :=
    ContinuousAt.comp (g := psqrt) (hasDerivAt_psqrt (domain_slitA hl)).continuousAt
      (hL.sub (continuousAt_const (y := (1 / 2 : ℂ))))
  have hPB : ContinuousAt (fun x ↦ psqrt ((1 + lamOf (f₁ x) (f₂ x) (f₃ x)) / 2)) t :=
    ContinuousAt.comp (g := psqrt) (hasDerivAt_psqrt (domain_slitB hl)).continuousAt
      (((continuousAt_const (y := (1 : ℂ))).add hL).div_const 2)
  have hκA : ContinuousAt (fun x ↦ s x * (I * psqrt (lamOf (f₁ x) (f₂ x) (f₃ x) - 1 / 2))) t :=
    hs.mul ((continuousAt_const (y := I)).mul hPA)
  have hκB : ContinuousAt (fun x ↦ s x * psqrt ((1 + lamOf (f₁ x) (f₂ x) (f₃ x)) / 2)) t :=
    hs.mul hPB
  have hκA0 : s t * (I * psqrt (lamOf (f₁ t) (f₂ t) (f₃ t) - 1 / 2)) ≠ 0 :=
    mul_ne_zero hs0 (mul_ne_zero I_ne_zero (psqrt_ne_zero (slitPlane_ne_zero (domain_slitA hl))))
  have hκB0 : s t * psqrt ((1 + lamOf (f₁ t) (f₂ t) (f₃ t)) / 2) ≠ 0 :=
    mul_ne_zero hs0 (psqrt_ne_zero (slitPlane_ne_zero (domain_slitB hl)))
  have c1 := hFA.div hκA hκA0
  have c2 := ((((h₁.add h₂).div_const 2).mul hFA).add
    (((h₂.sub h₁).div_const 2).mul hGA)).div hκA hκA0
  have c3 := hFB.div hκB hκB0
  have c4 := ((((h₂.add h₃).div_const 2).mul hFB).add
    (((h₃.sub h₂).div_const 2).mul hGB)).div hκB hκB0
  unfold basisFormula
  exact (c1.prodMk c2).prodMk (c3.prodMk c4)

theorem prod_perm_three (e : Fin 3 → ℂ) (p : Equiv.Perm (Fin 3)) (z : ℂ) :
    (z - e (p 0)) * (z - e (p 1)) * (z - e (p 2)) = (z - e 0) * (z - e 1) * (z - e 2) := by
  have := Equiv.prod_comp p (fun i ↦ z - e i)
  simpa [Fin.prod_univ_three] using this

/-- `exists_labelling` with the labelling given by a permutation of the indices.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem exists_perm_mem_domain (e : Fin 3 → ℂ) (he : Function.Injective e) :
    ∃ p : Equiv.Perm (Fin 3), lamOf (e (p 0)) (e (p 1)) (e (p 2)) ∈ domain := by
  have h01 : e 0 ≠ e 1 := fun h ↦ absurd (he h) (by decide)
  have h02 : e 0 ≠ e 2 := fun h ↦ absurd (he h) (by decide)
  have h12 : e 1 ≠ e 2 := fun h ↦ absurd (he h) (by decide)
  obtain ⟨f₁, f₂, f₃, hf, hl⟩ := exists_labelling h01 h02 h12
  have mem : ∀ x, (x - e 0) * (x - e 1) * (x - e 2) = 0 → ∃ j, e j = x := fun x hx ↦ by
    rcases root_cases hx with h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
  obtain ⟨j₁, hj₁⟩ := mem f₁ (by rw [hf]; ring)
  obtain ⟨j₂, hj₂⟩ := mem f₂ (by rw [hf]; ring)
  obtain ⟨j₃, hj₃⟩ := mem f₃ (by rw [hf]; ring)
  obtain ⟨d12, d13, d23⟩ := distinct_of_domain hl
  let g : Fin 3 → Fin 3 := ![j₁, j₂, j₃]
  have key : ∀ a, e (g a) = ![f₁, f₂, f₃] a := by
    intro a; fin_cases a <;> simp [g, hj₁, hj₂, hj₃]
  have hg : Function.Injective g := by
    intro a b hab
    have h : ![f₁, f₂, f₃] a = ![f₁, f₂, f₃] b := by rw [← key, ← key, hab]
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), ?_⟩
  simp only [Equiv.ofBijective_apply, g, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hj₁, hj₂, hj₃]
  exact hl

/-- **Transport of a period basis along a path of roots** (`SL₂(ℤ)` monodromy at the level of
periods): let `t ↦ (e₀(t), e₁(t), e₂(t))`, `t ∈ [0, 1]`, be a continuous path of distinct roots
and `Q_t` polynomials with these roots. Starting from any period basis `x₀` of `Q₀`, there is a
continuous `t ↦ x(t)` with `x(0) = x₀`, each `x(t)` a period basis of `Q_t` (an `SL₂(ℤ)`-image of
the period vectors of two pair cycles of `Q_t`), hence with Legendre combination
`B_A A_B − A_A B_B = −8πi` for every `t`.

v3-note: Periods of explicit circles (not homology classes); the path of roots is an input (no
lifting of paths in `(a, b)`-space); uniqueness of the transported basis is not stated.

v3: beyond (cf. eq:app-symp, l. 6849; l. 6844–6848) -/
theorem transport (γ : C(unitInterval, Fin 3 → ℂ)) (hγ : ∀ t, Function.Injective (γ t))
    (Q : unitInterval → ℂ[X])
    (hQ : ∀ t z, (Q t).eval z = (z - γ t 0) * (z - γ t 1) * (z - γ t 2))
    (x₀ : (ℂ × ℂ) × (ℂ × ℂ)) (hx₀ : IsPeriodBasis (Q 0) x₀) :
    ∃ x : unitInterval → (ℂ × ℂ) × (ℂ × ℂ), Continuous x ∧ x 0 = x₀ ∧
      ∀ t, IsPeriodBasis (Q t) (x t) ∧ legendreForm (x t).1 (x t).2 = -8 * π * I := by
  have hc : ∀ i, Continuous fun t ↦ γ t i := fun i ↦ (continuous_apply i).comp γ.continuous
  have hd : ∀ (p : Equiv.Perm (Fin 3)) t, γ t (p 1) - γ t (p 0) ≠ 0 := fun p t h0 ↦
    absurd (p.injective (hγ t (sub_eq_zero.mp h0))) (by decide)
  choose σ hσc hσ using fun p : Equiv.Perm (Fin 3) ↦
    PathTransport.exists_continuous_pow_eq ⟨fun t ↦ γ t (p 1) - γ t (p 0), (hc _).sub (hc _)⟩
      (hd p) two_ne_zero
  have hσ' : ∀ p t, σ p t ^ 2 = γ t (p 1) - γ t (p 0) := fun p t ↦ by
    rw [hσ p t]; rfl
  have hQp : ∀ (p : Equiv.Perm (Fin 3)) t z,
      (Q t).eval z = (z - γ t (p 0)) * (z - γ t (p 1)) * (z - γ t (p 2)) := fun p t z ↦ by
    rw [hQ, prod_perm_three]
  have dist : ∀ t, γ t 0 ≠ γ t 1 ∧ γ t 0 ≠ γ t 2 ∧ γ t 1 ≠ γ t 2 := fun t ↦
    ⟨fun h ↦ absurd (hγ t h) (by decide), fun h ↦ absurd (hγ t h) (by decide),
      fun h ↦ absurd (hγ t h) (by decide)⟩
  let W : Equiv.Perm (Fin 3) → Set unitInterval := fun p ↦
    {t | lamOf (γ t (p 0)) (γ t (p 1)) (γ t (p 2)) ∈ domain}
  let b : Equiv.Perm (Fin 3) → unitInterval → (ℂ × ℂ) × (ℂ × ℂ) := fun p t ↦
    basisFormula (γ t (p 0)) (γ t (p 1)) (γ t (p 2)) (σ p t)
  have htrans : ∀ (t : unitInterval) (x y : (ℂ × ℂ) × (ℂ × ℂ)), IsPeriodBasis (Q t) x →
      IsPeriodBasis (Q t) y → ∃ g, x = basisAct g y := fun t x y hx hy ↦
    IsPeriodBasis.exists_eq_basisAct (hQ t) (dist t).1 (dist t).2.1 (dist t).2.2 hx hy
  have hstab : ∀ (t : unitInterval) (g : SL(2, ℤ)) (y : (ℂ × ℂ) × (ℂ × ℂ)),
      IsPeriodBasis (Q t) y → IsPeriodBasis (Q t) (basisAct g y) := fun t g y hy ↦
    hy.basisAct g
  have hW : ∀ p, IsOpen (W p) := fun p ↦ isOpen_iff_mem_nhds.mpr fun t ht ↦
    (continuousAt_lamOf (hc (p 0)).continuousAt (hc (p 1)).continuousAt
      (hc (p 2)).continuousAt ht).preimage_mem_nhds (isOpen_domain.mem_nhds ht)
  have hcov : ∀ t, ∃ p, t ∈ W p := fun t ↦ exists_perm_mem_domain (γ t) (hγ t)
  have hb : ∀ p, ContinuousOn (b p) (W p) := fun p ↦
    continuousOn_of_forall_continuousAt fun t ht ↦
      continuousAt_basisFormula (hc (p 0)).continuousAt (hc (p 1)).continuousAt
        (hc (p 2)).continuousAt (hσc p).continuousAt
        (fun h0 ↦ hd p t (by rw [← hσ' p t, h0]; ring)) ht
  have hbP : ∀ p, ∀ t ∈ W p, IsPeriodBasis (Q t) (b p t) := fun p t ht ↦ by
    have h := isPeriodBasis_pair (hσ' p t) ht (hQp p t)
    rwa [← basisFormula_eq] at h
  obtain ⟨x, hxc, hxP, hx0⟩ := PathTransport.exists_continuous_section
    (fun t x ↦ IsPeriodBasis (Q t) x) basisAct continuous_basisAct htrans hstab W hW hcov b
    hb hbP x₀ hx₀
  exact ⟨x, hxc, hx0, fun t ↦ ⟨hxP t, (hxP t).legendreForm_eq⟩⟩

/-- **eq. `eq:app-symp` along a path of the cubic family**: for `x³ + a(t)x + b(t)` with a
continuous labelling `t ↦ (e₀(t), e₁(t), e₂(t))` of its (distinct) roots, `t ∈ [0, 1]` (so
`Δ(t) ≠ 0`), there is a continuous choice of period basis with Legendre combination `−8πi` for
every `t` (starting from a period basis at `t = 0`, which exists by `exists_isPeriodBasis`).

v3-note: The continuous root labelling is a hypothesis (lifting a path in `{Δ ≠ 0}` to the roots
is not formalised); periods of explicit circles, not homology classes.

v3: beyond (cf. eq:app-symp, l. 6849; l. 6844–6848) -/
theorem transport_cubic (a b : unitInterval → ℂ) (γ : C(unitInterval, Fin 3 → ℂ))
    (hγ : ∀ t, Function.Injective (γ t))
    (hroots : ∀ t z, (cubic (a t) (b t)).eval z = (z - γ t 0) * (z - γ t 1) * (z - γ t 2)) :
    ∃ x : unitInterval → (ℂ × ℂ) × (ℂ × ℂ), Continuous x ∧
      ∀ t, IsPeriodBasis (cubic (a t) (b t)) (x t) ∧
        legendreForm (x t).1 (x t).2 = -8 * π * I := by
  obtain ⟨x₀, hx₀⟩ := exists_isPeriodBasis (hroots 0) (fun h ↦ absurd (hγ 0 h) (by decide))
    (fun h ↦ absurd (hγ 0 h) (by decide)) (fun h ↦ absurd (hγ 0 h) (by decide))
  obtain ⟨x, hxc, -, hx⟩ := transport γ hγ (fun t ↦ cubic (a t) (b t)) hroots x₀ hx₀
  exact ⟨x, hxc, hx⟩

/-! ### A loop with an exchange of roots -/

/-- The half-turn `c(t) = e^{πit}`: the roots `−c, 0, c` of `x³ − c²x` are exchanged (`±c`) as
`t` runs over `[0, 1]`, and `(a, b) = (−e^{2πit}, 0)` runs once around `a = 0`. -/
noncomputable def loopRoot (t : unitInterval) : ℂ := exp (π * I * (t : ℝ))

theorem loopRoot_ne (t : unitInterval) : loopRoot t ≠ 0 := exp_ne_zero _

/-- **A non-trivial instance of `transport_cubic`**: along the loop `(a, b) = (−e^{2πit}, 0)`,
`t ∈ [0, 1]`, a loop in `{Δ ≠ 0}` (`a` runs once around `0`, `Δ = −4e^{6πit}`) that exchanges the
roots `±e^{πit}`, a continuous period basis with Legendre combination `−8πi` exists.

v3: beyond (cf. eq:app-symp, l. 6849) -/
theorem example_loop : ∃ x : unitInterval → (ℂ × ℂ) × (ℂ × ℂ), Continuous x ∧
    ∀ t, IsPeriodBasis (cubic (-loopRoot t ^ 2) 0) (x t) ∧
      legendreForm (x t).1 (x t).2 = -8 * π * I := by
  have hcont : Continuous loopRoot := by unfold loopRoot; fun_prop
  let γ : C(unitInterval, Fin 3 → ℂ) :=
    ⟨fun t ↦ ![-loopRoot t, 0, loopRoot t], continuous_pi fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · exact hcont.neg
      · exact continuous_const
      · exact hcont⟩
  refine transport_cubic (fun t ↦ -loopRoot t ^ 2) (fun _ ↦ 0) γ (fun t ↦ ?_) (fun t z ↦ ?_)
  · have h0 := loopRoot_ne t
    have h1 : -loopRoot t ≠ loopRoot t := fun h ↦ h0 (by linear_combination -h / 2)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [γ] at hij ⊢ <;> first
      | exact absurd hij h0 | exact absurd hij.symm h0 | exact absurd hij h1
      | exact absurd hij.symm h1
  · simp only [γ, ContinuousMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, cubic, eval_add, eval_pow, eval_X,
      eval_mul, eval_C]
    ring

end K3Atoms.LegendreMonodromy
