module

public import Mathlib
public import K3Atoms.DetLeastTermPos
public import K3Atoms.DetBetaContiguous

/-!
# The exact rationals `q_k` of the ray coefficients `a_k`, and least terms of log-convex sequences

Supports arXiv:2608.12191v4, §`subsec:lg-leastterm`: Lemma `lem:lt-beta` (the closed period
formula) and Theorem `thm:lt-ray`(iv) (the least term); and the moment proposition of the
companion paper on the cubic oscillator (in preparation): the moment representation
`a_k = π⁻¹ ∫₀^∞ r^{2k−2} log|d(r^{4/5}e^{iπ/5})|² dr`, hence `a_k > 0` and strict
log-convexity.

## The exact rationals

On `b = 0`, `a = 1`, the Riccati coefficients are `s_k = p_k(ξ) f^{(1−3k)/2}`, `f = ξ³ + ξ`, and
`p_k(ξ) = P_k(ξ²)` with `P₀ = 1` and
`P_k = −½ [2z(1 + z)P_{k−1}' − ((3k − 4)/2)(1 + 3z)P_{k−1} + Σ_{j=1}^{k−1} P_j P_{k−j}]`.
With `P_{2k} = Σ_m c_{k,m} z^m`, Lemma `lem:lt-beta` gives
`a_k = (−1)^k Σ_m (−1)^m c_{k,m} B((4m − 6k + 3)/4, (3 − 6k)/2)`, and `Γ(x₀ + n) = (x₀)_n Γ(x₀)`
turns this into `a_k = q_k G_k` with `G_k = B(1/4, 1/2)` (odd `k`), `B(3/4, 1/2)/4` (even `k`).
Here `P` (`Ptable`), the Pochhammer reduction (`poch`, `betaRed`) and `q` (`qList`) are
computable over `ℚ`, and the kernel evaluates them; the theorems below identify them with the
Riccati coefficients and the Beta values for every `k`.

## Main definitions

* `padd`, `psmul`, `pmul`, `pderiv`: coefficient lists (constant term first);
* `Ptable n = [P₀, …, P_n]`;
* `poch x₀ n = Γ(x₀ + n)/Γ(x₀)` for `n : ℤ`; `betaRed α β`: the rational `B(α, β)/B(α₀, β₀)`,
  `α₀, β₀` the fractional parts;
* `qList K = [q₁, …, q_K]`.

## Main results

* `qList_eight`: `q₁, …, q₈` are the rationals of `K3Atoms.DetLeastTermPos.Kslice` (for even `k`
  times `4`, as `G_k = B(3/4,1/2)/4`), which were obtained there from the machine-checked
  Griffiths–Dwork periods `K3Atoms.SliceBetaPeriods.K2_eq`, …, `K16_eq`;
* `aSlice_eq_qList`: for `1 ≤ k ≤ 8`, `a_k = i Kslice k e^{iπν_k/5} = q_k G_k`, with `q_k` the
  entries of `qList 8` (the theorem tying `qList` to `Kslice`);
* `qList_pos`: `q_k > 0` for `1 ≤ k ≤ 12` (kernel evaluation; `q_k > 0` for every `k` is
  the moment proposition of the companion paper, and `k ≤ 120` is checked exactly in v4,
  `rem:lt-positivity`);
* `rising_gamma`: `Γ(x + n) = (x)_n Γ(x)` (`rising`), when `x + j ≠ 0` for `j < n` (the reduction
  behind `poch` and `betaRed`);
* `LogConvex`, `LogConvex.ratio_mono`, `LogConvex.ascent_persist`, `LogConvex.least_term`: for a
  positive sequence with `b_{k+1}² ≤ b_k b_{k+2}`, `b_{k+1}/b_k` is nondecreasing, an ascent
  `b_j < b_{j+1}` persists, and the first ascent `k*` gives the least term (`b_{k*} ≤ b_k` for all
  `k`, strictly for `k > k*`); `LogConvex.mul_geom`: `b_k c^k` is again log-convex (the terms
  `a_k v^{1−2k}`);
* `moment_sq_le`: the even moments `m_k = ∫ x^{2k} w dμ` of a weight `w ≥ 0` satisfy
  `m_{k+1}² ≤ m_k m_{k+2}` (Cauchy–Schwarz, by the discriminant of `∫ x^{2k}(t x² − 1)² w`);
* `moment_sq_lt`: the strict inequality when `x^{2k}(t x² − 1)² w` is non-zero on a set of positive
  measure for every `t` and `m_{k+2} > 0`; `moment_sq_lt_Ioi`: hence strictly, for Lebesgue measure
  on `(0, ∞)`, `x = r` and `w > 0` there (the moment proposition (c));
  `moments_logConvex_Ioi`: these moments form a `LogConvex` sequence.

## Lemma `lem:lt-beta` as theorems (arXiv v4)

* (a), every `k`: `ev_Pk_succ` (the recursion computed by `step`, evaluated), `pk_rec` (the
  recursion of (a) for `p_k(ξ) = P_k(ξ²)`), `riccati_S` (on `ξ > 0`, `S_k = p_k f^{(1−3k)/2}`
  satisfy `S₀ = √f` and `2S₀S_k = −S_{k−1}′ − Σ_{j=1}^{k−1}S_jS_{k−j}`), `riccati_unique` (the
  recursion determines the `s_k`, so `s_k = S_k` for every `k`), `S_even_eq_sum`
  (`s_{2k} = Σ_m c_{k,m}ξ^{2m}f^{−3k}√f`);
* (b), contiguity step: `K3Atoms.DetBetaContiguous.loop_eq_beta` (a function on `(½ + ℤ)²` with
  the two relations of the proof and the Beta integral on `λ, μ ≥ −½` is `B((λ + 1)/2, μ + 1)`);
* (c): `poch_gamma` (`Γ(x₀ + n) = poch x₀ n · Γ(x₀)` for every `n : ℤ`), `Bq_eq_betaRed`
  (`betaRed` is the Beta ratio), `Bq_term`, `betaSum_eq_qOf` (the Beta-value sum of (c) is
  `q_k G_k` for every `k`), `aSum_of_loops` (from the loop periods, `i K_{2k} e^{iπ(1−2k)/4}` is
  that sum);
* `betaSum_pos`, `betaSum_Pk_pos`, `a_pos_of_loops`: hence `𝖺_k = q_k G_k > 0` for `k ≤ 12`,
  given the contour part of (b).

## Implementation notes

The contour part of Lemma `lem:lt-beta`(b) (that the loop periods satisfy the contiguous
relations, by exactness, and shrink onto the segment for `λ, μ > −1`) is a hypothesis of
`aSum_of_loops`, as are the substitution `ξ = −it` and the linearity of the period. The degree
bound in (a) and the dispersion argument of the moment proposition are not formalised.
-/

@[expose] public section

namespace K3Atoms.DetPositivityExact

open MeasureTheory

/-! ### Coefficient lists -/

/-- Sum of coefficient lists. -/
def padd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Scalar multiple. -/
def psmul (c : ℚ) (p : List ℚ) : List ℚ := p.map (c * ·)

/-- Product of coefficient lists. -/
def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => padd (psmul a q) (0 :: pmul p q)

/-- `[n c₀, (n+1) c₁, …]`. -/
def pderivAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | n, c :: p => ((n : ℚ) * c) :: pderivAux (n + 1) p

/-- The derivative. -/
def pderiv : List ℚ → List ℚ
  | [] => []
  | _ :: p => pderivAux 1 p

/-- `Σ_{j=1}^{k−1} P_j P_{k−j}` from the table `t = [P₀, …, P_{k−1}]`, using the symmetry
`j ↔ k − j`. -/
def conv (t : List (List ℚ)) (k : ℕ) : List ℚ :=
  let half := (List.range' 1 ((k - 1) / 2)).foldl
    (fun acc j => padd acc (pmul (t.getD j []) (t.getD (k - j) []))) []
  let mid := if k % 2 = 0 ∧ 2 ≤ k then pmul (t.getD (k / 2) []) (t.getD (k / 2) []) else []
  padd (psmul 2 half) mid

/-- One step of the recursion: `P_k` from `t = [P₀, …, P_{k−1}]`. -/
def step (t : List (List ℚ)) (k : ℕ) : List ℚ :=
  let prev := t.getD (k - 1) []
  psmul (-1 / 2) (padd (padd (psmul 2 (pmul [0, 1, 1] (pderiv prev)))
    (psmul (-((3 * (k : ℚ) - 4) / 2)) (pmul [1, 3] prev))) (conv t k))

/-- `[P₀, …, P_n]`. -/
def Ptable (n : ℕ) : List (List ℚ) :=
  (List.range n).foldl (fun t k => t ++ [step t (k + 1)]) [[1]]

/-! ### The Beta reduction -/

/-- `∏_{j<n} (x + j)`. -/
def rising (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => rising x n * (x + n)

/-- `Γ(x₀ + n)/Γ(x₀)` for `n : ℤ`. -/
def poch (x₀ : ℚ) (n : ℤ) : ℚ :=
  if 0 ≤ n then rising x₀ n.toNat else 1 / rising (x₀ + n) (-n).toNat

/-- The fractional part and the integer part. -/
def splitQ (x : ℚ) : ℚ × ℤ := (x - ⌊x⌋, ⌊x⌋)

/-- `B(α, β)/B(α₀, β₀)` with `α₀`, `β₀` the fractional parts of `α`, `β`, assuming
`α₀ + β₀` is the fractional part of `α + β` (true for `α ∈ ¼ + ½ℤ`, `β ∈ ½ + ℤ`). -/
def betaRed (α β : ℚ) : ℚ :=
  poch (splitQ α).1 (splitQ α).2 * poch (splitQ β).1 (splitQ β).2 /
    poch (splitQ (α + β)).1 (splitQ (α + β)).2

/-- `q_k` from `P_{2k}`. -/
def qOf (k : ℕ) (P2k : List ℚ) : ℚ :=
  (-1) ^ k * ((P2k.zipIdx).foldl (fun acc cm =>
    acc + (-1) ^ cm.2 * cm.1 * betaRed ((4 * (cm.2 : ℚ) - 6 * k + 3) / 4) ((3 - 6 * (k : ℚ)) / 2)) 0)

/-- `[q₁, …, q_K]`. -/
def qList (K : ℕ) : List ℚ :=
  let t := Ptable (2 * K)
  (List.range' 1 K).map (fun k => qOf k (t.getD (2 * k) []))

/-- `q₁, …, q₈` agree with the rationals of `K3Atoms.DetLeastTermPos.Kslice` (times `4` for even
`k`, where `G_k = B(3/4,1/2)/4`), up to the signs `(−1)^{⌊(k−1)/2⌋}` printed there. -/
theorem qList_eight : qList 8 = [1/16, 1617/1280, 435149/229376, 4 * (2822232963/20971520),
    5489151127005/1476395008, 4 * (6803075635196649/8589934592),
    14224761286783365675/274877906944,
    4 * (511262934291594761018976387/22869841857740800)] := by
  decide +kernel

open Complex in
/-- **The ray coefficients from `qList`.** For `1 ≤ k ≤ 8`, `a_k = i K_{2k} e^{iπν_k/5}`, with
`K_{2k}` the machine-checked Griffiths–Dwork period `K3Atoms.DetLeastTermPos.Kslice k`, equals
`q_k G_k`, where `q_k` is the `k`-th entry of `qList 8` and `G_k = B(1/4, 1/2)` for odd `k`,
`B(3/4, 1/2)/4` for even `k` (Lemma `lem:lt-beta`(c) for `k ≤ 8`). -/
theorem aSlice_eq_qList {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    I * DetLeastTermPos.Kslice k * cexp (Real.pi * I * (DetTSystem.nu k : ℂ) / 5) =
      (((qList 8).getD (k - 1) 0 : ℚ) : ℂ) *
        (if k % 2 = 1 then DetLeastTermPos.B1 else DetLeastTermPos.B3 / 4) := by
  have e1 := DetLeastTermPos.exp_quarter_mul_neg
  have e2 := DetLeastTermPos.exp_quarter_sq
  have key1 : ∀ (c b : ℂ) (n : ℕ), I * (c * (cexp (-(Real.pi / 4 * I)) * b)) *
      (cexp (Real.pi / 4 * I) * (-I) ^ n) = c * b * (I * (-I) ^ n) := fun c b n ↦ by
    linear_combination (I * c * b * (-I) ^ n) * e1
  have key2 : ∀ (c b : ℂ) (n : ℕ), I * (c * (cexp (Real.pi / 4 * I) * b)) *
      (cexp (Real.pi / 4 * I) * (-I) ^ n) = c * b * (I * I * (-I) ^ n) := fun c b n ↦ by
    linear_combination (I * c * b * (-I) ^ n) * e2
  rw [qList_eight, DetLeastTermPos.exp_nu]
  interval_cases k <;> simp only [DetLeastTermPos.Kslice] <;>
    (first | rw [key1] | rw [key2]) <;> norm_num [pow_succ] <;> ring

/-- `q_k > 0` for `1 ≤ k ≤ 12`. -/
theorem qList_pos : (qList 12).all (0 < ·) = true := by
  decide +kernel

/-! ### The reduction `Γ(x + n) = (x)_n Γ(x)` -/

theorem rising_gamma (x : ℚ) (n : ℕ) (hx : ∀ j < n, (x : ℝ) + j ≠ 0) :
    Real.Gamma ((x : ℝ) + n) = (rising x n : ℝ) * Real.Gamma x := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    have h := hx n (Nat.lt_succ_self n)
    rw [show (x : ℝ) + ((n + 1 : ℕ) : ℝ) = ((x : ℝ) + n) + 1 by push_cast; ring,
      Real.Gamma_add_one h, ih (fun j hj ↦ hx j (Nat.lt_succ_of_lt hj))]
    simp only [rising]
    push_cast
    ring


/-! ### The Pochhammer reduction as a theorem (arXiv v4, Lemma `lem:lt-beta`(c)) -/

/-- `(x)_n ≠ 0` when no `x + j` (`j < n`) vanishes. -/
theorem rising_ne_zero (x : ℚ) (n : ℕ) (hx : ∀ j < n, (x : ℝ) + j ≠ 0) : (rising x n : ℝ) ≠ 0 := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    simp only [rising]
    push_cast
    exact mul_ne_zero (ih fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)) (hx n (Nat.lt_succ_self n))

/-- **`poch` is the Gamma quotient for every integer shift**: `Γ(x₀ + n) = poch x₀ n · Γ(x₀)`
for `n : ℤ`, when `x₀` is not an integer (for `n < 0` from `rising_gamma` at `x₀ + n`).

v3: beyond (cf. rem:lt-positivity, l. 8858) -/
theorem poch_gamma (x₀ : ℚ) (n : ℤ) (hx : ∀ m : ℤ, (x₀ : ℝ) + m ≠ 0) :
    Real.Gamma ((x₀ : ℝ) + n) = (poch x₀ n : ℝ) * Real.Gamma x₀ := by
  unfold poch
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [Int.toNat_natCast]
    have := rising_gamma x₀ m (fun j _ ↦ by have := hx j; push_cast at this; exact this)
    push_cast
    exact this
  · push Not at hn
    set m := (-n).toNat with hm_def
    have hm : (m : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have hmR : ((m : ℕ) : ℝ) = -(n : ℝ) := by
      have := congrArg (fun z : ℤ ↦ (z : ℝ)) hm
      push_cast at this
      exact this
    have hx' : ∀ j < m, (((x₀ + n : ℚ)) : ℝ) + j ≠ 0 := fun j _ ↦ by
      have := hx (n + j); push_cast at this ⊢; rwa [add_assoc]
    have hr := rising_gamma (x₀ + n) m hx'
    have hr0 := rising_ne_zero (x₀ + n) m hx'
    have e : (((x₀ + n : ℚ)) : ℝ) + m = x₀ := by rw [hmR]; push_cast; ring
    rw [e] at hr
    have e2 : (((x₀ + n : ℚ)) : ℝ) = (x₀ : ℝ) + n := by push_cast; ring
    rw [e2] at hr
    rw [hr]
    push_cast
    field_simp

/-- `splitQ (n + r) = (r, n)` for `0 ≤ r < 1`. -/
theorem splitQ_eq (n : ℤ) (r : ℚ) (h0 : 0 ≤ r) (h1 : r < 1) : splitQ (n + r) = (r, n) := by
  have : ⌊(n : ℚ) + r⌋ = n := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  simp [splitQ, this]

/-- **`betaRed` is the Beta ratio**: if `α`, `β`, `α + β` are not integers, then
`B(α, β) = betaRed α β · Γ(α₀)Γ(β₀)/Γ(γ₀)`, with `α₀`, `β₀`, `γ₀` the fractional parts of `α`,
`β`, `α + β`.

v3: beyond (cf. rem:lt-positivity, l. 8858) -/
theorem Bq_eq_betaRed (α β : ℚ) (hα : ∀ m : ℤ, (α : ℝ) + m ≠ 0) (hβ : ∀ m : ℤ, (β : ℝ) + m ≠ 0)
    (hαβ : ∀ m : ℤ, ((α + β : ℚ) : ℝ) + m ≠ 0) :
    DetTSystem.StokesB.Bq α β = (betaRed α β : ℝ) *
      (Real.Gamma (splitQ α).1 * Real.Gamma (splitQ β).1 / Real.Gamma (splitQ (α + β)).1) := by
  have split : ∀ x : ℚ, (∀ m : ℤ, (x : ℝ) + m ≠ 0) →
      Real.Gamma x = (poch (splitQ x).1 (splitQ x).2 : ℝ) * Real.Gamma (splitQ x).1 := by
    intro x hx
    have h := poch_gamma (splitQ x).1 (splitQ x).2 (fun m ↦ by
      simp only [splitQ]
      have := hx (m - ⌊x⌋)
      push_cast at this ⊢
      convert this using 1
      ring)
    rw [← h]
    simp only [splitQ]
    push_cast
    ring_nf
  unfold DetTSystem.StokesB.Bq betaRed
  rw [show (α : ℝ) + β = ((α + β : ℚ) : ℝ) by push_cast; ring, split α hα, split β hβ,
    split (α + β) hαβ]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The two Gamma quotients of Lemma `lem:lt-beta`(c):
`G_k = Γ(1/4)Γ(1/2)/Γ(3/4) = B(1/4, 1/2)` for odd `k`, `Γ(3/4)Γ(1/2)/Γ(1/4) = B(3/4, 1/2)/4` for
even `k`.

v3: beyond (cf. rem:lt-positivity, l. 8858) -/
noncomputable def Gk (k : ℕ) : ℝ :=
  if k % 2 = 1 then Real.Gamma (1 / 4) * Real.Gamma (1 / 2) / Real.Gamma (3 / 4)
  else Real.Gamma (3 / 4) * Real.Gamma (1 / 2) / Real.Gamma (1 / 4)

theorem Gk_odd {k : ℕ} (hk : k % 2 = 1) : Gk k = DetTSystem.StokesB.Bq (1 / 4) (1 / 2) := by
  simp only [Gk, hk, ↓reduceIte]
  rw [DetTSystem.StokesB.Bq, show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num]

theorem Gk_even {k : ℕ} (hk : k % 2 = 0) : Gk k = DetTSystem.StokesB.Bq (3 / 4) (1 / 2) / 4 := by
  have h1 : ¬ k % 2 = 1 := by omega
  simp only [Gk, h1, ↓reduceIte]
  rw [DetTSystem.StokesB.Bq, show (3 / 4 : ℝ) + 1 / 2 = 1 / 4 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num)]
  have : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp

theorem Gk_pos (k : ℕ) : 0 < Gk k := by
  have g : ∀ x : ℝ, 0 < x → 0 < Real.Gamma x := fun x hx ↦ Real.Gamma_pos_of_pos hx
  unfold Gk
  split_ifs
  · exact div_pos (mul_pos (g _ (by norm_num)) (g _ (by norm_num))) (g _ (by norm_num))
  · exact div_pos (mul_pos (g _ (by norm_num)) (g _ (by norm_num))) (g _ (by norm_num))

theorem frac_add_int_ne (a : ℤ) (b : ℕ) (hb : 0 < b) (hab : ¬ (b : ℤ) ∣ a) (m : ℤ) :
    (((a : ℚ) / b : ℚ) : ℝ) + m ≠ 0 := by
  intro h
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have : ((a + b * m : ℤ) : ℝ) = 0 := by
    push_cast at h ⊢
    field_simp at h
    linarith
  have := Int.cast_eq_zero.mp this
  exact hab ⟨-m, by linarith⟩

/-- **The Pochhammer reduction of one Beta value** of Lemma `lem:lt-beta`(c):
`B((4m − 6k + 3)/4, (3 − 6k)/2) = betaRed(…) · G_k`.

v3: beyond (cf. rem:lt-positivity, l. 8858) -/
theorem Bq_term (k m : ℕ) :
    DetTSystem.StokesB.Bq ((4 * (m : ℝ) - 6 * k + 3) / 4) ((3 - 6 * (k : ℝ)) / 2)
      = (betaRed ((4 * (m : ℚ) - 6 * k + 3) / 4) ((3 - 6 * (k : ℚ)) / 2) : ℝ) * Gk k := by
  rw [show (4 * (m : ℝ) - 6 * k + 3) / 4 = (((4 * (m : ℚ) - 6 * k + 3) / 4 : ℚ) : ℝ) by push_cast; ring,
    show (3 - 6 * (k : ℝ)) / 2 = (((3 - 6 * (k : ℚ)) / 2 : ℚ) : ℝ) by push_cast; ring]
  -- the fractional parts are not integers: `1/4`, `1/2`, `3/4` plus integers
  have q14 : ∀ m : ℤ, (((1 / 4 : ℚ)) : ℝ) + m ≠ 0 := fun m ↦ by
    have := frac_add_int_ne 1 4 (by norm_num) (by decide) m; push_cast at this ⊢; exact this
  have q12 : ∀ m : ℤ, (((1 / 2 : ℚ)) : ℝ) + m ≠ 0 := fun m ↦ by
    have := frac_add_int_ne 1 2 (by norm_num) (by decide) m; push_cast at this ⊢; exact this
  have q34 : ∀ m : ℤ, (((3 / 4 : ℚ)) : ℝ) + m ≠ 0 := fun m ↦ by
    have := frac_add_int_ne 3 4 (by norm_num) (by decide) m; push_cast at this ⊢; exact this
  have shift : ∀ (x₀ : ℚ) (M : ℤ), (∀ m : ℤ, (x₀ : ℝ) + m ≠ 0) →
      Real.Gamma (((M : ℚ) + x₀ : ℚ) : ℝ) = (poch x₀ M : ℝ) * Real.Gamma x₀ := by
    intro x₀ M hx
    rw [← poch_gamma x₀ M hx]; push_cast; ring_nf
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' k
  · -- `k = 2r`: fractional parts `3/4`, `1/2`, `1/4`
    have eα : (4 * (m : ℚ) - 6 * ((2 * r : ℕ) : ℚ) + 3) / 4 = (((m : ℤ) - 3 * r : ℤ) : ℚ) + 3 / 4 := by
      push_cast; ring
    have eβ : (3 - 6 * ((2 * r : ℕ) : ℚ)) / 2 = ((1 - 6 * r : ℤ) : ℚ) + 1 / 2 := by push_cast; ring
    have eγ : (((m : ℤ) - 3 * r : ℤ) : ℚ) + 3 / 4 + (((1 - 6 * r : ℤ) : ℚ) + 1 / 2)
        = (((m : ℤ) - 9 * r + 2 : ℤ) : ℚ) + 1 / 4 := by push_cast; ring
    have eR : (((((m : ℤ) - 3 * r : ℤ) : ℚ) + 3 / 4 : ℚ) : ℝ) + (((((1 - 6 * r : ℤ) : ℚ) + 1 / 2 : ℚ)) : ℝ)
        = (((((m : ℤ) - 9 * r + 2 : ℤ) : ℚ) + 1 / 4 : ℚ) : ℝ) := by push_cast; ring
    rw [eα, eβ, Gk_even (by omega)]
    unfold betaRed DetTSystem.StokesB.Bq
    rw [eγ, splitQ_eq _ _ (by norm_num) (by norm_num), splitQ_eq _ _ (by norm_num) (by norm_num),
      splitQ_eq _ _ (by norm_num) (by norm_num), eR, shift _ _ q34, shift _ _ q12, shift _ _ q14]
    rw [show (3 / 4 : ℝ) + 1 / 2 = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · -- `k = 2r + 1`: fractional parts `1/4`, `1/2`, `3/4`
    have eα : (4 * (m : ℚ) - 6 * ((2 * r + 1 : ℕ) : ℚ) + 3) / 4
        = (((m : ℤ) - 3 * r - 1 : ℤ) : ℚ) + 1 / 4 := by push_cast; ring
    have eβ : (3 - 6 * ((2 * r + 1 : ℕ) : ℚ)) / 2 = ((-6 * r - 2 : ℤ) : ℚ) + 1 / 2 := by
      push_cast; ring
    have eγ : (((m : ℤ) - 3 * r - 1 : ℤ) : ℚ) + 1 / 4 + (((-6 * r - 2 : ℤ) : ℚ) + 1 / 2)
        = (((m : ℤ) - 9 * r - 3 : ℤ) : ℚ) + 3 / 4 := by push_cast; ring
    have eR : (((((m : ℤ) - 3 * r - 1 : ℤ) : ℚ) + 1 / 4 : ℚ) : ℝ)
        + (((((-6 * r - 2 : ℤ) : ℚ) + 1 / 2 : ℚ)) : ℝ)
        = (((((m : ℤ) - 9 * r - 3 : ℤ) : ℚ) + 3 / 4 : ℚ) : ℝ) := by push_cast; ring
    rw [eα, eβ, Gk_odd (by omega)]
    unfold betaRed DetTSystem.StokesB.Bq
    rw [eγ, splitQ_eq _ _ (by norm_num) (by norm_num), splitQ_eq _ _ (by norm_num) (by norm_num),
      splitQ_eq _ _ (by norm_num) (by norm_num), eR, shift _ _ q14, shift _ _ q12, shift _ _ q34]
    rw [show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num]
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring

/-- `foldl` of a running sum. -/
theorem foldl_add_eq {β : Type*} (g : β → ℚ) (L : List β) (a : ℚ) :
    L.foldl (fun acc x ↦ acc + g x) a = a + (L.map g).sum := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

theorem ratCast_list_sum (L : List ℚ) : ((L.sum : ℚ) : ℝ) = (L.map (fun q : ℚ ↦ (q : ℝ))).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]

theorem ofReal_list_sum (L : List ℝ) : ((L.sum : ℝ) : ℂ) = (L.map (fun x : ℝ ↦ (x : ℂ))).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]

/-- The Beta-value sum of Lemma `lem:lt-beta`(c) for a coefficient list `P = [c₀, c₁, …]`:
`(−1)^k Σ_m (−1)^m c_m B((4m − 6k + 3)/4, (3 − 6k)/2)`.

v3: beyond (cf. rem:lt-positivity, l. 8858) -/
noncomputable def betaSum (k : ℕ) (P : List ℚ) : ℝ :=
  (-1) ^ k * (P.zipIdx.map fun cm : ℚ × ℕ ↦ (-1) ^ cm.2 * (cm.1 : ℝ) *
    DetTSystem.StokesB.Bq ((4 * (cm.2 : ℝ) - 6 * k + 3) / 4) ((3 - 6 * (k : ℝ)) / 2)).sum

/-- **Lemma `lem:lt-beta`(c), the reduction**: the Beta-value sum is `q_k G_k`, with `q_k`
the rational `qOf k P` computed in exact arithmetic, for every `k` and every coefficient list.

v3: beyond (cf. rem:lt-positivity, l. 8858) -/
theorem betaSum_eq_qOf (k : ℕ) (P : List ℚ) : betaSum k P = (qOf k P : ℝ) * Gk k := by
  unfold betaSum qOf
  rw [foldl_add_eq, zero_add]
  push_cast
  rw [List.map_map, mul_assoc, ← List.sum_map_mul_right]
  congr 2
  apply List.map_congr_left
  intro cm _
  simp only [Function.comp_apply]
  rw [Bq_term]
  push_cast
  ring

/-- `q_k > 0` for `1 ≤ k ≤ 12`, entrywise. -/
theorem qOf_pos {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 12) : 0 < qOf k ((Ptable 24).getD (2 * k) []) := by
  have h := qList_pos
  rw [List.all_eq_true] at h
  have hm : qOf k ((Ptable 24).getD (2 * k) []) ∈ qList 12 := by
    unfold qList
    exact List.mem_map.mpr ⟨k, List.mem_range'_1.mpr ⟨hk1, by omega⟩, rfl⟩
  simpa using h _ hm

/-- **The Beta-value sums are positive for `k ≤ 12`**: with `P_{2k}` from the recursion
(`Ptable`), `(−1)^k Σ_m (−1)^m c_{k,m} B((4m − 6k + 3)/4, (3 − 6k)/2) = q_k G_k > 0`.

v3: beyond (cf. rem:lt-positivity, l. 8858) -/
theorem betaSum_pos {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 12) :
    0 < betaSum k ((Ptable 24).getD (2 * k) []) := by
  rw [betaSum_eq_qOf]
  exact mul_pos (by exact_mod_cast qOf_pos hk1 hk) (Gk_pos k)

open Complex in
/-- The phase of Lemma `lem:lt-beta`(b), (c):
`i · e^{−iπ/4}(−i)^{2m+1+k} · e^{iπ(1−2k)/4} = (−1)^k(−1)^m`. -/
theorem phase_eq (m k : ℕ) :
    I * (cexp (-(Real.pi / 4 * I)) * (-I) ^ (2 * m + 1 + k)) * cexp (Real.pi * (1 - 2 * k) / 4 * I)
      = (-1) ^ k * (-1) ^ m := by
  have e1 : cexp (-(Real.pi / 4 * I)) * cexp (Real.pi * (1 - 2 * k) / 4 * I)
      = cexp (-(Real.pi / 2 * I)) ^ k := by
    rw [← Complex.exp_add, ← Complex.exp_natCast_mul]; congr 1; ring
  have e2 : cexp (-(Real.pi / 2 * I)) = -I := by
    rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have e3 : (-I : ℂ) ^ 2 = -1 := by rw [neg_sq, I_sq]
  calc I * (cexp (-(Real.pi / 4 * I)) * (-I) ^ (2 * m + 1 + k)) * cexp (Real.pi * (1 - 2 * k) / 4 * I)
      = I * (-I) * ((-I) ^ 2) ^ m * (-I) ^ k
          * (cexp (-(Real.pi / 4 * I)) * cexp (Real.pi * (1 - 2 * k) / 4 * I)) := by
        rw [pow_add, pow_add, pow_mul]; ring
    _ = (-1) ^ k * (-1) ^ m := by
        rw [e1, e2, e3]
        have e4 : (-I : ℂ) ^ k * (-I) ^ k = (-1) ^ k := by rw [← mul_pow, neg_mul_neg, I_mul_I]
        have e5 : I * -I = 1 := by rw [mul_neg, I_mul_I, neg_neg]
        linear_combination (-1 : ℂ) ^ m * ((-I) ^ k * (-I) ^ k) * e5 + (-1 : ℂ) ^ m * e4

open Complex in
/-- **Lemma `lem:lt-beta`(b), (c) from the loop periods**: let `L(λ, μ)` (`λ = i + ½`,
`μ = j + ½`) satisfy the contiguous relations (R1), (R2) and the value (S) on the convergent
range (`K3Atoms.DetBetaContiguous`), and put
`J(n, k) = e^{−iπ/4}(−i)^{n+1+k} L(n − 3k + ½, ½ − 3k)` (the substitution `ξ = −it` of the proof
of (b)). For every coefficient list `P = [c₀, c₁, …]`, `K = Σ_m c_m J(2m, k)` gives
`i K e^{iπ(1−2k)/4} = betaSum k P = q_k G_k`.

v3: beyond (cf. rem:lt-positivity, l. 8858; lem:sr-input, l. 7959)

v3-note: (R1), (R2), (S) for the loop periods, the substitution and the linearity of the
period are hypotheses. -/
theorem aSum_of_loops (L : ℤ → ℤ → ℂ)
    (hR1 : ∀ i j : ℤ, L i j = L i (j + 1) + L (i + 2) j)
    (hR2 : ∀ i j : ℤ, ((i : ℂ) + 3 / 2) * L i (j + 1) = 2 * ((j : ℂ) + 3 / 2) * L (i + 2) j)
    (hS : ∀ i j : ℤ, -1 ≤ i → -1 ≤ j → L i j = DetBetaContiguous.loopInt i j)
    (k : ℕ) (P : List ℚ) :
    I * (P.zipIdx.map fun cm : ℚ × ℕ ↦ (cm.1 : ℂ) * (cexp (-(Real.pi / 4 * I)) *
        (-I) ^ (2 * cm.2 + 1 + k) * L (2 * cm.2 - 3 * k) (-3 * k))).sum
      * cexp (Real.pi * (1 - 2 * k) / 4 * I) = ((qOf k P : ℝ) : ℂ) * (Gk k : ℂ) := by
  rw [← ofReal_mul, ← betaSum_eq_qOf, betaSum, ofReal_mul, ofReal_list_sum, List.map_map,
    ← List.sum_map_mul_left, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro cm _
  simp only [Function.comp_apply]
  rw [DetBetaContiguous.loop_eq_beta L hR1 hR2 hS]
  have eB : DetBetaContiguous.betaLM (2 * (cm.2 : ℤ) - 3 * k) (-3 * k)
      = DetTSystem.StokesB.Bq ((4 * (cm.2 : ℝ) - 6 * k + 3) / 4) ((3 - 6 * (k : ℝ)) / 2) := by
    unfold DetBetaContiguous.betaLM; congr 1 <;> push_cast <;> ring
  rw [eB]
  have hp := phase_eq cm.2 k
  push_cast
  linear_combination ((cm.1 : ℂ) *
    (DetTSystem.StokesB.Bq ((4 * (cm.2 : ℝ) - 6 * k + 3) / 4) ((3 - 6 * (k : ℝ)) / 2) : ℂ)) * hp


/-! ### The Riccati recursion for every `k` (arXiv v4, Lemma `lem:lt-beta`(a)) -/

/-- Evaluation of a coefficient list (constant term first).

v3: beyond (cf. lem:det-lg-coeff, l. 7144) -/
noncomputable def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * ev p x

@[simp] theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl

@[simp] theorem ev_cons (a : ℚ) (p : List ℚ) (x : ℝ) : ev (a :: p) x = a + x * ev p x := rfl

theorem ev_padd (p q : List ℚ) (x : ℝ) : ev (padd p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons a p ih =>
    cases q with
    | nil => simp [padd]
    | cons b q => simp only [padd, ev_cons, ih]; push_cast; ring

theorem ev_psmul (c : ℚ) (p : List ℚ) (x : ℝ) : ev (psmul c p) x = c * ev p x := by
  induction p with
  | nil => simp [psmul]
  | cons a p ih =>
    simp only [psmul, List.map_cons, ev_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem ev_pmul (p q : List ℚ) (x : ℝ) : ev (pmul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih => simp only [pmul, ev_padd, ev_psmul, ev_cons, ih]; push_cast; ring

theorem hasDerivAt_ev_aux (p : List ℚ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ y ^ (m + 1) * ev p y) (x ^ m * ev (pderivAux (m + 1) p) x) x := by
  induction p generalizing m with
  | nil =>
    simp only [ev_nil, mul_zero, pderivAux]
    exact hasDerivAt_const x 0
  | cons c p ih =>
    have h := ((hasDerivAt_pow (m + 1) x).const_mul (c : ℝ)).add (ih (m + 1))
    convert h using 1
    · funext y; simp only [ev_cons, Pi.add_apply]; ring
    · simp only [pderivAux, ev_cons, Nat.add_sub_cancel]; push_cast; ring

/-- `pderiv` is the derivative. -/
theorem hasDerivAt_ev (p : List ℚ) (x : ℝ) : HasDerivAt (ev p) (ev (pderiv p) x) x := by
  cases p with
  | nil =>
    have : ev [] = fun _ ↦ (0 : ℝ) := funext fun _ ↦ rfl
    rw [this]
    simpa [pderiv] using hasDerivAt_const x (0 : ℝ)
  | cons c q =>
    have h := (hasDerivAt_ev_aux q 0 x).const_add (c : ℝ)
    convert h using 1
    · funext y; simp
    · simp [pderiv]

theorem Ptable_succ (n : ℕ) : Ptable (n + 1) = Ptable n ++ [step (Ptable n) (n + 1)] := by
  simp only [Ptable, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem Ptable_length (n : ℕ) : (Ptable n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Ptable_succ, List.length_append, ih]; simp

/-- `P_k`, the `k`-th entry of `Ptable`.

v3: beyond (cf. lem:det-lg-coeff, l. 7144) -/
def Pk (k : ℕ) : List ℚ := (Ptable k).getD k []

theorem Ptable_getD {k n : ℕ} (h : k ≤ n) : (Ptable n).getD k [] = Pk k := by
  induction n with
  | zero => obtain rfl : k = 0 := by omega
            rfl
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with hk | hk
    · rw [Ptable_succ, List.getD_append _ _ _ _ (by rw [Ptable_length]; exact hk), ih (by omega)]
    · obtain rfl : k = n + 1 := by omega
      rfl

theorem Pk_zero : Pk 0 = [1] := rfl

theorem Pk_succ (n : ℕ) : Pk (n + 1) = step (Ptable n) (n + 1) := by
  unfold Pk
  rw [Ptable_succ, List.getD_append_right _ _ _ _ (by rw [Ptable_length])]
  simp [Ptable_length]

theorem ev_foldl_padd (F : ℕ → List ℚ) (L : List ℕ) (acc : List ℚ) (x : ℝ) :
    ev (L.foldl (fun acc j ↦ padd acc (F j)) acc) x = ev acc x + (L.map fun j ↦ ev (F j) x).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons j L ih => simp only [List.foldl_cons, ih, ev_padd, List.map_cons, List.sum_cons]; ring

theorem sum_range'_eq (g : ℕ → ℝ) (s n : ℕ) :
    ((List.range' s n).map g).sum = ∑ i ∈ Finset.range n, g (s + i) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, Finset.sum_range_succ', add_zero,
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring

/-- The convolution `Σ_{j=1}^{k−1} a_j a_{k−j}` as twice its first half plus the middle term,
as `conv` computes it. -/
theorem sym_sum (a : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Ico 1 k, a j * a (k - j)
      = 2 * ∑ i ∈ Finset.range ((k - 1) / 2), a (1 + i) * a (k - (1 + i))
        + (if k % 2 = 0 ∧ 2 ≤ k then a (k / 2) * a (k / 2) else 0) := by
  rw [Finset.sum_Ico_eq_sum_range]
  set G : ℕ → ℝ := fun i ↦ a (1 + i) * a (k - (1 + i)) with hG
  show ∑ i ∈ Finset.range (k - 1), G i = 2 * ∑ i ∈ Finset.range ((k - 1) / 2), G i + _
  obtain ⟨h, hh | hh⟩ := Nat.even_or_odd' (k - 1)
  · have hrefl : ∑ x ∈ Finset.range h, G (h + x) = ∑ x ∈ Finset.range h, G x := by
      rw [← Finset.sum_range_reflect G h]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_range] at hx
      simp only [hG]
      rw [show k - (1 + (h + x)) = h - x by omega, show 1 + (h - 1 - x) = h - x by omega,
        show k - (h - x) = 1 + (h + x) by omega]
      ring
    have hc : ¬ (k % 2 = 0 ∧ 2 ≤ k) := by omega
    simp only [hc, ↓reduceIte, add_zero]
    rw [hh, two_mul h, Finset.sum_range_add, hrefl, show (h + h) / 2 = h by omega]
    ring
  · have hrefl : ∑ x ∈ Finset.range h, G (h + 1 + x) = ∑ x ∈ Finset.range h, G x := by
      rw [← Finset.sum_range_reflect G h]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_range] at hx
      simp only [hG]
      rw [show k - (1 + (h + 1 + x)) = h - x by omega, show 1 + (h - 1 - x) = h - x by omega,
        show k - (h - x) = 1 + (h + 1 + x) by omega]
      ring
    have hmid : G h = a (k / 2) * a (k / 2) := by
      simp only [hG]
      rw [show 1 + h = k / 2 by omega, show k - k / 2 = k / 2 by omega]
    have hc : k % 2 = 0 ∧ 2 ≤ k := by omega
    simp only [hc, and_self, ↓reduceIte]
    have e2 : ∑ x ∈ Finset.range h, G (h + (x + 1)) = ∑ x ∈ Finset.range h, G (h + 1 + x) :=
      Finset.sum_congr rfl fun x _ ↦ by congr 1; ring
    rw [hh, show 2 * h + 1 = h + (h + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ',
      add_zero, e2, hrefl, hmid, show (h + (h + 1)) / 2 = h by omega]
    ring

/-- `conv t k` evaluates to `Σ_{j=1}^{k−1} t_j t_{k−j}`. -/
theorem ev_conv (t : List (List ℚ)) (k : ℕ) (x : ℝ) :
    ev (conv t k) x = ∑ j ∈ Finset.Ico 1 k, ev (t.getD j []) x * ev (t.getD (k - j) []) x := by
  rw [sym_sum (fun j ↦ ev (t.getD j []) x) k]
  simp only [conv, ev_padd, ev_psmul, ev_foldl_padd, ev_nil, zero_add, ev_pmul, Rat.cast_ofNat]
  rw [sum_range'_eq (fun j ↦ ev (t.getD j []) x * ev (t.getD (k - j) []) x)]
  split_ifs <;> simp [ev_pmul]

/-- **The recursion of `P_k`** (the computation `step`, evaluated):
`P_{n+1}(z) = −½[2z(1 + z)P_n′(z) − ((3(n+1) − 4)/2)(1 + 3z)P_n(z) + Σ_{j=1}^{n} P_j(z)P_{n+1−j}(z)]`.

v3: beyond (cf. lem:det-lg-coeff, l. 7144) -/
theorem ev_Pk_succ (n : ℕ) (z : ℝ) :
    ev (Pk (n + 1)) z = -1 / 2 * (2 * (z + z ^ 2) * ev (pderiv (Pk n)) z
      - (3 * ((n : ℝ) + 1) - 4) / 2 * (1 + 3 * z) * ev (Pk n) z
      + ∑ j ∈ Finset.Ico 1 (n + 1), ev (Pk j) z * ev (Pk (n + 1 - j)) z) := by
  rw [Pk_succ]
  unfold step
  simp only [ev_psmul, ev_padd, ev_pmul, ev_conv, ev_cons, ev_nil, Nat.add_sub_cancel]
  rw [Ptable_getD (le_refl n)]
  have hsum : ∑ j ∈ Finset.Ico 1 (n + 1),
      ev ((Ptable n).getD j []) z * ev ((Ptable n).getD (n + 1 - j) []) z
      = ∑ j ∈ Finset.Ico 1 (n + 1), ev (Pk j) z * ev (Pk (n + 1 - j)) z := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Ptable_getD (by omega), Ptable_getD (by omega)]
  rw [hsum]
  push_cast
  ring

/-- `p_k(ξ) = P_k(ξ²)`.

v3: beyond (cf. lem:det-lg-coeff, l. 7144) -/
noncomputable def pk (k : ℕ) (ξ : ℝ) : ℝ := ev (Pk k) (ξ ^ 2)

/-- `f = ξ³ + ξ`. -/
noncomputable def fξ (ξ : ℝ) : ℝ := ξ ^ 3 + ξ

/-- `S_k = p_k f^{(1−3k)/2}`, on `ξ > 0`.

v3: beyond (cf. lem:det-lg-coeff, l. 7144) -/
noncomputable def S (k : ℕ) (ξ : ℝ) : ℝ := pk k ξ * fξ ξ ^ ((1 - 3 * (k : ℝ)) / 2)

theorem hasDerivAt_pk (k : ℕ) (ξ : ℝ) :
    HasDerivAt (pk k) (2 * ξ * ev (pderiv (Pk k)) (ξ ^ 2)) ξ := by
  have h := (hasDerivAt_ev (Pk k) (ξ ^ 2)).comp ξ (hasDerivAt_pow 2 ξ)
  exact h.congr_deriv (by simp; ring)

/-- **The recursion of Lemma `lem:lt-beta`(a)** for `p_k(ξ) = P_k(ξ²)`, every `k ≥ 1`:
`p_k = −½[p_{k−1}′f − ((3k − 4)/2)p_{k−1}f′ + Σ_{j=1}^{k−1}p_jp_{k−j}]`. So the `P_k` computed by
`Ptable` are the paper's `p_k` (in the variable `z = ξ²`; `p_k` is even), for every `k`.

v3: beyond (cf. lem:det-lg-coeff, l. 7144) -/
theorem pk_rec (n : ℕ) (ξ : ℝ) :
    pk (n + 1) ξ = -1 / 2 * (deriv (pk n) ξ * fξ ξ
      - (3 * ((n : ℝ) + 1) - 4) / 2 * pk n ξ * (3 * ξ ^ 2 + 1)
      + ∑ j ∈ Finset.Ico 1 (n + 1), pk j ξ * pk (n + 1 - j) ξ) := by
  rw [(hasDerivAt_pk n ξ).deriv]
  unfold pk fξ
  rw [ev_Pk_succ]
  ring

theorem fξ_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < fξ ξ := by unfold fξ; positivity

theorem S_zero (ξ : ℝ) : S 0 ξ = √(fξ ξ) := by
  unfold S pk
  rw [Pk_zero, Real.sqrt_eq_rpow]
  simp only [ev_cons, ev_nil, Rat.cast_one, mul_zero, add_zero, one_mul, Nat.cast_zero]
  norm_num

/-- **The Riccati recursion** (Lemma `lem:lt-beta`(a), every `k`): on `ξ > 0`, the functions
`S_k = p_k f^{(1−3k)/2}` satisfy `S₀ = √f` and
`2S₀S_k = −S_{k−1}′ − Σ_{j=1}^{k−1}S_jS_{k−j}` for `k ≥ 1`.

v3: beyond (cf. lem:det-lg-coeff, l. 7144) -/
theorem riccati_S (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    2 * S 0 ξ * S (n + 1) ξ
      = -deriv (S n) ξ - ∑ j ∈ Finset.Ico 1 (n + 1), S j ξ * S (n + 1 - j) ξ := by
  have hf := fξ_pos hξ
  have hfd : HasDerivAt fξ (3 * ξ ^ 2 + 1) ξ := by
    have := (hasDerivAt_pow 3 ξ).add (hasDerivAt_id ξ)
    exact this.congr_deriv (by simp)
  set e : ℝ := (1 - 3 * (n : ℝ)) / 2 with he
  have hdS : HasDerivAt (S n) (2 * ξ * ev (pderiv (Pk n)) (ξ ^ 2) * fξ ξ ^ e
      + pk n ξ * ((3 * ξ ^ 2 + 1) * e * fξ ξ ^ (e - 1))) ξ :=
    (hasDerivAt_pk n ξ).mul (hfd.rpow_const (Or.inl hf.ne'))
  rw [hdS.deriv]
  set E : ℝ := (-1 - 3 * (n : ℝ)) / 2 with hE
  have hE1 : fξ ξ ^ e = fξ ξ ^ E * fξ ξ := by
    rw [show e = E + 1 by rw [he, hE]; ring, Real.rpow_add hf, Real.rpow_one]
  have hE2 : fξ ξ ^ (e - 1) = fξ ξ ^ E := by congr 1; rw [he, hE]; ring
  have hS0 : 2 * S 0 ξ * S (n + 1) ξ = 2 * (pk (n + 1) ξ * fξ ξ ^ E) := by
    rw [S_zero ξ, Real.sqrt_eq_rpow]
    unfold S
    have : fξ ξ ^ (1 / 2 : ℝ) * fξ ξ ^ ((1 - 3 * ((n + 1 : ℕ) : ℝ)) / 2) = fξ ξ ^ E := by
      rw [← Real.rpow_add hf]; congr 1; rw [hE]; push_cast; ring
    rw [← this]; ring
  have hSS : ∀ j ∈ Finset.Ico 1 (n + 1),
      S j ξ * S (n + 1 - j) ξ = pk j ξ * pk (n + 1 - j) ξ * fξ ξ ^ E := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    unfold S
    have : fξ ξ ^ ((1 - 3 * (j : ℝ)) / 2) * fξ ξ ^ ((1 - 3 * ((n + 1 - j : ℕ) : ℝ)) / 2)
        = fξ ξ ^ E := by
      rw [← Real.rpow_add hf]; congr 1; rw [hE, Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; ring
  rw [Finset.sum_congr rfl hSS, ← Finset.sum_mul, hS0, hE1, hE2, pk_rec n ξ,
    (hasDerivAt_pk n ξ).deriv, he]
  ring

/-- **Uniqueness**: the Riccati recursion with `s₀ = √f` determines the `s_k` on `ξ > 0`; so the
Riccati coefficients of Lemma `lem:lt-beta`(a) are `s_k = p_k f^{(1−3k)/2}` for every `k`, with
`p_k(ξ) = P_k(ξ²)` and `P_k` the polynomials of `Ptable`.

v3: beyond (cf. lem:det-lg-coeff, l. 7144) -/
theorem riccati_unique (s : ℕ → ℝ → ℝ) (h0 : ∀ ξ, 0 < ξ → s 0 ξ = √(fξ ξ))
    (hrec : ∀ n ξ, 0 < ξ → 2 * s 0 ξ * s (n + 1) ξ
      = -deriv (s n) ξ - ∑ j ∈ Finset.Ico 1 (n + 1), s j ξ * s (n + 1 - j) ξ) :
    ∀ k ξ, 0 < ξ → s k ξ = S k ξ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ξ hξ
    cases k with
    | zero => rw [h0 ξ hξ, S_zero ξ]
    | succ n =>
      have hf := fξ_pos hξ
      have hd : deriv (s n) ξ = deriv (S n) ξ := by
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [Ioi_mem_nhds hξ] with y hy using ih n (Nat.lt_succ_self n) y hy
      have hsum : ∑ j ∈ Finset.Ico 1 (n + 1), s j ξ * s (n + 1 - j) ξ
          = ∑ j ∈ Finset.Ico 1 (n + 1), S j ξ * S (n + 1 - j) ξ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [ih j (by omega) ξ hξ, ih (n + 1 - j) (by omega) ξ hξ]
      have h1 := hrec n ξ hξ
      rw [hd, hsum, ← riccati_S n hξ, h0 ξ hξ, S_zero ξ] at h1
      have hs : (2 : ℝ) * √(fξ ξ) ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hf).ne'
      exact mul_left_cancel₀ hs h1

theorem ev_eq_sum_aux (p : List ℚ) (x : ℝ) (n : ℕ) :
    ((p.zipIdx n).map fun cm : ℚ × ℕ ↦ (cm.1 : ℝ) * x ^ cm.2).sum = x ^ n * ev p x := by
  induction p generalizing n with
  | nil => simp
  | cons a p ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]
    simp only [ev_cons]
    ring

/-- `s_{2k} = p_{2k} f^{−3k}√f = Σ_m c_{k,m} ξ^{2m} f^{−3k}√f`, `P_{2k} = Σ_m c_{k,m} z^m`: the
integrand of `K_{2k}` as a combination of the monomial differentials of Lemma `lem:lt-beta`(b).

v3: beyond (cf. lem:det-lg-coeff, l. 7144) -/
theorem S_even_eq_sum (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    S (2 * k) ξ = ((Pk (2 * k)).zipIdx.map fun cm : ℚ × ℕ ↦
      (cm.1 : ℝ) * (ξ ^ (2 * cm.2) * fξ ξ ^ (-(3 * (k : ℝ))) * √(fξ ξ))).sum := by
  have hf := fξ_pos hξ
  have h := ev_eq_sum_aux (Pk (2 * k)) (ξ ^ 2) 0
  simp only [pow_zero, one_mul] at h
  have e : ∀ cm : ℚ × ℕ, (cm.1 : ℝ) * (ξ ^ (2 * cm.2) * fξ ξ ^ (-(3 * (k : ℝ))) * √(fξ ξ))
      = (cm.1 : ℝ) * (ξ ^ 2) ^ cm.2 * (fξ ξ ^ (-(3 * (k : ℝ))) * √(fξ ξ)) := fun cm ↦ by
    rw [← pow_mul]; ring
  simp_rw [e]
  rw [List.sum_map_mul_right, h]
  unfold S pk
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hf]
  congr 2
  push_cast
  ring

/-- `q_k > 0` for `1 ≤ k ≤ 12`, with `P_{2k} = Pk (2k)`. -/
theorem betaSum_Pk_pos {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 12) : 0 < betaSum k (Pk (2 * k)) := by
  rw [← Ptable_getD (n := 24) (by omega)]
  exact betaSum_pos hk1 hk

open Complex in
/-- **`𝖺_k > 0` for `k ≤ 12` from the contour part of Lemma `lem:lt-beta`(b)**: with
`P_{2k} = Σ_m c_{k,m} z^m` from the recursion and the loop periods `L` as in `aSum_of_loops`,
`i K_{2k} e^{iπ(1−2k)/4}`, `K_{2k} = Σ_m c_{k,m} J(2m, k)`, is the positive real `q_k G_k`.

v3: beyond (cf. rem:lt-positivity, l. 8858)

v3-note: (R1), (R2), (S) for the loop periods, the substitution and the linearity of the
period are hypotheses. -/
theorem a_pos_of_loops (L : ℤ → ℤ → ℂ)
    (hR1 : ∀ i j : ℤ, L i j = L i (j + 1) + L (i + 2) j)
    (hR2 : ∀ i j : ℤ, ((i : ℂ) + 3 / 2) * L i (j + 1) = 2 * ((j : ℂ) + 3 / 2) * L (i + 2) j)
    (hS : ∀ i j : ℤ, -1 ≤ i → -1 ≤ j → L i j = DetBetaContiguous.loopInt i j)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 12) :
    ∃ a : ℝ, 0 < a ∧ I * ((Pk (2 * k)).zipIdx.map fun cm : ℚ × ℕ ↦ (cm.1 : ℂ) *
        (cexp (-(Real.pi / 4 * I)) * (-I) ^ (2 * cm.2 + 1 + k) * L (2 * cm.2 - 3 * k) (-3 * k))).sum
      * cexp (Real.pi * (1 - 2 * k) / 4 * I) = a := by
  refine ⟨betaSum k (Pk (2 * k)), betaSum_Pk_pos hk1 hk, ?_⟩
  rw [aSum_of_loops L hR1 hR2 hS, betaSum_eq_qOf, ofReal_mul]


/-! ### Log-convex sequences and their least terms -/

/-- A positive sequence with `b_{k+1}² ≤ b_k b_{k+2}`. -/
structure LogConvex (b : ℕ → ℝ) : Prop where
  pos : ∀ k, 0 < b k
  sq_le : ∀ k, b (k + 1) ^ 2 ≤ b k * b (k + 2)

theorem LogConvex.ratio_le {b : ℕ → ℝ} (h : LogConvex b) (k : ℕ) :
    b (k + 1) / b k ≤ b (k + 2) / b (k + 1) := by
  have h0 := h.pos k
  have h1 := h.pos (k + 1)
  rw [div_le_div_iff₀ h0 h1]
  nlinarith [h.sq_le k]

theorem LogConvex.ratio_mono {b : ℕ → ℝ} (h : LogConvex b) :
    Monotone (fun k ↦ b (k + 1) / b k) :=
  monotone_nat_of_le_succ (fun k ↦ h.ratio_le k)

/-- After an ascent `b_j < b_{j+1}`, the sequence increases strictly. -/
theorem LogConvex.ascent_persist {b : ℕ → ℝ} (h : LogConvex b) {j k : ℕ} (hjk : j ≤ k)
    (hj : b j < b (j + 1)) : b k < b (k + 1) := by
  have hr : 1 < b (j + 1) / b j := by rw [one_lt_div (h.pos j)]; exact hj
  have hm := h.ratio_mono hjk
  simp only at hm
  have : 1 < b (k + 1) / b k := lt_of_lt_of_le hr hm
  rwa [one_lt_div (h.pos k)] at this

/-- Non-ascent `b_{k+1} ≤ b_k` propagates downwards. -/
theorem LogConvex.descent_back {b : ℕ → ℝ} (h : LogConvex b) {j k : ℕ} (hjk : j ≤ k)
    (hk : b (k + 1) ≤ b k) : b (j + 1) ≤ b j := by
  by_contra hc
  exact absurd (h.ascent_persist hjk (lt_of_not_ge hc)) (not_lt.mpr hk)

/-- The least term: if `k*` is an ascent (`b_{k*} < b_{k*+1}`) and no `j < k*` is, then
`b_{k*} ≤ b_k` for every `k`, and `b_{k*} < b_k` for every `k > k*`. -/
theorem LogConvex.least_term {b : ℕ → ℝ} (h : LogConvex b) {ks : ℕ}
    (hasc : b ks < b (ks + 1)) (hfirst : ∀ j < ks, b (j + 1) ≤ b j) :
    (∀ k, b ks ≤ b k) ∧ ∀ k, ks < k → b ks < b k := by
  have up : ∀ n, b ks < b (ks + n + 1) := by
    intro n
    induction n with
    | zero => simpa using hasc
    | succ n ih =>
      have := h.ascent_persist (j := ks) (k := ks + n + 1) (by omega) hasc
      exact ih.trans (by simpa [Nat.add_assoc] using this)
  have down : ∀ n, n ≤ ks → b ks ≤ b (ks - n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := hfirst (ks - (n + 1)) (by omega)
      have e : ks - (n + 1) + 1 = ks - n := by omega
      rw [e] at h1
      exact (ih (by omega)).trans h1
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rcases le_or_gt k ks with hk | hk
    · simpa [Nat.sub_sub_self hk] using down (ks - k) (Nat.sub_le _ _)
    · obtain ⟨n, rfl⟩ : ∃ n, k = ks + n + 1 := ⟨k - ks - 1, by omega⟩
      exact (up n).le
  · obtain ⟨n, rfl⟩ : ∃ n, k = ks + n + 1 := ⟨k - ks - 1, by omega⟩
    exact up n

/-- Multiplying by a geometric sequence preserves log-convexity: `t_k = b_k v^{−2k}`. -/
theorem LogConvex.mul_geom {b : ℕ → ℝ} (h : LogConvex b) {c : ℝ} (hc : 0 < c) :
    LogConvex (fun k ↦ b k * c ^ k) where
  pos k := mul_pos (h.pos k) (pow_pos hc k)
  sq_le k := by
    have e1 : (b (k + 1) * c ^ (k + 1)) ^ 2 = b (k + 1) ^ 2 * c ^ (2 * k + 2) := by ring
    have e2 : b k * c ^ k * (b (k + 2) * c ^ (k + 2)) = b k * b (k + 2) * c ^ (2 * k + 2) := by
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (h.sq_le k) (pow_pos hc _).le

/-! ### Moments of a positive weight -/

/-- Cauchy–Schwarz for even moments: with `m_k = ∫ x^{2k} w`, `m_{k+1}² ≤ m_k m_{k+2}`. -/
theorem moment_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {x w : α → ℝ}
    (hw : ∀ r, 0 ≤ w r) (hint : ∀ k : ℕ, Integrable (fun r ↦ x r ^ (2 * k) * w r) μ) (k : ℕ) :
    (∫ r, x r ^ (2 * (k + 1)) * w r ∂μ) ^ 2 ≤
      (∫ r, x r ^ (2 * k) * w r ∂μ) * ∫ r, x r ^ (2 * (k + 2)) * w r ∂μ := by
  set A := ∫ r, x r ^ (2 * k) * w r ∂μ
  set B := ∫ r, x r ^ (2 * (k + 1)) * w r ∂μ
  set C := ∫ r, x r ^ (2 * (k + 2)) * w r ∂μ
  have hq : ∀ t : ℝ, 0 ≤ C * (t * t) + (-2 * B) * t + A := by
    intro t
    have hpt : ∀ r, x r ^ (2 * k) * (t * x r ^ 2 - 1) ^ 2 * w r =
        t * t * (x r ^ (2 * (k + 2)) * w r) + (-2 * t) * (x r ^ (2 * (k + 1)) * w r) +
          x r ^ (2 * k) * w r := by
      intro r; ring
    have hI : ∫ r, x r ^ (2 * k) * (t * x r ^ 2 - 1) ^ 2 * w r ∂μ =
        t * t * C + (-2 * t) * B + A := by
      simp_rw [hpt]
      have hf1 : Integrable (fun r ↦ t * t * (x r ^ (2 * (k + 2)) * w r)) μ :=
        (hint (k + 2)).const_mul _
      have hf2 : Integrable (fun r ↦ (-2 * t) * (x r ^ (2 * (k + 1)) * w r)) μ :=
        (hint (k + 1)).const_mul _
      have hf12 : Integrable (fun r ↦ t * t * (x r ^ (2 * (k + 2)) * w r) +
          (-2 * t) * (x r ^ (2 * (k + 1)) * w r)) μ := hf1.add hf2
      rw [integral_add hf12 (hint k), integral_add hf1 hf2, integral_const_mul,
        integral_const_mul]
    have h0 : 0 ≤ ∫ r, x r ^ (2 * k) * (t * x r ^ 2 - 1) ^ 2 * w r ∂μ :=
      integral_nonneg fun r ↦ mul_nonneg (mul_nonneg ((even_two_mul k).pow_nonneg _) (sq_nonneg _)) (hw r)
    linarith
  have := discrim_le_zero hq
  rw [discrim] at this
  nlinarith [this]

/-- The integral identity behind `moment_sq_le`: `∫ x^{2k}(t x² − 1)² w = t² m_{k+2} − 2t m_{k+1} + m_k`,
and the integrand is integrable. -/
theorem moment_quad {α : Type*} [MeasurableSpace α] {μ : Measure α} {x w : α → ℝ}
    (hint : ∀ k : ℕ, Integrable (fun r ↦ x r ^ (2 * k) * w r) μ) (k : ℕ) (t : ℝ) :
    Integrable (fun r ↦ x r ^ (2 * k) * (t * x r ^ 2 - 1) ^ 2 * w r) μ ∧
    ∫ r, x r ^ (2 * k) * (t * x r ^ 2 - 1) ^ 2 * w r ∂μ =
      (∫ r, x r ^ (2 * (k + 2)) * w r ∂μ) * (t * t) +
        (-2 * ∫ r, x r ^ (2 * (k + 1)) * w r ∂μ) * t + ∫ r, x r ^ (2 * k) * w r ∂μ := by
  have hpt : (fun r ↦ x r ^ (2 * k) * (t * x r ^ 2 - 1) ^ 2 * w r) = fun r ↦
      t * t * (x r ^ (2 * (k + 2)) * w r) + (-2 * t) * (x r ^ (2 * (k + 1)) * w r) +
        x r ^ (2 * k) * w r := by
    funext r; ring
  have hf1 : Integrable (fun r ↦ t * t * (x r ^ (2 * (k + 2)) * w r)) μ :=
    (hint (k + 2)).const_mul _
  have hf2 : Integrable (fun r ↦ (-2 * t) * (x r ^ (2 * (k + 1)) * w r)) μ :=
    (hint (k + 1)).const_mul _
  have hf12 : Integrable (fun r ↦ t * t * (x r ^ (2 * (k + 2)) * w r) +
      (-2 * t) * (x r ^ (2 * (k + 1)) * w r)) μ := hf1.add hf2
  rw [hpt]
  refine ⟨hf12.add (hint k), ?_⟩
  rw [integral_add hf12 (hint k), integral_add hf1 hf2, integral_const_mul,
    integral_const_mul]
  ring

/-- **Strict Cauchy–Schwarz for even moments** (strict log-convexity, the moment proposition (c)): `m_{k+1}² < m_k m_{k+2}` if `m_{k+2} > 0` and, for every `t`, the
weight `x^{2k}(t x² − 1)² w` is non-zero on a set of positive measure (that is, `x²` is not
a.e. constant on the support of `x^{2k} w`). -/
theorem moment_sq_lt {α : Type*} [MeasurableSpace α] {μ : Measure α} {x w : α → ℝ}
    (hw : ∀ r, 0 ≤ w r) (hint : ∀ k : ℕ, Integrable (fun r ↦ x r ^ (2 * k) * w r) μ) (k : ℕ)
    (hsupp : ∀ t : ℝ,
      0 < μ (Function.support fun r ↦ x r ^ (2 * k) * (t * x r ^ 2 - 1) ^ 2 * w r))
    (hC : 0 < ∫ r, x r ^ (2 * (k + 2)) * w r ∂μ) :
    (∫ r, x r ^ (2 * (k + 1)) * w r ∂μ) ^ 2 <
      (∫ r, x r ^ (2 * k) * w r ∂μ) * ∫ r, x r ^ (2 * (k + 2)) * w r ∂μ := by
  have hq : ∀ t : ℝ, 0 < (∫ r, x r ^ (2 * (k + 2)) * w r ∂μ) * (t * t) +
      (-2 * ∫ r, x r ^ (2 * (k + 1)) * w r ∂μ) * t + ∫ r, x r ^ (2 * k) * w r ∂μ := by
    intro t
    obtain ⟨hI, hval⟩ := moment_quad hint k t
    rw [← hval, integral_pos_iff_support_of_nonneg
      (fun r ↦ mul_nonneg (mul_nonneg ((even_two_mul k).pow_nonneg _) (sq_nonneg _)) (hw r)) hI]
    exact hsupp t
  have := discrim_lt_zero hC.ne' hq
  rw [discrim] at this
  nlinarith [this]

/-- The weight `r^{2k}(t r² − 1)² w(r)` is positive on `(0, 1/(|t| + 1))` if `w > 0` there. -/
theorem quad_weight_pos {w : ℝ → ℝ} (hwpos : ∀ r, 0 < r → 0 < w r) (k : ℕ) (t : ℝ) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (1 / (|t| + 1))) : 0 < r ^ (2 * k) * (t * r ^ 2 - 1) ^ 2 * w r := by
  obtain ⟨h0, h1⟩ := hr
  have ht : 0 < |t| + 1 := by positivity
  have h2 : r * (|t| + 1) < 1 := by rwa [lt_div_iff₀ ht] at h1
  have hr1 : r < 1 := by nlinarith [abs_nonneg t]
  have h3 : t * r ^ 2 < 1 := by
    nlinarith [le_abs_self t, abs_nonneg t, mul_pos h0 h0, mul_le_mul_of_nonneg_left hr1.le h0.le]
  have h4 : 0 < (t * r ^ 2 - 1) ^ 2 := by
    have : t * r ^ 2 - 1 ≠ 0 := by linarith
    positivity
  exact mul_pos (mul_pos (pow_pos h0 _) h4) (hwpos r h0)

theorem restrict_Ioi_Ioo_pos {ε : ℝ} (hε : 0 < ε) :
    0 < volume.restrict (Set.Ioi (0 : ℝ)) (Set.Ioo 0 ε) := by
  rw [Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self, Real.volume_Ioo]
  simpa using hε

/-- **Strict log-convexity of the moments on `(0, ∞)`**: for `w ≥ 0` with `w > 0` on `(0, ∞)`
and all even moments `m_k = ∫₀^∞ r^{2k} w(r) dr` finite, `m_{k+1}² < m_k m_{k+2}`. With
`w(r) = log|d(r^{4/5}e^{iπ/5})|²` and `m_{k−1} = π a_k` this is the strict log-convexity of
the moment proposition (c). -/
theorem moment_sq_lt_Ioi {w : ℝ → ℝ} (hw : ∀ r, 0 ≤ w r) (hwpos : ∀ r, 0 < r → 0 < w r)
    (hint : ∀ k : ℕ, Integrable (fun r ↦ r ^ (2 * k) * w r) (volume.restrict (Set.Ioi 0)))
    (k : ℕ) :
    (∫ r in Set.Ioi 0, r ^ (2 * (k + 1)) * w r) ^ 2 <
      (∫ r in Set.Ioi 0, r ^ (2 * k) * w r) * ∫ r in Set.Ioi 0, r ^ (2 * (k + 2)) * w r := by
  refine moment_sq_lt (x := id) hw hint k (fun t ↦ ?_) ?_
  · refine lt_of_lt_of_le (restrict_Ioi_Ioo_pos (ε := 1 / (|t| + 1)) (by positivity))
      (measure_mono fun r hr ↦ ?_)
    exact (quad_weight_pos hwpos k t hr).ne'
  · show 0 < ∫ r in Set.Ioi 0, r ^ (2 * (k + 2)) * w r
    rw [integral_pos_iff_support_of_nonneg
      (fun r ↦ mul_nonneg ((even_two_mul (k + 2)).pow_nonneg _) (hw r)) (hint (k + 2))]
    refine lt_of_lt_of_le (restrict_Ioi_Ioo_pos one_pos) (measure_mono fun r hr ↦ ?_)
    exact (mul_pos (pow_pos hr.1 _) (hwpos r hr.1)).ne'

/-- The even moments of a weight positive on `(0, ∞)` form a (positive) log-convex sequence, so
`LogConvex.least_term` applies to `m_k v^{−2k}` (`LogConvex.mul_geom`). -/
theorem moments_logConvex_Ioi {w : ℝ → ℝ} (hw : ∀ r, 0 ≤ w r) (hwpos : ∀ r, 0 < r → 0 < w r)
    (hint : ∀ k : ℕ, Integrable (fun r ↦ r ^ (2 * k) * w r) (volume.restrict (Set.Ioi 0))) :
    LogConvex (fun k ↦ ∫ r in Set.Ioi 0, r ^ (2 * k) * w r) where
  pos k := by
    rw [integral_pos_iff_support_of_nonneg
      (fun r ↦ mul_nonneg ((even_two_mul k).pow_nonneg _) (hw r)) (hint k)]
    exact lt_of_lt_of_le (restrict_Ioi_Ioo_pos one_pos) (measure_mono fun r hr ↦
      (mul_pos (pow_pos hr.1 _) (hwpos r hr.1)).ne')
  sq_le k := (moment_sq_lt_Ioi hw hwpos hint k).le

end K3Atoms.DetPositivityExact
