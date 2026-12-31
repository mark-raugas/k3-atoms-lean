module

public import Mathlib

/-!
# The least-term remainder on the Stokes ray: the elementary parts

Supports, in arXiv:2608.12191 (v3), §`subsec:lg-leastterm`: the algebra of
Lemma `lem:lt-median`, the formula for `R_N` at the start of the proof of Theorem `thm:lt-ray`,
and the least-term arithmetic of Theorem `thm:lt-ray`(iv). The analytic inputs (the splitting
of Lemma `lem:lt-split`, the terminant asymptotics of Lemma `lem:lt-laplace`, and
Theorem `thm:lt-ray`(i)–(iii)) are hypotheses.

* `partial_fraction`: for even `M = 2m`,
  `1/(λ−s) + 1/(λ+s) − ∑_{j<m} 2s^{2j}/λ^{2j+1} = (s/λ)^{2m} · 2λ/(λ² − s²)`
  (proof of Lemma `lem:lt-median`); `subst_q`: under `s = λq` the kernel becomes
  `q^M · 2/(1 − q²)` (the terminant `𝒯_M` of eq. `eq:lt-V`);
* `R_eq`: with `log D − κ₀ − Z₀(γ₋) = −iC₊`, `C₋ = conj C₊` and `Z_{2k}(γ₋) = −i a_k v^{1−2k}`,
  `R_N = −(½(C₊ + C₋) − ∑_{1≤k<N} a_k v^{1−2k})`;
* `leastTerm_window`: if the ratio `r_k = a_{k+1}/(a_k v²)` is within relative error
  `η ≤ 1/(4Λ²)` of `2k(2k−1)/Λ²`, the first `k ≥ Λ/4` with `r_k > 1` has
  `M = 2k ∈ (Λ + ½, Λ + 5/2 + 3/(8Λ)]`, i.e. `ρ = M − Λ ∈ (½, 5/2] + O(Λ⁻¹)`;
* `no_early_ascent`: if all `a_k > 0`, no `k < Λ/4` has ratio `> 1` (the bound
  `C₀β²k₀²Λ⁻²` for `k < k₀`, the large-order bound for `k₀ ≤ k < Λ/4`) (arXiv v4);
* `leastTerm_bounds`: with (iii) in the form `R/e^X = (ρ − 1/6 + E)/√(2πΛ)`, `|E| ≤ ε`, this
  gives `(1/3 − ε)/√(2πΛ) < R/e^X ≤ (7/3 + 3/(8Λ) + ε)/√(2πΛ)`.
-/

@[expose] public section

open Complex Finset
open scoped Real

namespace K3Atoms.DetLeastTerm

/-- **The partial-fraction identity** of the proof of Lemma `lem:lt-median` (`M = 2m`).

v3: beyond (cf. lem:lt-median, l. 8509) -/
theorem partial_fraction {l s : ℂ} (hl : l ≠ 0) (hls : l ^ 2 - s ^ 2 ≠ 0) (m : ℕ) :
    1 / (l - s) + 1 / (l + s) - ∑ j ∈ range m, 2 * s ^ (2 * j) / l ^ (2 * j + 1) =
      (s / l) ^ (2 * m) * (2 * l / (l ^ 2 - s ^ 2)) := by
  have h1 : l - s ≠ 0 := fun h ↦ hls (by linear_combination (l + s) * h)
  have h2 : l + s ≠ 0 := fun h ↦ hls (by linear_combination (l - s) * h)
  induction m with
  | zero => simp; field_simp; ring
  | succ m ih =>
    rw [sum_range_succ, ← sub_sub, ih, div_pow, div_pow]
    field_simp
    ring

/-- **The substitution `s = λq`**: `(s/λ)^M · 2λ/(λ² − s²) · λ = q^M · 2/(1 − q²)`.

v3: beyond (cf. lem:lt-median, l. 8509) -/
theorem subst_q {l q : ℂ} (hl : l ≠ 0) (hq : 1 - q ^ 2 ≠ 0) (M : ℕ) :
    (l * q / l) ^ M * (2 * l / (l ^ 2 - (l * q) ^ 2)) * l = q ^ M * (2 / (1 - q ^ 2)) := by
  have : l ^ 2 - (l * q) ^ 2 = l ^ 2 * (1 - q ^ 2) := by ring
  rw [this, mul_div_cancel_left₀ _ hl]
  field_simp

/-- **`R_N` from the lateral Laplace integrals** (proof of Theorem `thm:lt-ray`): if
`log D − κ₀ − Z₀(γ₋) = −iC₊` and the terms are `Z_{2k}(γ₋) = −i w_k` with `w_k = a_k v^{1−2k}`
real, then `Im(log D − κ₀ − ∑_{k<N} Z_{2k}) = −(½(C₊ + conj C₊) − ∑_{1≤k<N} w_k)`, the real
number `½(C₊ + C₋)` being the median sum.

v3: beyond (cf. thm:lt-ray, l. 8686) -/
theorem R_eq {L Cp : ℂ} {w : ℕ → ℝ} {N : ℕ} (hL : L = -I * Cp) :
    (L - ∑ k ∈ Ico 1 N, -I * (w k : ℂ)).im =
      -(((Cp + (starRingEnd ℂ) Cp) / 2).re - ∑ k ∈ Ico 1 N, w k) := by
  subst hL
  simp [im_sum, conj_re]
  ring

/-- **The least-term window** (Theorem `thm:lt-ray`(iv)): if `r_j` is within relative error
`η ≤ 1/(4Λ²)` of `q_j = 2j(2j−1)/Λ²`, and `k` is the first index `≥ Λ/4` with `r_k > 1`, then
`Λ + ½ < 2k ≤ Λ + 5/2 + 3/(8Λ)`: `ρ = 2k − Λ ∈ (½, 5/2] + O(Λ⁻¹)`. (By
Cor. `cor:sr-largeorder`, `r_k = q_k(1 + O(k⁻²))`, so `η = O(Λ⁻²)`.)

v3: beyond (cf. thm:lt-ray, l. 8686) -/
theorem leastTerm_window {Λ η : ℝ} (hΛ : 1 ≤ Λ) (hη0 : 0 ≤ η) (hη : η * Λ ^ 2 ≤ 1 / 4)
    {r : ℕ → ℝ} (hr : ∀ j : ℕ, |r j - 2 * j * (2 * j - 1) / Λ ^ 2| ≤
      η * (2 * j * (2 * j - 1) / Λ ^ 2))
    {k : ℕ} (hkΛ : Λ / 4 ≤ k) (hk : 1 < r k) (hmin : ∀ j : ℕ, Λ / 4 ≤ j → j < k → r j ≤ 1) :
    Λ + 1 / 2 < 2 * (k : ℝ) ∧ 2 * (k : ℝ) ≤ Λ + 5 / 2 + 3 / (8 * Λ) := by
  have hΛ0 : 0 < Λ := by linarith
  have hΛ2 : 0 < Λ ^ 2 := by positivity
  have hη4 : η ≤ 1 / 4 := by nlinarith
  have hk1 : (1 : ℝ) ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hkΛ; linarith
    · exact_mod_cast h0
  constructor
  · have h := (abs_le.mp (hr k)).2
    set q := 2 * (k : ℝ) * (2 * k - 1) / Λ ^ 2 with hq
    have hq0 : 0 ≤ q := by rw [hq]; apply div_nonneg _ hΛ2.le; nlinarith
    have h1 : 1 - η < q := by nlinarith
    have h2 : Λ ^ 2 - η * Λ ^ 2 < 2 * k * (2 * k - 1) := by
      rw [hq, lt_div_iff₀ hΛ2] at h1; linarith
    nlinarith
  · rcases lt_or_ge ((k : ℝ) - 1) (Λ / 4) with hlt | hge
    · linarith [show 0 < 3 / (8 * Λ) by positivity]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
        have : 1 ≤ k := by exact_mod_cast hk1
        omega⟩
      push_cast at hge ⊢
      have hj := hmin j (by linarith) (by omega)
      have h := (abs_le.mp (hr j)).1
      set q := 2 * (j : ℝ) * (2 * j - 1) / Λ ^ 2 with hq
      have h1 : (1 - η) * q ≤ 1 := by linarith
      have hj1 : (1 : ℝ) ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; simp at hge; linarith
        · exact_mod_cast h0
      have hq0 : 0 ≤ q := by
        rw [hq]; apply div_nonneg _ hΛ2.le
        nlinarith
      have h2 : q ≤ 1 + 2 * η := by nlinarith
      have h3 : 2 * (j : ℝ) * (2 * j - 1) ≤ Λ ^ 2 + 1 / 2 := by
        have h2' : 2 * (j : ℝ) * (2 * j - 1) / Λ ^ 2 ≤ 1 + 2 * η := h2
        rw [div_le_iff₀ hΛ2] at h2'
        nlinarith
      set t := 3 / (8 * Λ) with ht
      have htΛ : Λ * t = 3 / 8 := by rw [ht]; field_simp
      have ht0 : 0 < t := by positivity
      by_contra hc
      push Not at hc
      have : (Λ + t) ^ 2 < (2 * (j : ℝ) - 1 / 2) ^ 2 := by
        apply pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
      nlinarith

/-- **The bounds of Theorem `thm:lt-ray`(iv)** from (iii): if `R/e^X = (ρ − 1/6 + E)/√(2πΛ)`
with `|E| ≤ ε` and `½ < ρ ≤ 5/2 + δ`, then `(1/3 − ε)/√(2πΛ) < R/e^X ≤ (7/3 + δ + ε)/√(2πΛ)`.

v3: beyond (cf. thm:lt-ray, l. 8686) -/
theorem leastTerm_bounds {Λ ρ E ε δ x : ℝ} (hΛ : 0 < Λ) (hρ1 : 1 / 2 < ρ) (hρ2 : ρ ≤ 5 / 2 + δ)
    (hE : |E| ≤ ε) (hx : x = (ρ - 1 / 6 + E) / √(2 * π * Λ)) :
    (1 / 3 - ε) / √(2 * π * Λ) < x ∧ x ≤ (7 / 3 + δ + ε) / √(2 * π * Λ) := by
  have hs : 0 < √(2 * π * Λ) := Real.sqrt_pos.mpr (by positivity)
  have hE' := abs_le.mp hE
  rw [hx]
  constructor
  · exact div_lt_div_of_pos_right (by linarith) hs
  · exact div_le_div_of_nonneg_right (by linarith) hs.le

/-- **The least-term remainder relative to `e^X`** (Theorem `thm:lt-ray`(iv), with (iii) and the
large-order ratio as hypotheses): at the least-term index `k*`, with `M = 2k*`, `ρ = M − Λ`,
`(1/3 − ε)/√(2πΛ) < R_{N*}/e^X ≤ (7/3 + 3/(8Λ) + ε)/√(2πΛ)`.

v3: beyond (cf. thm:lt-ray, l. 8686) -/
theorem leastTerm_ray {Λ η ε E x : ℝ} (hΛ : 1 ≤ Λ) (hη0 : 0 ≤ η) (hη : η * Λ ^ 2 ≤ 1 / 4)
    {r : ℕ → ℝ} (hr : ∀ j : ℕ, |r j - 2 * j * (2 * j - 1) / Λ ^ 2| ≤
      η * (2 * j * (2 * j - 1) / Λ ^ 2))
    {k : ℕ} (hkΛ : Λ / 4 ≤ k) (hk : 1 < r k) (hmin : ∀ j : ℕ, Λ / 4 ≤ j → j < k → r j ≤ 1)
    (hE : |E| ≤ ε) (hx : x = (2 * k - Λ - 1 / 6 + E) / √(2 * π * Λ)) :
    (1 / 3 - ε) / √(2 * π * Λ) < x ∧ x ≤ (7 / 3 + 3 / (8 * Λ) + ε) / √(2 * π * Λ) := by
  obtain ⟨h1, h2⟩ := leastTerm_window hΛ hη0 hη hr hkΛ hk hmin
  exact leastTerm_bounds (ρ := 2 * k - Λ) (δ := 3 / (8 * Λ)) (by linarith) (by linarith)
    (by linarith) hE hx

/-- **No ascent before `Λ/4`** (Theorem `thm:lt-ray`(iv), the clause "if all `𝖺_k` are
positive"): let `𝖺_k > 0` for all `k`, `v = Λ/β`, `C₀ ≥ 𝖺_{k+1}/(k²𝖺_k)` for `1 ≤ k < k₀`, and
`C₀β²k₀² < Λ²`. If for `k ≥ k₀` the ratio `𝖺_{k+1}/(𝖺_kv²)` is at most `(1 + δ)2k(2k − 1)/Λ²`
with `δ < 3`, then the ratio is `< 1` for every `1 ≤ k < Λ/4`: for `k < k₀` it is at most
`C₀β²k₀²Λ⁻²`, for `k₀ ≤ k < Λ/4` at most `(1 + δ)/4`.

v3: beyond (cf. thm:lt-ray, l. 8686)

v3-note: the large-order bound for `k ≥ k₀` (from `cor:sr-largeorder`) is a hypothesis. -/
theorem no_early_ascent {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) {β Λ C₀ δ : ℝ} {k₀ : ℕ}
    (hβ : 0 < β) (hΛ : 0 < Λ)
    (hC : ∀ k : ℕ, 1 ≤ k → k < k₀ → a (k + 1) / ((k : ℝ) ^ 2 * a k) ≤ C₀)
    (hlarge : C₀ * β ^ 2 * (k₀ : ℝ) ^ 2 < Λ ^ 2)
    (hasym : ∀ k : ℕ, k₀ ≤ k →
      a (k + 1) / (a k * (Λ / β) ^ 2) ≤ (1 + δ) * (2 * k * (2 * k - 1)) / Λ ^ 2)
    (hδ : δ < 3) :
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) < Λ / 4 → a (k + 1) / (a k * (Λ / β) ^ 2) < 1 := by
  intro k hk1 hkΛ
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hak := ha k
  rcases Nat.lt_or_ge k k₀ with hlt | hge
  · -- `k < k₀`: the ratio is `(𝖺_{k+1}/(k²𝖺_k)) · k²β²/Λ²`
    have hr := hC k hk1 hlt
    have hr0 : 0 < a (k + 1) / ((k : ℝ) ^ 2 * a k) := by
      have := ha (k + 1); positivity
    have hC0 : 0 ≤ C₀ := hr0.le.trans hr
    have e : a (k + 1) / (a k * (Λ / β) ^ 2)
        = a (k + 1) / ((k : ℝ) ^ 2 * a k) * ((k : ℝ) ^ 2 * β ^ 2 / Λ ^ 2) := by
      field_simp
    have hkk : (k : ℝ) ^ 2 ≤ (k₀ : ℝ) ^ 2 := by
      have : (k : ℝ) ≤ k₀ := by exact_mod_cast hlt.le
      nlinarith
    rw [e, show (1 : ℝ) = Λ ^ 2 / Λ ^ 2 by field_simp]
    have hΛ2 : 0 < Λ ^ 2 := by positivity
    calc a (k + 1) / ((k : ℝ) ^ 2 * a k) * ((k : ℝ) ^ 2 * β ^ 2 / Λ ^ 2)
        ≤ C₀ * ((k₀ : ℝ) ^ 2 * β ^ 2 / Λ ^ 2) := by
          apply mul_le_mul hr _ (by positivity) hC0
          apply div_le_div_of_nonneg_right _ hΛ2.le
          exact mul_le_mul_of_nonneg_right hkk (by positivity)
      _ = C₀ * β ^ 2 * (k₀ : ℝ) ^ 2 / Λ ^ 2 := by ring
      _ < Λ ^ 2 / Λ ^ 2 := div_lt_div_of_pos_right hlarge hΛ2
  · -- `k₀ ≤ k < Λ/4`: `2k(2k − 1) < Λ²/4`
    refine lt_of_le_of_lt (hasym k hge) ?_
    have hX0 : 0 ≤ 2 * (k : ℝ) * (2 * k - 1) := by nlinarith
    have hX : 2 * (k : ℝ) * (2 * k - 1) < Λ ^ 2 / 4 := by nlinarith
    have hΛ2 : 0 < Λ ^ 2 := by positivity
    rw [div_lt_one hΛ2]
    rcases le_or_gt (1 + δ) 0 with hd | hd
    · nlinarith
    · nlinarith

end K3Atoms.DetLeastTerm
