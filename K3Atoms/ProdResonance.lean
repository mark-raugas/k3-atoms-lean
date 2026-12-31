module

public import Mathlib
public import K3Atoms.EntryTime
public import K3Atoms.GapMonotone

/-!
# The factorisation `γ₁ = g₁`, `γ₂ = g₂` and the single wall at resonance, derived

Supports, in arXiv:2608.12191 (v3), the step "By eq:prodZ and Lemma lem:prod-path, `γ₁ = g₁` and
`γ₂ = g₂`, so at resonance `γ₁ ≡ γ₂ ≡ g`" (v3: l. 1992–1997), the clause `γ₁ ≡ γ₂ ≡ g` of
Prop. `prop:prod-entry`, the phase-locking of Lemma `lem:swap`(2), and through them the single wall
at resonance (v3: l. 516–518).

`EntryTime.resonance_single_wall` takes `γ₁ = γ₂ = g` as hypotheses. Here they are **derived** from
the data the paper uses (`ProdPhaseData`).

## Main definitions

* `ProdPhaseData`, with fields:
  * the factor central charges `Z⁽ʲ⁾(𝒪(k))` (`k = 0, 1`, factor `j = 0, 1`) and the product
    central charges `Z(𝒪(a, b))`, with **eq. `eq:prodZ`**
    `Z(𝒪(a, b)) = Z⁽⁰⁾(𝒪(a)) Z⁽¹⁾(𝒪(b))` as a field;
  * lifted phases: `Z = m e^{iπφ}` with `m > 0`, for the factors and for the product (this is what
    a lifted phase is);
  * continuity of the lifted phases in the path parameter on `(0, ∞)`, and the normalisation at
    `0⁺`: the factor gaps `g_j = φ⁽ʲ⁾(𝒪(1)) − φ⁽ʲ⁾(𝒪)` (eq. `eq:gap`) and the product phase
    differences `φ(𝒪(a, b)) − φ(𝒪)` tend to `0` (the paper: "tend to `0` as `t → 0`", proof of
    Lemma `lem:prod-path`(4)).
* `gap`, `γ₁`, `γ₂`: the factor gaps and the two product phase differences;
* `Resonant`: the two factor central charges coincide;
* `exampleData`: a non-degenerate instance (`Z⁽ʲ⁾(𝒪(k)) = e^{iπτk}`, gap `g(τ) = τ`), with
  `example_resonance`.

## Main results

From eq. `eq:prodZ` the phase differences are congruent to the factor gaps modulo `2`
(`phase_diff_cong`); a continuous function on `(0, ∞)` with values in `2ℤ` tending to `0` at `0⁺`
vanishes (`eq_zero_of_two_int`). Hence

* `γ₁_eq`, `γ₂_eq`: `γ₁ = φ(𝒪(1,0)) − φ(𝒪) = g₁` and `γ₂ = φ(𝒪(1,1)) − φ(𝒪(1,0)) = g₂`;
* at resonance (`q₁ = q₂`: the two factor central charges coincide) `gap_eq_of_resonance`
  (`g₁ = g₂`), `locking` (eq. `eq:locking`, `Z(𝒪(1,0)) = Z(𝒪(0,1))`) and `phase_locked`
  (`φ(𝒪(1,0)) = φ(𝒪(0,1))`, Lemma `lem:swap`(2));
* `resonance_single_wall`: with `EntryTime.GapHyp` for the factor gap, the walls
  `{γ₁ = 1} ∪ {γ₂ = 1}` are the single time `τ₀` and the region `{γ₁ > 1, γ₂ > 1}` is `τ > τ₀`,
  with no hypothesis `γ₁ = γ₂ = g`; `resonance_single_wall_K0` from the `K₀` inputs
  (`GapMonotone.K0Input`).

## Implementation notes

The paper argues instead that the phase differences lie in `(−2, 2)`; the continuity argument used
here needs only continuity and the normalisation at `0⁺`. Not modelled: the derivation of eq.
`eq:prodZ` itself (Fubini on product thimbles) and the existence of the path `σ_t` carrying these
phases (Lemma `lem:prod-path`(4)); both enter as the fields of `ProdPhaseData`.

## References

* arXiv:2608.12191 (v3), Lemma `lem:prod-path`, Prop. `prop:prod-entry`, Lemma `lem:swap`,
  eqs. `eq:prodZ`, `eq:gap`, `eq:locking`
-/

@[expose] public section

namespace K3Atoms.ProdResonance

open Complex Set Filter Topology
open scoped Real

/-! ### Lifted phases of products -/

/-- Two polar forms with positive moduli agree only if the phases differ by an even integer. -/
theorem phase_sub_mem {m₁ m₂ x y : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (h : (m₁ : ℂ) * exp (π * x * I) = m₂ * exp (π * y * I)) : ∃ n : ℤ, x - y = 2 * n := by
  have hn : ∀ (m z : ℝ), 0 < m → ‖(m : ℂ) * exp (π * z * I)‖ = m := by
    intro m z hm
    rw [norm_mul, show (π : ℂ) * z * I = ((π * z : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, mul_one]
  have hm : m₁ = m₂ := by rw [← hn m₁ x h₁, ← hn m₂ y h₂, h]
  subst hm
  have hm0 : (m₁ : ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  obtain ⟨n, hn'⟩ := exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hm0 h)
  refine ⟨n, ?_⟩
  have h0 : ((x - y - 2 * n : ℝ) : ℂ) * (π * I) = 0 := by push_cast; linear_combination hn'
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have := (mul_eq_zero.mp h0).resolve_right hpi
  have : x - y - 2 * n = 0 := by exact_mod_cast this
  linarith

/-- **Phase differences of a ratio identity.** If `Z₁ W₂ = Z₂ W₁` for four charges in polar form
`Zᵢ = mᵢ e^{iπxᵢ}`, `Wᵢ = nᵢ e^{iπyᵢ}`, then `(x₁ − x₂) − (y₁ − y₂) ∈ 2ℤ`. -/
theorem phase_diff_cong {m₁ m₂ n₁ n₂ x₁ x₂ y₁ y₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (h : (m₁ : ℂ) * exp (π * x₁ * I) * (n₂ * exp (π * y₂ * I))
      = m₂ * exp (π * x₂ * I) * (n₁ * exp (π * y₁ * I))) :
    ∃ k : ℤ, (x₁ - x₂) - (y₁ - y₂) = 2 * k := by
  have hL : (m₁ : ℂ) * exp (π * x₁ * I) * (n₂ * exp (π * y₂ * I))
      = ((m₁ * n₂ : ℝ) : ℂ) * exp (π * ((x₁ + y₂ : ℝ) : ℂ) * I) := by
    push_cast; rw [mul_add, add_mul, exp_add]; ring
  have hR : (m₂ : ℂ) * exp (π * x₂ * I) * (n₁ * exp (π * y₁ * I))
      = ((m₂ * n₁ : ℝ) : ℂ) * exp (π * ((x₂ + y₁ : ℝ) : ℂ) * I) := by
    push_cast; rw [mul_add, add_mul, exp_add]; ring
  rw [hL, hR] at h
  obtain ⟨k, hk⟩ := phase_sub_mem (mul_pos hm₁ hn₂) (mul_pos hm₂ hn₁) h
  exact ⟨k, by linarith⟩

/-- **A continuous lift of `0` normalised at `0⁺` is `0`.** A function continuous on `(0, ∞)`, with
values in `2ℤ` and tending to `0` at `0⁺`, vanishes on `(0, ∞)`. -/
theorem eq_zero_of_two_int {d : ℝ → ℝ} (hc : ContinuousOn d (Ioi 0))
    (h2 : ∀ τ, 0 < τ → ∃ n : ℤ, d τ = 2 * n) (h0 : Tendsto d (𝓝[>] 0) (𝓝 0)) :
    ∀ τ, 0 < τ → d τ = 0 := by
  intro τ₁ hτ₁
  by_contra hne
  obtain ⟨n, hn⟩ := h2 τ₁ hτ₁
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 τ₁ ∧ d τ ∈ Ioo (-1) 1 :=
    Filter.Eventually.and (show ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 τ₁ from Ioo_mem_nhdsGT hτ₁)
      (h0 (Ioo_mem_nhds (by norm_num) (by norm_num)))
  obtain ⟨τ₂, ⟨hτ₂0, hτ₂1⟩, hd₂⟩ := hev.exists
  obtain ⟨k, hk⟩ := h2 τ₂ hτ₂0
  have hk0 : k = 0 := by
    rw [hk] at hd₂
    have a : (-1 : ℝ) < 2 * k := hd₂.1
    have b : (2 * k : ℝ) < 1 := hd₂.2
    have a' : -1 < 2 * k := by exact_mod_cast a
    have b' : 2 * k < 1 := by exact_mod_cast b
    omega
  rw [hk0] at hk
  have hsub : uIcc τ₂ τ₁ ⊆ Ioi 0 := by
    rw [uIcc_of_le (le_of_lt hτ₂1)]; exact fun x hx ↦ lt_of_lt_of_le hτ₂0 hx.1
  have hn0 : n ≠ 0 := by rintro rfl; exact hne (by simpa using hn)
  have main : ∀ v : ℝ, v ∈ uIcc (d τ₂) (d τ₁) → (∀ j : ℤ, v ≠ 2 * j) → False := by
    intro v hv hvj
    obtain ⟨u, hu, hdu⟩ := intermediate_value_uIcc (hc.mono hsub) hv
    obtain ⟨j, hj⟩ := h2 u (hsub hu)
    exact hvj j (hdu ▸ hj)
  rw [hk, hn] at main
  rcases lt_or_gt_of_ne hn0 with h | h
  · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    refine main (-1) ?_ (fun j hj ↦ ?_)
    · rw [uIcc_comm, uIcc_of_le (by push_cast; linarith)]
      constructor <;> push_cast <;> linarith
    · have : (-1 : ℤ) = 2 * j := by exact_mod_cast hj
      omega
  · have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    refine main 1 ?_ (fun j hj ↦ ?_)
    · rw [uIcc_of_le (by push_cast; linarith)]
      constructor <;> push_cast <;> linarith
    · have : (1 : ℤ) = 2 * j := by exact_mod_cast hj
      omega

/-! ### The data of eq. `eq:prodZ` with lifted phases -/

/-- The product central charge of `ℙ¹ × ℙ¹` along the path, factorised (eq. `eq:prodZ`), with
lifted phases. The parameter `τ > 0` is the path parameter; `Zf j τ k = Z⁽ʲ⁾_τ(𝒪(k))` for factor
`j ∈ {0, 1}` and `k ∈ {0, 1}`; `Z τ a b = Z_τ(𝒪(a, b))`.

v3: eq:prodZ, l. 1811; l. 1992–1997 -/
structure ProdPhaseData where
  /-- Factor central charges `Z⁽ʲ⁾(𝒪(k))`. -/
  Zf : Fin 2 → ℝ → Fin 2 → ℂ
  /-- Their masses. -/
  mf : Fin 2 → ℝ → Fin 2 → ℝ
  /-- Their lifted phases. -/
  φf : Fin 2 → ℝ → Fin 2 → ℝ
  mf_pos : ∀ j τ k, 0 < τ → 0 < mf j τ k
  Zf_polar : ∀ j τ k, 0 < τ → Zf j τ k = mf j τ k * exp (π * φf j τ k * I)
  /-- Product central charges `Z(𝒪(a, b))`. -/
  Z : ℝ → Fin 2 → Fin 2 → ℂ
  /-- The masses of the product central charges. -/
  m : ℝ → Fin 2 → Fin 2 → ℝ
  /-- Lifted phases along the path `σ_τ`. -/
  φ : ℝ → Fin 2 → Fin 2 → ℝ
  m_pos : ∀ τ a b, 0 < τ → 0 < m τ a b
  Z_polar : ∀ τ a b, 0 < τ → Z τ a b = m τ a b * exp (π * φ τ a b * I)
  /-- **eq. `eq:prodZ`**: `Z(𝒪(a, b)) = Z⁽⁰⁾(𝒪(a)) Z⁽¹⁾(𝒪(b))`. -/
  prodZ : ∀ τ a b, 0 < τ → Z τ a b = Zf 0 τ a * Zf 1 τ b
  φf_cont : ∀ j k, ContinuousOn (fun τ ↦ φf j τ k) (Ioi 0)
  φ_cont : ∀ a b, ContinuousOn (fun τ ↦ φ τ a b) (Ioi 0)
  /-- The factor gaps (eq. `eq:gap`) tend to `0` at `0⁺`. -/
  gap_lim : ∀ j, Tendsto (fun τ ↦ φf j τ 1 - φf j τ 0) (𝓝[>] 0) (𝓝 0)
  /-- The phase differences of the four line bundles tend to `0` at `0⁺`. -/
  phase_lim : ∀ a b, Tendsto (fun τ ↦ φ τ a b - φ τ 0 0) (𝓝[>] 0) (𝓝 0)

namespace ProdPhaseData

variable (D : ProdPhaseData)

/-- The gap `g_j = φ⁽ʲ⁾(𝒪(1)) − φ⁽ʲ⁾(𝒪)` of factor `j` (eq. `eq:gap`).

v3: eq:gap, l. 1448 -/
def gap (j : Fin 2) (τ : ℝ) : ℝ := D.φf j τ 1 - D.φf j τ 0

/-- `γ₁ = φ(B) − φ(𝒪)`, with `φ(B) = φ(𝒪(1,0))`. -/
def γ₁ (τ : ℝ) : ℝ := D.φ τ 1 0 - D.φ τ 0 0

/-- `γ₂ = φ(𝒪(1,1)) − φ(B)`, with `φ(B) = φ(𝒪(1,0))`. -/
def γ₂ (τ : ℝ) : ℝ := D.φ τ 1 1 - D.φ τ 1 0

/-- Polar-form congruence for four entries satisfying a ratio identity. -/
theorem cong_of_ratio {τ : ℝ} (hτ : 0 < τ) {a₁ b₁ a₂ b₂ : Fin 2} {j : Fin 2} {k₁ k₂ : Fin 2}
    (h : D.Z τ a₁ b₁ * D.Zf j τ k₂ = D.Z τ a₂ b₂ * D.Zf j τ k₁) :
    ∃ n : ℤ, (D.φ τ a₁ b₁ - D.φ τ a₂ b₂) - (D.φf j τ k₁ - D.φf j τ k₂) = 2 * n := by
  rw [D.Z_polar τ a₁ b₁ hτ, D.Z_polar τ a₂ b₂ hτ, D.Zf_polar j τ k₂ hτ, D.Zf_polar j τ k₁ hτ] at h
  exact phase_diff_cong (D.m_pos τ a₁ b₁ hτ) (D.m_pos τ a₂ b₂ hτ) (D.mf_pos j τ k₁ hτ)
    (D.mf_pos j τ k₂ hτ) h

/-- **`γ₁ = g₁`** (v3: l. 1992–1997). -/
theorem γ₁_eq : ∀ τ, 0 < τ → D.γ₁ τ = D.gap 0 τ := by
  have key := eq_zero_of_two_int (d := fun τ ↦ D.γ₁ τ - D.gap 0 τ)
    (((D.φ_cont 1 0).sub (D.φ_cont 0 0)).sub ((D.φf_cont 0 1).sub (D.φf_cont 0 0)))
    (fun τ hτ ↦ D.cong_of_ratio hτ (by rw [D.prodZ τ 1 0 hτ, D.prodZ τ 0 0 hτ]; ring))
    (by simpa [γ₁, gap] using (D.phase_lim 1 0).sub (D.gap_lim 0))
  intro τ hτ
  linarith [key τ hτ]

/-- **`γ₂ = g₂`** (v3: l. 1992–1997). -/
theorem γ₂_eq : ∀ τ, 0 < τ → D.γ₂ τ = D.gap 1 τ := by
  have hlim : Tendsto (fun τ ↦ D.γ₂ τ - D.gap 1 τ) (𝓝[>] 0) (𝓝 0) := by
    have := ((D.phase_lim 1 1).sub (D.phase_lim 1 0)).sub (D.gap_lim 1)
    simp only [sub_zero] at this
    refine this.congr (fun τ ↦ ?_)
    simp only [γ₂, gap]; ring
  have key := eq_zero_of_two_int (d := fun τ ↦ D.γ₂ τ - D.gap 1 τ)
    (((D.φ_cont 1 1).sub (D.φ_cont 1 0)).sub ((D.φf_cont 1 1).sub (D.φf_cont 1 0)))
    (fun τ hτ ↦ D.cong_of_ratio hτ (by rw [D.prodZ τ 1 1 hτ, D.prodZ τ 1 0 hτ]; ring)) hlim
  intro τ hτ
  linarith [key τ hτ]

/-- Resonance `q₁ = q₂`: the two factor central charges coincide. -/
def Resonant : Prop := ∀ τ k, 0 < τ → D.Zf 0 τ k = D.Zf 1 τ k

/-- **At resonance the two factor gaps agree** (both are the `ℙ¹` gap `g`). -/
theorem gap_eq_of_resonance (hres : D.Resonant) : ∀ τ, 0 < τ → D.gap 0 τ = D.gap 1 τ := by
  have key := eq_zero_of_two_int (d := fun τ ↦ D.gap 0 τ - D.gap 1 τ)
    (((D.φf_cont 0 1).sub (D.φf_cont 0 0)).sub ((D.φf_cont 1 1).sub (D.φf_cont 1 0)))
    (fun τ hτ ↦ by
      have h : D.Zf 0 τ 1 * D.Zf 1 τ 0 = D.Zf 0 τ 0 * D.Zf 1 τ 1 := by
        rw [hres τ 1 hτ, hres τ 0 hτ]; ring
      rw [D.Zf_polar 0 τ 1 hτ, D.Zf_polar 0 τ 0 hτ, D.Zf_polar 1 τ 0 hτ, D.Zf_polar 1 τ 1 hτ] at h
      exact phase_diff_cong (D.mf_pos 0 τ 1 hτ) (D.mf_pos 0 τ 0 hτ) (D.mf_pos 1 τ 1 hτ)
        (D.mf_pos 1 τ 0 hτ) h)
    (by simpa [gap] using (D.gap_lim 0).sub (D.gap_lim 1))
  intro τ hτ
  linarith [key τ hτ]

/-- **eq. `eq:locking`** from eq. `eq:prodZ` at resonance: `Z(𝒪(1,0)) = Z(𝒪(0,1))`.

v3: eq:locking, l. 1923 -/
theorem locking (hres : D.Resonant) : ∀ τ, 0 < τ → D.Z τ 1 0 = D.Z τ 0 1 := by
  intro τ hτ
  rw [D.prodZ τ 1 0 hτ, D.prodZ τ 0 1 hτ, hres τ 1 hτ, hres τ 0 hτ]; ring

/-- **Phase-locking** (Lemma `lem:swap`(2)): at resonance `φ(𝒪(1,0)) = φ(𝒪(0,1))` along the path.

v3-note: Equal lifted phases, from eq:locking, continuity and the normalisation at `0⁺`; the
stability of the two objects (Lemma `lem:prod-path`(5)) is not modelled.

v3: lem:swap, l. 1917; l. 1947–1952 -/
theorem phase_locked (hres : D.Resonant) : ∀ τ, 0 < τ → D.φ τ 1 0 = D.φ τ 0 1 := by
  have key := eq_zero_of_two_int (d := fun τ ↦ D.φ τ 1 0 - D.φ τ 0 1)
    ((D.φ_cont 1 0).sub (D.φ_cont 0 1))
    (fun τ hτ ↦ by
      have h : D.Z τ 1 0 * D.Z τ 0 0 = D.Z τ 0 1 * D.Z τ 0 0 := by rw [D.locking hres τ hτ]
      rw [D.Z_polar τ 1 0 hτ, D.Z_polar τ 0 1 hτ, D.Z_polar τ 0 0 hτ] at h
      obtain ⟨n, hn⟩ := phase_diff_cong (D.m_pos τ 1 0 hτ) (D.m_pos τ 0 1 hτ) (D.m_pos τ 0 0 hτ)
        (D.m_pos τ 0 0 hτ) h
      exact ⟨n, by linarith⟩)
    (by
      have := (D.phase_lim 1 0).sub (D.phase_lim 0 1)
      simp only [sub_zero] at this
      exact this.congr (fun τ ↦ by ring))
  intro τ hτ
  linarith [key τ hτ]

/-- **Prop. `prop:prod-entry`: `γ₁ ≡ γ₂ ≡ g` at resonance**, derived from eq. `eq:prodZ`, the lifted
phases and their normalisation at `0⁺`.

v3: prop:prod-entry, l. 2047; l. 1992–1997 -/
theorem γ_eq_gap (hres : D.Resonant) :
    ∀ τ, 0 < τ → D.γ₁ τ = D.gap 0 τ ∧ D.γ₂ τ = D.gap 0 τ := fun τ hτ ↦
  ⟨D.γ₁_eq τ hτ, (D.γ₂_eq τ hτ).trans (D.gap_eq_of_resonance hres τ hτ).symm⟩

/-- **The single wall at resonance** (Prop. `prop:prod-entry`, Lemma `lem:prod-path`), with
`γ₁ = γ₂ = g` derived (`γ_eq_gap`) rather than assumed: given `EntryTime.GapHyp` for the factor
gap `g`, the walls `{γ₁ = 1} ∪ {γ₂ = 1}` occur at the single time `τ₀` and the region
`{γ₁ > 1, γ₂ > 1}` of Lemma `lem:prod-extent` is `τ > τ₀`.

v3-note: Conditional on `GapHyp` for the factor gap (as `EntryTime.resonance_single_wall`) and on
`ProdPhaseData` (eq:prodZ with lifted phases, continuous and normalised at `0⁺`); `γ₁ = γ₂ = g`
is derived. Wall-time and region bookkeeping of parts (2)-(3) only.

v3: prop:prod-entry, l. 2047; lem:prod-path, l. 1824; l. 516–518 -/
theorem resonance_single_wall (hres : D.Resonant) (H : EntryTime.GapHyp (D.gap 0)) :
    {τ | 0 < τ ∧ (D.γ₁ τ = 1 ∨ D.γ₂ τ = 1)} = {H.τ₀} ∧
      {τ | 0 < τ ∧ 1 < D.γ₁ τ ∧ 1 < D.γ₂ τ} = Ioi H.τ₀ := by
  obtain ⟨e₁, e₂⟩ := EntryTime.resonance_single_wall H (γ₁ := D.gap 0) (γ₂ := D.gap 0) rfl rfl
  have h := D.γ_eq_gap hres
  refine ⟨?_, ?_⟩
  · rw [← e₁]; ext τ
    constructor
    · rintro ⟨hτ, hh⟩; exact ⟨hτ, by rwa [(h τ hτ).1, (h τ hτ).2] at hh⟩
    · rintro ⟨hτ, hh⟩; exact ⟨hτ, by rwa [(h τ hτ).1, (h τ hτ).2]⟩
  · rw [← e₂]; ext τ
    constructor
    · rintro ⟨hτ, hh⟩; exact ⟨hτ, by rwa [(h τ hτ).1, (h τ hτ).2] at hh⟩
    · rintro ⟨hτ, hh⟩; exact ⟨hτ, by rwa [(h τ hτ).1, (h τ hτ).2]⟩

/-- **The single wall at resonance from the classical facts about `K₀`** (`GapMonotone.K0Input`
for the factor gap), with `γ₁ = γ₂ = g` derived.

v3-note: Conditional on `K0Input` for the factor gap and on `ProdPhaseData`; `γ₁ = γ₂ = g` is
derived. Wall-time and region bookkeeping of parts (2)-(3) only.

v3: prop:prod-entry, l. 2047; lem:prod-path, l. 1824; l. 516–518 -/
theorem resonance_single_wall_K0 (hres : D.Resonant) {ψ : ℝ}
    (H : GapMonotone.K0Input (D.gap 0) ψ) :
    {τ | 0 < τ ∧ (D.γ₁ τ = 1 ∨ D.γ₂ τ = 1)} = {H.toBesselGapInput.toGapHyp.τ₀} ∧
      {τ | 0 < τ ∧ 1 < D.γ₁ τ ∧ 1 < D.γ₂ τ} = Ioi H.toBesselGapInput.toGapHyp.τ₀ :=
  D.resonance_single_wall hres H.toBesselGapInput.toGapHyp

end ProdPhaseData

/-! ### A non-degenerate instance -/

theorem tendsto_mul_const_nhdsGT (c : ℝ) : Tendsto (fun τ : ℝ ↦ τ * c) (𝓝[>] 0) (𝓝 0) := by
  have : Tendsto (fun τ : ℝ ↦ τ * c) (𝓝 0) (𝓝 (0 * c)) :=
    (continuous_id.mul continuous_const).tendsto 0
  rw [zero_mul] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `ProdPhaseData` is satisfiable with non-constant phases: `Z⁽ʲ⁾(𝒪(k)) = e^{iπτk}` for both
factors (resonant), `Z(𝒪(a, b)) = e^{iπτ(a+b)}`, unit masses; the factor gap is `g(τ) = τ`. -/
noncomputable def exampleData : ProdPhaseData where
  Zf _ τ k := exp (π * (τ * ((k : ℕ) : ℝ)) * I)
  mf _ _ _ := 1
  φf _ τ k := τ * ((k : ℕ) : ℝ)
  mf_pos _ _ _ _ := one_pos
  Zf_polar _ _ _ _ := by simp
  Z τ a b := exp (π * (τ * ((a : ℕ) : ℝ)) * I) * exp (π * (τ * ((b : ℕ) : ℝ)) * I)
  m _ _ _ := 1
  φ τ a b := τ * (((a : ℕ) : ℝ) + ((b : ℕ) : ℝ))
  m_pos _ _ _ _ := one_pos
  Z_polar τ a b _ := by
    push_cast
    rw [one_mul, ← exp_add]
    ring_nf
  prodZ _ _ _ _ := rfl
  φf_cont _ _ := (continuous_id.mul continuous_const).continuousOn
  φ_cont _ _ := (continuous_id.mul continuous_const).continuousOn
  gap_lim _ := by simpa using tendsto_mul_const_nhdsGT 1
  phase_lim a b := by simpa using tendsto_mul_const_nhdsGT (((a : ℕ) : ℝ) + ((b : ℕ) : ℝ))

theorem exampleData_resonant : exampleData.Resonant := fun _ _ _ ↦ rfl

theorem exampleData_gap : exampleData.gap 0 = id := by
  funext τ; simp [ProdPhaseData.gap, exampleData]

/-- In the instance, the single wall is at `τ₀ = 1`.

v3: beyond (cf. prop:prod-entry, l. 2047) -/
theorem example_resonance :
    {τ | 0 < τ ∧ (exampleData.γ₁ τ = 1 ∨ exampleData.γ₂ τ = 1)} = {1} := by
  have H : EntryTime.GapHyp (exampleData.gap 0) := exampleData_gap ▸ EntryTime.gapHypId
  have h1 : H.τ₀ = 1 := ((H.eq_one_iff one_pos).mp (by rw [exampleData_gap]; rfl)).symm
  rw [(exampleData.resonance_single_wall exampleData_resonant H).1, h1]

end K3Atoms.ProdResonance
