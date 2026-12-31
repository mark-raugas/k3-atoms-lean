module

public import Mathlib
public import K3Atoms.BesselK0Gap

/-!
# Proof of the Palomar registration *entry time* (Lemma 4.3 of arXiv:2608.12191v4)

The definitions `besselI₀`, `besselK₀`, `ray`, `IsGap` are repeated verbatim from
`Palomar.EntryTime.Challenge`. Bridge lemmas identify them with the K3Atoms constants
(`Complex.besselI 0`, `Complex.besselK₀`, `K3Atoms.GapMonotone.ray`), and the four theorems are
proved from the K3Atoms development:

* existence of the gap: `K3Atoms.BesselK0Gap.exists_gap_lift`;
* uniqueness: any two gaps have the same derivative `Re F(τe^{iψ})/τ`
  (`K3Atoms.GapMonotone.K0Input.hasDerivAt` for `K0Input.ofBessel`) and the same limit `0` at `0⁺`;
* monotonicity and the unique transversal crossing: `K0Input.gap_monotone_besselK₀`;
  real-analyticity: `BesselK0Gap.analyticOnNhd_gap`; the asymptote with the constant `1/2`:
  `BesselK0Gap.abs_gap_sub_le_besselK₀`;
* the reflection `τ₀(π − ψ) = τ₀(ψ)`: `K0Input.τ₀_reflect`;
* the positivity of `Re 1/(K₀(w) K₀(−w))`: `BesselGapInput.reF_pos` (minimum principle) for
  `K0Input.ofBessel` on the ray through `w`, with `BesselK0Input.gapF_eq`.
-/

@[expose] public section

noncomputable section

namespace Palomar.EntryTime

open Filter Topology Set Asymptotics
open scoped Real

/-- The modified Bessel function of the first kind of order zero,
`I₀(z) = ∑_{k ≥ 0} (z/2)^{2k} / (k!)²` (DLMF 10.25.2). The series converges absolutely for every
`z : ℂ`, and `I₀` is entire. -/
def besselI₀ (z : ℂ) : ℂ := ∑' k : ℕ, (z / 2) ^ (2 * k) / (k.factorial : ℂ) ^ 2

/-- The modified Bessel function of the second kind (Macdonald function) of order zero, principal
branch (DLMF 10.31.2):
`K₀(z) = −(log(z/2) + γ) I₀(z) + ∑_{k ≥ 0} H_k (z/2)^{2k} / (k!)²`,
where `log` is the principal logarithm `Complex.log` (cut along `(−∞, 0]`), `γ` is the
Euler–Mascheroni constant and `H_k = 1 + 1/2 + ⋯ + 1/k` is the `k`-th harmonic number (`H₀ = 0`).
This is the standard `K₀`, holomorphic on `|arg z| < π`, positive on `(0, ∞)`, and
`K₀(z) ∼ √(π/(2z)) e^{−z}` as `z → ∞` there. (At `z = 0`, where `K₀` has a logarithmic
singularity, the formula returns a junk value; it is never used below.) -/
def besselK₀ (z : ℂ) : ℂ :=
  -(Complex.log (z / 2) + Real.eulerMascheroniConstant) * besselI₀ z +
    ∑' k : ℕ, (harmonic k : ℂ) * (z / 2) ^ (2 * k) / (k.factorial : ℂ) ^ 2

/-- The point `w = τ e^{iψ}` of the ray of angle `ψ`, at distance `τ` from the origin when
`τ ≥ 0`. -/
def ray (ψ τ : ℝ) : ℂ := τ * Complex.exp (ψ * Complex.I)

/-- `IsGap ψ g` says that `g` is the lifted phase gap of eq. (4.3) along the ray of angle `ψ`:
`g(τ) = (1/π) arg (K₀(w e^{−iπ}) / K₀(w))` with `w = τ e^{iψ}` and `K₀(w e^{−iπ}) = K₀(−w)`, the
argument being continued from `τ → 0⁺`, where it tends to `0`. Precisely:
1. for every `τ > 0`, `π g(τ)` is an argument of `K₀(−w)/K₀(w)`, i.e.
   `K₀(−w)/K₀(w) = |K₀(−w)/K₀(w)| · e^{iπ g(τ)}`;
2. `g` is continuous on `(0, ∞)`;
3. `g(τ) → 0` as `τ → 0⁺`.

Since `K₀` has no zeros on `|arg z| < π`, the ratio is defined and nonzero for every `τ > 0`.
Values of `g` at `τ ≤ 0` play no role. By `gap_exists_unique` such a `g` exists for every
`ψ ∈ (0, π)` and is unique on `(0, ∞)`, so it is *the* gap of the paper. -/
def IsGap (ψ : ℝ) (g : ℝ → ℝ) : Prop :=
  (∀ τ : ℝ, 0 < τ → besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ) =
      ‖besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ)‖ * Complex.exp ((π * g τ : ℝ) * Complex.I)) ∧
    ContinuousOn g (Ioi 0) ∧ Tendsto g (𝓝[>] 0) (𝓝 0)

/-! ### Bridge to the K3Atoms definitions -/

theorem besselI₀_eq (z : ℂ) : besselI₀ z = Complex.besselI 0 z :=
  (Complex.besselI_zero_eq_tsum z).symm

theorem besselK₀_eq : besselK₀ = Complex.besselK₀ := by
  funext z
  rw [besselK₀, Complex.besselK₀, besselI₀_eq, Complex.besselK₀Series_eq_tsum]

theorem ray_eq : ray = K3Atoms.GapMonotone.ray := rfl

theorem isGap_iff {ψ : ℝ} {g : ℝ → ℝ} :
    IsGap ψ g ↔
      (∀ τ : ℝ, 0 < τ → Complex.besselK₀ (-K3Atoms.GapMonotone.ray ψ τ) /
          Complex.besselK₀ (K3Atoms.GapMonotone.ray ψ τ) =
        ‖Complex.besselK₀ (-K3Atoms.GapMonotone.ray ψ τ) /
          Complex.besselK₀ (K3Atoms.GapMonotone.ray ψ τ)‖ *
          Complex.exp ((π * g τ : ℝ) * Complex.I)) ∧
        ContinuousOn g (Ioi 0) ∧ Tendsto g (𝓝[>] 0) (𝓝 0) := by
  rw [IsGap, besselK₀_eq, ray_eq]

/-! ### The theorems -/

open K3Atoms.GapMonotone K3Atoms.BesselK0Gap in
theorem gap_exists_unique {ψ : ℝ} (hψ₀ : 0 < ψ) (hψ₁ : ψ < π) :
    (∃ g : ℝ → ℝ, IsGap ψ g) ∧
      ∀ g₁ g₂ : ℝ → ℝ, IsGap ψ g₁ → IsGap ψ g₂ → ∀ τ : ℝ, 0 < τ → g₁ τ = g₂ τ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hl, hc, h0⟩ := exists_gap_lift hψ₀ hψ₁
    exact ⟨g, isGap_iff.2 ⟨hl, hc, h0⟩⟩
  · intro g₁ g₂ h₁ h₂ τ hτ
    obtain ⟨l₁, c₁, z₁⟩ := isGap_iff.1 h₁
    obtain ⟨l₂, c₂, z₂⟩ := isGap_iff.1 h₂
    have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ g₁ s - g₂ s) 0 s := by
      intro s (hs : 0 < s)
      have d₁ := (K0Input.ofBessel hψ₀ hψ₁ l₁ c₁ z₁).hasDerivAt s hs
      have d₂ := (K0Input.ofBessel hψ₀ hψ₁ l₂ c₂ z₂).hasDerivAt s hs
      exact (d₁.sub d₂).congr_deriv (sub_self _)
    obtain ⟨a, ha⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hd s hs).deriv)
    have hlim : Tendsto (fun s ↦ g₁ s - g₂ s) (𝓝[>] 0) (𝓝 a) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs using (ha s hs).symm)
    have ha0 : a = 0 := tendsto_nhds_unique hlim (by simpa using z₁.sub z₂)
    linarith [ha τ hτ]

open K3Atoms.GapMonotone K3Atoms.BesselK0Gap in
theorem gap_monotone {ψ : ℝ} (hψ₀ : 0 < ψ) (hψ₁ : ψ < π) {g : ℝ → ℝ} (hg : IsGap ψ g) :
    AnalyticOnNhd ℝ g (Ioi 0) ∧ StrictMonoOn g (Ioi 0) ∧ (∀ τ : ℝ, 0 < τ → 0 < g τ) ∧
      (fun τ ↦ g τ - (2 / π * τ * Real.sin ψ + 1 / 2)) =O[atTop] (fun τ ↦ τ⁻¹) ∧
      (∃! τ₀ : ℝ, 0 < τ₀ ∧ g τ₀ = 1) ∧
      ∀ τ₀ : ℝ, 0 < τ₀ → g τ₀ = 1 → 0 < deriv g τ₀ := by
  obtain ⟨hl, hc, h0⟩ := isGap_iff.1 hg
  obtain ⟨hmono, τ₁, ⟨hτ₁, hg₁, -, -, hd₁⟩, -⟩ := K0Input.gap_monotone_besselK₀ hψ₀ hψ₁ hl hc h0
  have hpos : ∀ τ, 0 < τ → 0 < g τ := by
    have hge : ∀ s, 0 < s → 0 ≤ g s := fun s hs ↦ le_of_tendsto h0 (by
      filter_upwards [Ioo_mem_nhdsGT hs] with r hr using (hmono hr.1 hs hr.2).le)
    intro τ hτ
    exact (hge (τ / 2) (half_pos hτ)).trans_lt (hmono (half_pos hτ) hτ (half_lt_self hτ))
  obtain ⟨C, T, hT, hb⟩ := abs_gap_sub_le_besselK₀ hψ₀ hψ₁ hl hc h0
  refine ⟨analyticOnNhd_gap hψ₀ hψ₁ hl hc, hmono, hpos, ?_,
    ⟨τ₁, ⟨hτ₁, hg₁⟩, fun y hy ↦ hmono.injOn hy.1 hτ₁ (hy.2.trans hg₁.symm)⟩,
    fun τ₀ hτ₀ hg₀ ↦ (hmono.injOn hτ₀ hτ₁ (hg₀.trans hg₁.symm)) ▸ hd₁⟩
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop T] with τ hτ
  have hτ0 : 0 < τ := hT.trans_le hτ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hτ0,
    show g τ - (2 / π * τ * Real.sin ψ + 1 / 2) = g τ - 2 / π * τ * Real.sin ψ - 1 / 2 by ring,
    ← div_eq_mul_inv]
  exact hb τ hτ

open K3Atoms.GapMonotone in
theorem gap_reflect {ψ : ℝ} (hψ₀ : 0 < ψ) (hψ₁ : ψ < π) {g₁ g₂ : ℝ → ℝ} (h₁ : IsGap ψ g₁)
    (h₂ : IsGap (π - ψ) g₂) :
    (∀ τ : ℝ, 0 < τ → g₂ τ = g₁ τ) ∧ ∀ τ₀ : ℝ, 0 < τ₀ → (g₂ τ₀ = 1 ↔ g₁ τ₀ = 1) := by
  obtain ⟨l₁, c₁, z₁⟩ := isGap_iff.1 h₁
  obtain ⟨l₂, c₂, z₂⟩ := isGap_iff.1 h₂
  have key := (K0Input.τ₀_reflect (K0Input.ofBessel hψ₀ hψ₁ l₁ c₁ z₁)
    (K0Input.ofBessel (by linarith) (by linarith) l₂ c₂ z₂) rfl).1
  exact ⟨key, fun τ₀ hτ₀ ↦ by rw [key τ₀ hτ₀]⟩

open K3Atoms.GapMonotone K3Atoms.BesselK0Gap K3Atoms.BesselK0Input in
theorem re_inv_besselK₀_mul_pos {w : ℂ} (hw : 0 < w.im) :
    0 < (1 / (besselK₀ w * besselK₀ (-w))).re := by
  have hψ₀ : 0 < Complex.arg w := (Complex.arg_nonneg_iff.2 hw.le).lt_of_ne
    (fun h ↦ by rw [eq_comm, Complex.arg_eq_zero_iff] at h; linarith [h.2])
  have hψ₁ : Complex.arg w < π := (Complex.arg_le_pi w).lt_of_ne
    (fun h ↦ by rw [Complex.arg_eq_pi_iff] at h; linarith [h.2])
  have hτ : 0 < ‖w‖ := norm_pos_iff.2 (fun h ↦ by simp [h] at hw)
  obtain ⟨g, hl, hc, h0⟩ := exists_gap_lift hψ₀ hψ₁
  have key := (K0Input.ofBessel hψ₀ hψ₁ hl hc h0).toBesselGapInput.reF_pos hτ
  have hray : K3Atoms.GapMonotone.ray (Complex.arg w) ‖w‖ = w := Complex.norm_mul_exp_arg_mul_I w
  rw [hray] at key
  rw [besselK₀_eq, ← gapF_eq hw]
  exact key

end Palomar.EntryTime
