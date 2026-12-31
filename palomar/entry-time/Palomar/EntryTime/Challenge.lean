module

public import Mathlib

/-!
# The exact entry time on `ℙ¹` (Lemma 4.3 of arXiv:2608.12191v4)

This is the statement surface of the Palomar registration *entry time*. It imports only Mathlib.

**Context.** Along the quantum-cohomology central charge path of `ℙ¹`, the phase gap
`g = φ(𝒪(1)) − φ(𝒪)` of the two line bundles is, by the `Γ̂`-integral matching, the continuous
argument
`g = (1/π) arg (K₀(w e^{−iπ}) / K₀(w))`                                          (eq. (4.3))
of a ratio of Macdonald functions `K₀`, continued from `w → 0`, where it tends to `0`. This
identification, and the chamber structure below, are taken from the paper and are not formalized:
the statements here concern the Bessel-function quantity `g` only. The path
enters the algebraic chamber of the exceptional pair `(𝒪, 𝒪(1))` (where these two are the only
stable objects) exactly when `g` crosses `1`. Lemma 4.3 (*Exact entry time*) says that along every
ray the gap is real-analytic and strictly increasing, tends to `0⁺` at the origin, and satisfies
`g = (2/π) τ sin ψ + 1/2 + O(1/τ)`; hence it crosses `1` exactly once and transversally, and the
crossing radius `τ₀(ψ)` satisfies `τ₀(π − ψ) = τ₀(ψ)`.

**Normalisation.** The paper writes `w = 2mt e^{−iθ}` with `m > 0`, `sin θ < 0` and time `t > 0`,
and puts `τ := |w| = 2mt`, `ψ := arg w = −θ ∈ (0, π)`, `s := 4m |sin θ| / π`. Here the gap is a
function of `τ` on the ray of angle `ψ`; the paper's `g(t)` is `g(2mt)`, and the paper's linear
term `st` equals `(2/π) τ sin ψ`. For `ψ ∈ (0, π)` the point `w e^{−iπ}` is reached from `w` by a
clockwise rotation inside the cut plane `ℂ ∖ (−∞, 0]`, so `K₀(w e^{−iπ})` is the principal-branch
value `K₀(−w)`; the statements below use `K₀(−w)`.

## Statements

* `gap_exists_unique`: on every ray `ψ ∈ (0, π)` the gap exists and is unique on `(0, ∞)`;
* `gap_monotone`: Lemma 4.3 for *every* gap (real-analytic, strictly increasing, positive, the
  asymptote with the constant `1/2` and rate `O(1/τ)`, a unique and transversal crossing of `1`);
* `gap_reflect`: the gaps on the rays `ψ` and `π − ψ` coincide, hence `τ₀(π − ψ) = τ₀(ψ)`;
* `re_inv_besselK₀_mul_pos`: the inequality behind the monotonicity,
  `Re 1/(K₀(w) K₀(−w)) > 0` on the open upper half-plane.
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

/-- **The gap exists and is unique** (the definition (4.3) of `g` in arXiv:2608.12191v4 is
meaningful): along every ray of angle `ψ ∈ (0, π)` there is a gap in the sense of `IsGap`, and
any two gaps agree on `(0, ∞)`. -/
theorem gap_exists_unique {ψ : ℝ} (hψ₀ : 0 < ψ) (hψ₁ : ψ < π) :
    (∃ g : ℝ → ℝ, IsGap ψ g) ∧
      ∀ g₁ g₂ : ℝ → ℝ, IsGap ψ g₁ → IsGap ψ g₂ → ∀ τ : ℝ, 0 < τ → g₁ τ = g₂ τ := by
  sorry

/-- **Lemma 4.3 of arXiv:2608.12191v4 (Exact entry time).** Along every ray of angle
`ψ ∈ (0, π)` (the paper's rays with `sin θ < 0`), the gap `g` of (4.3), as a function of
`τ = |w|`:
* is real-analytic on `(0, ∞)`;
* is strictly increasing on `(0, ∞)`;
* is positive on `(0, ∞)`; together with `g → 0` as `τ → 0⁺` (part of `IsGap`) this is the
  paper's `g → 0⁺`;
* satisfies `g(τ) = (2/π) τ sin ψ + 1/2 + O(1/τ)` as `τ → ∞` (the paper's `st + 1/2 + O(1/t)`);
* takes the value `1` at exactly one `τ₀ > 0`, and the crossing is transversal: `g′(τ₀) > 0`. -/
theorem gap_monotone {ψ : ℝ} (hψ₀ : 0 < ψ) (hψ₁ : ψ < π) {g : ℝ → ℝ} (hg : IsGap ψ g) :
    AnalyticOnNhd ℝ g (Ioi 0) ∧ StrictMonoOn g (Ioi 0) ∧ (∀ τ : ℝ, 0 < τ → 0 < g τ) ∧
      (fun τ ↦ g τ - (2 / π * τ * Real.sin ψ + 1 / 2)) =O[atTop] (fun τ ↦ τ⁻¹) ∧
      (∃! τ₀ : ℝ, 0 < τ₀ ∧ g τ₀ = 1) ∧
      ∀ τ₀ : ℝ, 0 < τ₀ → g τ₀ = 1 → 0 < deriv g τ₀ := by
  sorry

/-- **Lemma 4.3 of arXiv:2608.12191v4, last clause: `τ₀(π − ψ) = τ₀(ψ)`.** For `ψ ∈ (0, π)`, the
gaps along the rays of angles `ψ` and `π − ψ` coincide on `(0, ∞)`; in particular they cross `1`
at the same radius `τ₀` (the second conjunct restates the first at the level `1`). -/
theorem gap_reflect {ψ : ℝ} (hψ₀ : 0 < ψ) (hψ₁ : ψ < π) {g₁ g₂ : ℝ → ℝ} (h₁ : IsGap ψ g₁)
    (h₂ : IsGap (π - ψ) g₂) :
    (∀ τ : ℝ, 0 < τ → g₂ τ = g₁ τ) ∧ ∀ τ₀ : ℝ, 0 < τ₀ → (g₂ τ₀ = 1 ↔ g₁ τ₀ = 1) := by
  sorry

/-- **The positivity behind Lemma 4.3.** For `Im w > 0`, `Re 1/(K₀(w) K₀(−w)) > 0`. In the paper
this is `Re F > 0` on the open upper half-plane for `F(w) = 1/(K₀(w) K₀(w e^{−iπ}))`, proved by the
minimum principle (compare Halpern-Leistner, arXiv:2301.13168, Lemma 27); since
`g′(τ) = Re F(τ e^{iψ}) / τ`, it gives the strict monotonicity of the gap. -/
theorem re_inv_besselK₀_mul_pos {w : ℂ} (hw : 0 < w.im) :
    0 < (1 / (besselK₀ w * besselK₀ (-w))).re := by
  sorry

end Palomar.EntryTime
