module

public import Mathlib
public import K3Atoms.SpecialValues

/-!
# The Painlevé I dictionary: poles of `q″ = 6q² + t` and cubic oscillators

Supports arXiv:2608.12191v4, §`subsec:det-divisor`: the dictionary `eq:det-dict-PI`,
`a = 2^{−1/5} t*`, `b = −28·2^{−4/5} h`, between pole data `(t*, h)` of Painlevé I and cubic
oscillators `y″ = (x³ + ax + b) y`. The exact algebra is proved here; the analytic input from Masoero's
paper is recorded as hypotheses (`MasoeroAtPole`, `PoleOscillatorCorrespondence`).

Conventions: `q″ = 6q² + t` (Kapaev's normalisation), `H = q′²/2 − 2q³ − tq`, `s = t − t*`;
`κ` is any number with `κ⁵ = 2` (in the paper `κ = 2^{1/5}`).

## Main results

* `laurent_next`: with the forced coefficients through `h`, the next three Laurent coefficients
  (of `s⁵, s⁶, s⁷`) are forced to be `0, t*²/300, t*/150` (polynomial residual identity for
  `Q = s²q`).
* `ham_finite_part`: for **any** tail values `u, v`,
  `H = s⁻¹ − 14h + s·P(t*, h, u, v, s)` with `P` an explicit polynomial: the finite part of the
  Hamiltonian at a pole is `−14h`.
* `frob_expansion`, `apparent_kapaev`, `apparent_bm`: the Frobenius obstruction at the double pole
  `λ = q` is `ρ² − R₀`; it vanishes identically for the Lax potential
  `V = 4λ³ + 2tλ + 2H − q′/(λ − q) + 3/(4(λ − q)²)`, and, under the map
  `(a, q_B, p, b) = (t/κ, κ²q, −q′/κ², 2H/κ⁴)`, the Bridgeland–Masoero condition `p² = Q₀(q_B)`
  of `lem:apparent` holds identically; `potential_scaling`: the two operators agree under
  `x = κ²λ`.
* `V_sub_eq`, `tendsto_V`: the apparent-singularity limit. `V_t(λ) − V* = s·F(s)` with `F`
  explicit and continuous at `s = 0`, so `V_t(λ) → V* = 4λ³ + 2t*λ − 28h` as `t → t*`;
  `Vstar_scaling`: `κ⁻⁴ V*(x/κ²) = x³ + (t*/κ)x − 28h/κ⁴`, which is `eq:det-dict-PI`.
* `bm_flow_*`: the isomonodromic flow `eq:PIflow` (`ħ = 1`, `r = 0`) is `q″ = 6q² + t` under
  the same map.
* Stokes data (`SibuyaData`, `MasoeroAtPole`): `C_quadratic` (Plücker:
  `ω⁻¹ C_{k−1} C_k + ω² C_{k+2} = 1`); `MasoeroAtPole.C_eq`: `C_k = r σ_{k+1}` with one constant
  `r`, `r² = −ω`; `MasoeroAtPole.omega_sq_mul_r`: Kapaev's relation `1 + s_k s_{k+1} = −i s_{k+3}`
  forces `ω² r = −i`; `r_eq_e10_pow_seven`: for `ω = e^{2πi/5}` this is `r = e^{7πi/10}`.
  Masoero's `Ψ_k` are indexed by `ℤ` with `Ψ_{k+5} = εΨ_k`; `eps_eq`, `eps_sq`: `ε = r⁵`,
  `ε² = −1`. (The unit coefficients of the relation force `ε ≠ 1`, since
  `∏ c_k/c_{k+2} = (−ω)⁵ = −1`; so the `Ψ_k` are indexed by `ℤ`, not by `ZMod 5`.)
* `PoleOscillatorCorrespondence.zero_set`: the zero set `{C₀ = 0}` is exactly the set of
  rescaled pole data of the solutions with `σ₁ = 0`; `stokes_const`: the `C_k` are the same at all
  pole data of one solution.
* `sibEx`, `masoeroEx`, `correspondenceEx`: an explicit instance (`C_k ≡ 1 + ω`, `σ ≡ −iφ`),
  so the hypotheses are consistent.

## What is assumed

`MasoeroAtPole` (Masoero, arXiv:0909.5537v2, Thm 2(iv), with uniqueness of subdominant solutions)
and the fields `kapaev` (Kapaev, nlin/0404026, (2.8′); Masoero Lemma 2(ii)) and `exists_sol`
(Masoero Lemma 3, converse part) of `PoleOscillatorCorrespondence` are hypotheses.
-/

@[expose] public section

noncomputable section

namespace K3Atoms.PainleveDictionary

open Complex Filter Topology

/-! ## The Laurent coefficients -/

/-- `Q = s² q` for the ansatz `q = s⁻² − (t/10)s² − s³/6 + hs⁴ + e₅s⁵ + e₆s⁶ + e₇s⁷`. -/
def Qpol (t h e5 e6 e7 s : ℂ) : ℂ :=
  1 + (-t / 10) * s ^ 4 + (-1 / 6) * s ^ 5 + h * s ^ 6 + e5 * s ^ 7 + e6 * s ^ 8 + e7 * s ^ 9

/-- `Q′`. -/
def dQpol (t h e5 e6 e7 s : ℂ) : ℂ :=
  4 * (-t / 10) * s ^ 3 + 5 * (-1 / 6) * s ^ 4 + 6 * h * s ^ 5 + 7 * e5 * s ^ 6
    + 8 * e6 * s ^ 7 + 9 * e7 * s ^ 8

/-- `Q″`. -/
def d2Qpol (t h e5 e6 e7 s : ℂ) : ℂ :=
  12 * (-t / 10) * s ^ 2 + 20 * (-1 / 6) * s ^ 3 + 30 * h * s ^ 4 + 42 * e5 * s ^ 5
    + 56 * e6 * s ^ 6 + 72 * e7 * s ^ 7

theorem hasDerivAt_Qpol (t h e5 e6 e7 s : ℂ) :
    HasDerivAt (Qpol t h e5 e6 e7) (dQpol t h e5 e6 e7 s) s := by
  have := ((((((hasDerivAt_const s (1 : ℂ)).add ((hasDerivAt_pow 4 s).const_mul (-t / 10))).add
    ((hasDerivAt_pow 5 s).const_mul (-1 / 6))).add ((hasDerivAt_pow 6 s).const_mul h)).add
    ((hasDerivAt_pow 7 s).const_mul e5)).add ((hasDerivAt_pow 8 s).const_mul e6)).add
    ((hasDerivAt_pow 9 s).const_mul e7)
  convert this using 1
  · ext x; simp only [Qpol, Pi.add_apply]
  · simp only [dQpol]; push_cast; ring

theorem hasDerivAt_dQpol (t h e5 e6 e7 s : ℂ) :
    HasDerivAt (dQpol t h e5 e6 e7) (d2Qpol t h e5 e6 e7 s) s := by
  have := (((((((hasDerivAt_pow 3 s).const_mul (4 * (-t / 10))).add
    ((hasDerivAt_pow 4 s).const_mul (5 * (-1 / 6)))).add ((hasDerivAt_pow 5 s).const_mul (6 * h))).add
    ((hasDerivAt_pow 6 s).const_mul (7 * e5))).add ((hasDerivAt_pow 7 s).const_mul (8 * e6))).add
    ((hasDerivAt_pow 8 s).const_mul (9 * e7)))
  convert this using 1
  · ext x; simp only [dQpol, Pi.add_apply]
  · simp only [d2Qpol]; push_cast; ring

/-- The remainder of `laurent_next`. -/
def Rlaurent (t h e5 e6 e7 s : ℂ) : ℂ :=
  -6*e5^2*s^4 - 12*e5*e6*s^5 - 12*e5*e7*s^6 - 12*e5*h*s^3 + 2*e5*s^2 + 6*e5*s*t/5
    - 6*e6^2*s^6 - 12*e6*e7*s^7 - 12*e6*h*s^4 + 2*e6*s^3 + 6*e6*s^2*t/5 - 6*e7^2*s^8
    - 12*e7*h*s^5 + 2*e7*s^4 + 6*e7*s^3*t/5 - 6*h^2*s^2 + 2*h*s + 6*h*t/5 - 1/6

/-- **The residual of `q″ = 6q² + t* + s` in the variable `Q = s²q`.** Multiplying the equation
by `s⁴` gives `s²Q″ − 4sQ′ + 6Q − 6Q² − (t* + s)s⁴`; for the ansatz with the forced coefficients
through `h` it equals `8e₅s⁷ + (18e₆ − 3t*²/50)s⁸ + (30e₇ − t*/5)s⁹ + s¹⁰R`. The coefficient of
`s^n` in the linear part is `(n − 6)(n + 1)`, which vanishes at `n = 6` (the free `h`). -/
theorem laurent_residual_Q (t h e5 e6 e7 s : ℂ) :
    s ^ 2 * d2Qpol t h e5 e6 e7 s - 4 * s * dQpol t h e5 e6 e7 s + 6 * Qpol t h e5 e6 e7 s
        - 6 * Qpol t h e5 e6 e7 s ^ 2 - (t + s) * s ^ 4
      = 8 * e5 * s ^ 7 + (18 * e6 - 3 * t ^ 2 / 50) * s ^ 8 + (30 * e7 - t / 5) * s ^ 9
        + s ^ 10 * Rlaurent t h e5 e6 e7 s := by
  simp only [Qpol, dQpol, d2Qpol, Rlaurent]; ring

/-- **The next Laurent coefficients are forced:** the residual vanishes through `s⁹` iff
`e₅ = 0`, `e₆ = t*²/300`, `e₇ = t*/150`. -/
theorem laurent_next (t e5 e6 e7 : ℂ) :
    (8 * e5 = 0 ∧ 18 * e6 - 3 * t ^ 2 / 50 = 0 ∧ 30 * e7 - t / 5 = 0) ↔
      (e5 = 0 ∧ e6 = t ^ 2 / 300 ∧ e7 = t / 150) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination h1 / 8, by linear_combination h2 / 18,
      by linear_combination h3 / 30⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩

/-! ## The finite part of the Hamiltonian -/

/-- The Laurent ansatz with an arbitrary tail value `u`:
`q = s⁻² − (t*/10)s² − s³/6 + hs⁴ + s⁵u`. -/
def qT (t h u s : ℂ) : ℂ := s⁻¹ ^ 2 + (-t / 10) * s ^ 2 + (-1 / 6) * s ^ 3 + h * s ^ 4 + s ^ 5 * u

/-- The derivative ansatz with an arbitrary tail value `v`:
`q′ = −2s⁻³ − (t*/5)s − s²/2 + 4hs³ + s⁴v`. -/
def dqT (t h v s : ℂ) : ℂ :=
  -2 * s⁻¹ ^ 3 + 2 * (-t / 10) * s + 3 * (-1 / 6) * s ^ 2 + 4 * h * s ^ 3 + s ^ 4 * v

/-- The Painlevé I Hamiltonian `H = q′²/2 − 2q³ − tq` (so `dH/dt = −q` along solutions). -/
def ham (t q dq : ℂ) : ℂ := dq ^ 2 / 2 - 2 * q ^ 3 - t * q

/-- The polynomial `P` of `ham_finite_part`. -/
def Pham (t h u v s : ℂ) : ℂ :=
  -2*h^3*s^11 - 6*h^2*s^12*u + h^2*s^10 + 3*h^2*s^9*t/5 + 2*h^2*s^5 - 6*h*s^13*u^2
    + 2*h*s^11*u + 6*h*s^10*t*u/5 - h*s^9/6 - h*s^8*t/5 - 3*h*s^7*t^2/50 - 12*h*s^6*u
    + 4*h*s^6*v - h*s^4 - 3*h*s^3*t/5 - 2*s^14*u^3 + s^12*u^2 + 3*s^11*t*u^2/5 - s^10*u/6
    - s^9*t*u/5 - 3*s^8*t^2*u/50 + s^8/108 + s^7*t/60 - 6*s^7*u^2 + s^7*v^2/2 + s^6*t^2/100
    + s^5*t^3/500 + s^5*u - s^5*v/2 + s^4*t*u/5 - s^4*t*v/5 + s^3/8 + s^2*t/6 + 3*s*t^2/50
    - 6*u - 2*v

/-- **The finite part of the Hamiltonian at a pole is `−14h`.** For every value of the tails
`u`, `v` (in particular for the true Laurent series, where `u = O(s)`, `v = O(s)`),
`H(t* + s) = s⁻¹ − 14h + s·P`. The `s⁰` term collects `−8h` from `q′²/2` and `−6h` from
`−2q³`; `−tq` contributes nothing. -/
theorem ham_finite_part (t h u v : ℂ) {s : ℂ} (hs : s ≠ 0) :
    ham (t + s) (qT t h u s) (dqT t h v s) = s⁻¹ - 14 * h + s * Pham t h u v s := by
  simp only [ham, qT, dqT, Pham]
  field_simp
  ring

/-! ## The apparent singularity -/

/-- **Frobenius at the double pole.** For `y = T^{−1/2}u`, the equation
`y″ = (3/(4T²) + ρ/T + R₀ + R₁T + ⋯) y` reads `T u″ − u′ = (ρ + R₀T + R₁T² + ⋯) u`. With
`u = 1 + c₁T + c₂T² + c₃T³` the coefficients of `T⁰` and `T¹` are `−c₁ − ρ` and `−ρc₁ − R₀`;
`c₂` drops out of the second (the resonance of the exponents `−1/2, 3/2`). -/
theorem frob_expansion (ρ R₀ R₁ c₁ c₂ c₃ T : ℂ) :
    T * (2 * c₂ + 6 * c₃ * T) - (c₁ + 2 * c₂ * T + 3 * c₃ * T ^ 2)
        - (ρ + R₀ * T + R₁ * T ^ 2) * (1 + c₁ * T + c₂ * T ^ 2 + c₃ * T ^ 3)
      = (-c₁ - ρ) + (-ρ * c₁ - R₀) * T
        + T ^ 2 * (3 * c₃ - ρ * c₂ - R₀ * c₁ - R₁ - (ρ * c₃ + R₀ * c₂ + R₁ * c₁) * T
          - (R₀ * c₃ + R₁ * c₂) * T ^ 2 - R₁ * c₃ * T ^ 3) := by
  ring

/-- With `c₁ = −ρ` forced at `T⁰`, the obstruction at `T¹` is `ρ² − R₀`: the singularity is
apparent (no logarithm) iff `R₀ = ρ²`. -/
theorem frob_obstruction (ρ R₀ : ℂ) : -ρ * (-ρ) - R₀ = ρ ^ 2 - R₀ := by ring

/-- **The Lax potential has an apparent singularity, identically.** For
`V = 4λ³ + 2tλ + 2H − q′/(λ − q) + 3/(4(λ − q)²)` the residue is `ρ = −q′` and the regular part
at `λ = q` is `R₀ = 4q³ + 2tq + 2H = q′² = ρ²`. -/
theorem apparent_kapaev (t q dq : ℂ) :
    4 * q ^ 3 + 2 * t * q + 2 * ham t q dq = (-dq) ^ 2 := by
  simp only [ham]; ring

/-- **The Bridgeland–Masoero condition `p² = q_B³ + a q_B + b` (`lem:apparent`) under the map**
`a = t/κ`, `q_B = κ²q`, `p = −q′/κ²`, `b = 2H/κ⁴`, for `κ⁵ = 2`. -/
theorem apparent_bm {κ : ℂ} (hκ : κ ^ 5 = 2) (t q dq : ℂ) :
    (-dq / κ ^ 2) ^ 2 = (κ ^ 2 * q) ^ 3 + t / κ * (κ ^ 2 * q) + 2 * ham t q dq / κ ^ 4 := by
  have hκ0 : κ ≠ 0 := by rintro rfl; norm_num at hκ
  simp only [ham]
  field_simp
  linear_combination (-(q ^ 3 * (κ ^ 5 + 2) + q * t)) * hκ

/-- **The two operators agree.** Under `x = κ²λ` (`κ⁵ = 2`), `κ⁴` times the Bridgeland–Masoero
potential `x³ + ax + b + p/(x − q_B) + 3/(4(x − q_B)²)` (`ħ = 1`, `r = 0`) with the map of
`apparent_bm` is the Lax potential `V` (`d²/dλ² = κ⁴ d²/dx²`). -/
theorem potential_scaling {κ : ℂ} (hκ : κ ^ 5 = 2) (t q dq lam : ℂ) (hl : lam ≠ q) :
    κ ^ 4 * ((κ ^ 2 * lam) ^ 3 + t / κ * (κ ^ 2 * lam) + 2 * ham t q dq / κ ^ 4
        + (-dq / κ ^ 2) / (κ ^ 2 * lam - κ ^ 2 * q) + 3 / (4 * (κ ^ 2 * lam - κ ^ 2 * q) ^ 2))
      = 4 * lam ^ 3 + 2 * t * lam + 2 * ham t q dq - dq / (lam - q)
        + 3 / (4 * (lam - q) ^ 2) := by
  have hκ0 : κ ≠ 0 := by rintro rfl; norm_num at hκ
  have hlq : lam - q ≠ 0 := sub_ne_zero.mpr hl
  have h10 : κ ^ 10 = 4 := by rw [show κ ^ 10 = (κ ^ 5) ^ 2 by ring, hκ]; norm_num
  have e1 : κ ^ 2 * lam - κ ^ 2 * q = κ ^ 2 * (lam - q) := by ring
  rw [e1]
  simp only [ham]
  field_simp
  linear_combination (4 * (lam - q) ^ 2 * lam * ((κ ^ 5 + 2) * lam ^ 2 + t)) * hκ

/-! ## The apparent-singularity limit -/

/-- `m = s²(q − λ) = 1 − λs² − (t*/10)s⁴ − s⁵/6 + hs⁶ + s⁷u`. -/
def mT (t h u lam s : ℂ) : ℂ :=
  1 - lam * s ^ 2 + (-t / 10) * s ^ 4 + (-1 / 6) * s ^ 5 + h * s ^ 6 + s ^ 7 * u

/-- `K = (2m + s³q′)/s²`. -/
def KT (t h u v lam s : ℂ) : ℂ :=
  -2 * lam + 4 * (-t / 10) * s ^ 2 + 5 * (-1 / 6) * s ^ 3 + 6 * h * s ^ 4 + s ^ 5 * (2 * u + v)

/-- The Lax potential `V = 4λ³ + 2tλ + 2H − q′/(λ − q) + 3/(4(λ − q)²)`. -/
def Vlax (t q dq lam : ℂ) : ℂ :=
  4 * lam ^ 3 + 2 * t * lam + 2 * ham t q dq - dq / (lam - q) + 3 / (4 * (lam - q) ^ 2)

/-- The limit potential `V* = 4λ³ + 2t*λ − 28h`. -/
def Vstar (t h lam : ℂ) : ℂ := 4 * lam ^ 3 + 2 * t * lam - 28 * h

/-- The function `F` with `V_t − V* = s F`. -/
def FT (t h u v lam s : ℂ) : ℂ :=
  2 * lam + 2 * Pham t h u v s + KT t h u v lam s / mT t h u lam s
    + 3 * s ^ 3 / (4 * mT t h u lam s ^ 2)

theorem lam_sub_qT (t h u lam : ℂ) {s : ℂ} (hs : s ≠ 0) :
    lam - qT t h u s = -(mT t h u lam s) / s ^ 2 := by
  simp only [qT, mT]; field_simp; ring

/-- **The limit identity.** For `s ≠ 0` and `m ≠ 0` (i.e. `λ ≠ q`),
`V_{t*+s}(λ) − V*(λ) = s·F(s)`: the poles `2/s` of `2H` and of `−q′/(λ − q)` cancel, and the
double pole contributes `3s⁴/(4m²)`. -/
theorem V_sub_eq (t h u v lam : ℂ) {s : ℂ} (hs : s ≠ 0) (hm : mT t h u lam s ≠ 0) :
    Vlax (t + s) (qT t h u s) (dqT t h v s) lam - Vstar t h lam = s * FT t h u v lam s := by
  have hl := lam_sub_qT t h u lam hs
  simp only [Vlax, Vstar, FT]
  rw [ham_finite_part t h u v hs, hl]
  simp only [dqT, KT]
  field_simp
  simp only [mT]
  ring

theorem mT_zero (t h u lam : ℂ) : mT t h u lam 0 = 1 := by simp [mT]

attribute [irreducible] Pham KT mT

/-- **The apparent singularity escapes and the potential converges.** If the tails `u(s)`,
`v(s)` are continuous at `0` (true for the convergent Laurent series of a solution), then
`V_{t*+s}(λ) → 4λ³ + 2t*λ − 28h` as `s → 0`, `s ≠ 0`. -/
theorem tendsto_V (t h lam : ℂ) {u v : ℂ → ℂ} (hu : ContinuousAt u 0) (hv : ContinuousAt v 0) :
    Tendsto (fun s => Vlax (t + s) (qT t h (u s) s) (dqT t h (v s) s) lam) (𝓝[≠] 0)
      (𝓝 (Vstar t h lam)) := by
  have hmc : ContinuousAt (fun s => mT t h (u s) lam s) 0 := by unfold mT; fun_prop
  have hm0 : mT t h (u 0) lam 0 ≠ 0 := by rw [mT_zero]; exact one_ne_zero
  have hP : ContinuousAt (fun s => Pham t h (u s) (v s) s) 0 := by unfold Pham; fun_prop
  have hK : ContinuousAt (fun s => KT t h (u s) (v s) lam s) 0 := by unfold KT; fun_prop
  have hm2 : 4 * mT t h (u 0) lam 0 ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hm0)
  have hFc : ContinuousAt (fun s => FT t h (u s) (v s) lam s) 0 := by
    unfold FT
    fun_prop (disch := assumption)
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      Vstar t h lam + s * FT t h (u s) (v s) lam s
        = Vlax (t + s) (qT t h (u s) s) (dqT t h (v s) s) lam := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), mT t h (u s) lam s ≠ 0 := hmc.eventually_ne hm0
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs1 hs2
    have hs0 : s ≠ 0 := by simpa using hs2
    linear_combination -(V_sub_eq t h (u s) (v s) lam hs0 hs1)
  refine Tendsto.congr' hev ?_
  have : Tendsto (fun s => Vstar t h lam + s * FT t h (u s) (v s) lam s) (𝓝 0)
      (𝓝 (Vstar t h lam + 0 * FT t h (u 0) (v 0) lam 0)) :=
    tendsto_const_nhds.add (continuousAt_id.tendsto.mul hFc.tendsto)
  simpa using this.mono_left nhdsWithin_le_nhds

/-- **`eq:det-dict-PI`.** Under `x = κ²λ`, `κ⁻⁴V*(x/κ²) = x³ + (t*/κ)x − 28h/κ⁴`, i.e.
`a = 2^{−1/5}t*` and `b = −28·2^{−4/5}h` for `κ = 2^{1/5}`. -/
theorem Vstar_scaling {κ : ℂ} (hκ : κ ^ 5 = 2) (t h x : ℂ) :
    Vstar t h (x / κ ^ 2) / κ ^ 4 = x ^ 3 + t / κ * x + (-28 * h / κ ^ 4) := by
  have hκ0 : κ ≠ 0 := by rintro rfl; norm_num at hκ
  have h10 : κ ^ 10 = 4 := by rw [show κ ^ 10 = (κ ^ 5) ^ 2 by ring, hκ]; norm_num
  simp only [Vstar]
  field_simp
  linear_combination (-(x ^ 3 * (κ ^ 5 + 2) + κ ^ 4 * x * t)) * hκ

/-! ## The Bridgeland–Masoero flow is Painlevé I -/

section BMFlow

variable {κ : ℂ} (hκ : κ ^ 5 = 2) (t q dq d2q : ℂ)
include hκ

/-- Along `d/da = κ d/dt`: `dq_B/da = κ·κ²q′ = −2p`. -/
theorem bm_flow_q : κ * (κ ^ 2 * dq) = -2 * (-dq / κ ^ 2) := by
  have hκ0 : κ ≠ 0 := by rintro rfl; norm_num at hκ
  field_simp; linear_combination dq * hκ

/-- `dp/da = κ·(−q″/κ²) = −(3q_B² + a)` **iff** `q″ = 6q² + t`. -/
theorem bm_flow_p : κ * (-d2q / κ ^ 2) = -(3 * (κ ^ 2 * q) ^ 2 + t / κ) ↔ d2q = 6 * q ^ 2 + t := by
  have hκ0 : κ ≠ 0 := by rintro rfl; norm_num at hκ
  constructor
  · intro h
    field_simp at h
    linear_combination -h + 3 * q ^ 2 * hκ
  · intro h
    rw [h]
    field_simp
    linear_combination 3 * q ^ 2 * hκ

/-- `db/da = κ·2H′/κ⁴ = −q_B`, using `H′ = −q` (`∂_t H`). -/
theorem bm_flow_b : κ * (2 * (-q) / κ ^ 4) = -(κ ^ 2 * q) := by
  have hκ0 : κ ≠ 0 := by rintro rfl; norm_num at hκ
  field_simp; linear_combination q * hκ

end BMFlow

/-! ## Stokes data: Sibuya's `C_k` and Masoero's `σ_k` -/

/-- The determinant of two vectors of `ℂ²` (the Wronskian of two solutions, in Cauchy data). -/
def det2 (v w : Fin 2 → ℂ) : ℂ := v 0 * w 1 - v 1 * w 0

theorem det2_swap (v w : Fin 2 → ℂ) : det2 w v = -det2 v w := by simp only [det2]; ring

theorem plucker (a b c d : Fin 2 → ℂ) :
    det2 a c * det2 b d = det2 a b * det2 c d + det2 a d * det2 b c := by
  simp only [det2]; ring

/-- Sibuya's five solutions `y_k` of `y″ = (x³ + ax + b) y` at one point `(a, b)`, as Cauchy data,
with the adjacent Wronskians `W[y_{k+1}, y_{k+2}] = ω⁻¹ W[y_k, y_{k+1}]` (`W[y_k, y_{k+1}] =
2i ω^{−k} e^{−iπ/5}` in the paper), all nonzero. -/
structure SibuyaData where
  /-- The solutions `y_k`, `k ∈ ℤ/5`. -/
  y : ZMod 5 → Fin 2 → ℂ
  /-- The rotation constant. -/
  ω : ℂ
  hω : ω ≠ 0
  hadj : ∀ k, det2 (y (k + 1)) (y (k + 2)) = ω⁻¹ * det2 (y k) (y (k + 1))
  hne : ∀ k, det2 (y k) (y (k + 1)) ≠ 0

namespace SibuyaData

variable (S : SibuyaData)

/-- Sibuya's Stokes multiplier `C_k = W[y_k, y_{k+2}] / W[y_{k+1}, y_{k+2}]`. -/
def C (k : ZMod 5) : ℂ :=
  det2 (S.y k) (S.y (k + 2)) / det2 (S.y (k + 1)) (S.y (k + 2))

/-- **The quadratic relations (Plücker):** `ω⁻¹ C_{k−1} C_k + ω² C_{k+2} = 1`, given `ω⁵ = 1`. -/
theorem C_quadratic (h5 : S.ω ^ 5 = 1) (k : ZMod 5) :
    S.ω⁻¹ * S.C (k - 1) * S.C k + S.ω ^ 2 * S.C (k + 2) = 1 := by
  have hω := S.hω
  have five : (5 : ZMod 5) = 0 := rfl
  have e0 : k - 1 + 1 = k := by ring
  have e1 : k - 1 + 2 = k + 1 := by ring
  have e3 : k + 2 + 2 = k - 1 := by linear_combination five
  have e4 : k + 2 + 1 = k + 3 := by ring
  have e5 : k + 3 + 1 = k - 1 := by linear_combination five
  set w := det2 (S.y (k - 1)) (S.y k) with hw
  have a1 : det2 (S.y k) (S.y (k + 1)) = S.ω⁻¹ * w := by
    have := S.hadj (k - 1); rwa [e0, e1] at this
  have a2 : det2 (S.y (k + 1)) (S.y (k + 2)) = S.ω⁻¹ ^ 2 * w := by
    rw [S.hadj k, a1]; ring
  have a3 : det2 (S.y (k + 2)) (S.y (k + 3)) = S.ω⁻¹ ^ 3 * w := by
    have := S.hadj (k + 1)
    rw [show k + 1 + 1 = k + 2 by ring, show k + 1 + 2 = k + 3 by ring] at this
    rw [this, a2]; ring
  have a4 : det2 (S.y (k + 3)) (S.y (k - 1)) = S.ω⁻¹ ^ 4 * w := by
    have := S.hadj (k + 2)
    rw [e4, show k + 2 + 2 = k - 1 from e3] at this
    rw [this, a3]; ring
  have hw0 : w ≠ 0 := by
    have := S.hne (k - 1); rwa [e0] at this
  have hC1 : S.C (k - 1) = det2 (S.y (k - 1)) (S.y (k + 1)) / (S.ω⁻¹ * w) := by
    simp only [C]; rw [e0, e1, a1]
  have hC2 : S.C k = det2 (S.y k) (S.y (k + 2)) / (S.ω⁻¹ ^ 2 * w) := by
    simp only [C]; rw [a2]
  have hC3 : S.C (k + 2) = det2 (S.y (k + 2)) (S.y (k - 1)) / (S.ω⁻¹ ^ 4 * w) := by
    simp only [C]; rw [e3, e4, a4]
  have hpl := plucker (S.y (k - 1)) (S.y k) (S.y (k + 1)) (S.y (k + 2))
  rw [det2_swap (S.y (k + 2)) (S.y (k - 1)), ← hw, a1, a2] at hpl
  rw [hC1, hC2, hC3]
  have e : S.ω * S.ω⁻¹ = 1 := mul_inv_cancel₀ hω
  field_simp
  linear_combination S.ω ^ 2 * hpl + w * det2 (S.y (k + 2)) (S.y (k - 1)) * S.ω * h5
    + w ^ 2 * (S.ω * S.ω⁻¹ + 1) * e - w * det2 (S.y (k + 2)) (S.y (k - 1)) * S.ω * e

end SibuyaData

/-- **Masoero's theorem at one pole, recorded as a hypothesis.** At a pole datum of a solution of
Painlevé I with monodromy data `σ`, the limits `Ψ_k` of [Masoero, Thm 2(ii)–(iv)] are solutions of
the limit cubic oscillator, subdominant on the same rays as Sibuya's `y_k` (the variables differ by
a positive factor), and satisfy `Ψ_{k−1} = Ψ_{k+1} + σ_k Ψ_k` (his eq. (4) and Thm 2(iv)). The
`Ψ_k` are indexed by `ℤ`: continuing once around `λ = ∞` multiplies them by a constant `ε`
(`ε = ∓i`, from the branch of `λ^{1/4}`; compare Kapaev's (2.7)), while `σ` is `5`-periodic. By
uniqueness of subdominant solutions, `y_k = c_k Ψ_k` with `c_k ≠ 0`. -/
structure MasoeroAtPole (S : SibuyaData) (σ : ZMod 5 → ℂ) where
  /-- Masoero's solutions `Ψ_k`, `k ∈ ℤ`. -/
  Ψ : ℤ → Fin 2 → ℂ
  /-- The proportionality constants `y_k = c_k Ψ_k`. -/
  c : ℤ → ℂ
  /-- The monodromy of the labelling: `Ψ_{k+5} = ε Ψ_k`. -/
  ε : ℂ
  hc : ∀ k, c k ≠ 0
  hy : ∀ k : ℤ, S.y (k : ZMod 5) = c k • Ψ k
  hε : ∀ k, Ψ (k + 5) = ε • Ψ k
  hΨ : ∀ k : ℤ, Ψ k = σ ((k + 1 : ℤ) : ZMod 5) • Ψ (k + 1) + Ψ (k + 2)

namespace MasoeroAtPole

variable {S : SibuyaData} {σ : ZMod 5 → ℂ} (M : MasoeroAtPole S σ)

theorem det2_y (j k : ℤ) :
    det2 (S.y (j : ZMod 5)) (S.y (k : ZMod 5)) = M.c j * M.c k * det2 (M.Ψ j) (M.Ψ k) := by
  simp only [M.hy, det2, Pi.smul_apply, smul_eq_mul]; ring

theorem det2_Ψ_succ (k : ℤ) :
    det2 (M.Ψ k) (M.Ψ (k + 1)) = -det2 (M.Ψ (k + 1)) (M.Ψ (k + 2)) := by
  rw [M.hΨ k]; simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem det2_Ψ_skip (k : ℤ) :
    det2 (M.Ψ k) (M.Ψ (k + 2)) = σ ((k + 1 : ℤ) : ZMod 5) * det2 (M.Ψ (k + 1)) (M.Ψ (k + 2)) := by
  rw [M.hΨ k]; simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem det2_Ψ_ne (k : ℤ) : det2 (M.Ψ k) (M.Ψ (k + 1)) ≠ 0 := by
  intro h
  apply S.hne (k : ZMod 5)
  have := M.det2_y k (k + 1)
  push_cast at this
  rw [this, h, mul_zero]

theorem hadj_int (k : ℤ) :
    det2 (S.y ((k + 1 : ℤ) : ZMod 5)) (S.y ((k + 2 : ℤ) : ZMod 5))
      = S.ω⁻¹ * det2 (S.y (k : ZMod 5)) (S.y ((k + 1 : ℤ) : ZMod 5)) := by
  push_cast; exact S.hadj k

/-- `c_k / c_{k+2} = −ω`. -/
theorem c_ratio (k : ℤ) : M.c k = -S.ω * M.c (k + 2) := by
  have h := hadj_int (S := S) k
  rw [M.det2_y, M.det2_y, M.det2_Ψ_succ] at h
  have hne := M.det2_Ψ_ne (k + 1)
  rw [show k + 1 + 1 = k + 2 by ring] at hne
  have hc1 := M.hc (k + 1)
  have e : S.ω * S.ω⁻¹ = 1 := mul_inv_cancel₀ S.hω
  have h' : M.c (k + 1) * det2 (M.Ψ (k + 1)) (M.Ψ (k + 2)) * (M.c (k + 2) * S.ω + M.c k) = 0 := by
    linear_combination S.ω * h - (M.c k * M.c (k + 1) * det2 (M.Ψ (k + 1)) (M.Ψ (k + 2))) * e
  rcases mul_eq_zero.mp h' with h'' | h''
  · exact absurd h'' (mul_ne_zero hc1 hne)
  · linear_combination h''

/-- `c_k = ε c_{k+5}`. -/
theorem c_period (k : ℤ) : M.c k = M.ε * M.c (k + 5) := by
  have h1 := M.hy (k + 5)
  have h2 := M.hy k
  have hcast : ((k + 5 : ℤ) : ZMod 5) = (k : ZMod 5) := by
    push_cast; rw [show (5 : ZMod 5) = 0 from rfl, add_zero]
  rw [hcast, h2, M.hε, smul_smul] at h1
  -- `Ψ_k ≠ 0` since `det(Ψ_k, Ψ_{k+1}) ≠ 0`
  have hne := M.det2_Ψ_ne k
  have hv : M.Ψ k ≠ 0 := by
    intro h0; apply hne; simp [det2, h0]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  have := mul_right_cancel₀ hi this
  linear_combination this

/-- The ratio `r_k = c_k / c_{k+1}`. -/
def r (k : ℤ) : ℂ := M.c k / M.c (k + 1)

theorem r_mul_r (k : ℤ) : M.r k * M.r (k + 1) = -S.ω := by
  simp only [r]
  rw [show k + 1 + 1 = k + 2 by ring]
  have h2 := M.hc (k + 2); have h1 := M.hc (k + 1)
  rw [M.c_ratio k]; field_simp

theorem r_ne (k : ℤ) : M.r k ≠ 0 := div_ne_zero (M.hc k) (M.hc (k + 1))

theorem r_add_two (k : ℤ) : M.r (k + 2) = M.r k := by
  have h1 := M.r_mul_r k
  have h2 := M.r_mul_r (k + 1)
  rw [show k + 1 + 1 = k + 2 by ring] at h2
  have hne := M.r_ne (k + 1)
  have : M.r (k + 1) * (M.r (k + 2) - M.r k) = 0 := by linear_combination h2 - h1
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hne
  · linear_combination h

theorem r_add_five (k : ℤ) : M.r (k + 5) = M.r k := by
  simp only [r]
  rw [M.c_period k, M.c_period (k + 1), show k + 1 + 5 = k + 5 + 1 by ring]
  have hε : M.ε ≠ 0 := by
    intro h0; have := M.c_period k; rw [h0, zero_mul] at this; exact M.hc k this
  have := M.hc (k + 5 + 1)
  field_simp

/-- **One constant:** `r_k = r_0` for every `k` (the period `5` is odd). -/
theorem r_const (k : ℤ) : M.r k = M.r 0 := by
  have step : ∀ j : ℤ, M.r (j + 1) = M.r j := by
    intro j
    have := M.r_add_five j
    rw [show j + 5 = j + 1 + 2 + 2 by ring, M.r_add_two, M.r_add_two] at this
    exact this
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [step, ih]
  | pred n ih =>
    have := step (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -n by ring] at this
    rw [← this, ih]

theorem r_sq : M.r 0 ^ 2 = -S.ω := by
  have := M.r_mul_r 0; rw [zero_add, M.r_const 1] at this; linear_combination this

/-- The twist is `ε = r⁵`; with `r² = −ω` and `ω⁵ = 1` this gives `ε² = −1`. -/
theorem eps_eq : M.ε = M.r 0 ^ 5 := by
  have h : ∀ k : ℤ, M.c k = M.r 0 * M.c (k + 1) := by
    intro k
    have hk : M.r k * M.c (k + 1) = M.c k := by
      have := M.hc (k + 1); simp only [r]; field_simp
    rw [M.r_const] at hk; exact hk.symm
  have h5 : M.c 0 = M.r 0 ^ 5 * M.c 5 := by
    have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3; have e4 := h 4
    norm_num at e0 e1 e2 e3 e4
    rw [e0, e1, e2, e3, e4]; ring
  have hp := M.c_period 0
  rw [zero_add] at hp
  have hc5 := M.hc 5
  have : (M.ε - M.r 0 ^ 5) * M.c 5 = 0 := by linear_combination h5 - hp
  rcases mul_eq_zero.mp this with h' | h'
  · linear_combination h'
  · exact absurd h' hc5

theorem eps_sq (h5 : S.ω ^ 5 = 1) : M.ε ^ 2 = -1 := by
  rw [M.eps_eq, show (M.r 0 ^ 5) ^ 2 = (M.r 0 ^ 2) ^ 5 by ring, M.r_sq]
  linear_combination -h5

/-- **The dictionary at a pole:** `C_k = r σ_{k+1}` with one constant `r`, `r² = −ω`. -/
theorem C_eq (k : ZMod 5) : S.C k = M.r 0 * σ (k + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ZMod 5) = k := ⟨k.val, by simp⟩
  have e1 : (n : ZMod 5) + 1 = ((n + 1 : ℤ) : ZMod 5) := by push_cast; ring
  have e2 : (n : ZMod 5) + 2 = ((n + 2 : ℤ) : ZMod 5) := by push_cast; ring
  simp only [SibuyaData.C]
  rw [e1, e2, M.det2_y, M.det2_y, M.det2_Ψ_skip, ← M.r_const n]
  have hne := M.det2_Ψ_ne (n + 1)
  rw [show n + 1 + 1 = n + 2 by ring] at hne
  have h1 := M.hc (n + 1); have h2 := M.hc (n + 2)
  simp only [r]; field_simp

include M in
theorem C_eq_zero_iff (k : ZMod 5) : S.C k = 0 ↔ σ (k + 1) = 0 := by
  rw [M.C_eq]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (M.r_ne 0), fun h => by rw [h, mul_zero]⟩

/-- **The sign of `r`.** If `ω⁵ = 1` and the multipliers satisfy Kapaev's relations
`1 + σ_k σ_{k+1} = −i σ_{k+3}` (Kapaev (2.8′), Masoero Lemma 2(ii)), then `ω² r = −i`. -/
theorem omega_sq_mul_r (h5 : S.ω ^ 5 = 1) (hK : ∀ k, 1 + σ k * σ (k + 1) = -I * σ (k + 3)) :
    S.ω ^ 2 * M.r 0 = -I := by
  have hω := S.hω
  -- from the Plücker relation and `C = rσ`: `1 + σ_k σ_{k+1} = ω² r σ_{k+3}`
  have key : ∀ k : ZMod 5, (S.ω ^ 2 * M.r 0 + I) * σ (k + 4) = 0 := by
    intro k
    have hq := S.C_quadratic h5 (k + 1)
    rw [M.C_eq, M.C_eq, M.C_eq] at hq
    rw [show k + 1 - 1 + 1 = k + 1 by ring, show k + 1 + 1 = k + 2 by ring,
      show k + 1 + 2 + 1 = k + 4 by ring] at hq
    have hr := M.r_sq
    have hk := hK (k + 1)
    rw [show k + 1 + 1 = k + 2 by ring, show k + 1 + 3 = k + 4 by ring] at hk
    have e : S.ω * S.ω⁻¹ = 1 := mul_inv_cancel₀ hω
    have : S.ω * ((S.ω ^ 2 * M.r 0 + I) * σ (k + 4)) = 0 := by
      linear_combination S.ω * hq - σ (k + 1) * σ (k + 2) * M.r 0 ^ 2 * e
        - σ (k + 1) * σ (k + 2) * hr + S.ω * hk
    exact (mul_eq_zero.mp this).resolve_left hω
  by_contra hne
  have hne' : S.ω ^ 2 * M.r 0 + I ≠ 0 := fun h => hne (by linear_combination h)
  have hz : ∀ k : ZMod 5, σ k = 0 := by
    intro k
    have := key (k - 4)
    rw [show k - 4 + 4 = k by ring] at this
    exact (mul_eq_zero.mp this).resolve_left hne'
  have := hK 0
  rw [hz, hz, hz] at this
  norm_num at this

end MasoeroAtPole

open K3Atoms.SpecialValues in
/-- **The constant for `ω = e^{2πi/5}`:** `r² = −ω` and `ω² r = −i` force `r = e^{7πi/10}`;
hence `σ_{k+1} = e^{−7πi/10} C_k`. -/
theorem r_eq_e10_pow_seven {r : ℂ} (h : ω ^ 2 * r = -I) : r = e10 ^ 7 := by
  have h20 : e10 ^ 20 = 1 := by
    have := e10_pow_ten; rw [show e10 ^ 20 = (e10 ^ 10) ^ 2 by ring, this]; norm_num
  have hI : I = e10 ^ 5 := e10_pow_five.symm
  rw [omega_eq, hI] at h
  have hne := e10_ne_zero
  have : e10 ^ 8 * (r - e10 ^ 7) = 0 := by
    linear_combination h - e10 ^ 5 * e10_pow_ten
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' (pow_ne_zero _ hne)
  · linear_combination h'

open K3Atoms.SpecialValues in
theorem omega_pow_five' : ω ^ 5 = 1 := by
  rw [omega_eq, show (e10 ^ 4) ^ 5 = (e10 ^ 10) ^ 2 by ring, e10_pow_ten]; norm_num

/-! ## The dictionary for all pole data -/

/-- **Masoero's pole/oscillator correspondence, recorded as hypotheses.** A set `Sol` of solutions
of `q″ = 6q² + t` with monodromy data `σ`, the relation `PoleDatum q t* h` (`t*` is a pole of `q`
with fourth Laurent coefficient `h`), and Sibuya's data of `y″ = (x³ + ax + b)y` at every
`(a, b)`. Fields: Masoero's theorem at each pole (`masoero`, with `(a, b)` given by
`eq:det-dict-PI`); Kapaev's relations (`kapaev`); every `(t*, h)` is a pole datum of some
solution (`exists_sol`, Masoero Lemma 3, converse part); `ω` is `e^{2πi/5}` throughout. -/
structure PoleOscillatorCorrespondence (κ : ℂ) where
  /-- Solutions of Painlevé I. -/
  Sol : Type
  /-- Their monodromy data. -/
  σ : Sol → ZMod 5 → ℂ
  /-- `PoleDatum q t h`: `t` is a pole of `q` with Laurent coefficient `h`. -/
  PoleDatum : Sol → ℂ → ℂ → Prop
  /-- Sibuya's data of the cubic oscillator at `(a, b)`. -/
  sib : ℂ → ℂ → SibuyaData
  homega : ∀ a b, (sib a b).ω = K3Atoms.SpecialValues.ω
  masoero : ∀ q t h, PoleDatum q t h → MasoeroAtPole (sib (t / κ) (-28 * h / κ ^ 4)) (σ q)
  kapaev : ∀ q k, 1 + σ q k * σ q (k + 1) = -I * σ q (k + 3)
  exists_sol : ∀ t h, ∃ q, PoleDatum q t h

namespace PoleOscillatorCorrespondence

open K3Atoms.SpecialValues

variable {κ : ℂ} (P : PoleOscillatorCorrespondence κ)

/-- **The Stokes multipliers at a pole datum:** `C_k(a, b) = e^{7πi/10} σ_{k+1}(q)`. -/
theorem stokes_at_pole {q : P.Sol} {t h : ℂ} (hp : P.PoleDatum q t h) (k : ZMod 5) :
    (P.sib (t / κ) (-28 * h / κ ^ 4)).C k = e10 ^ 7 * P.σ q (k + 1) := by
  set M := P.masoero q t h hp
  have h5 : (P.sib (t / κ) (-28 * h / κ ^ 4)).ω ^ 5 = 1 := by rw [P.homega]; exact omega_pow_five'
  have hr := M.omega_sq_mul_r h5 (P.kapaev q)
  rw [P.homega] at hr
  rw [M.C_eq, r_eq_e10_pow_seven hr]

/-- **Isomonodromy:** the `C_k` are the same at all pole data of one solution. -/
theorem stokes_const {q : P.Sol} {t h t' h' : ℂ} (hp : P.PoleDatum q t h)
    (hp' : P.PoleDatum q t' h') (k : ZMod 5) :
    (P.sib (t / κ) (-28 * h / κ ^ 4)).C k = (P.sib (t' / κ) (-28 * h' / κ ^ 4)).C k := by
  rw [P.stokes_at_pole hp, P.stokes_at_pole hp']

/-- **The zero divisor of `C₀`:** for `κ ≠ 0`, `C₀(a, b) = 0` iff `(a, b)` is the rescaled pole
datum `(t*/κ, −28h/κ⁴)` of a solution with `σ₁ = 0`. -/
theorem zero_set (hκ : κ ≠ 0) (a b : ℂ) :
    (P.sib a b).C 0 = 0 ↔
      ∃ q t h, P.PoleDatum q t h ∧ P.σ q 1 = 0 ∧ a = t / κ ∧ b = -28 * h / κ ^ 4 := by
  constructor
  · intro h0
    obtain ⟨q, hq⟩ := P.exists_sol (κ * a) (-(κ ^ 4 * b) / 28)
    have ha : κ * a / κ = a := by field_simp
    have hb : -28 * (-(κ ^ 4 * b) / 28) / κ ^ 4 = b := by field_simp
    refine ⟨q, κ * a, -(κ ^ 4 * b) / 28, hq, ?_, ha.symm, hb.symm⟩
    have := P.stokes_at_pole hq 0
    rw [ha, hb, h0, zero_add] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ e10_ne_zero)
  · rintro ⟨q, t, h, hp, hσ, rfl, rfl⟩
    rw [P.stokes_at_pole hp 0, zero_add, hσ, mul_zero]

end PoleOscillatorCorrespondence

/-! ## Non-vacuity

An explicit instance of `SibuyaData`, `MasoeroAtPole` and `PoleOscillatorCorrespondence` (at the
level of the algebra only): five vectors with `C_k ≡ 1 + ω` (the value of Sibuya's `C₀(0, 0)`),
`σ ≡ (1 + ω)e^{−7πi/10} = −iφ`, `Ψ_k = r^k y_k`, `ε = r⁵`. -/

section Example

open K3Atoms.SpecialValues

theorem omega_geom : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
  have := omega_isPrimitiveRoot.geom_sum_eq_zero (by norm_num : 1 < 5)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at this
  linear_combination this

theorem omega_ne_zero' : ω ≠ 0 := by rw [omega_eq]; exact pow_ne_zero _ e10_ne_zero

theorem omega_inv' : ω⁻¹ = ω ^ 4 := by
  have := omega_pow_five'
  have h0 := omega_ne_zero'
  field_simp; linear_combination -this

/-- The five example vectors (`y_{k+2} = ω⁻¹((1 + ω)y_{k+1} − y_k)`, closed up by `Φ₅(ω) = 0`). -/
def yEx (k : ZMod 5) : Fin 2 → ℂ :=
  if k = 0 then ![1, 0] else if k = 1 then ![0, 1]
  else if k = 2 then ![ω ^ 3 + ω ^ 2 + ω + 1, -ω ^ 3 - ω ^ 2 - ω]
  else if k = 3 then ![ω ^ 2 + ω + 1, -ω ^ 2 - ω] else ![ω + 1, -ω]

theorem yEx_rec (m : ZMod 5) : yEx m = (1 + ω) • yEx (m + 1) - ω • yEx (m + 2) := by
  have hΦ := omega_geom
  fin_cases m
  · change yEx 0 = (1 + ω) • yEx 1 - ω • yEx 2
    funext i; fin_cases i <;> simp (config := {decide := true}) [yEx]
    · linear_combination hΦ
    · linear_combination -hΦ
  · change yEx 1 = (1 + ω) • yEx 2 - ω • yEx 3
    funext i; fin_cases i <;> simp (config := {decide := true}) [yEx]
    · linear_combination -hΦ
    · linear_combination hΦ
  · change yEx 2 = (1 + ω) • yEx 3 - ω • yEx 4
    funext i; fin_cases i <;> simp (config := {decide := true}) [yEx] <;> ring
  · change yEx 3 = (1 + ω) • yEx 4 - ω • yEx 0
    funext i; fin_cases i <;> simp (config := {decide := true}) [yEx] <;> ring
  · change yEx 4 = (1 + ω) • yEx 0 - ω • yEx 1
    funext i; fin_cases i <;> simp (config := {decide := true}) [yEx]
    ring

theorem yEx_adj (k : ZMod 5) :
    det2 (yEx (k + 1)) (yEx (k + 2)) = ω⁻¹ * det2 (yEx k) (yEx (k + 1)) := by
  have hΦ := omega_geom
  rw [omega_inv']
  fin_cases k
  · change det2 (yEx 1) (yEx 2) = ω ^ 4 * det2 (yEx 0) (yEx 1)
    simp (config := {decide := true}) [yEx, det2]; linear_combination -hΦ
  · change det2 (yEx 2) (yEx 3) = ω ^ 4 * det2 (yEx 1) (yEx 2)
    simp (config := {decide := true}) [yEx, det2]; linear_combination ω ^ 3 * hΦ
  · change det2 (yEx 3) (yEx 4) = ω ^ 4 * det2 (yEx 2) (yEx 3)
    simp (config := {decide := true}) [yEx, det2]; linear_combination (-ω ^ 3 + ω ^ 2) * hΦ
  · change det2 (yEx 4) (yEx 0) = ω ^ 4 * det2 (yEx 3) (yEx 4)
    simp (config := {decide := true}) [yEx, det2]; linear_combination (-ω ^ 2 + ω) * hΦ
  · change det2 (yEx 0) (yEx 1) = ω ^ 4 * det2 (yEx 4) (yEx 0)
    simp (config := {decide := true}) [yEx, det2]; linear_combination (1 - ω) * hΦ

theorem yEx_ne (k : ZMod 5) : det2 (yEx k) (yEx (k + 1)) ≠ 0 := by
  have hΦ := omega_geom
  have h0 := omega_ne_zero'
  fin_cases k
  · change det2 (yEx 0) (yEx 1) ≠ 0
    simp (config := {decide := true}) [yEx, det2]
  · change det2 (yEx 1) (yEx 2) ≠ 0
    have : det2 (yEx 1) (yEx 2) = ω ^ 4 := by
      simp (config := {decide := true}) [yEx, det2]; linear_combination -hΦ
    rw [this]; exact pow_ne_zero _ h0
  · change det2 (yEx 2) (yEx 3) ≠ 0
    have : det2 (yEx 2) (yEx 3) = ω ^ 3 := by
      simp (config := {decide := true}) [yEx, det2]; ring
    rw [this]; exact pow_ne_zero _ h0
  · change det2 (yEx 3) (yEx 4) ≠ 0
    have : det2 (yEx 3) (yEx 4) = ω ^ 2 := by
      simp (config := {decide := true}) [yEx, det2]; ring
    rw [this]; exact pow_ne_zero _ h0
  · change det2 (yEx 4) (yEx 0) ≠ 0
    have : det2 (yEx 4) (yEx 0) = ω := by
      simp (config := {decide := true}) [yEx, det2]
    rw [this]; exact h0

/-- The example `SibuyaData`. -/
def sibEx : SibuyaData where
  y := yEx
  ω := ω
  hω := omega_ne_zero'
  hadj := yEx_adj
  hne := yEx_ne

/-- The example multipliers `σ ≡ (1 + ω)e^{13πi/10} = (1 + ω)e^{−7πi/10}`. -/
def σEx : ZMod 5 → ℂ := fun _ => (1 + ω) * e10 ^ 13

theorem e10_pow_fourteen : e10 ^ 14 = -ω := by
  rw [omega_eq]; linear_combination e10 ^ 4 * e10_pow_ten

/-- The example `MasoeroAtPole`: `Ψ_k = r^k y_k`, `c_k = r^{−k}`, `ε = r⁵`, `r = e^{7πi/10}`. -/
def masoeroEx : MasoeroAtPole sibEx σEx where
  Ψ := fun k => (e10 ^ 7) ^ k • yEx (k : ZMod 5)
  c := fun k => ((e10 ^ 7) ^ k)⁻¹
  ε := (e10 ^ 7) ^ 5
  hc := fun k => inv_ne_zero (zpow_ne_zero _ (pow_ne_zero _ e10_ne_zero))
  hy := by
    intro k
    have : (e10 ^ 7) ^ k ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ e10_ne_zero)
    change yEx (k : ZMod 5) = _
    rw [smul_smul, inv_mul_cancel₀ this, one_smul]
  hε := by
    intro k
    have hcast : ((k + 5 : ℤ) : ZMod 5) = (k : ZMod 5) := by
      push_cast; rw [show (5 : ZMod 5) = 0 from rfl, add_zero]
    simp only [hcast, smul_smul]
    rw [zpow_add₀ (pow_ne_zero _ e10_ne_zero)]
    congr 1; norm_cast; ring
  hΨ := by
    intro k
    have hne : e10 ^ 7 ≠ 0 := pow_ne_zero _ e10_ne_zero
    have c1 : ((k + 1 : ℤ) : ZMod 5) = (k : ZMod 5) + 1 := by push_cast; ring
    have c2 : ((k + 2 : ℤ) : ZMod 5) = (k : ZMod 5) + 2 := by push_cast; ring
    rw [c1, c2, zpow_add₀ hne, zpow_add₀ hne, zpow_one, zpow_two]
    conv_lhs => rw [yEx_rec (k : ZMod 5)]
    have h20 : e10 ^ 20 = 1 := by
      rw [show e10 ^ 20 = (e10 ^ 10) ^ 2 by ring, e10_pow_ten]; norm_num
    funext i
    simp only [σEx, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -((e10 ^ 7) ^ k * (1 + ω) * yEx ((k : ZMod 5) + 1) i * h20)
      - (e10 ^ 7) ^ k * yEx ((k : ZMod 5) + 2) i * e10_pow_fourteen

/-- **Non-vacuity of `PoleOscillatorCorrespondence`** (one solution, every `(t*, h)` a pole datum,
constant Sibuya data): the hypotheses are consistent. -/
def correspondenceEx (κ : ℂ) : PoleOscillatorCorrespondence κ where
  Sol := Unit
  σ := fun _ => σEx
  PoleDatum := fun _ _ _ => True
  sib := fun _ _ => sibEx
  homega := fun _ _ => rfl
  masoero := fun _ _ _ _ => masoeroEx
  kapaev := by
    intro _ _
    have hΦ := omega_geom
    rw [omega_eq] at hΦ
    simp only [σEx]
    rw [omega_eq, ← e10_pow_five]
    linear_combination (e10 ^ 24 + 2 * e10 ^ 20 + e10 ^ 16 - e10 ^ 14 + e10 ^ 12 - 2 * e10 ^ 10
      + e10 ^ 8 + e10 ^ 4 + 2) * e10_pow_ten - hΦ
  exists_sol := fun _ _ => ⟨(), trivial⟩

end Example

end K3Atoms.PainleveDictionary

end
