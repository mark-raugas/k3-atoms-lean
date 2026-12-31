module

public import Mathlib
public import K3Atoms.DetStokesOffSlice
public import K3Atoms.DetBetaContiguous

/-!
# The disc lemma for the set `𝓜`: exact parts

Supports arXiv:2608.12191v4: Lemma `lem:det-disc` (the disc `|ς| ≤ 0.3522` lies in `𝓜`) and the
explicit form of Lemma `lem:det-R`(c); and the companion paper on the cubic oscillator (in
preparation): the explicit `δ` of its lemma on the first quantum periods near the slice and of
part (e) of its proposition on the reflection and the median.

The certified computation (ball arithmetic on the circle `|ς| = ρ`, in the ancillary files of
arXiv:2608.12191v4) evaluates
the Taylor series `Z₀(γ₊)(1, ς) = Σ zₙ ςⁿ` with a rigorous tail. The tail rests on the exact
two-step recurrence of the closed-form coefficients and on an elementary decay estimate, which
are proved here.

## Main results

* `zn`: the closed form `zₙ = binom(1/2, n) e^{iπ(3/2 − n)/2} B(3/4 − n/2, 3/2 − n)`, with
  `zn_one`, `zn_two` (agreement with `DetTSystem.StokesB.z1`, `z2`);
* `zr_add_two`, `zn_add_two`: the recurrence
  `z_{n+2} = −(27/4)(n − 5/6)(n − 1/6)/((n + 1)(n + 2)) · zₙ`;
* `ratio_nonneg`, `ratio_le`: `0 ≤ qₙ ≤ (n/(n + 2))²` for `n ≥ 1`, with
  `qₙ = (n − 5/6)(n − 1/6)/((n + 1)(n + 2))`;
* `tail_decay`: a sequence with `a_{n+2} ≤ (n/(n+2))² aₙ` for `n ≥ N ≥ 1` has
  `n² aₙ ≤ max(N² a_N, (N+1)² a_{N+1})` for all `n ≥ N` (the bound `|wₙ| ≤ M_N/n²`);
* `geom_tail`: `Σ_{K ≤ n < K+L} aₙ ≤ a_K/(1 − r)` when `a_{n+1} ≤ r aₙ` for `n ≥ K`;
* `rho_lt_rc`, `rho_hi_lt_rc`: `0.3522 < 0.3523 < 2/√27`;
* `window_of_eta`: `|A₊ − 3π/4| ≤ η` and `−π + 4η/5 < α < 3π/5 − 4η/5` give
  `−π/2 < 5α/4 + A₊ < 3π/2` (the region of Lemma `lem:det-R`(a));
* `window_example`: the window `−0.8711π < α < 0.7288π` at `ς = 1/5` from
  `0.588994531π < A < 0.588994532π` (the worked example (a)).

## The closed form (arXiv v4)

* `zn_zero`: `z₀ = β e^{3πi/4}` (`DetTSystem.StokesB.z0`);
* `zn_eq_loop`: **the closed form is proved, not only defined**: with `x = iu`, the coefficient
  `binom(1/2, n) ∮_{γ₊}(x³ + x)^{1/2−n} dx` is `binom(1/2, n) e^{iπ(3/2 − n)/2} I(½ − n, ½ − n)`,
  `I` the loop period of `K3Atoms.DetBetaContiguous`; for every `I` with the contiguous
  relations (R1), (R2) and the value (S) on the convergent range, this equals `zn n`
  (`K3Atoms.DetBetaContiguous.loop_eq_beta`; the "finite part" of the proof is this analytic
  continuation).

## The harmonic step of Lemma `lem:det-disc`(a) (arXiv v4)

* `cos_pos_of_sin`: (C2) in the form `sin(h + 3π/2) < 0` gives `cos h > 0`;
* `exists_branch`: a continuous `h` on a connected set with `cos h > 0` stays in one interval
  `(2πk − π/2, 2πk + π/2)`;
* `disc_harmonic_step`: if moreover `h(0) = 0` at a point of a set `D` on which `h` lies between
  its values on the circle (the maximum principle, a hypothesis), then `k = 0` and `|h| < π/2`
  on `D`.

## What is not formalized

That the actual loop periods satisfy the contiguous relations and the shrinking to the segment
(hypotheses of `zn_eq_loop`), the ball arithmetic on the circle, and the maximum principle for
the harmonic functions `A₊ − A₋`, `Im ε₁`, `Re g` (a hypothesis of `disc_harmonic_step`).
-/

@[expose] public section

open Complex Finset
open scoped Real

namespace K3Atoms.DetDiscM

/-- `binom(1/2, n)`, by the product formula. -/
noncomputable def bh : ℕ → ℝ
  | 0 => 1
  | n + 1 => bh n * (1 / 2 - n) / (n + 1)

/-- The real factor `binom(1/2, n) B(3/4 − n/2, 3/2 − n)` of `zₙ`. -/
noncomputable def zr (n : ℕ) : ℝ :=
  bh n * DetTSystem.StokesB.Bq (3 / 4 - n / 2) (3 / 2 - n)

/-- `zₙ = binom(1/2, n) e^{iπ(3/2 − n)/2} B(3/4 − n/2, 3/2 − n)`. -/
noncomputable def zn (n : ℕ) : ℂ :=
  (zr n : ℂ) * exp ((3 / 2 - n) / 2 * π * I)

/-- The ratio `qₙ = (n − 5/6)(n − 1/6)/((n + 1)(n + 2))`. -/
noncomputable def q (n : ℝ) : ℝ := (n - 5 / 6) * (n - 1 / 6) / ((n + 1) * (n + 2))

/-- `Γ(x − 1) = Γ(x)/(x − 1)` for `x ≠ 1`. -/
theorem Gamma_sub_one {x : ℝ} (hx : x - 1 ≠ 0) :
    Real.Gamma (x - 1) = Real.Gamma x / (x - 1) := by
  have h := Real.Gamma_add_one hx
  rw [sub_add_cancel] at h
  rw [h]; field_simp

/-- A natural number `n` is not `b/a` when `a n ≠ b`. -/
theorem cast_ne {n a b : ℕ} (h : a * n ≠ b) (ha : (a : ℝ) ≠ 0) : (n : ℝ) ≠ (b : ℝ) / a := by
  intro hn
  apply h
  have : (a : ℝ) * n = b := by rw [hn]; field_simp
  exact_mod_cast this

/-- The field identity behind the recurrence, with the Gamma values as variables. -/
theorem recurrence_algebra (b X Y W x : ℝ) (hx : 0 ≤ x)
    (hs1 : 5 / 4 - 3 * x / 2 ≠ 0) (hs2 : 1 / 4 - 3 * x / 2 ≠ 0) :
    b * (1 / 2 - x) / (x + 1) * (1 / 2 - (x + 1)) / (x + 1 + 1) * (X * Y / W)
      = 27 / 4 * ((x - 5 / 6) * (x - 1 / 6) / ((x + 1) * (x + 2)))
        * (b * (((-1 / 4 - x / 2) * X) * (((1 / 2 - x) * (-1 / 2 - x)) * Y)
          / (((5 / 4 - 3 * x / 2) * (1 / 4 - 3 * x / 2) * (-3 / 4 - 3 * x / 2)) * W))) := by
  have h1 : x + 1 ≠ 0 := by positivity
  have h2 : x + 2 ≠ 0 := by positivity
  have h11 : x + 1 + 1 ≠ 0 := by positivity
  have hs3 : -3 / 4 - 3 * x / 2 ≠ 0 := by intro h; linarith
  have hp : -1 / 4 - x / 2 ≠ 0 := by intro h; linarith
  rcases eq_or_ne W 0 with hW | hW
  · subst hW; simp
  have hD : (5 / 4 - 3 * x / 2) * (1 / 4 - 3 * x / 2) * (-3 / 4 - 3 * x / 2) * W ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero hs1 hs2) hs3) hW
  have e1 : (1 / 2 - x) / (x + 1) * (1 / 2 - (x + 1)) / (x + 1 + 1)
      = (1 / 2 - x) * (-1 / 2 - x) / ((x + 1) * (x + 2)) := by
    rw [show x + 1 + 1 = x + 2 by ring]; field_simp; ring
  have e2 : (x - 5 / 6) * (x - 1 / 6) = (5 / 4 - 3 * x / 2) * (1 / 4 - 3 * x / 2) * (4 / 9) := by
    ring
  have e3 : (-3 / 4 - 3 * x / 2) = 3 * (-1 / 4 - x / 2) := by ring
  calc b * (1 / 2 - x) / (x + 1) * (1 / 2 - (x + 1)) / (x + 1 + 1) * (X * Y / W)
      = b * ((1 / 2 - x) / (x + 1) * (1 / 2 - (x + 1)) / (x + 1 + 1)) * (X * Y / W) := by ring
    _ = b * ((1 / 2 - x) * (-1 / 2 - x) / ((x + 1) * (x + 2))) * (X * Y / W) := by rw [e1]
    _ = _ := by
      rw [e2, e3]
      have hDn : (x + 1) * (x + 2) ≠ 0 := mul_ne_zero h1 h2
      generalize (5 / 4 - 3 * x / 2) = u at hs1 ⊢
      generalize (1 / 4 - 3 * x / 2) = v at hs2 ⊢
      generalize (-1 / 4 - x / 2) = w at hp ⊢
      generalize (1 / 2 - x) * (-1 / 2 - x) = R
      generalize (x + 1) * (x + 2) = Dn at hDn ⊢
      field_simp
      ring

/-- **The recurrence of the real factor**:
`zr(n + 2) = (27/4)(n − 5/6)(n − 1/6)/((n + 1)(n + 2)) · zr(n)`. -/
theorem zr_add_two (n : ℕ) :
    zr (n + 2) = 27 / 4 * ((n - 5 / 6) * (n - 1 / 6) / ((n + 1) * (n + 2))) * zr n := by
  have h56 : (n : ℝ) ≠ 5 / 6 := by
    have := cast_ne (n := n) (a := 6) (b := 5) (by omega) (by norm_num); norm_num at this
    exact this
  have h16 : (n : ℝ) ≠ 1 / 6 := by
    have := cast_ne (n := n) (a := 6) (b := 1) (by omega) (by norm_num); norm_num at this
    exact this
  have h12 : (n : ℝ) ≠ 1 / 2 := by
    have := cast_ne (n := n) (a := 2) (b := 1) (by omega) (by norm_num); norm_num at this
    exact this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs1 : 5 / 4 - 3 * (n : ℝ) / 2 ≠ 0 := by intro h; exact h56 (by linarith)
  have hs2 : 1 / 4 - 3 * (n : ℝ) / 2 ≠ 0 := by intro h; exact h16 (by linarith)
  -- Γ(x + 1) = x Γ(x) at the shifted arguments
  have shift : ∀ {x y : ℝ}, x ≠ 0 → x + 1 = y → Real.Gamma y = x * Real.Gamma x := by
    intro x y hx hxy; rw [← hxy]; exact Real.Gamma_add_one hx
  have gP : Real.Gamma (3 / 4 - (n : ℝ) / 2)
      = (-1 / 4 - (n : ℝ) / 2) * Real.Gamma (-1 / 4 - (n : ℝ) / 2) :=
    shift (by intro h; linarith) (by ring)
  have gR : Real.Gamma (3 / 2 - (n : ℝ))
      = ((1 / 2 - (n : ℝ)) * (-1 / 2 - (n : ℝ))) * Real.Gamma (-1 / 2 - (n : ℝ)) := by
    rw [shift (x := 1 / 2 - (n : ℝ)) (by intro h; exact h12 (by linarith)) (by ring),
      shift (x := -1 / 2 - (n : ℝ)) (y := 1 / 2 - (n : ℝ)) (by intro h; linarith) (by ring)]
    ring
  have gS : Real.Gamma (3 / 4 - (n : ℝ) / 2 + (3 / 2 - n))
      = ((5 / 4 - 3 * (n : ℝ) / 2) * (1 / 4 - 3 * (n : ℝ) / 2) * (-3 / 4 - 3 * (n : ℝ) / 2))
        * Real.Gamma (-3 / 4 - 3 * (n : ℝ) / 2) := by
    rw [shift (x := 5 / 4 - 3 * (n : ℝ) / 2) hs1 (by ring),
      shift (x := 1 / 4 - 3 * (n : ℝ) / 2) (y := 5 / 4 - 3 * (n : ℝ) / 2) hs2 (by ring),
      shift (x := -3 / 4 - 3 * (n : ℝ) / 2) (y := 1 / 4 - 3 * (n : ℝ) / 2)
        (by intro h; linarith) (by ring)]
    ring
  have eP : (3 / 4 - ((n + 2 : ℕ) : ℝ) / 2) = -1 / 4 - (n : ℝ) / 2 := by push_cast; ring
  have eR : (3 / 2 - ((n + 2 : ℕ) : ℝ)) = -1 / 2 - (n : ℝ) := by push_cast; ring
  have eS : -1 / 4 - (n : ℝ) / 2 + (-1 / 2 - (n : ℝ)) = -3 / 4 - 3 * (n : ℝ) / 2 := by ring
  have hbh : bh (n + 2) = bh n * (1 / 2 - n) / (n + 1) * (1 / 2 - (n + 1)) / (n + 1 + 1) := by
    simp only [bh]; push_cast; ring
  unfold zr DetTSystem.StokesB.Bq
  rw [eP, eR, eS, gP, gR, gS, hbh]
  exact recurrence_algebra _ _ _ _ _ hn0 hs1 hs2

/-- **The recurrence (R)**: `z_{n+2} = −(27/4) qₙ zₙ`. -/
theorem zn_add_two (n : ℕ) : zn (n + 2) = -((27 / 4 * q n : ℝ) : ℂ) * zn n := by
  unfold zn
  rw [zr_add_two]
  have he : exp ((3 / 2 - ((n + 2 : ℕ) : ℂ)) / 2 * π * I)
      = -exp ((3 / 2 - (n : ℂ)) / 2 * π * I) := by
    have : (3 / 2 - ((n + 2 : ℕ) : ℂ)) / 2 * π * I = (3 / 2 - (n : ℂ)) / 2 * π * I - π * I := by
      push_cast; ring
    rw [this, exp_sub, exp_pi_mul_I]; field_simp
  rw [he, q]
  push_cast
  ring

/-- `z₁ = (1/2) e^{iπ/4} B(1/4, 1/2)`, as in `DetTSystem.StokesB.z1`. -/
theorem zn_one : zn 1 = DetTSystem.StokesB.z1 := by
  unfold zn zr DetTSystem.StokesB.z1
  have hb : bh 1 = 1 / 2 := by simp [bh]
  rw [hb]
  have e1 : (3 / 4 - ((1 : ℕ) : ℝ) / 2) = 1 / 4 := by norm_num
  have e2 : (3 / 2 - ((1 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  have e3 : (3 / 2 - ((1 : ℕ) : ℂ)) / 2 * π * I = π / 4 * I := by push_cast; ring
  rw [e1, e2, e3]
  push_cast
  ring

/-- `z₂ = −(1/8) e^{−iπ/4} B(−1/4, −1/2)`, as in `DetTSystem.StokesB.z2`. -/
theorem zn_two : zn 2 = DetTSystem.StokesB.z2 := by
  unfold zn zr DetTSystem.StokesB.z2
  have hb : bh 2 = -1 / 8 := by simp [bh]; norm_num
  rw [hb]
  have e1 : (3 / 4 - ((2 : ℕ) : ℝ) / 2) = -1 / 4 := by norm_num
  have e2 : (3 / 2 - ((2 : ℕ) : ℝ)) = -1 / 2 := by norm_num
  have e3 : (3 / 2 - ((2 : ℕ) : ℂ)) / 2 * π * I = -(π / 4 * I) := by push_cast; ring
  rw [e1, e2, e3]
  push_cast
  ring

/-- `qₙ ≥ 0` for `n ≥ 1`. -/
theorem ratio_nonneg {n : ℝ} (hn : 1 ≤ n) : 0 ≤ q n := by
  unfold q
  apply div_nonneg
  · apply mul_nonneg <;> linarith
  · have : 0 < (n + 1) * (n + 2) := by positivity
    exact this.le

/-- `qₙ ≤ (n/(n + 2))²` for `n ≥ 1`: the polynomial inequality
`(n − 5/6)(n − 1/6)(n + 2)² ≤ n²(n + 1)(n + 2)`. -/
theorem ratio_le {n : ℝ} (hn : 1 ≤ n) : q n ≤ (n / (n + 2)) ^ 2 := by
  have h0 : 0 < n := by linarith
  unfold q
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg n, mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]

/-- **Decay of the scaled coefficients**: if `a_{n+2} ≤ (n/(n+2))² aₙ` for `n ≥ N ≥ 1`, then
`n² aₙ ≤ max(N² a_N, (N+1)² a_{N+1})` for `n ≥ N`. -/
theorem tail_decay (a : ℕ → ℝ) (N : ℕ)
    (h : ∀ n, N ≤ n → a (n + 2) ≤ ((n : ℝ) / (n + 2)) ^ 2 * a n) :
    ∀ n, N ≤ n → (n : ℝ) ^ 2 * a n ≤ max ((N : ℝ) ^ 2 * a N) (((N + 1 : ℕ) : ℝ) ^ 2 * a (N + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n (N + 2) with hlt | hge
    · rcases (by omega : n = N ∨ n = N + 1) with h' | h'
      · subst h'; exact le_max_left _ _
      · subst h'; exact le_max_right _ _
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm : N ≤ m := by omega
      have h1 := h m hm
      have h2 := ih m (by omega) hm
      have key : ((m + 2 : ℕ) : ℝ) ^ 2 * a (m + 2) ≤ (m : ℝ) ^ 2 * a m := by
        push_cast
        have hpos : (0 : ℝ) < ((m : ℝ) + 2) ^ 2 := by positivity
        calc ((m : ℝ) + 2) ^ 2 * a (m + 2)
            ≤ ((m : ℝ) + 2) ^ 2 * (((m : ℝ) / (m + 2)) ^ 2 * a m) :=
              mul_le_mul_of_nonneg_left h1 hpos.le
          _ = (m : ℝ) ^ 2 * a m := by
              have : ((m : ℝ) + 2) ≠ 0 := by positivity
              field_simp
      exact key.trans h2

/-- **Geometric tail**: if `a_{n+1} ≤ r aₙ` for `n ≥ K`, `0 ≤ r < 1` and `a ≥ 0`, then every
partial sum from `K` is at most `a_K/(1 − r)`. -/
theorem geom_tail (a : ℕ → ℝ) (K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : ∀ n, 0 ≤ a n) (h : ∀ n, K ≤ n → a (n + 1) ≤ r * a n) (L : ℕ) :
    ∑ i ∈ range L, a (K + i) ≤ a K / (1 - r) := by
  have hpow : ∀ i, a (K + i) ≤ r ^ i * a K := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc a (K + (i + 1)) = a (K + i + 1) := by rw [add_assoc]
        _ ≤ r * a (K + i) := h _ (by omega)
        _ ≤ r * (r ^ i * a K) := mul_le_mul_of_nonneg_left ih hr0
        _ = r ^ (i + 1) * a K := by ring
  have h1r : 0 < 1 - r := by linarith
  have hgs : ∑ i ∈ range L, r ^ i ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne, le_div_iff₀ h1r]
    have : (r ^ L - 1) / (r - 1) * (1 - r) = 1 - r ^ L := by
      have : r - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [this]
    have := pow_nonneg hr0 L
    linarith
  calc ∑ i ∈ range L, a (K + i) ≤ ∑ i ∈ range L, r ^ i * a K := sum_le_sum fun i _ => hpow i
    _ = (∑ i ∈ range L, r ^ i) * a K := by rw [sum_mul]
    _ ≤ 1 / (1 - r) * a K := mul_le_mul_of_nonneg_right hgs (ha K)
    _ = a K / (1 - r) := by ring

/-- `0.3522 < 2/√27`, in the form `27 · 0.3522² < 4`. -/
theorem rho_lt_rc : 27 * (0.3522 : ℝ) ^ 2 < 4 := by norm_num

/-- The sharpness interval lies in the disc of convergence: `27 · 0.3523² < 4`. -/
theorem rho_hi_lt_rc : 27 * (0.3523 : ℝ) ^ 2 < 4 := by norm_num

/-- **The region from a bound on `A₊`**: `|A₊ − 3π/4| ≤ η` and
`−π + 4η/5 < α < 3π/5 − 4η/5` give `−π/2 < 5α/4 + A₊ < 3π/2`. -/
theorem window_of_eta {A α η : ℝ} (hA : |A - 3 * π / 4| ≤ η)
    (h1 : -π + 4 * η / 5 < α) (h2 : α < 3 * π / 5 - 4 * η / 5) :
    -(π / 2) < 5 * α / 4 + A ∧ 5 * α / 4 + A < 3 * π / 2 := by
  have := abs_le.mp hA
  constructor <;> linarith [this.1, this.2]

/-- **The window at the worked example**: from `0.588994531π < A < 0.588994532π`, every
`α` with `−0.8711π < α < 0.7288π` has `−π/2 < 5α/4 + A < 3π/2`. -/
theorem window_example {A α : ℝ} (hA1 : 0.588994531 * π < A) (hA2 : A < 0.588994532 * π)
    (h1 : -0.8711 * π < α) (h2 : α < 0.7288 * π) :
    -(π / 2) < 5 * α / 4 + A ∧ 5 * α / 4 + A < 3 * π / 2 := by
  have hπ := Real.pi_pos
  constructor <;> nlinarith

/-! ### The closed form of `zₙ` from the loop periods -/

/-- `z₀ = β e^{3πi/4}`, as in `DetTSystem.StokesB.z0`.

v3: beyond (cf. thm:det-lg, l. 6978) -/
theorem zn_zero : zn 0 = DetTSystem.StokesB.z0 := by
  unfold zn zr DetTSystem.StokesB.z0 DetBetaBound.betaConst DetTSystem.StokesB.Bq
  have hb : bh 0 = 1 := rfl
  rw [hb]
  have e1 : (3 / 4 - ((0 : ℕ) : ℝ) / 2) = 3 / 4 := by norm_num
  have e2 : (3 / 2 - ((0 : ℕ) : ℝ)) = 3 / 2 := by norm_num
  have e3 : (3 / 2 - ((0 : ℕ) : ℂ)) / 2 * π * I = 3 * π / 4 * I := by push_cast; ring
  rw [e1, e2, e3, show (3 / 4 : ℝ) + 3 / 2 = 9 / 4 by norm_num]
  push_cast
  ring

/-- **The closed form of `zₙ`** (Lemma `lem:det-disc`, proof, "The series"): with `x = iu`,
`binom(1/2, n)∮_{γ₊}(x³ + x)^{1/2−n} dx = binom(1/2, n) e^{iπ(3/2 − n)/2} L(½ − n, ½ − n)`, where
`L(λ, μ) = ∮ u^λ(1 − u²)^μ du` (indexed by `λ = i + ½`, `μ = j + ½`). If `L` satisfies the
contiguous relations (R1), (R2) and equals `2∫₀¹ u^λ(1 − u²)^μ du` for `λ, μ ≥ −½`, this is
`zₙ = binom(1/2, n) e^{iπ(3/2 − n)/2} B(3/4 − n/2, 3/2 − n)` for every `n`.

v3: beyond (cf. thm:det-lg, l. 6978)

v3-note: (R1), (R2) and (S) for the loop periods (the contour part) are hypotheses. -/
theorem zn_eq_loop (L : ℤ → ℤ → ℂ)
    (hR1 : ∀ i j : ℤ, L i j = L i (j + 1) + L (i + 2) j)
    (hR2 : ∀ i j : ℤ, ((i : ℂ) + 3 / 2) * L i (j + 1) = 2 * ((j : ℂ) + 3 / 2) * L (i + 2) j)
    (hS : ∀ i j : ℤ, -1 ≤ i → -1 ≤ j → L i j = DetBetaContiguous.loopInt i j) (n : ℕ) :
    (bh n : ℂ) * exp ((3 / 2 - n) / 2 * π * I) * L (-n) (-n) = zn n := by
  rw [DetBetaContiguous.loop_eq_beta L hR1 hR2 hS]
  unfold zn zr DetBetaContiguous.betaLM
  have e1 : (((-(n : ℤ) : ℤ) : ℝ) + 3 / 2) / 2 = 3 / 4 - (n : ℝ) / 2 := by push_cast; ring
  have e2 : (((-(n : ℤ) : ℤ) : ℝ) + 3 / 2) = 3 / 2 - (n : ℝ) := by push_cast; ring
  rw [e1, e2]
  push_cast
  ring

/-! ### The harmonic step of Lemma `lem:det-disc`(a) -/

/-- (C2) in the form `sin(h + 3π/2) < 0` (`h + 3π/2` an argument of `Z₀(γ₊)/Z₀(γ₋)`, whose
imaginary part has the sign of `Im(Z₀(γ₊) conj Z₀(γ₋))`) gives `cos h > 0`.

v3: beyond -/
theorem cos_pos_of_sin {h : ℝ} (hs : Real.sin (h + 3 * π / 2) < 0) : 0 < Real.cos h := by
  have : Real.sin (h + 3 * π / 2) = -Real.cos h := by
    rw [show h + 3 * π / 2 = (h + π / 2) + π by ring, Real.sin_add_pi, Real.sin_add_pi_div_two]
  linarith

/-- A real number with positive cosine is within `π/2` of a multiple of `2π`. -/
theorem exists_int_of_cos_pos {y : ℝ} (hy : 0 < Real.cos y) : ∃ k : ℤ, |y - 2 * π * k| < π / 2 := by
  set k : ℤ := round (y / (2 * π))
  refine ⟨k, ?_⟩
  have hπ := Real.pi_pos
  have hr := abs_sub_round (y / (2 * π))
  have h2 : |y - 2 * π * k| ≤ π := by
    have : y - 2 * π * k = 2 * π * (y / (2 * π) - k) := by field_simp
    rw [this, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  have hc : Real.cos (y - 2 * π * k) = Real.cos y := by
    rw [show y - 2 * π * k = y - (k : ℤ) * (2 * π) by ring]
    exact Real.cos_sub_int_mul_two_pi y k
  by_contra hcon
  push Not at hcon
  rcases le_or_gt 0 (y - 2 * π * k) with h0 | h0
  · rw [abs_of_nonneg h0] at hcon h2
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hcon (by linarith)
    linarith
  · rw [abs_of_neg h0] at hcon h2
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -(y - 2 * π * k)) hcon (by linarith)
    rw [Real.cos_neg] at this
    linarith

/-- **One branch on a connected set**: a continuous `h` with `cos h > 0` on a connected set `C`
stays in a single interval `(2πk − π/2, 2πk + π/2)` ("with one `k` by connectedness").

v3: beyond -/
theorem exists_branch {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsConnected C)
    {h : X → ℝ} (hh : ContinuousOn h C) (hcos : ∀ x ∈ C, 0 < Real.cos (h x)) :
    ∃ k : ℤ, ∀ x ∈ C, |h x - 2 * π * k| < π / 2 := by
  obtain ⟨x₀, hx₀⟩ := hC.nonempty
  obtain ⟨k, hk⟩ := exists_int_of_cos_pos (hcos x₀ hx₀)
  refine ⟨k, fun x hx ↦ ?_⟩
  have hpre : IsPreconnected (h '' C) := hC.isPreconnected.image h hh
  have bad : ∀ c, Real.cos c = 0 → c ∉ h '' C := by
    rintro c hc ⟨y, hy, rfl⟩
    have := hcos y hy
    linarith
  by_contra hcon
  push Not at hcon
  have hk' := abs_lt.mp hk
  rcases le_or_gt 0 (h x - 2 * π * k) with h0 | h0
  · rw [abs_of_nonneg h0] at hcon
    have hmem : 2 * π * k + π / 2 ∈ Set.Icc (h x₀) (h x) := ⟨by linarith, by linarith⟩
    refine bad _ ?_ (hpre.Icc_subset ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ hmem)
    rw [show 2 * π * k + π / 2 = π / 2 + (k : ℤ) * (2 * π) by ring, Real.cos_add_int_mul_two_pi,
      Real.cos_pi_div_two]
  · rw [abs_of_neg h0] at hcon
    have hmem : 2 * π * k - π / 2 ∈ Set.Icc (h x) (h x₀) := ⟨by linarith, by linarith⟩
    refine bad _ ?_ (hpre.Icc_subset ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ hmem)
    rw [show 2 * π * k - π / 2 = -(π / 2) + (k : ℤ) * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi_div_two]

/-- **The harmonic step of Lemma `lem:det-disc`(a)**: let `h` be continuous on the circle `C`
(connected) with `cos h > 0` there (check (C2)), let `h(p) = 0` at a point `p ∈ D`, and let `h`
on `D` lie between its values on `C` (the maximum principle for the harmonic `h` on the disc
`D`, a hypothesis). Then `|h| < π/2` on `D`: the branch index `k` is `0`.

v3: beyond

v3-note: the maximum principle is a hypothesis (`hmax`). -/
theorem disc_harmonic_step {X : Type*} [TopologicalSpace X] {C D : Set X} (hC : IsConnected C)
    {h : X → ℝ} (hh : ContinuousOn h C) (hcos : ∀ x ∈ C, 0 < Real.cos (h x))
    (hmax : ∀ z ∈ D, ∃ w₁ ∈ C, ∃ w₂ ∈ C, h w₁ ≤ h z ∧ h z ≤ h w₂)
    {p : X} (hp : p ∈ D) (hp0 : h p = 0) : ∀ z ∈ D, |h z| < π / 2 := by
  obtain ⟨k, hk⟩ := exists_branch hC hh hcos
  have hπ := Real.pi_pos
  obtain ⟨w₁, hw₁, w₂, hw₂, h1, h2⟩ := hmax p hp
  have a1 := abs_lt.mp (hk w₁ hw₁)
  have a2 := abs_lt.mp (hk w₂ hw₂)
  have hk0 : k = 0 := by
    have hlo : (2 * π * k : ℝ) < π / 2 := by linarith
    have hhi : -(π / 2) < (2 * π * k : ℝ) := by linarith
    have hk1 : (k : ℝ) < 1 := by nlinarith
    have hk2 : (-1 : ℝ) < k := by nlinarith
    have : k < 1 := by exact_mod_cast hk1
    have : -1 < k := by exact_mod_cast hk2
    omega
  subst hk0
  intro z hz
  obtain ⟨v₁, hv₁, v₂, hv₂, g1, g2⟩ := hmax z hz
  have b1 := abs_lt.mp (hk v₁ hv₁)
  have b2 := abs_lt.mp (hk v₂ hv₂)
  push_cast at b1 b2
  rw [abs_lt]
  constructor <;> linarith [b1.1, b2.2]

end K3Atoms.DetDiscM
