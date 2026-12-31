module

public import Mathlib
public import K3Atoms.DetBorelStep
public import K3Atoms.DetOffSlice

/-!
# Rotation of the phase and Borel summability off the slice: the elementary parts

Supports arXiv:2608.12191v4, §`subsec:lg-offslice`: Lemma `lem:det-phase` (rotation of the
phase) and the parts of Proposition `prop:det-borel-b` that
follow from it (v3: beyond (cf. prop:det-borel-b, l. 9097; def:det-R, l. 8950)).

## The rotation and the cover

`rot φ (a, b) = (e^{−4iφ/5}a, e^{−6iφ/5}b)` (`𝗋_φ` in the paper); `rot_add`, `rot_five_pi`,
`rot_pi` (`𝗋_π` is the rotation `sig` of `K3Atoms.DetOffSlice`) and `disc_rot`
(`Δ(𝗋_φ(a,b)) = e^{−12iφ/5}Δ(a,b)`). The transformation formulas of the proof of
`lem:det-phase`(a): `Q0_rot` (`Q₀(x; a, b) = e^{6iφ/5}Q₀(x′; 𝗋_φ(a, b))` for `x = e^{2iφ/5}x′`),
`quadDiff_rot` (`e^{−2iθ₀}Q₀ dx² = e^{−2i(θ₀−φ)}Q₀′ dx′²`), `vertex_rot` (the vertex `k` of the
phase `θ₀` is the vertex `k` of the phase `θ₀ − φ` turned by `2φ/5`), `vertex_add_int_pi`
(the vertex `k` of the phase `θ + jπ` is the vertex `k + j` of the phase `θ`), `E_rot`
(`E(x; a) = e^{iφ}E(x′; a′)` in the logarithmic coordinate `x = e^ξ`), and the bookkeeping of
the periods `Z′_{2k} = e^{iφ(2k−1)}Z_{2k}` (`rotZ`): `term_rot` (`ħ′^{2k−1}Z′_{2k} = ħ^{2k−1}Z_{2k}`
for `ħ′ = e^{−iφ}ħ`), `expansion_rot`, `leading_rot`, `borelSeries_rot`
(`B̂′(t) = e^{iφ}B̂(e^{iφ}t)`), `rayLaplace_rotB` and `mem_rayLaplaceDomain_rot` (the Laplace
integrals and their strips correspond). `Dcov D p h φ = D(𝗋_φ p; h)` is the determinant on the
universal cover of `ℂ^×` (`ħ = he^{iφ}`); `Dcov_rot` is `D(a,b;ħ) = D(a′,b′;ħ′)` and
`Dcov_add_five_pi` its period `5π`.

## The hypotheses

* `PhaseGeometry`: the trajectory structure of `e^{−2iθ}Q₀ dx²` (Definition `def:det-R`, extended
  to every phase), its heights and periods, with their transport by the pull-back
  `x = e^{2iφ/5}x′` and the invariance of the differential under `θ ↦ θ + π`.
* `PhaseGeometry.ZeroStable`: the trajectory argument of the proof of `lem:det-phase`(b) at the
  phase `0`: an admissible phase `0` has an admissible neighbourhood with the same periods.
* `PhaseGeometry.Triangulation`: [BS, Lemma 10.1] and the countability of the saddle phases.
* `PhaseGeometry.RegionChart`: Lemma `lem:det-R`(a) at the rotated points near the slice, in the
  coordinates `(α, ς)` of a representation, with `π < A − B < 2π` (the window lemma near the slice) and
  `A₊(−ς) = A₋(ς) + 3π/2`.
* `LGCover`: Theorem `thm:det-lg-b`(i), (ii) on the half-plane `|arg ħ − θ₀| < π/2` of the cover.
* The continued Borel transform on a sector (the output of `lem:sr-laplace`) and the Laplace
  representation in one direction (from Nemes's strip theorem) are `BorelSector` and
  `BorelStrip` of `K3Atoms.DetBorelStep`; the sectorial Liouville–Green input is its
  `SectorialExpansion`.

## Main results

* `PhaseGeometry.mem_J_rot`, `mem_J_add_five_pi`, `height_add_five_pi`, `Z_add_five_pi`:
  `lem:det-phase`(a): `𝒥♯(𝗋_φ(a,b)) = 𝒥♯(a,b) − φ`, the period `5π`, `Z_{2k}(θ + 5π) = −Z_{2k}(θ)`.
* `PhaseGeometry.ZeroStable.isOpen`, `eq_of_isPreconnected`: `lem:det-phase`(b): `𝒥♯` is open
  and the periods are constant on every preconnected subset, given the argument at the phase `0`.
* `LGCover.ofRot`: `lem:det-phase`(c): Theorem `thm:det-lg-b`(i), (ii) at the phase `0` for
  `𝗋_{θ₀}(a, b)` give them at the phase `θ₀` for `(a, b)`, with the periods `Z_{2k}(θ₀)`.
* `PhaseGeometry.Triangulation.mem_J`, `J_nonempty`: `lem:det-phase`(d).
* `PhaseGeometry.RegionChart.mem_J_iff`, `PhaseGeometry.RegionChart.J_eq`, `window_closure_disjoint`,
  `height_formula`: `lem:det-phase`(e): the window formulas `X_{2n} = A + 5πn`,
  `X_{2n−1} = B − π + 5πn`, `𝒥♯ = ⋃ₙ ((A − π, A) ∪ (B − 2π, B − π)) + 5πn`, the closures are
  pairwise disjoint, and `h(θ) = ½|Z₀(γ₊)| sin(A − θ)`.
* `BorelStrip.eqOn_rot`, `BorelStrip.eqOn_of_sectorial_rot`, `SectorialExpansion.unrot`: the
  reduction of the proof of `prop:det-borel-b` to the phase `0`: `BorelStrip.eqOn` and
  `BorelStrip.eqOn_of_sectorial` at `𝗋_{θ₀}(a, b)` give the Borel sums of `(a, b)` in every
  direction of the rotated sector.
* `LGCover.ne_zero`, `LGCover.ne_zero_sector`, `LGCover.Dlog_ne_zero`: `prop:det-borel-b`(iii):
  for `R > max V/log(3/2)` and `|ħ| ≤ 1/R`, `|ϱ| < 1` and `D ≠ 0` on the union of the two
  half-planes; in particular on the strip `rayLaplaceDomain R θ` of a direction.
* (arXiv v4) `gap_of_connected`, `RegionChart.gap_of_connected`: the `gap` field of
  `RegionChart`, `π < A − B < 2π`, follows from `A₊ − A₋ ∉ πℤ` on the connected set `𝓜` and
  its value `3π/2` at `0` (proof of `lem:det-phase`(e)); `arg_lt_of_near_ray`: the covering
  geometry of `prop:det-borel-b`(iv) (a point within `w` of `e^{iθ}[0, ∞)` with
  `|s| ≥ w(1 + 1/sin δ)` has `|arg s − θ| < δ`).

## What is not formalized

The trajectory geometry (the strips, their heights and classes, and their transport by the
pull-back), the [BS] decomposition and Lemma 10.1, the chart `lem:det-R`(a), the
Liouville–Green asymptotics (`thm:det-lg-b`), Nemes's theorem and Steps B1–B7, the sectorial
inverse Laplace transform (`lem:sr-laplace`), Lerch's theorem, the scaling
`s_k[λ²Q] = λ^{1−k}s_k[Q]` of the WKB forms, and parts (iv) and (v) of `prop:det-borel-b`
beyond the covering geometry of (iv) (the compactness of the bounded part is not formalized).
-/

@[expose] public section

open Complex Set Filter Topology TauCeti K3Atoms.DetBorelStep
open scoped Real

namespace K3Atoms.DetPhase

/-! ### The rotation `𝗋_φ` -/

/-- The rotation `𝗋_φ(a, b) = (e^{−4iφ/5}a, e^{−6iφ/5}b)`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
noncomputable def rot (φ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (cexp (-(4 * (φ : ℂ) / 5) * I) * p.1, cexp (-(6 * (φ : ℂ) / 5) * I) * p.2)

theorem re_add_ofReal_mul_I (ζ : ℂ) (t : ℝ) : (ζ + (t : ℂ) * I).re = ζ.re := by simp

theorem im_add_ofReal_mul_I (ζ : ℂ) (t : ℝ) : (ζ + (t : ℂ) * I).im = ζ.im + t := by simp

theorem rot_zero (p : ℂ × ℂ) : rot 0 p = p := by
  ext <;> simp [rot]

/-- `𝗋_φ 𝗋_{φ′} = 𝗋_{φ+φ′}`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem rot_add (φ φ' : ℝ) (p : ℂ × ℂ) : rot φ (rot φ' p) = rot (φ + φ') p := by
  ext <;> simp only [rot] <;> rw [← mul_assoc, ← Complex.exp_add] <;> push_cast <;> ring_nf

/-- `𝗋_{5π} = id`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem rot_five_pi (p : ℂ × ℂ) : rot (5 * π) p = p := by
  have h1 : cexp (-(4 * ((5 * π : ℝ) : ℂ) / 5) * I) = 1 := by
    rw [show -(4 * ((5 * π : ℝ) : ℂ) / 5) * I = ((-2 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact exp_int_mul_two_pi_mul_I _
  have h2 : cexp (-(6 * ((5 * π : ℝ) : ℂ) / 5) * I) = 1 := by
    rw [show -(6 * ((5 * π : ℝ) : ℂ) / 5) * I = ((-3 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact exp_int_mul_two_pi_mul_I _
  ext <;> simp only [rot, h1, h2, one_mul]

theorem rot_neg_five_pi (p : ℂ × ℂ) : rot (-(5 * π)) p = p := by
  conv_lhs => rw [← rot_five_pi p, rot_add, neg_add_cancel, rot_zero]

/-- `𝗋_π` is the rotation `(a, b) ↦ (ω⁻²a, ω⁻³b)` of `K3Atoms.DetOffSlice`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem rot_pi (p : ℂ × ℂ) : rot π p = K3Atoms.DetTSystem.sig p := by
  have hω : K3Atoms.SpecialValues.ω⁻¹ = cexp (-(2 * π * I / 5)) := by
    rw [K3Atoms.SpecialValues.ω, Complex.exp_neg]
  have e2 : K3Atoms.SpecialValues.ω⁻¹ ^ 2 = cexp (-(4 * (π : ℂ) / 5) * I) := by
    rw [hω, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have e3 : K3Atoms.SpecialValues.ω⁻¹ ^ 3 = cexp (-(6 * (π : ℂ) / 5) * I) := by
    rw [hω, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  ext <;> simp only [rot, K3Atoms.DetTSystem.sig, e2, e3]

/-- The discriminant `Δ = 4a³ + 27b²`. -/
def disc (p : ℂ × ℂ) : ℂ := 4 * p.1 ^ 3 + 27 * p.2 ^ 2

/-- `Δ(𝗋_φ(a, b)) = e^{−12iφ/5}Δ(a, b)`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem disc_rot (φ : ℝ) (p : ℂ × ℂ) :
    disc (rot φ p) = cexp (-(12 * (φ : ℂ) / 5) * I) * disc p := by
  have h3 : cexp (-(4 * (φ : ℂ) / 5) * I) ^ 3 = cexp (-(12 * (φ : ℂ) / 5) * I) := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have h2 : cexp (-(6 * (φ : ℂ) / 5) * I) ^ 2 = cexp (-(12 * (φ : ℂ) / 5) * I) := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  simp only [disc, rot, mul_pow, h3, h2]; ring

/-! ### The transformation formulas of the proof of `lem:det-phase`(a) -/

/-- `Q₀(x; a, b) = x³ + ax + b`. -/
def Q0 (p : ℂ × ℂ) (x : ℂ) : ℂ := x ^ 3 + p.1 * x + p.2

/-- Powers of `c = e^{iφ/5}`. -/
private theorem cexp_mul_fifth (φ : ℝ) (n : ℕ) :
    cexp ((n : ℂ) * (φ : ℂ) / 5 * I) = cexp ((φ : ℂ) / 5 * I) ^ n := by
  rw [← Complex.exp_natCast_mul]; congr 1; ring

private theorem cexp_neg_mul_fifth (φ : ℝ) (n : ℕ) :
    cexp (-((n : ℂ) * (φ : ℂ) / 5) * I) = (cexp ((φ : ℂ) / 5 * I) ^ n)⁻¹ := by
  rw [← cexp_mul_fifth, ← Complex.exp_neg]; congr 1; ring

/-- **The pull-back of `Q₀`**: for `x = e^{2iφ/5}x′`, `Q₀(x; a, b) = e^{6iφ/5}Q₀(x′; 𝗋_φ(a, b))`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem Q0_rot (φ : ℝ) (p : ℂ × ℂ) (x' : ℂ) :
    Q0 p (cexp (2 * (φ : ℂ) / 5 * I) * x') = cexp (6 * (φ : ℂ) / 5 * I) * Q0 (rot φ p) x' := by
  have c2 := cexp_mul_fifth φ 2
  have c6 := cexp_mul_fifth φ 6
  have n4 := cexp_neg_mul_fifth φ 4
  have n6 := cexp_neg_mul_fifth φ 6
  push_cast at c2 c6 n4 n6
  have hc : cexp ((φ : ℂ) / 5 * I) ≠ 0 := Complex.exp_ne_zero _
  simp only [Q0, rot, c2, c6, n4, n6]
  field_simp

/-- **The pull-back of the quadratic differential**: `e^{−2iθ₀}Q₀(x; a, b)(dx/dx′)² =
e^{−2i(θ₀−φ)}Q₀(x′; 𝗋_φ(a, b))` for `x = e^{2iφ/5}x′`.

v3: beyond (cf. prop:det-borel-b, l. 9097; def:det-R, l. 8950) -/
theorem quadDiff_rot (θ₀ φ : ℝ) (p : ℂ × ℂ) (x' : ℂ) :
    cexp (-(2 * (θ₀ : ℂ)) * I) * Q0 p (cexp (2 * (φ : ℂ) / 5 * I) * x') *
        cexp (2 * (φ : ℂ) / 5 * I) ^ 2 =
      cexp (-(2 * ((θ₀ : ℂ) - φ)) * I) * Q0 (rot φ p) x' := by
  rw [Q0_rot, ← Complex.exp_natCast_mul]
  have : cexp (-(2 * ((θ₀ : ℂ) - φ)) * I) =
      cexp (-(2 * (θ₀ : ℂ)) * I) * cexp (6 * (φ : ℂ) / 5 * I) *
        cexp (((2 : ℕ) : ℂ) * (2 * (φ : ℂ) / 5 * I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

/-- The direction of the vertex `k` of the phase `θ`, `(2θ + 2πk)/5`, as an angle. -/
noncomputable def vertex (θ : ℝ) (k : ℤ) : Real.Angle := (((2 * θ + 2 * π * k) / 5 : ℝ) : Real.Angle)

/-- **Labels under the pull-back**: the direction `(2θ₀ + 2πk)/5` of `x` is the direction
`(2(θ₀ − φ) + 2πk)/5` of `x′ = e^{−2iφ/5}x`.

v3: beyond (cf. prop:det-borel-b, l. 9097; def:det-R, l. 8950) -/
theorem vertex_rot (θ₀ φ : ℝ) (k : ℤ) :
    vertex (θ₀ - φ) k + ((2 * φ / 5 : ℝ) : Real.Angle) = vertex θ₀ k := by
  rw [vertex, vertex, ← Real.Angle.coe_add]; congr 1; ring

/-- **Labels under `θ ↦ θ + jπ`**: the vertex `k` of the phase `θ + jπ` is the vertex `k + j` of
the phase `θ`.

v3: beyond (cf. prop:det-borel-b, l. 9097; def:det-R, l. 8950) -/
theorem vertex_add_int_pi (θ : ℝ) (j k : ℤ) : vertex (θ + j * π) k = vertex θ (k + j) := by
  rw [vertex, vertex]; congr 1; push_cast; ring

/-- The labels are taken modulo `5`. -/
theorem vertex_add_five (θ : ℝ) (k : ℤ) : vertex θ (k + 5) = vertex θ k := by
  rw [vertex, vertex, show (2 * θ + 2 * π * ((k + 5 : ℤ) : ℝ)) / 5 =
    (2 * θ + 2 * π * k) / 5 + 2 * π by push_cast; ring, Real.Angle.coe_add,
    Real.Angle.coe_two_pi, add_zero]

/-- The leading term `E(x; a) = (2/5)x^{5/2} + ax^{1/2}` in the logarithmic coordinate `x = e^ξ`,
which fixes the branches by continuity along `arg x`. -/
noncomputable def E (p : ℂ × ℂ) (ξ : ℂ) : ℂ := 2 / 5 * cexp (5 / 2 * ξ) + p.1 * cexp (ξ / 2)

/-- **The normalisation at the vertex `0`**: with `arg x = arg x′ + 2φ/5`,
`E(x; a) = e^{iφ}E(x′; a′)`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem E_rot (φ : ℝ) (p : ℂ × ℂ) (ξ' : ℂ) :
    E p (ξ' + 2 * (φ : ℂ) / 5 * I) = cexp ((φ : ℂ) * I) * E (rot φ p) ξ' := by
  have h1 : cexp (5 / 2 * (ξ' + 2 * (φ : ℂ) / 5 * I)) = cexp (5 / 2 * ξ') * cexp ((φ : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : cexp ((ξ' + 2 * (φ : ℂ) / 5 * I) / 2) =
      cexp ((φ : ℂ) * I) * cexp (-(4 * (φ : ℂ) / 5) * I) * cexp (ξ' / 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  simp only [E, rot, h1, h2]; ring

/-! ### Periods, expansions and Borel transforms under the rotation -/

/-- The periods of `𝗋_φ(a, b)` at the phase `θ₀ − φ`: `Z′_{2k} = e^{iφ(2k−1)}Z_{2k}`. -/
noncomputable def rotZ (φ : ℝ) (Z : ℕ → ℂ) (k : ℕ) : ℂ :=
  cexp ((φ : ℂ) * (2 * (k : ℂ) - 1) * I) * Z k

theorem rotZ_zero_apply (φ : ℝ) (Z : ℕ → ℂ) : rotZ φ Z 0 = cexp (-(φ : ℂ) * I) * Z 0 := by
  simp only [rotZ]
  rw [show (φ : ℂ) * (2 * ((0 : ℕ) : ℂ) - 1) * I = -(φ : ℂ) * I by push_cast; ring]

theorem rotZ_injective (φ : ℝ) : Function.Injective (rotZ φ) := by
  intro Z Z' h
  funext k
  have := congrFun h k
  simp only [rotZ] at this
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) this

theorem rotZ_zero (Z : ℕ → ℂ) : rotZ 0 Z = Z := by
  funext k; simp [rotZ]

theorem rotZ_add (φ φ' : ℝ) (Z : ℕ → ℂ) : rotZ φ (rotZ φ' Z) = rotZ (φ + φ') Z := by
  funext k
  simp only [rotZ, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- `e^{5πi(2k−1)} = −1`. -/
theorem rotZ_five_pi (Z : ℕ → ℂ) : rotZ (5 * π) Z = -Z := by
  funext k
  have : cexp (((5 * π : ℝ) : ℂ) * (2 * (k : ℂ) - 1) * I) = -1 := by
    rw [show ((5 * π : ℝ) : ℂ) * (2 * (k : ℂ) - 1) * I =
      ((5 * k - 3 : ℤ) : ℂ) * (2 * π * I) + π * I by push_cast; ring, Complex.exp_add,
      exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  simp only [rotZ, Pi.neg_apply]
  rw [this]; ring

theorem rotZ_neg_five_pi (Z : ℕ → ℂ) : rotZ (-(5 * π)) Z = -Z := by
  funext k
  have : cexp (((-(5 * π) : ℝ) : ℂ) * (2 * (k : ℂ) - 1) * I) = -1 := by
    rw [show ((-(5 * π) : ℝ) : ℂ) * (2 * (k : ℂ) - 1) * I =
      ((2 - 5 * k : ℤ) : ℂ) * (2 * π * I) + π * I by push_cast; ring, Complex.exp_add,
      exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  simp only [rotZ, Pi.neg_apply]
  rw [this]; ring

/-- The parameter on the cover: `ħ = he^{iφ}`. -/
noncomputable def hbar (h φ : ℝ) : ℂ := (h : ℂ) * cexp ((φ : ℂ) * I)

theorem hbar_rot (h φ θ₀ : ℝ) : cexp (-(θ₀ : ℂ) * I) * hbar h φ = hbar h (φ - θ₀) := by
  simp only [hbar]
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

theorem norm_hbar {h : ℝ} (hh : 0 ≤ h) (φ : ℝ) : ‖hbar h φ‖ = h := by
  simp [hbar, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hh]

/-- **The terms of the expansion are invariant**: `ħ′^{2k−1}Z′_{2k} = ħ^{2k−1}Z_{2k}` for
`ħ′ = e^{−iφ}ħ` and `Z′ = rotZ φ Z`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem term_rot (φ : ℝ) (Z : ℕ → ℂ) (ħ : ℂ) (k : ℕ) :
    (cexp (-(φ : ℂ) * I) * ħ) ^ (2 * (k : ℤ) - 1) * rotZ φ Z k = ħ ^ (2 * (k : ℤ) - 1) * Z k := by
  have h1 : cexp (-(φ : ℂ) * I) ^ (2 * (k : ℤ) - 1) * cexp ((φ : ℂ) * (2 * (k : ℂ) - 1) * I) = 1 := by
    rw [← Complex.exp_intCast_mul, ← Complex.exp_add]
    rw [show (((2 * (k : ℤ) - 1 : ℤ)) : ℂ) * (-(φ : ℂ) * I) + (φ : ℂ) * (2 * (k : ℂ) - 1) * I = 0 by
      push_cast; ring, Complex.exp_zero]
  simp only [rotZ, mul_zpow]
  linear_combination ħ ^ (2 * (k : ℤ) - 1) * Z k * h1

/-- **The truncated expansion is invariant**: `Σ_{k<N} ħ′^{2k−1}Z′_{2k} = Σ_{k<N} ħ^{2k−1}Z_{2k}`.

v3: beyond (cf. prop:det-borel-b, l. 9097; thm:det-lg-b, l. 9033) -/
theorem expansion_rot (φ : ℝ) (Z : ℕ → ℂ) (ħ : ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (cexp (-(φ : ℂ) * I) * ħ) ^ (2 * (k : ℤ) - 1) * rotZ φ Z k =
      ∑ k ∈ Finset.range N, ħ ^ (2 * (k : ℤ) - 1) * Z k :=
  Finset.sum_congr rfl fun k _ ↦ term_rot φ Z ħ k

/-- **The leading term in the Laplace variable**: `Z′₀ v′ = Z₀ v` for `v′ = e^{iφ}v`
(`v = e^ζ = 1/ħ`), so `log D − Z₀/ħ − κ₀` is carried to the same function.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem leading_rot (φ : ℝ) (Z : ℕ → ℂ) (ζ : ℂ) :
    rotZ φ Z 0 * cexp (ζ + (φ : ℂ) * I) = Z 0 * cexp ζ := by
  simp only [rotZ, Nat.cast_zero, mul_zero, zero_sub, mul_neg, mul_one, neg_mul]
  rw [mul_comm (cexp _) (Z 0), mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- The Borel transform `B̂(t) = Σ_{k≥1} Z_{2k} t^{2k−2}/(2k−2)!` of `Σ_{k≥1} ħ^{2k−1}Z_{2k}`. -/
noncomputable def borelSeries (Z : ℕ → ℂ) (t : ℂ) : ℂ :=
  ∑' k : ℕ, Z (k + 1) / ((2 * k).factorial : ℂ) * t ^ (2 * k)

/-- **The Borel transform of the rotated series**: `B̂′(t) = e^{iφ}B̂(e^{iφ}t)`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem borelSeries_rot (φ : ℝ) (Z : ℕ → ℂ) (t : ℂ) :
    borelSeries (rotZ φ Z) t = cexp ((φ : ℂ) * I) * borelSeries Z (cexp ((φ : ℂ) * I) * t) := by
  simp only [borelSeries]
  rw [← tsum_mul_left]
  congr 1; funext k
  have : cexp ((φ : ℂ) * (2 * ((k + 1 : ℕ) : ℂ) - 1) * I) =
      cexp ((φ : ℂ) * I) * cexp ((φ : ℂ) * I) ^ (2 * k) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [rotZ, this, mul_pow]
  ring

/-- The inverse rotation of a Borel transform: `B̂(s) = e^{−iθ₀}B̂′(e^{−iθ₀}s)`. -/
noncomputable def rotB (θ₀ : ℝ) (b : ℂ → ℂ) (s : ℂ) : ℂ :=
  cexp (-(θ₀ : ℂ) * I) * b (cexp (-(θ₀ : ℂ) * I) * s)

theorem rotB_borelSeries (θ₀ : ℝ) (Z : ℕ → ℂ) :
    rotB θ₀ (borelSeries (rotZ θ₀ Z)) = borelSeries Z := by
  funext s
  simp only [rotB, borelSeries_rot]
  have h1 : cexp (-(θ₀ : ℂ) * I) * cexp ((θ₀ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2 : cexp ((θ₀ : ℂ) * I) * (cexp (-(θ₀ : ℂ) * I) * s) = s := by
    rw [← mul_assoc, mul_comm (cexp _), h1, one_mul]
  rw [h2, ← mul_assoc, h1, one_mul]

/-- **The Laplace integrals correspond**: the Laplace integral of `B̂ = rotB θ₀ B̂′` along
`arg s = θ + θ₀` at `ζ` is that of `B̂′` along `arg t = θ` at `ζ + iθ₀` (`s = e^{iθ₀}t`,
`e^{−s/ħ} = e^{−t/ħ′}`).

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem rayLaplace_rotB (θ₀ : ℝ) (b : ℂ → ℂ) (θ : ℝ) (ζ : ℂ) :
    rayLaplace (rotB θ₀ b) (θ + θ₀) ζ = rayLaplace b θ (ζ + θ₀ * I) := by
  simp only [rayLaplace_def, rotB, smul_eq_mul]
  have he : ∀ r : ℝ, cexp (-(θ₀ : ℂ) * I) * ((r : ℂ) * cexp (((θ + θ₀ : ℝ) : ℂ) * I)) =
      (r : ℂ) * cexp ((θ : ℂ) * I) := by
    intro r
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have hz : cexp (ζ + ((θ + θ₀ : ℝ) : ℂ) * I) = cexp (ζ + (θ₀ : ℂ) * I + (θ : ℂ) * I) := by
    congr 1; push_cast; ring
  simp only [he, hz]
  have hi : (∫ r in Ioi (0 : ℝ), cexp (-(cexp (ζ + (θ₀ : ℂ) * I + (θ : ℂ) * I) * r)) *
      (cexp (-(θ₀ : ℂ) * I) * b ((r : ℂ) * cexp ((θ : ℂ) * I)))) =
      cexp (-(θ₀ : ℂ) * I) * ∫ r in Ioi (0 : ℝ),
        cexp (-(cexp (ζ + (θ₀ : ℂ) * I + (θ : ℂ) * I) * r)) * b ((r : ℂ) * cexp ((θ : ℂ) * I)) := by
    rw [← MeasureTheory.integral_const_mul]; congr 1; funext r; ring
  rw [hi, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- The strips correspond: `ζ` lies in the strip of `θ + θ₀` iff `ζ + iθ₀` lies in that of `θ`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem mem_rayLaplaceDomain_rot (σ θ₀ θ : ℝ) (ζ : ℂ) :
    ζ ∈ rayLaplaceDomain σ (θ + θ₀) ↔ ζ + θ₀ * I ∈ rayLaplaceDomain σ θ := by
  simp only [mem_rayLaplaceDomain]
  have him : (ζ + (θ₀ : ℂ) * I).im + θ = ζ.im + (θ + θ₀) := by simp; ring
  have hz : cexp (ζ + (θ₀ : ℂ) * I + (θ : ℂ) * I) = cexp (ζ + ((θ + θ₀ : ℝ) : ℂ) * I) := by
    congr 1; push_cast; ring
  rw [him, hz]

/-! ### The determinant on the cover -/

/-- The determinant on the universal cover of `ℂ^×`: `D(a, b; he^{iφ}) = D(𝗋_φ(a, b); h)`, where
`D p h` is `D(a, b; h)` for `h > 0` (eq. `eq:ob-D`).

v3: beyond (cf. prop:det-borel-b, l. 9097; eq:ob-D, l. 8937) -/
noncomputable def Dcov (D : ℂ × ℂ → ℝ → ℂ) (p : ℂ × ℂ) (h φ : ℝ) : ℂ := D (rot φ p) h

/-- **The reduction identity** `D(a, b; ħ) = D(𝗋_{θ₀}(a, b); e^{−iθ₀}ħ)`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem Dcov_rot (D : ℂ × ℂ → ℝ → ℂ) (p : ℂ × ℂ) (h φ θ₀ : ℝ) :
    Dcov D (rot θ₀ p) h (φ - θ₀) = Dcov D p h φ := by
  simp only [Dcov, rot_add, sub_add_cancel]

/-- The period `5π` in `arg ħ`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem Dcov_add_five_pi (D : ℂ × ℂ → ℝ → ℂ) (p : ℂ × ℂ) (h φ : ℝ) :
    Dcov D p h (φ + 5 * π) = Dcov D p h φ := by
  simp only [Dcov, ← rot_add, rot_five_pi]

/-- The determinant in the logarithm `ζ = log v = −log ħ` of the Laplace variable. -/
noncomputable def Dlog (D : ℂ × ℂ → ℝ → ℂ) (p : ℂ × ℂ) (ζ : ℂ) : ℂ :=
  Dcov D p (Real.exp (-ζ.re)) (-ζ.im)

/-- In the logarithmic coordinate the reduction is the translation `ζ′ = ζ + iθ₀`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem Dlog_rot (D : ℂ × ℂ → ℝ → ℂ) (p : ℂ × ℂ) (θ₀ : ℝ) (ζ : ℂ) :
    Dlog D (rot θ₀ p) (ζ + θ₀ * I) = Dlog D p ζ := by
  simp only [Dlog]
  have hre : (ζ + (θ₀ : ℂ) * I).re = ζ.re := by simp
  have him : -(ζ + (θ₀ : ℂ) * I).im = -ζ.im - θ₀ := by simp; ring
  rw [hre, him, Dcov_rot]

/-! ### The trajectory geometry as a hypothesis -/

/-- **The trajectory structure of `e^{−2iθ}Q₀ dx²` at every phase, as a hypothesis.**
`strip p θ d₀ d₁ d₂`: the differential `e^{−2iθ}Q₀(·; p) dx²` has a horizontal strip joining the
asymptotic directions `d₀` and `d₂`, and the component of its complement containing the
direction `d₁` contains exactly one zero of `Q₀` (Definition `def:det-R` with the vertices
`d_k = (2θ + 2πk)/5`). `height p θ` and `Z p θ k = Z_{2k}(θ)` are the height and the periods of
the strip at an admissible phase.

The fields are the geometric content of the proof of `lem:det-phase`(a): the pull-back
`x = e^{2iφ/5}x′` (`quadDiff_rot`) carries trajectories, strips, their heights and the
directions, turned by `−2φ/5` (`vertex_rot`), to the corresponding objects of `𝗋_φ(a, b)` at the
phase `θ − φ`, and the periods acquire the factor `e^{iφ(2k−1)}` (`E_rot` and the scaling of the
WKB forms); the differential depends on `θ` only through `e^{−2iθ}`.

v3: beyond (cf. def:det-R, l. 8950; prop:det-borel-b, l. 9097)

v3-note: the trajectory geometry, the transport by the pull-back and the scaling
`s_k[λ²Q] = λ^{1−k}s_k[Q]` are hypotheses. -/
structure PhaseGeometry where
  /-- The strip predicate. -/
  strip : ℂ × ℂ → ℝ → Real.Angle → Real.Angle → Real.Angle → Prop
  /-- The height of the strip at an admissible phase. -/
  height : ℂ × ℂ → ℝ → ℝ
  /-- The periods `Z_{2k}(θ)` at an admissible phase. -/
  Z : ℂ × ℂ → ℝ → ℕ → ℂ
  /-- The pull-back by `x = e^{2iφ/5}x′`. -/
  strip_rot : ∀ (φ : ℝ) (p : ℂ × ℂ) (θ : ℝ) (d₀ d₁ d₂ : Real.Angle),
    strip (rot φ p) (θ - φ) d₀ d₁ d₂ ↔
      strip p θ (d₀ + ((2 * φ / 5 : ℝ) : Real.Angle)) (d₁ + ((2 * φ / 5 : ℝ) : Real.Angle))
        (d₂ + ((2 * φ / 5 : ℝ) : Real.Angle))
  /-- `e^{−2i(θ+π)} = e^{−2iθ}`. -/
  strip_add_pi : ∀ (p : ℂ × ℂ) (θ : ℝ) (d₀ d₁ d₂ : Real.Angle),
    strip p (θ + π) d₀ d₁ d₂ ↔ strip p θ d₀ d₁ d₂
  height_rot : ∀ (φ : ℝ) (p : ℂ × ℂ) (θ : ℝ), strip p θ (vertex θ 0) (vertex θ 1) (vertex θ 2) →
    height (rot φ p) (θ - φ) = height p θ
  Z_rot : ∀ (φ : ℝ) (p : ℂ × ℂ) (θ : ℝ), strip p θ (vertex θ 0) (vertex θ 1) (vertex θ 2) →
    Z (rot φ p) (θ - φ) = rotZ φ (Z p θ)

namespace PhaseGeometry

variable (G : PhaseGeometry)

/-- The set `𝒥♯(a, b)` of admissible phases. -/
def J (p : ℂ × ℂ) : Set ℝ := {θ | G.strip p θ (vertex θ 0) (vertex θ 1) (vertex θ 2)}

/-- **`lem:det-phase`(a)**: `𝒥♯(𝗋_φ(a, b)) = 𝒥♯(a, b) − φ`.

v3: beyond (cf. prop:det-borel-b, l. 9097; def:det-R, l. 8950)

v3-note: the transport of the strips by the pull-back is the hypothesis `PhaseGeometry`. -/
theorem mem_J_rot (φ : ℝ) (p : ℂ × ℂ) (θ : ℝ) : θ - φ ∈ G.J (rot φ p) ↔ θ ∈ G.J p := by
  simp only [J, mem_ofPred_eq, G.strip_rot, vertex_rot]

theorem mem_J_rot' (φ : ℝ) (p : ℂ × ℂ) (θ : ℝ) : θ ∈ G.J (rot φ p) ↔ θ + φ ∈ G.J p := by
  rw [← G.mem_J_rot φ p, add_sub_cancel_right]

/-- **`lem:det-phase`(a), the period**: `𝒥♯(a, b) + 5π = 𝒥♯(a, b)`.

v3: beyond (cf. prop:det-borel-b, l. 9097)

v3-note: the transport of the strips by the pull-back is the hypothesis `PhaseGeometry`. -/
theorem mem_J_add_five_pi (p : ℂ × ℂ) (θ : ℝ) : θ + 5 * π ∈ G.J p ↔ θ ∈ G.J p := by
  have := G.mem_J_rot (-(5 * π)) p θ
  rw [rot_neg_five_pi, sub_neg_eq_add] at this
  exact this

/-- `h(θ + 5π) = h(θ)`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem height_add_five_pi {p : ℂ × ℂ} {θ : ℝ} (hθ : θ ∈ G.J p) :
    G.height p (θ + 5 * π) = G.height p θ := by
  have := G.height_rot (-(5 * π)) p θ hθ
  rwa [rot_neg_five_pi, sub_neg_eq_add] at this

/-- **`lem:det-phase`(a)**: `Z_{2k}(θ + 5π) = −Z_{2k}(θ)`.

v3: beyond (cf. prop:det-borel-b, l. 9097)

v3-note: the transport of the periods by the pull-back is the hypothesis `PhaseGeometry`. -/
theorem Z_add_five_pi {p : ℂ × ℂ} {θ : ℝ} (hθ : θ ∈ G.J p) :
    G.Z p (θ + 5 * π) = -G.Z p θ := by
  have := G.Z_rot (-(5 * π)) p θ hθ
  rwa [rot_neg_five_pi, sub_neg_eq_add, rotZ_neg_five_pi] at this

/-- `θ ∈ 𝒥♯(a, b)` iff `0 ∈ 𝒥♯(𝗋_θ(a, b))`: every admissible phase is the phase `0` after
rotation.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem mem_J_iff_zero_mem (p : ℂ × ℂ) (θ : ℝ) : θ ∈ G.J p ↔ (0 : ℝ) ∈ G.J (rot θ p) := by
  rw [← G.mem_J_rot θ p θ, sub_self]

/-- The strip at the phase `θ + jπ`, `j ∈ ℤ`. -/
theorem strip_add_int_pi (p : ℂ × ℂ) (θ : ℝ) (j : ℤ) (d₀ d₁ d₂ : Real.Angle) :
    G.strip p (θ + j * π) d₀ d₁ d₂ ↔ G.strip p θ d₀ d₁ d₂ := by
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have e : θ + ((n + 1 : ℤ) : ℝ) * π = θ + ((n : ℤ) : ℝ) * π + π := by push_cast; ring
    rw [e, G.strip_add_pi]; exact ih
  | pred n ih =>
    have e : θ + ((-(n : ℤ) : ℤ) : ℝ) * π = θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * π + π := by
      push_cast; ring
    rw [← ih, e, G.strip_add_pi]

/-- **The phase `θ + jπ`** (proof of `lem:det-phase`(d)): `θ + jπ` is admissible iff the phase-`θ`
differential has a strip joining the vertices `j` and `j + 2` with one zero on the side of the
vertex `j + 1`.

v3: beyond (cf. prop:det-borel-b, l. 9097; def:det-R, l. 8950) -/
theorem add_int_pi_mem_J (p : ℂ × ℂ) (θ : ℝ) (j : ℤ) :
    θ + j * π ∈ G.J p ↔ G.strip p θ (vertex θ j) (vertex θ (j + 1)) (vertex θ (j + 2)) := by
  simp only [J, mem_ofPred_eq, vertex_add_int_pi, G.strip_add_int_pi]
  rw [zero_add, add_comm (1 : ℤ), add_comm (2 : ℤ)]

/-! ### `lem:det-phase`(b): openness, from the argument at the phase `0` -/

/-- **The trajectory argument of `lem:det-phase`(b) at the phase `0`, as a hypothesis**: if `0` is
admissible for a point `q`, so is every small phase, with the same periods (the trajectories of
the phase `ε` near the strip, through the local coordinate `τ` at infinity, and the [BS]
decomposition).

v3: beyond (cf. prop:det-borel-b, l. 9097)

v3-note: the trajectory argument at the phase `0` is a hypothesis. -/
structure ZeroStable : Prop where
  stable : ∀ q : ℂ × ℂ, (0 : ℝ) ∈ G.J q →
    ∃ ε > 0, ∀ θ : ℝ, |θ| < ε → θ ∈ G.J q ∧ G.Z q θ = G.Z q 0

namespace ZeroStable

variable {G} (H : G.ZeroStable)
include H

theorem local_const {p : ℂ × ℂ} {θ₀ : ℝ} (hθ₀ : θ₀ ∈ G.J p) :
    ∃ ε > 0, ∀ θ : ℝ, |θ - θ₀| < ε → θ ∈ G.J p ∧ G.Z p θ = G.Z p θ₀ := by
  obtain ⟨ε, hε, hS⟩ := H.stable (rot θ₀ p) ((G.mem_J_iff_zero_mem p θ₀).mp hθ₀)
  refine ⟨ε, hε, fun θ hθ ↦ ?_⟩
  obtain ⟨hm, hZ⟩ := hS (θ - θ₀) hθ
  have hm' : θ ∈ G.J p := (G.mem_J_rot θ₀ p θ).mp hm
  refine ⟨hm', ?_⟩
  rw [G.Z_rot θ₀ p θ hm', show (0 : ℝ) = θ₀ - θ₀ by ring, G.Z_rot θ₀ p θ₀ hθ₀] at hZ
  exact rotZ_injective θ₀ hZ

/-- **`lem:det-phase`(b)**: `𝒥♯(a, b)` is open.

v3: beyond (cf. prop:det-borel-b, l. 9097)

v3-note: the trajectory argument at the phase `0` (`ZeroStable`) is a hypothesis. -/
theorem isOpen (p : ℂ × ℂ) : IsOpen (G.J p) := by
  rw [Metric.isOpen_iff]
  intro θ₀ hθ₀
  obtain ⟨ε, hε, hS⟩ := H.local_const hθ₀
  exact ⟨ε, hε, fun θ hθ ↦ (hS θ (by rwa [Metric.mem_ball, Real.dist_eq] at hθ)).1⟩

/-- **`lem:det-phase`(b)**: the periods `Z_{2k}(θ)` are constant on every preconnected set of
admissible phases, in particular on each component of `𝒥♯(a, b)`.

v3: beyond (cf. prop:det-borel-b, l. 9097)

v3-note: the trajectory argument at the phase `0` (`ZeroStable`) is a hypothesis. -/
theorem eq_of_isPreconnected {p : ℂ × ℂ} {S : Set ℝ} (hS : IsPreconnected S) (hSJ : S ⊆ G.J p)
    {θ θ' : ℝ} (hθ : θ ∈ S) (hθ' : θ' ∈ S) : G.Z p θ = G.Z p θ' := by
  refine hS.induction₂' (fun x y ↦ G.Z p x = G.Z p y) (fun x hx ↦ ?_)
    (fun x y z _ _ _ h1 h2 ↦ h1.trans h2) hθ hθ'
  obtain ⟨ε, hε, hL⟩ := H.local_const (hSJ hx)
  have : ∀ᶠ y in 𝓝 x, G.Z p x = G.Z p y ∧ G.Z p y = G.Z p x := by
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    exact ⟨(hL y hy).2.symm, (hL y hy).2⟩
  exact nhdsWithin_le_nhds this

/-- The periods are constant on the connected component of `θ` in `𝒥♯(a, b)`.

v3: beyond (cf. prop:det-borel-b, l. 9097)

v3-note: the trajectory argument at the phase `0` (`ZeroStable`) is a hypothesis. -/
theorem eq_of_mem_connectedComponentIn {p : ℂ × ℂ} {θ θ' : ℝ}
    (hθ' : θ' ∈ connectedComponentIn (G.J p) θ) : G.Z p θ = G.Z p θ' := by
  have hθ : θ ∈ connectedComponentIn (G.J p) θ :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨θ', hθ'⟩)
  exact H.eq_of_isPreconnected (isPreconnected_connectedComponentIn)
    (connectedComponentIn_subset _ _) hθ hθ'

end ZeroStable

/-! ### `lem:det-phase`(d): nonemptiness, from [BS, Lemma 10.1] -/

/-- **The WKB triangulation, as a hypothesis**: the saddle phases of `(a, b)` are countable; at a
saddle-free phase the triangulation of the pentagon has a diagonal `e_{j,j+2}`, and for every such
diagonal the differential has a strip joining the vertices `j` and `j + 2` with exactly one zero on
the side of the vertex `j + 1` ([BS, Lemma 10.1], as in the lemma on rotated diagonals (b)).

v3: beyond (cf. prop:det-borel-b, l. 9097; def:det-R, l. 8950)

v3-note: [BS, Lemma 10.1] and the countability of the saddle phases are hypotheses. -/
structure Triangulation (p : ℂ × ℂ) where
  /-- The saddle phases. -/
  saddle : Set ℝ
  countable : saddle.Countable
  /-- `e_{j,j+2}` is an edge of the WKB triangulation of `e^{−2iθ}Q₀ dx²`. -/
  edge : ℝ → ℤ → Prop
  edge_exists : ∀ θ ∉ saddle, ∃ j, edge θ j
  strip_of_edge : ∀ θ ∉ saddle, ∀ j, edge θ j →
    G.strip p θ (vertex θ j) (vertex θ (j + 1)) (vertex θ (j + 2))

namespace Triangulation

variable {G} {p : ℂ × ℂ} (T : G.Triangulation p)
include T

/-- **`lem:det-phase`(d)**: if `θ` is saddle-free and `e_{j,j+2}` is a diagonal of the WKB
triangulation, then `θ + jπ ∈ 𝒥♯(a, b)`.

v3: beyond (cf. prop:det-borel-b, l. 9097)

v3-note: [BS, Lemma 10.1] (`Triangulation`) is a hypothesis. -/
theorem mem_J {θ : ℝ} (hθ : θ ∉ T.saddle) {j : ℤ} (hj : T.edge θ j) : θ + j * π ∈ G.J p :=
  (G.add_int_pi_mem_J p θ j).mpr (T.strip_of_edge θ hθ j hj)

/-- **`lem:det-phase`(d)**: `𝒥♯(a, b) ≠ ∅`.

v3: beyond (cf. prop:det-borel-b, l. 9097)

v3-note: [BS, Lemma 10.1] (`Triangulation`) is a hypothesis. -/
theorem J_nonempty : (G.J p).Nonempty := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ ∉ T.saddle := by
    by_contra h
    exact Cardinal.not_countable_real
      (T.countable.mono fun x _ ↦ by by_contra hx; exact h ⟨x, hx⟩)
  obtain ⟨j, hj⟩ := T.edge_exists θ hθ
  exact ⟨_, T.mem_J hθ hj⟩

end Triangulation

/-! ### `lem:det-phase`(e): the windows near the slice -/

/-- The condition of Lemma `lem:det-R`(a) on the argument `x` of `Z₀(γ₊)` of a representation:
`−π/2 < x < 3π/2` and `Im Z₀(γ₊) > 0`.

v3: beyond (cf. lem:det-R, l. 8977) -/
def window (x : ℝ) : Prop := -(π / 2) < x ∧ x < 3 * π / 2 ∧ 0 < Real.sin x

/-- On `(−π/2, 3π/2)`, `sin x > 0` iff `0 < x < π`.

v3: beyond (cf. prop:det-borel-b, l. 9097; lem:det-R, l. 8977) -/
theorem window_iff (x : ℝ) : window x ↔ 0 < x ∧ x < π := by
  have hπ := Real.pi_pos
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · by_contra h
      exact absurd h3 (not_lt.mpr (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp h)
        (by linarith)))
    · by_contra h
      rw [not_lt] at h
      have h4 : 0 ≤ Real.sin (x - π) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h4
      linarith
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith, Real.sin_pos_of_pos_of_lt_pi h1 h2⟩

/-- **Even representations**: for `α_{2n} = α − 4θ/5 + 4πn`, `ς_{2n} = ς`,
`(5/4)α_{2n} + A₊(ς) = X_{2n} − θ` with `X_{2n} = A + 5πn`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem rep_even (Ap : ℂ → ℝ) (α θ : ℝ) (ς : ℂ) (n : ℤ) :
    5 / 4 * (α - 4 * θ / 5 + 2 * π * (2 * n : ℤ)) + Ap ς = (5 / 4 * α + Ap ς) + 5 * π * n - θ := by
  push_cast; ring

/-- **Odd representations**: for `α_{2n−1} = α − 4θ/5 + 2π(2n − 1)`, `ς_{2n−1} = −ς`, and
`A₊(−ς) = A₋(ς) + 3π/2`, `(5/4)α_{2n−1} + A₊(−ς) = X_{2n−1} − θ` with `X_{2n−1} = B − π + 5πn`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem rep_odd {Ap Am : ℂ → ℝ} {ς : ℂ} (hA : Ap (-ς) = Am ς + 3 * π / 2) (α θ : ℝ) (n : ℤ) :
    5 / 4 * (α - 4 * θ / 5 + 2 * π * (2 * n - 1 : ℤ)) + Ap (-ς) =
      (5 / 4 * α + Am ς) - π + 5 * π * n - θ := by
  rw [hA]; push_cast; ring

/-- **The chart near the slice, as a hypothesis** (Lemma `lem:det-R`(a) at the points `𝗋_θ(a, b)`):
`(a, b) = (re^{iα}, r^{3/2}e^{3iα/2}ς)` with `ς ∈ 𝓜`; `𝗋_θ(a, b)` has the representations
`(α − 4θ/5 + 2πm, (−1)^m ς)`, and `0 ∈ 𝒥♯(𝗋_θ(a, b))` iff one of them satisfies the condition
`window` of `lem:det-R`(a). With `A = 5α/4 + A₊(ς)`, `B = 5α/4 + A₋(ς)`,
`π < A − B < 2π` (the window lemma near the slice) and `A₊(−ς) = A₋(ς) + 3π/2`.

v3: beyond (cf. lem:det-R, l. 8977; prop:det-borel-b, l. 9097)

v3-note: the chart `lem:det-R`(a), `π < A − B < 2π` and the symmetry of `A₊` are hypotheses. -/
structure RegionChart (p : ℂ × ℂ) where
  /-- The argument of `a`. -/
  α : ℝ
  /-- The coordinate `ς = b a^{−3/2}`. -/
  ς : ℂ
  /-- The continuous arguments `A₊`, `A₋` of `Z₀(γ±)(1, ·)` on `𝓜`. -/
  Ap : ℂ → ℝ
  Am : ℂ → ℝ
  sym : Ap (-ς) = Am ς + 3 * π / 2
  gap : π < (5 / 4 * α + Ap ς) - (5 / 4 * α + Am ς) ∧ (5 / 4 * α + Ap ς) - (5 / 4 * α + Am ς) < 2 * π
  chart : ∀ θ : ℝ, (0 : ℝ) ∈ G.J (rot θ p) ↔
    ∃ m : ℤ, window (5 / 4 * (α - 4 * θ / 5 + 2 * π * m) + Ap ((-1 : ℂ) ^ m * ς))

namespace RegionChart

variable {G} {p : ℂ × ℂ} (C : G.RegionChart p)

/-- `A = 5α/4 + A₊(ς)`. -/
noncomputable def A : ℝ := 5 / 4 * C.α + C.Ap C.ς

/-- `B = 5α/4 + A₋(ς)`. -/
noncomputable def B : ℝ := 5 / 4 * C.α + C.Am C.ς

/-- **`lem:det-phase`(e), the window formulas**: `θ ∈ 𝒥♯(a, b)` iff `0 < X_m − θ < π` for some
`m`, with `X_{2n} = A + 5πn` and `X_{2n−1} = B − π + 5πn`.

v3: beyond (cf. prop:det-borel-b, l. 9097; lem:det-R, l. 8977)

v3-note: the chart `lem:det-R`(a) (`RegionChart`) and the transport of the strips
(`PhaseGeometry`) are hypotheses. -/
theorem mem_J_iff (θ : ℝ) : θ ∈ G.J p ↔ ∃ n : ℤ,
    (0 < C.A + 5 * π * n - θ ∧ C.A + 5 * π * n - θ < π) ∨
      (0 < C.B - π + 5 * π * n - θ ∧ C.B - π + 5 * π * n - θ < π) := by
  rw [G.mem_J_iff_zero_mem, C.chart]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
    · refine ⟨k, Or.inl ?_⟩
      rw [zpow_mul, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, one_mul, rep_even] at hm
      exact (window_iff _).mp hm
    · refine ⟨k + 1, Or.inr ?_⟩
      have hs : (-1 : ℂ) ^ (2 * k + 1) * C.ς = -C.ς := by
        rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
      rw [hs, show 2 * k + 1 = 2 * (k + 1) - 1 by ring, rep_odd C.sym] at hm
      exact (window_iff _).mp hm
  · rintro ⟨n, h | h⟩
    · refine ⟨2 * n, ?_⟩
      rw [zpow_mul, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, one_mul, rep_even]
      exact (window_iff _).mpr h
    · refine ⟨2 * n - 1, ?_⟩
      have hs : (-1 : ℂ) ^ (2 * n - 1) * C.ς = -C.ς := by
        rw [zpow_sub₀ (by norm_num), zpow_mul]; norm_num
      rw [hs, rep_odd C.sym]
      exact (window_iff _).mpr h

/-- **`lem:det-phase`(e)**: `𝒥♯(a, b) = ⋃ₙ ((A − π, A) ∪ (B − 2π, B − π)) + 5πn`.

v3: beyond (cf. prop:det-borel-b, l. 9097; lem:det-R, l. 8977)

v3-note: the chart `lem:det-R`(a) (`RegionChart`) and the transport of the strips
(`PhaseGeometry`) are hypotheses. -/
theorem J_eq : G.J p = ⋃ n : ℤ,
    (Ioo (C.A - π + 5 * π * n) (C.A + 5 * π * n) ∪
      Ioo (C.B - 2 * π + 5 * π * n) (C.B - π + 5 * π * n)) := by
  ext θ
  rw [C.mem_J_iff, mem_iUnion]
  refine exists_congr fun n ↦ ?_
  simp only [mem_union, mem_Ioo]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- `π < A − B < 2π`. -/
theorem gap' : π < C.A - C.B ∧ C.A - C.B < 2 * π := C.gap

end RegionChart

/-- **`lem:det-phase`(e), the closures are disjoint**: for `π < A − B < 2π` the closed intervals
`[A − π, A] + 5πn` and `[B − 2π, B − π] + 5πn′` are pairwise disjoint (for distinct indices
within one family, and for all indices across the families).

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem window_closure_disjoint {A B : ℝ} (hAB : π < A - B ∧ A - B < 2 * π) :
    (∀ n n' : ℤ, n ≠ n' →
      Disjoint (Icc (A - π + 5 * π * n) (A + 5 * π * n))
        (Icc (A - π + 5 * π * n') (A + 5 * π * n'))) ∧
    (∀ n n' : ℤ, n ≠ n' →
      Disjoint (Icc (B - 2 * π + 5 * π * n) (B - π + 5 * π * n))
        (Icc (B - 2 * π + 5 * π * n') (B - π + 5 * π * n'))) ∧
    (∀ n n' : ℤ,
      Disjoint (Icc (A - π + 5 * π * n) (A + 5 * π * n))
        (Icc (B - 2 * π + 5 * π * n') (B - π + 5 * π * n'))) := by
  have hπ := Real.pi_pos
  -- integer gaps
  have key : ∀ d : ℤ, d ≠ 0 → 1 ≤ (d : ℝ) ∨ (d : ℝ) ≤ -1 := by
    intro d hd
    rcases lt_or_gt_of_ne hd with h | h
    · right; exact_mod_cast Int.le_sub_one_of_lt h
    · left; exact_mod_cast h
  refine ⟨fun n n' hn ↦ ?_, fun n n' hn ↦ ?_, fun n n' ↦ ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases key (n' - n) (sub_ne_zero.mpr hn.symm) with h | h <;> push_cast at h <;> nlinarith
  · rw [Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases key (n' - n) (sub_ne_zero.mpr hn.symm) with h | h <;> push_cast at h <;> nlinarith
  · rw [Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases le_or_gt (n' - n) 0 with h | h
    · have h' : ((n' - n : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
      push_cast at h'
      nlinarith
    · have h' : (1 : ℝ) ≤ ((n' - n : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      nlinarith

/-- **The height near the slice** (`lem:det-phase`(e)): for `Z₀(γ₊) = |Z₀(γ₊)|e^{iA}`,
`½ Im(e^{−iθ}Z₀(γ₊)) = ½|Z₀(γ₊)| sin(A − θ)`.

v3: beyond (cf. prop:det-borel-b, l. 9097; lem:det-R, l. 8977) -/
theorem height_formula {Z : ℂ} {A : ℝ} (hZ : Z = ‖Z‖ * cexp (A * I)) (θ : ℝ) :
    (1 / 2 : ℝ) * (cexp (-(θ : ℂ) * I) * Z).im = 1 / 2 * ‖Z‖ * Real.sin (A - θ) := by
  conv_lhs => rw [hZ]
  rw [mul_left_comm, ← Complex.exp_add,
    show -(θ : ℂ) * I + (A : ℂ) * I = ((A - θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [mul_im, ofReal_re, ofReal_im, add_im, mul_re, I_re, I_im, add_re]
  ring

end PhaseGeometry

/-! ### `lem:det-phase`(c): the Liouville–Green asymptotics at every admissible phase -/

/-- **Theorem `thm:det-lg-b`(i), (ii) on the half-plane `|arg ħ − θ₀| < π/2` of the cover, as a
hypothesis**: `D(a, b; ħ) = 2e^{iπ/10}e^{Z₀/ħ}(1 + ϱ)` with `|ϱ| ≤ 2(e^{V|ħ|} − 1)`, and, for every
`N`, a logarithm `log D = Σ_{k<N} ħ^{2k−1}Z_{2k} + κ₀ + r` with `|r| ≤ C_N|ħ|^{2N−1}` for
`|ħ| < h_N`; `ħ = he^{iφ}`, `D` on the cover as in `Dcov`. At `θ₀ = 0` and `ħ = 1` the expansion
is the input `LGOffSlice` of `K3Atoms.DetOffSlice`.

v3: beyond (cf. thm:det-lg-b, l. 9033)

v3-note: the Liouville–Green asymptotics are a hypothesis. -/
structure LGCover (D : ℂ × ℂ → ℝ → ℂ) (p : ℂ × ℂ) (θ₀ : ℝ) (Z : ℕ → ℂ) where
  /-- The constant `V(a, b, θ₀)` of (i). -/
  V : ℝ
  lead : ∀ h : ℝ, 0 < h → ∀ φ : ℝ, |φ - θ₀| < π / 2 → ∃ ϱ : ℂ,
    Dcov D p h φ = 2 * cexp (π * I / 10) * cexp (Z 0 / hbar h φ) * (1 + ϱ) ∧
      ‖ϱ‖ ≤ 2 * (Real.exp (V * h) - 1)
  /-- The radii `h_N`. -/
  hN : ℕ → ℝ
  /-- The constants `C_N`. -/
  CN : ℕ → ℝ
  expansion : ∀ (N : ℕ) (h : ℝ), 0 < h → h < hN N → ∀ φ : ℝ, |φ - θ₀| < π / 2 →
    ∃ L r : ℂ, cexp L = Dcov D p h φ ∧
      L = ∑ k ∈ Finset.range N, hbar h φ ^ (2 * (k : ℤ) - 1) * Z k +
        K3Atoms.DetTSystem.kappa0 + r ∧
      ‖r‖ ≤ CN N * h ^ (2 * N - 1)

namespace LGCover

variable {D : ℂ × ℂ → ℝ → ℂ} {p : ℂ × ℂ}

/-- **`lem:det-phase`(c)**: Theorem `thm:det-lg-b`(i), (ii) at the phase `0` for
`(a′, b′) = 𝗋_{θ₀}(a, b)`, whose periods are `e^{iθ₀(2k−1)}Z_{2k}(θ₀)`, give them at the phase `θ₀`
for `(a, b)` and every `ħ` of the cover with `|arg ħ − θ₀| < π/2`, with the same constants.

v3: beyond (cf. thm:det-lg-b, l. 9033; prop:det-borel-b, l. 9097)

v3-note: Theorem `thm:det-lg-b` at the phase `0` (`LGCover`) is a hypothesis. -/
def ofRot {θ₀ : ℝ} {Z : ℕ → ℂ} (L : LGCover D (rot θ₀ p) 0 (rotZ θ₀ Z)) : LGCover D p θ₀ Z where
  V := L.V
  lead h hh φ hφ := by
    have hφ' : |φ - θ₀ - 0| < π / 2 := by rw [sub_zero]; exact hφ
    obtain ⟨ϱ, h1, h2⟩ := L.lead h hh (φ - θ₀) hφ'
    refine ⟨ϱ, ?_, h2⟩
    rw [← Dcov_rot D p h φ θ₀, h1, ← hbar_rot, rotZ_zero_apply,
      mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  hN := L.hN
  CN := L.CN
  expansion N h hh hhN φ hφ := by
    have hφ' : |φ - θ₀ - 0| < π / 2 := by rw [sub_zero]; exact hφ
    obtain ⟨Λ, r, h1, h2, h3⟩ := L.expansion N h hh hhN (φ - θ₀) hφ'
    refine ⟨Λ, r, by rw [h1, Dcov_rot], ?_, h3⟩
    rw [h2, ← hbar_rot, expansion_rot]

/-- `2(e^{V|ħ|} − 1) < 1` for `R > V/log(3/2)` and `|ħ| ≤ 1/R`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem two_mul_exp_sub_one_lt {V R h : ℝ} (hR : 0 < R) (hV : V / Real.log (3 / 2) < R)
    (hh : 0 ≤ h) (hhR : h ≤ 1 / R) : 2 * (Real.exp (V * h) - 1) < 1 := by
  have hl : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hVR : V < R * Real.log (3 / 2) := by rwa [div_lt_iff₀ hl] at hV
  have hVh : V * h < Real.log (3 / 2) := by
    rcases le_or_gt V 0 with hV0 | hV0
    · nlinarith
    · have : V * h ≤ V * (1 / R) := mul_le_mul_of_nonneg_left hhR hV0.le
      have h2 : V * (1 / R) < Real.log (3 / 2) := by
        rw [mul_one_div, div_lt_iff₀ hR]; linarith
      linarith
  have := Real.exp_lt_exp.mpr hVh
  rw [Real.exp_log (by norm_num)] at this
  linarith

/-- **`prop:det-borel-b`(iii), the type `R`**: for `R > V/log(3/2)`, `D(a, b; ħ) ≠ 0` for
`|arg ħ − θ₀| < π/2` and `0 < |ħ| ≤ 1/R`, since `|ϱ| < 1`.

v3: beyond (cf. prop:det-borel-b, l. 9097)

v3-note: Theorem `thm:det-lg-b`(i) (`LGCover`) is a hypothesis. -/
theorem ne_zero {θ₀ : ℝ} {Z : ℕ → ℂ} (L : LGCover D p θ₀ Z) {R : ℝ} (hR : 0 < R)
    (hV : L.V / Real.log (3 / 2) < R) {h φ : ℝ} (hh : 0 < h) (hhR : h ≤ 1 / R)
    (hφ : |φ - θ₀| < π / 2) : Dcov D p h φ ≠ 0 := by
  obtain ⟨ϱ, h1, h2⟩ := L.lead h hh φ hφ
  have hlt : ‖ϱ‖ < 1 := h2.trans_lt (two_mul_exp_sub_one_lt hR hV hh.le hhR)
  have h1ϱ : 1 + ϱ ≠ 0 := by
    intro h0
    have : ϱ = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at hlt
    exact lt_irrefl _ hlt
  rw [h1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
    (Complex.exp_ne_zero _)) h1ϱ

/-- Two half-planes `|arg ħ − θⱼ′| < π/2` with `θ₂′ − θ₁′ < π` cover
`θ₁′ − π/2 < arg ħ < θ₂′ + π/2`. -/
theorem halfplanes_cover {θ₁ θ₂ φ : ℝ} (hπ : θ₂ - θ₁ < π)
    (hφ : θ₁ - π / 2 < φ ∧ φ < θ₂ + π / 2) : |φ - θ₁| < π / 2 ∨ |φ - θ₂| < π / 2 := by
  rcases le_or_gt φ ((θ₁ + θ₂) / 2) with h | h
  · left; rw [abs_lt]; constructor <;> linarith
  · right; rw [abs_lt]; constructor <;> linarith

/-- **`prop:det-borel-b`(iii), the sector**: with Theorem `thm:det-lg-b`(i) at two phases
`θ₂′ − θ₁′ < π`, and `R > max(V(θ₁′), V(θ₂′))/log(3/2)`, `D(a, b; ħ) ≠ 0` for
`θ₁′ − π/2 < arg ħ < θ₂′ + π/2` and `0 < |ħ| ≤ 1/R`.

v3: beyond (cf. prop:det-borel-b, l. 9097)

v3-note: Theorem `thm:det-lg-b`(i) at the two phases (`LGCover`) is a hypothesis. -/
theorem ne_zero_sector {θ₁ θ₂ : ℝ} {Z₁ Z₂ : ℕ → ℂ} (L₁ : LGCover D p θ₁ Z₁)
    (L₂ : LGCover D p θ₂ Z₂) (hπ : θ₂ - θ₁ < π) {R : ℝ} (hR : 0 < R)
    (hV : max L₁.V L₂.V / Real.log (3 / 2) < R) {h φ : ℝ} (hh : 0 < h) (hhR : h ≤ 1 / R)
    (hφ : θ₁ - π / 2 < φ ∧ φ < θ₂ + π / 2) : Dcov D p h φ ≠ 0 := by
  have hl : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  rcases halfplanes_cover hπ hφ with h1 | h2
  · exact L₁.ne_zero hR (lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_left _ _) hl.le) hV)
      hh hhR h1
  · exact L₂.ne_zero hR (lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_right _ _) hl.le) hV)
      hh hhR h2

/-- **The type `R` on the strip of a direction**: for `ζ` in `rayLaplaceDomain R θ₀` (the strip
`|arg ħ − θ₀| < π/2`, `Re(e^{iθ₀}/ħ) > R` of `prop:det-borel-b`(ii), (iii)), `|ħ| < 1/R`, so
`D ≠ 0` there when `R > V/log(3/2)`.

v3: beyond (cf. prop:det-borel-b, l. 9097)

v3-note: Theorem `thm:det-lg-b`(i) (`LGCover`) is a hypothesis. -/
theorem Dlog_ne_zero {θ₀ : ℝ} {Z : ℕ → ℂ} (L : LGCover D p θ₀ Z) {R : ℝ} (hR : 0 < R)
    (hV : L.V / Real.log (3 / 2) < R) {ζ : ℂ} (hζ : ζ ∈ rayLaplaceDomain R θ₀) :
    Dlog D p ζ ≠ 0 := by
  rw [mem_rayLaplaceDomain] at hζ
  obtain ⟨h1, h2⟩ := hζ
  have hle : (cexp (ζ + θ₀ * I)).re ≤ Real.exp ζ.re := by
    refine (re_le_norm _).trans ?_
    rw [Complex.norm_exp]; simp
  have hlt : R < Real.exp ζ.re := by linarith
  have hh : Real.exp (-ζ.re) ≤ 1 / R := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hR hlt.le
  refine L.ne_zero hR hV (Real.exp_pos _) hh ?_
  rw [show -ζ.im - θ₀ = -(ζ.im + θ₀) by ring, abs_neg]
  exact h1

end LGCover

/-! ### `prop:det-borel-b`: reduction to the phase `0` -/

/-- **The sectorial input after rotation**: if `g′(ω) = g(ω − iθ₀)` has the sectorial expansion
with coefficients `e^{iθ₀(2k−1)}K_k` on `α₁ < Im ω < α₂`, then `g` has the expansion with
coefficients `K_k` on `α₁ − θ₀ < Im ω < α₂ − θ₀`.

v3: beyond (cf. prop:det-borel-b, l. 9097; thm:det-lg-b, l. 9033) -/
def SectorialExpansion.unrot {g g' : ℂ → ℂ} {K : ℕ → ℂ} {α₁ α₂ ρ θ₀ : ℝ}
    (hg : ∀ ζ, g ζ = g' (ζ + θ₀ * I)) (E : SectorialExpansion g' (rotZ θ₀ K) α₁ α₂ ρ) :
    SectorialExpansion g K (α₁ - θ₀) (α₂ - θ₀) ρ where
  hα := by linarith [E.hα]
  holo := by
    have hT : DifferentiableOn ℂ (fun ζ : ℂ ↦ ζ + θ₀ * I)
        {ω : ℂ | ρ < ω.re ∧ α₁ - θ₀ < ω.im ∧ ω.im < α₂ - θ₀} :=
      (differentiable_id.add_const _).differentiableOn
    have hmaps : MapsTo (fun ζ : ℂ ↦ ζ + θ₀ * I)
        {ω : ℂ | ρ < ω.re ∧ α₁ - θ₀ < ω.im ∧ ω.im < α₂ - θ₀}
        {ω : ℂ | ρ < ω.re ∧ α₁ < ω.im ∧ ω.im < α₂} := by
      intro ζ hζ
      obtain ⟨h1, h2, h3⟩ := hζ
      refine ⟨by rw [re_add_ofReal_mul_I]; exact h1, ?_, ?_⟩ <;>
        rw [im_add_ofReal_mul_I] <;> linarith
    refine (E.holo.comp hT hmaps).congr fun ζ _ ↦ ?_
    simp only [Function.comp_apply, hg]
  C := E.C
  ρN := E.ρN
  expansion N ζ h1 h2 h3 := by
    have := E.expansion N (ζ + θ₀ * I) (by rw [re_add_ofReal_mul_I]; exact h1)
      (by rw [im_add_ofReal_mul_I]; linarith) (by rw [im_add_ofReal_mul_I]; linarith)
    rw [re_add_ofReal_mul_I] at this
    have hs : ∀ k : ℕ, rotZ θ₀ K (k + 1) * cexp (-((2 * k + 1 : ℂ) * (ζ + θ₀ * I))) =
        K (k + 1) * cexp (-((2 * k + 1 : ℂ) * ζ)) := by
      intro k
      simp only [rotZ]
      rw [mul_comm (cexp _) (K (k + 1)), mul_assoc, ← Complex.exp_add]
      have e : (θ₀ : ℂ) * (2 * ((k + 1 : ℕ) : ℂ) - 1) * I + -((2 * k + 1 : ℂ) * (ζ + θ₀ * I)) =
          -((2 * k + 1 : ℂ) * ζ) := by push_cast; ring
      rw [e]
    rw [hg, ← Finset.sum_congr rfl fun k _ ↦ hs k]
    exact this

/-- **Borel sums of `(a, b)` from the phase `0` of `𝗋_{θ₀}(a, b)`** (proof of
`prop:det-borel-b`, reduction to `θ₀ = 0`): if the continued Borel transform `b′` of
`(a′, b′) = 𝗋_{θ₀}(a, b)` on the sector `(θ₁, θ₂)` sums `g′` in one direction, and `g′` is
holomorphic on the strips, then `B̂ = rotB θ₀ b′` sums `g(ζ) = g′(ζ + iθ₀)` in every direction
`θ + θ₀`, `θ ∈ (θ₁, θ₂)`, on its strip.

v3: beyond (cf. prop:det-borel-b, l. 9097; thm:det-stokes, l. 8056)

v3-note: the continued Borel transform (`BorelSector`) and the representation in one direction
(`BorelStrip`) at the rotated point are hypotheses. -/
theorem BorelStrip.eqOn_rot {g g' : ℂ → ℂ} {θ₁ θ₂ a σ : ℝ} {B : BorelSector θ₁ θ₂ a σ}
    (S : BorelStrip g' B) {U : Set ℂ} (hg' : DifferentiableOn ℂ g' U)
    (hU : ∀ θ ∈ Ioo θ₁ θ₂, rayLaplaceDomain σ θ ⊆ U) (θ₀ : ℝ)
    (hg : ∀ ζ, g ζ = g' (ζ + θ₀ * I)) {θ : ℝ} (hθ : θ ∈ Ioo θ₁ θ₂) :
    EqOn (rayLaplace (rotB θ₀ B.b) (θ + θ₀)) g (rayLaplaceDomain σ (θ + θ₀)) := by
  intro ζ hζ
  rw [rayLaplace_rotB, hg]
  exact S.eqOn hg' hU hθ ((mem_rayLaplaceDomain_rot σ θ₀ θ ζ).mp hζ)

/-- **Borel sums of `(a, b)` from the sectorial expansion at `𝗋_{θ₀}(a, b)`**: as
`BorelStrip.eqOn_rot`, with the domain of `g′` given by its sectorial expansion
(`BorelStrip.eqOn_of_sectorial`); `σ ≥ e^ρ` is the exponential type, e.g. `R` of
`prop:det-borel-b`(iii) (`LGCover.ne_zero_sector`).

v3: beyond (cf. prop:det-borel-b, l. 9097; thm:det-stokes, l. 8056)

v3-note: the continued Borel transform (`BorelSector`), the representation in one direction
(`BorelStrip`) and the sectorial expansion (`SectorialExpansion`) at the rotated point are
hypotheses. -/
theorem BorelStrip.eqOn_of_sectorial_rot {g g' : ℂ → ℂ} {K : ℕ → ℂ} {α₁ α₂ ρ θ₁ θ₂ a σ : ℝ}
    (E : SectorialExpansion g' K α₁ α₂ ρ) {B : BorelSector θ₁ θ₂ a σ} (S : BorelStrip g' B)
    (hσ : Real.exp ρ ≤ σ) (h₁ : π / 2 - α₂ ≤ θ₁) (h₂ : θ₂ ≤ -(π / 2) - α₁) (θ₀ : ℝ)
    (hg : ∀ ζ, g ζ = g' (ζ + θ₀ * I)) {θ : ℝ} (hθ : θ ∈ Ioo θ₁ θ₂) :
    EqOn (rayLaplace (rotB θ₀ B.b) (θ + θ₀)) g (rayLaplaceDomain σ (θ + θ₀)) :=
  BorelStrip.eqOn_rot S E.holo (fun φ hφ ↦ E.strip_subset hσ (by linarith [hφ.1]) (by linarith [hφ.2])) θ₀ hg hθ

/-! ### The gap `π < A − B < 2π` from connectedness, and the covering geometry (arXiv v4) -/

/-- **A continuous function avoiding `πℤ` on a connected set** with the value `3π/2` at one
point stays in `(π, 2π)` (proof of Lemma `lem:det-phase`(e): `A₊ − A₋ ∉ πℤ` on `𝓜`, as
`Z₀(γ₊)/Z₀(γ₋) ∉ ℝ`, and `A₊(0) − A₋(0) = 3π/2`).

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem gap_of_connected {X : Type*} [TopologicalSpace X] {M : Set X} (hM : IsPreconnected M)
    {g : X → ℝ} (hg : ContinuousOn g M) (hπ : ∀ x ∈ M, ∀ n : ℤ, g x ≠ n * π) {x₀ : X}
    (hx₀ : x₀ ∈ M) (h0 : g x₀ = 3 * π / 2) : ∀ x ∈ M, π < g x ∧ g x < 2 * π := by
  have hpre : IsPreconnected (g '' M) := hM.image g hg
  have hp := Real.pi_pos
  intro x hx
  constructor
  · by_contra hc
    push Not at hc
    obtain ⟨y, hy, hgy⟩ := hpre.Icc_subset ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩
      (⟨hc, by linarith⟩ : π ∈ Set.Icc (g x) (g x₀))
    exact hπ y hy 1 (by rw [hgy]; push_cast; ring)
  · by_contra hc
    push Not at hc
    obtain ⟨y, hy, hgy⟩ := hpre.Icc_subset ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩
      (⟨by linarith, hc⟩ : 2 * π ∈ Set.Icc (g x₀) (g x))
    exact hπ y hy 2 (by rw [hgy]; push_cast; ring)

/-- **The `gap` field of `RegionChart` from connectedness**: if `A₊ − A₋` is continuous on a
connected set `𝓜 ∋ 0, ς`, avoids `πℤ` there, and `A₊(0) = 3π/4`, `A₋(0) = −3π/4`, then
`π < A − B < 2π` for `A = 5α/4 + A₊(ς)`, `B = 5α/4 + A₋(ς)` (Lemma `lem:det-phase`(e) derives
this from the connectedness of `𝓜`).

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem RegionChart.gap_of_connected (α : ℝ) (Ap Am : ℂ → ℝ) {M : Set ℂ} (hM : IsPreconnected M)
    (hc : ContinuousOn (fun ς ↦ Ap ς - Am ς) M) (hπ : ∀ ς ∈ M, ∀ n : ℤ, Ap ς - Am ς ≠ n * π)
    (h0 : (0 : ℂ) ∈ M) (hAp : Ap 0 = 3 * π / 4) (hAm : Am 0 = -(3 * π / 4)) {ς : ℂ} (hς : ς ∈ M) :
    π < (5 / 4 * α + Ap ς) - (5 / 4 * α + Am ς) ∧
      (5 / 4 * α + Ap ς) - (5 / 4 * α + Am ς) < 2 * π := by
  have := DetPhase.gap_of_connected hM hc hπ h0 (by simp only [hAp, hAm]; ring) ς hς
  constructor <;> linarith [this.1, this.2]

/-- **The covering geometry of Proposition `prop:det-borel-b`(iv)**: if `s` is within `w` of a
point of the ray `e^{iθ}[0, ∞)` and `|s| ≥ w(1 + 1/sin δ)` with `0 < δ ≤ π/2`, then
`|arg(s e^{−iθ})| < δ`, i.e. `arg s` is within `δ` of `θ`.

v3: beyond (cf. prop:det-borel-b, l. 9097) -/
theorem arg_lt_of_near_ray {s : ℂ} {θ w δ : ℝ} (hw : 0 < w) (hδ0 : 0 < δ) (hδ : δ ≤ π / 2)
    (hnear : ∃ r : ℝ, 0 ≤ r ∧ ‖s - r * exp (θ * I)‖ < w)
    (hfar : w * (1 + 1 / Real.sin δ) ≤ ‖s‖) :
    |arg (s * exp (-(θ * I)))| < δ := by
  obtain ⟨r, hr, hd⟩ := hnear
  have hp := Real.pi_pos
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  set t := s * exp (-(θ * I)) with ht
  have hu : ‖exp (-(θ * I))‖ = 1 := by
    rw [show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hnt : ‖t‖ = ‖s‖ := by rw [ht, norm_mul, hu, mul_one]
  have hdt : ‖t - r‖ < w := by
    have e : t - r = (s - r * exp (θ * I)) * exp (-(θ * I)) := by
      rw [ht, sub_mul, mul_assoc, ← Complex.exp_add]; simp
    rw [e, norm_mul, hu, mul_one]; exact hd
  have hw1 : w < ‖t‖ := by
    rw [hnt]
    have : w < w * (1 + 1 / Real.sin δ) := by
      have : 0 < 1 / Real.sin δ := by positivity
      nlinarith
    linarith
  -- `Re t ≥ 0`: otherwise `|t| ≤ |t − r| < w`
  have hre : 0 ≤ t.re := by
    by_contra hneg
    push Not at hneg
    have h1 : ‖t‖ ≤ ‖t - r‖ := by
      rw [← Real.sqrt_sq (norm_nonneg t), ← Real.sqrt_sq (norm_nonneg (t - r))]
      apply Real.sqrt_le_sqrt
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
      nlinarith
    linarith
  have htpos : 0 < ‖t‖ := by linarith
  have him : |t.im| < w := by
    have := Complex.abs_im_le_norm (t - r)
    simp only [sub_im, ofReal_im, sub_zero] at this
    linarith
  -- `|Im t|/|t| < sin δ`
  have hq : |t.im / ‖t‖| < Real.sin δ := by
    rw [abs_div, abs_of_pos htpos, div_lt_iff₀ htpos]
    have h2 : w * (1 + 1 / Real.sin δ) * Real.sin δ = w * Real.sin δ + w := by
      field_simp
    have h3 : Real.sin δ * (w * (1 + 1 / Real.sin δ)) ≤ Real.sin δ * ‖t‖ :=
      mul_le_mul_of_nonneg_left (hnt ▸ hfar) hsin.le
    nlinarith
  rw [Complex.arg_of_re_nonneg hre]
  have hq' := abs_lt.mp hq
  have hs1 : Real.sin δ ≤ 1 := Real.sin_le_one δ
  rw [abs_lt]
  constructor
  · have := Real.arcsin_lt_arcsin (x := -Real.sin δ) (y := t.im / ‖t‖) (by linarith) hq'.1
      (by linarith)
    rw [Real.arcsin_neg, Real.arcsin_sin (by linarith) hδ] at this
    exact this
  · have := Real.arcsin_lt_arcsin (x := t.im / ‖t‖) (y := Real.sin δ) (by linarith) hq'.2 hs1
    rw [Real.arcsin_sin (by linarith) hδ] at this
    exact this

end K3Atoms.DetPhase
