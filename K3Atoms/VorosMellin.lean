module

public import Mathlib
public import K3Atoms.HWKB

/-!
# The canonical Mellin continuation through a large-`a` expansion, and its Abelian limits

The third step of the Mellin-transform dictionary between the large-`a` expansion of the
zeta-normalised determinant and the zeta function of its zeros (arXiv:2608.12191 (v3), the
sentence before eq. `eq:det-zeta0` and the proof of Prop. `prop:det-log2`, step (iii)). For a
function `f` on `(0, ∞)` with `f(a) = O(a²)` at `0⁺` and a canonical expansion
`f(a) = b a^{5/4} + d a log a + c₁ a + c_log log a + c₀ + o(1)` as `a → +∞`, the Mellin transform
`∫₀^∞ f(a) a^{−s−1} da` (convergent for `5/4 < s < 2`) continues holomorphically to the strip
`0 < Re s < 2` minus `{1, 5/4}`, with principal parts read off from the expansion, and the
coefficients are recovered by Abelian limits along the real axis. Only the direction used in the
paper (expansion ⇒ singularities) is formalized; it needs no growth bound and no sector.

## Main definitions

* `canonPoles b d c₁ cl c₀ s = b/(s − 5/4) + d/(s − 1)² + c₁/(s − 1) + cl/s² + c₀/s`, the Mellin
  transform `∫₁^∞ (canonical terms) a^{−s−1} da`.
* `canonCont f b d c₁ cl c₀ s`: the canonical continuation, the Mellin transform of `f` on `(0, 1]`
  plus that of the remainder `f − canonTerms` on `(1, ∞)` plus `canonPoles`.
* `voroStrip = {0 < Re s < 2} \ {1, 5/4}`, its domain of holomorphy.
* `CanonExpansion f b d c₁ cl c₀`: the hypotheses on `f` (continuity on `(0, ∞)`, `O(a²)` at `0⁺`,
  the canonical expansion with `o(1)` remainder).

## Main results

* `integral_Ioi_one_rpow_mul_log`: `∫₁^∞ t^p log t dt = 1/(p + 1)²` for `p < −1`;
  `integral_canonTerms_mul_cpow`: `∫₁^∞ canonTerms(a) a^{−s−1} da = canonPoles(s)` for `s > 5/4`.
* `canonCont_eq_integral`: for real `5/4 < s < 2` the integral `∫₀^∞ f(a) a^{−s−1} da` converges
  and equals `canonCont f … s`.
* `differentiableOn_canonCont`: `canonCont f …` is holomorphic on `voroStrip`;
  `isOpen_voroStrip`, `isPreconnected_voroStrip`.
* `tendsto_mul_mellin_indicator_Ioi_one`: the Abelian lemma, `s ∫₁^∞ r(a) a^{−s−1} da → 0` as
  real `s → 0⁺` when `r → 0` at `+∞`.
* `tendsto_mul_canonCont_sub_zero`, `tendsto_sq_mul_canonCont_zero`: along real `s → 0⁺`,
  `s (F̃(s) − cl/s²) → c₀` and `s² F̃(s) → cl`;
  `tendsto_mul_canonCont_sub_one`, `tendsto_sq_mul_canonCont_one`: along real `s → 1`, `s ≠ 1`,
  `(s − 1)(F̃(s) − d/(s − 1)²) → c₁` and `(s − 1)² F̃(s) → d`.

## What is assumed

Nothing beyond the hypotheses `CanonExpansion` (and `5/4 < s < 2` where stated). The remainder is
only `o(1)`: no rate is needed for the continuation to `Re s > 0` and the limits at `0` and `1`.
The identification of `canonCont` with `ζ(s) π / (s sin πs)` is in `K3Atoms.VorosDictionary`.
The power-logarithm integrals are proved here from Mathlib (fundamental theorem of calculus on
`(1, ∞)`), not taken from Tau Ceti. A Tau Ceti module (an extension of the pure-power
continuation at `+∞` to logarithmic terms).

## References

* arXiv:2608.12191 (v3), the Mellin dictionary before eq. `eq:det-zeta0`, Prop. `prop:det-log2`
* P. Flajolet, X. Gourdon, P. Dumas, *Mellin transforms and asymptotics: harmonic sums*,
  Theoret. Comput. Sci. **144** (1995), §2
* A. Voros, *Spectral functions, special functions and the Selberg zeta function*,
  Comm. Math. Phys. **110** (1987)
-/

@[expose] public section

namespace K3Atoms.VorosMellin

open Real Set MeasureTheory Filter Topology Asymptotics
open K3Atoms.HWKB

/-! ### Power-logarithm integrals on `(1, ∞)` -/

/-- An antiderivative of `t^p log t` on `(0, ∞)` (`p ≠ −1`). -/
theorem hasDerivAt_rpow_mul_log_antideriv {p x : ℝ} (hp : p + 1 ≠ 0) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ (p + 1) * Real.log t / (p + 1) - t ^ (p + 1) / (p + 1) ^ 2)
      (x ^ p * Real.log x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (p + 1)) ((p + 1) * x ^ p) x := by
    simpa using Real.hasDerivAt_rpow_const (x := x) (p := p + 1) (Or.inl hx.ne')
  have h3 := ((h1.mul (Real.hasDerivAt_log hx.ne')).div_const (p + 1)).sub
    (h1.div_const ((p + 1) ^ 2))
  convert h3 using 1
  rw [Real.rpow_add hx, Real.rpow_one]
  field_simp
  ring

/-- `t^q log t → 0` as `t → +∞`, for `q < 0`. -/
theorem tendsto_rpow_mul_log_atTop {q : ℝ} (hq : q < 0) :
    Tendsto (fun t : ℝ ↦ t ^ q * Real.log t) atTop (𝓝 0) := by
  refine (isLittleO_log_rpow_atTop (r := -q) (by linarith)).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.rpow_neg ht.le, div_inv_eq_mul, mul_comm]

/-- **The power-logarithm integral**: for `p < −1`, `t ↦ t^p log t` is integrable on `(1, ∞)` and
`∫₁^∞ t^p log t dt = 1/(p + 1)²`. -/
theorem integral_Ioi_one_rpow_mul_log {p : ℝ} (hp : p < -1) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.log t) (Ioi 1) ∧
      ∫ t in Ioi (1 : ℝ), t ^ p * Real.log t = 1 / (p + 1) ^ 2 := by
  have hp1 : p + 1 ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt
      (fun t : ℝ ↦ t ^ (p + 1) * Real.log t / (p + 1) - t ^ (p + 1) / (p + 1) ^ 2)
      (x ^ p * Real.log x) x := fun x hx ↦
    hasDerivAt_rpow_mul_log_antideriv hp1 (lt_of_lt_of_le one_pos hx)
  have hpos : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ x ^ p * Real.log x := fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (by linarith [hx.out]) _) (Real.log_nonneg hx.out.le)
  have hlim : Tendsto
      (fun t : ℝ ↦ t ^ (p + 1) * Real.log t / (p + 1) - t ^ (p + 1) / (p + 1) ^ 2)
      atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_log_atTop (q := p + 1) (by linarith)).div_const (p + 1)
    have h2 := (tendsto_rpow_neg_atTop (y := -(p + 1)) (by linarith)).div_const ((p + 1) ^ 2)
    simp only [neg_neg] at h2
    simpa using h1.sub h2
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  simp

/-! ### The canonical terms and their Mellin transform on `(1, ∞)` -/

/-- **The principal parts** of the canonical continuation:
`b/(s − 5/4) + d/(s − 1)² + c₁/(s − 1) + cl/s² + c₀/s`, the Mellin transform
`∫₁^∞ canonTerms b d c₁ cl c₀ a · a^{−s−1} da` (`integral_canonTerms_mul_cpow`).

v3: beyond (cf. l. 4988–4999) -/
noncomputable def canonPoles (b d c₁ cl c₀ : ℂ) (s : ℂ) : ℂ :=
  b / (s - 5 / 4) + d / (s - 1) ^ 2 + c₁ / (s - 1) + cl / s ^ 2 + c₀ / s

/-- For `a > 0`, `canonTerms b d c₁ cl c₀ a · a^{−s−1}` (real `s`) as a combination of real
powers and power-logarithms. -/
theorem canonTerms_mul_cpow {b d c₁ cl c₀ : ℂ} {s a : ℝ} (ha : 0 < a) :
    canonTerms b d c₁ cl c₀ a * (a : ℂ) ^ (-(s : ℂ) - 1) =
      b * ((a ^ (1 / 4 - s) : ℝ) : ℂ) + d * ((a ^ (-s) * Real.log a : ℝ) : ℂ) +
        c₁ * ((a ^ (-s) : ℝ) : ℂ) + cl * ((a ^ (-s - 1) * Real.log a : ℝ) : ℂ) +
        c₀ * ((a ^ (-s - 1) : ℝ) : ℂ) := by
  have hc : (a : ℂ) ^ (-(s : ℂ) - 1) = ((a ^ (-s - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow ha.le]; push_cast; ring_nf
  have e1 : a ^ (5 / 4 : ℝ) * a ^ (-s - 1) = a ^ (1 / 4 - s) := by
    rw [← Real.rpow_add ha]; ring_nf
  have e2 : a * a ^ (-s - 1) = a ^ (-s) := by
    have h : a ^ (1 + (-s - 1)) = a * a ^ (-s - 1) := by rw [Real.rpow_add ha, Real.rpow_one]
    rw [← h]; ring_nf
  rw [hc, canonTerms]
  simp only [← e1, ← e2]
  push_cast
  ring

/-- **The Mellin transform of the canonical terms on `(1, ∞)`**: for real `s > 5/4` the integrand
is integrable on `(1, ∞)` and `∫₁^∞ canonTerms b d c₁ cl c₀ a · a^{−s−1} da = canonPoles b d c₁ cl
c₀ s`.

v3: beyond (cf. l. 4988–4999) -/
theorem integral_canonTerms_mul_cpow (b d c₁ cl c₀ : ℂ) {s : ℝ} (hs : 5 / 4 < s) :
    IntegrableOn (fun a : ℝ ↦ canonTerms b d c₁ cl c₀ a * (a : ℂ) ^ (-(s : ℂ) - 1)) (Ioi 1) ∧
      ∫ a in Ioi (1 : ℝ), canonTerms b d c₁ cl c₀ a * (a : ℂ) ^ (-(s : ℂ) - 1) =
        canonPoles b d c₁ cl c₀ s := by
  have i1 := integrableOn_Ioi_rpow_of_lt (a := 1 / 4 - s) (by linarith) one_pos
  have i3 := integrableOn_Ioi_rpow_of_lt (a := -s) (by linarith) one_pos
  have i5 := integrableOn_Ioi_rpow_of_lt (a := -s - 1) (by linarith) one_pos
  obtain ⟨i2, v2⟩ := integral_Ioi_one_rpow_mul_log (p := -s) (by linarith)
  obtain ⟨i4, v4⟩ := integral_Ioi_one_rpow_mul_log (p := -s - 1) (by linarith)
  have v1 := integral_Ioi_rpow_of_lt (a := 1 / 4 - s) (by linarith) one_pos
  have v3 := integral_Ioi_rpow_of_lt (a := -s) (by linarith) one_pos
  have v5 := integral_Ioi_rpow_of_lt (a := -s - 1) (by linarith) one_pos
  simp only [Real.one_rpow] at v1 v3 v5
  have hcongr : EqOn (fun a : ℝ ↦ canonTerms b d c₁ cl c₀ a * (a : ℂ) ^ (-(s : ℂ) - 1))
      (fun a : ℝ ↦ b * ((a ^ (1 / 4 - s) : ℝ) : ℂ) + d * ((a ^ (-s) * Real.log a : ℝ) : ℂ) +
        c₁ * ((a ^ (-s) : ℝ) : ℂ) + cl * ((a ^ (-s - 1) * Real.log a : ℝ) : ℂ) +
        c₀ * ((a ^ (-s - 1) : ℝ) : ℂ)) (Ioi 1) := fun a ha ↦
    canonTerms_mul_cpow (lt_trans one_pos ha)
  have j1 : Integrable (fun a : ℝ ↦ b * ((a ^ (1 / 4 - s) : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
    i1.ofReal.const_mul b
  have j2 : Integrable (fun a : ℝ ↦ d * ((a ^ (-s) * Real.log a : ℝ) : ℂ))
      (volume.restrict (Ioi 1)) := i2.ofReal.const_mul d
  have j3 : Integrable (fun a : ℝ ↦ c₁ * ((a ^ (-s) : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
    i3.ofReal.const_mul c₁
  have j4 : Integrable (fun a : ℝ ↦ cl * ((a ^ (-s - 1) * Real.log a : ℝ) : ℂ))
      (volume.restrict (Ioi 1)) := i4.ofReal.const_mul cl
  have j5 : Integrable (fun a : ℝ ↦ c₀ * ((a ^ (-s - 1) : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
    i5.ofReal.const_mul c₀
  have hall : IntegrableOn (fun a : ℝ ↦ b * ((a ^ (1 / 4 - s) : ℝ) : ℂ) +
      d * ((a ^ (-s) * Real.log a : ℝ) : ℂ) + c₁ * ((a ^ (-s) : ℝ) : ℂ) +
      cl * ((a ^ (-s - 1) * Real.log a : ℝ) : ℂ) + c₀ * ((a ^ (-s - 1) : ℝ) : ℂ)) (Ioi 1) :=
    (((j1.add j2).add j3).add j4).add j5
  refine ⟨hall.congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
  have k2 : Integrable (fun a : ℝ ↦ b * ((a ^ (1 / 4 - s) : ℝ) : ℂ) +
      d * ((a ^ (-s) * Real.log a : ℝ) : ℂ)) (volume.restrict (Ioi 1)) := j1.add j2
  have k3 : Integrable (fun a : ℝ ↦ b * ((a ^ (1 / 4 - s) : ℝ) : ℂ) +
      d * ((a ^ (-s) * Real.log a : ℝ) : ℂ) + c₁ * ((a ^ (-s) : ℝ) : ℂ))
      (volume.restrict (Ioi 1)) := k2.add j3
  have k4 : Integrable (fun a : ℝ ↦ b * ((a ^ (1 / 4 - s) : ℝ) : ℂ) +
      d * ((a ^ (-s) * Real.log a : ℝ) : ℂ) + c₁ * ((a ^ (-s) : ℝ) : ℂ) +
      cl * ((a ^ (-s - 1) * Real.log a : ℝ) : ℂ)) (volume.restrict (Ioi 1)) := k3.add j4
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have e := integral_add k4 j5
  rw [integral_add k3 j4, integral_add k2 j3, integral_add j1 j2] at e
  simp only [integral_const_mul, integral_complex_ofReal, v1, v2, v3, v4, v5] at e
  have hs1 : s - 1 ≠ 0 := by intro h; linarith
  have hs0 : s ≠ 0 := by intro h; linarith
  have hs54 : s - 5 / 4 ≠ 0 := by intro h; linarith
  have r1 : -1 / (1 / 4 - s + 1) = 1 / (s - 5 / 4) := by
    rw [show 1 / 4 - s + 1 = -(s - 5 / 4) by ring, div_neg, neg_div, neg_neg]
  have r2 : 1 / (-s + 1) ^ 2 = 1 / (s - 1) ^ 2 := by rw [show (-s + 1) ^ 2 = (s - 1) ^ 2 by ring]
  have r3 : -1 / (-s + 1) = 1 / (s - 1) := by
    rw [show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg]
  have r4 : 1 / (-s - 1 + 1) ^ 2 = 1 / s ^ 2 := by rw [show (-s - 1 + 1) ^ 2 = s ^ 2 by ring]
  have r5 : -1 / (-s - 1 + 1) = 1 / s := by
    rw [show -s - 1 + 1 = -s by ring, div_neg, neg_div, neg_neg]
  rw [r1, r2, r3, r4, r5] at e
  refine e.trans ?_
  simp only [canonPoles]
  push_cast
  ring

/-! ### Mellin transforms of restrictions -/

/-- The Mellin transform of `S.indicator f` for `S ⊆ (0, ∞)` is the integral over `S`. -/
theorem mellin_indicator {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) (f : ℝ → ℂ)
    (z : ℂ) : mellin (S.indicator f) z = ∫ t in S, (t : ℂ) ^ (z - 1) * f t := by
  have h : (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • S.indicator f t) =
      S.indicator (fun t ↦ (t : ℂ) ^ (z - 1) * f t) := by
    ext t; by_cases ht : t ∈ S <;> simp [ht]
  rw [mellin, h, setIntegral_indicator hS, inter_eq_right.2 hS0]

/-- The restriction to a measurable set of a function continuous on `(0, ∞)` is locally
integrable on `(0, ∞)`. -/
theorem locallyIntegrableOn_indicator {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0)) : LocallyIntegrableOn (S.indicator f) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k hk hkc
  exact ((hf.mono hk).integrableOn_compact hkc).indicator hS

/-- **The hypotheses of the canonical continuation**: `f` is continuous on `(0, ∞)`,
`f(a) = O(a²)` as `a → 0⁺`, and `f(a) − canonTerms b d c₁ cl c₀ a → 0` as `a → +∞`, i.e.
`f(a) = b a^{5/4} + d a log a + c₁ a + cl log a + c₀ + o(1)`.

v3: beyond (cf. l. 4988–4999) -/
structure CanonExpansion (f : ℝ → ℂ) (b d c₁ cl c₀ : ℂ) : Prop where
  continuousOn : ContinuousOn f (Ioi 0)
  isBigO_zero : f =O[𝓝[>] 0] (fun a ↦ a ^ (2 : ℝ))
  tendsto_sub : Tendsto (fun a ↦ f a - canonTerms b d c₁ cl c₀ a) atTop (𝓝 0)

/-- **The canonical Mellin continuation** of `∫₀^∞ f(a) a^{−s−1} da` through the expansion
`f = canonTerms b d c₁ cl c₀ + o(1)`: the Mellin transform of `f` on `(0, 1]` and of the remainder
on `(1, ∞)`, both at `−s`, plus the principal parts `canonPoles` (the transform of the canonical
terms on `(1, ∞)`).

v3: beyond (cf. l. 4988–4999) -/
noncomputable def canonCont (f : ℝ → ℂ) (b d c₁ cl c₀ : ℂ) (s : ℂ) : ℂ :=
  mellin ((Ioc 0 1).indicator f) (-s) +
    mellin ((Ioi 1).indicator fun a ↦ f a - canonTerms b d c₁ cl c₀ a) (-s) +
    canonPoles b d c₁ cl c₀ s

/-- **The domain of holomorphy** `{0 < Re s < 2} \ {1, 5/4}` of the canonical continuation. -/
noncomputable def voroStrip : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 2} \ {1, 5 / 4}

/-! ### The domain `voroStrip` -/

/-- `voroStrip` is open. -/
theorem isOpen_voroStrip : IsOpen voroStrip := by
  refine IsOpen.sdiff ?_ (Set.Finite.isClosed (by simp))
  rw [ofPred_and]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

/-- **`voroStrip` is preconnected**: it is the union of its parts above and below the real axis
and of the three vertical strips `0 < Re s < 1`, `1 < Re s < 5/4`, `5/4 < Re s < 2`, all convex,
chained through common points. -/
theorem isPreconnected_voroStrip : IsPreconnected voroStrip := by
  set Up : Set ℂ := {s | 0 < s.re} ∩ {s | s.re < 2} ∩ {s | 0 < s.im}
  set Lo : Set ℂ := {s | 0 < s.re} ∩ {s | s.re < 2} ∩ {s | s.im < 0}
  set S1 : Set ℂ := {s | 0 < s.re} ∩ {s | s.re < 1}
  set S2 : Set ℂ := {s | 1 < s.re} ∩ {s | s.re < 5 / 4}
  set S3 : Set ℂ := {s | 5 / 4 < s.re} ∩ {s | s.re < 2}
  have cUp : IsPreconnected Up := ((convex_halfSpace_re_gt 0).inter
    (convex_halfSpace_re_lt 2) |>.inter (convex_halfSpace_im_gt 0)).isPreconnected
  have cLo : IsPreconnected Lo := ((convex_halfSpace_re_gt 0).inter
    (convex_halfSpace_re_lt 2) |>.inter (convex_halfSpace_im_lt 0)).isPreconnected
  have c1 : IsPreconnected S1 :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have c2 : IsPreconnected S2 :=
    ((convex_halfSpace_re_gt 1).inter (convex_halfSpace_re_lt (5 / 4))).isPreconnected
  have c3 : IsPreconnected S3 :=
    ((convex_halfSpace_re_gt (5 / 4)).inter (convex_halfSpace_re_lt 2)).isPreconnected
  have h1 := IsPreconnected.union (⟨1 / 2, 1⟩ : ℂ) (by simp [Up]; norm_num)
    (by simp [S1]; norm_num) cUp c1
  have h2 := IsPreconnected.union (⟨9 / 8, 1⟩ : ℂ) (Or.inl (by simp [Up]; norm_num))
    (by simp [S2]; norm_num) h1 c2
  have h3 := IsPreconnected.union (⟨3 / 2, 1⟩ : ℂ) (Or.inl (Or.inl (by simp [Up]; norm_num)))
    (by simp [S3]; norm_num) h2 c3
  have h4 := IsPreconnected.union (⟨1 / 2, -1⟩ : ℂ) (Or.inl (Or.inl (Or.inr (by
    simp [S1]; norm_num)))) (by simp [Lo]; norm_num) h3 cLo
  convert h4 using 1
  ext s
  simp only [voroStrip, Set.mem_sdiff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, not_or,
    mem_union, mem_inter_iff, Up, Lo, S1, S2, S3]
  constructor
  · rintro ⟨⟨h0, h2⟩, hs1, hs54⟩
    rcases lt_trichotomy s.im 0 with him | him | him
    · exact Or.inr ⟨⟨h0, h2⟩, him⟩
    · have hs : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [him])
      have hr1 : s.re ≠ 1 := fun h ↦ hs1 (by rw [hs, h]; simp)
      have hr54 : s.re ≠ 5 / 4 := fun h ↦ hs54 (by rw [hs, h]; push_cast; ring)
      rcases lt_or_gt_of_ne hr1 with h1 | h1
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h0, h1⟩)))
      rcases lt_or_gt_of_ne hr54 with h54 | h54
      · exact Or.inl (Or.inl (Or.inr ⟨h1, h54⟩))
      · exact Or.inl (Or.inr ⟨h54, h2⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨h0, h2⟩, him⟩)))
  · have h1im : (1 : ℂ).im = 0 := by simp
    have h54im : (5 / 4 : ℂ).im = 0 := by norm_num
    have h54re : (5 / 4 : ℂ).re = 5 / 4 := by norm_num
    rintro ((((⟨⟨h0, h2⟩, him⟩ | ⟨h0, h1⟩) | ⟨h1, h54⟩) | ⟨h54, h2⟩) | ⟨⟨h0, h2⟩, him⟩)
    · refine ⟨⟨h0, h2⟩, ?_, ?_⟩ <;> rintro rfl <;> simp_all
    · refine ⟨⟨h0, by linarith⟩, ?_, ?_⟩ <;> rintro rfl <;> norm_num at h1
    · refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> rintro rfl <;> simp_all
    · refine ⟨⟨by linarith, h2⟩, ?_, ?_⟩ <;> rintro rfl <;> norm_num at h54
    · refine ⟨⟨h0, h2⟩, ?_, ?_⟩ <;> rintro rfl <;> simp_all

/-- Real points of `(0, 2) \ {1, 5/4}` lie in `voroStrip`. -/
theorem ofReal_mem_voroStrip {s : ℝ} (h0 : 0 < s) (h2 : s < 2) (h1 : s ≠ 1) (h54 : s ≠ 5 / 4) :
    (s : ℂ) ∈ voroStrip := by
  refine ⟨⟨by simpa using h0, by simpa using h2⟩, ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨by exact_mod_cast h1, fun h ↦ h54 (by
    have := congrArg Complex.re h; norm_num at this; exact this)⟩

/-! ### The Abelian lemma -/

/-- **The Abelian lemma**: if `r` is continuous on `[1, ∞)` and `r(a) → 0` as `a → +∞`, then
`s ∫₁^∞ r(a) a^{−s−1} da → 0` as real `s → 0⁺`.

v3: beyond (cf. l. 4997–4999) -/
theorem tendsto_mul_mellin_indicator_Ioi_one {r : ℝ → ℂ} (hc : ContinuousOn r (Ici 1))
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun s : ℝ ↦ (s : ℂ) * mellin ((Ioi 1).indicator r) (-s)) (𝓝[>] 0) (𝓝 0) := by
  -- a uniform bound on `[1, ∞)`
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ t, 1 ≤ t → ‖r t‖ ≤ B := by
    obtain ⟨A₀, hA₀⟩ := eventually_atTop.1 (hr.norm.eventually (ge_mem_nhds (by
      simp : ‖(0 : ℂ)‖ < 1)))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := max A₀ 1)).exists_bound_of_continuousOn
      (hc.mono Icc_subset_Ici_self)
    refine ⟨max C 1, fun t ht ↦ ?_⟩
    rcases le_or_gt t (max A₀ 1) with h | h
    · exact (hC t ⟨ht, h⟩).trans (le_max_left _ _)
    · exact (hA₀ t (le_of_lt (lt_of_le_of_lt (le_max_left _ _) h))).trans (le_max_right _ _)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 le_rfl)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hr.norm.eventually (ge_mem_nhds (by
    simpa using half_pos hε : ‖(0 : ℂ)‖ < ε / 2)))
  set A' := max A 1
  have hA'1 : 1 ≤ A' := le_max_right _ _
  set K := B * A' ^ 2
  have hK : 0 ≤ K := by positivity
  refine ⟨min 1 (ε / (2 * (K + 1))), by positivity, fun {s} hs hsd ↦ ?_⟩
  have hs0 : 0 < s := hs
  have hsd' : s < ε / (2 * (K + 1)) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hsd; exact lt_of_lt_of_le hsd (min_le_right _ _)
  -- the bound on the Mellin transform
  have hbound : ‖mellin ((Ioi 1).indicator r) (-s)‖ ≤ K + ε / 2 * (1 / s) := by
    rw [mellin_indicator measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hg1 := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos
    have hg2 := integrableOn_Ioi_rpow_of_lt (a := -s - 1) (by linarith) one_pos
    have hint : IntegrableOn (fun t : ℝ ↦ K * t ^ (-2 : ℝ) + ε / 2 * t ^ (-s - 1)) (Ioi 1) :=
      (hg1.const_mul K).add (hg2.const_mul (ε / 2))
    have hv1 := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos
    have hv2 := integral_Ioi_rpow_of_lt (a := -s - 1) (by linarith) one_pos
    have hval : ∫ t in Ioi (1 : ℝ), (K * t ^ (-2 : ℝ) + ε / 2 * t ^ (-s - 1)) =
        K + ε / 2 * (1 / s) := by
      rw [integral_add (hg1.const_mul K) (hg2.const_mul (ε / 2)), integral_const_mul,
        integral_const_mul, hv1, hv2]
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, show -s - 1 + 1 = -s by ring]
      simp only [Real.one_rpow, neg_div_neg_eq, div_one, mul_one]
    rw [← hval]
    refine integral_mono_of_nonneg (Eventually.of_forall fun t ↦ norm_nonneg _) hint ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    have ht1 : (1 : ℝ) ≤ t := ht.out.le
    show ‖(t : ℂ) ^ (-(s : ℂ) - 1) * r t‖ ≤ K * t ^ (-2 : ℝ) + ε / 2 * t ^ (-s - 1)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-(s : ℂ) - 1).re = -s - 1 := by simp
    rw [hre]
    have hpow : 0 ≤ t ^ (-s - 1) := Real.rpow_nonneg ht0.le _
    have hpow1 : t ^ (-s - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
    have hK2 : 0 ≤ K * t ^ (-2 : ℝ) := mul_nonneg hK (Real.rpow_nonneg ht0.le _)
    have hε2 : 0 ≤ ε / 2 * t ^ (-s - 1) := mul_nonneg (by positivity) hpow
    rcases le_or_gt t A' with htA | htA
    · -- `t ≤ A'`: bounded by `B ≤ B A'² t^{−2}`
      have h2 : 1 ≤ A' ^ 2 * t ^ (-2 : ℝ) := by
        rw [Real.rpow_neg ht0.le, Real.rpow_two, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_left₀ ht0.le htA 2
      calc t ^ (-s - 1) * ‖r t‖ ≤ 1 * B := mul_le_mul hpow1 (hB t ht1) (norm_nonneg _) zero_le_one
        _ ≤ K * t ^ (-2 : ℝ) := by
          rw [one_mul]; calc B = B * 1 := (mul_one B).symm
            _ ≤ B * (A' ^ 2 * t ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left h2 hB0
            _ = K * t ^ (-2 : ℝ) := by ring
        _ ≤ _ := le_add_of_nonneg_right hε2
    · -- `t > A'`: `‖r t‖ ≤ ε/2`
      have hrt : ‖r t‖ ≤ ε / 2 := hA t (le_of_lt (lt_of_le_of_lt (le_max_left _ _) htA))
      calc t ^ (-s - 1) * ‖r t‖ ≤ t ^ (-s - 1) * (ε / 2) := mul_le_mul_of_nonneg_left hrt hpow
        _ = ε / 2 * t ^ (-s - 1) := mul_comm _ _
        _ ≤ _ := le_add_of_nonneg_left hK2
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  calc s * ‖mellin ((Ioi 1).indicator r) (-s)‖ ≤ s * (K + ε / 2 * (1 / s)) :=
        mul_le_mul_of_nonneg_left hbound hs0.le
    _ = s * K + ε / 2 := by field_simp
    _ < ε := by
      have : s * K < ε / 2 := by
        calc s * K ≤ s * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
          _ < ε / (2 * (K + 1)) * (K + 1) := mul_lt_mul_of_pos_right hsd' (by positivity)
          _ = ε / 2 := by field_simp
      linarith

namespace CanonExpansion

variable {f : ℝ → ℂ} {b d c₁ cl c₀ : ℂ} (hf : CanonExpansion f b d c₁ cl c₀)
include hf

/-- The remainder `f − canonTerms` is continuous on `(0, ∞)`. -/
theorem continuousOn_sub : ContinuousOn (fun a ↦ f a - canonTerms b d c₁ cl c₀ a) (Ioi 0) := by
  refine hf.continuousOn.sub ?_
  intro a ha
  have ha' : (0 : ℝ) < a := ha
  refine ContinuousAt.continuousWithinAt ?_
  unfold canonTerms
  have h1 : ContinuousAt (fun x : ℝ ↦ x ^ (5 / 4 : ℝ)) a :=
    Real.continuousAt_rpow_const _ _ (Or.inl ha'.ne')
  have h2 : ContinuousAt Real.log a := Real.continuousAt_log ha'.ne'
  fun_prop

/-- The part on `(0, 1]` is `O(a^{2})` at `0⁺`. -/
theorem isBigO_indicator_Ioc_zero :
    (Ioc 0 1).indicator f =O[𝓝[>] 0] (fun a : ℝ ↦ a ^ (-(-2 : ℝ))) := by
  refine (hf.isBigO_zero.congr' ?_ (Eventually.of_forall fun a ↦ by norm_num)).trans_eventuallyEq
    EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
  exact (indicator_of_mem (show a ∈ Ioc (0 : ℝ) 1 from ⟨ha.1, ha.2.le⟩) f).symm

omit hf in
/-- The part on `(0, 1]` vanishes near `+∞`. -/
theorem isBigO_indicator_Ioc_top (c : ℝ) :
    (Ioc 0 1).indicator f =O[atTop] (fun a : ℝ ↦ a ^ (-c)) := by
  refine (Asymptotics.isBigO_zero (E' := ℂ) _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 1] with a ha
  exact (indicator_of_notMem (fun h : a ∈ Ioc (0 : ℝ) 1 ↦ absurd h.2 (not_le.2 ha)) f).symm

/-- The remainder on `(1, ∞)` is bounded near `+∞`. -/
theorem isBigO_indicator_Ioi_top :
    ((Ioi 1).indicator fun a ↦ f a - canonTerms b d c₁ cl c₀ a) =O[atTop]
      (fun a : ℝ ↦ a ^ (-(0 : ℝ))) := by
  refine (hf.tendsto_sub.isBigO_one ℝ).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with a ha
    exact (indicator_of_mem (show a ∈ Ioi (1 : ℝ) from ha)
      (fun a ↦ f a - canonTerms b d c₁ cl c₀ a)).symm
  · filter_upwards with a using by simp

omit hf in
/-- The remainder on `(1, ∞)` vanishes near `0⁺`. -/
theorem isBigO_indicator_Ioi_zero (c : ℝ) :
    ((Ioi 1).indicator fun a ↦ f a - canonTerms b d c₁ cl c₀ a) =O[𝓝[>] 0]
      (fun a : ℝ ↦ a ^ (-c)) := by
  refine (Asymptotics.isBigO_zero (E' := ℂ) _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
  exact (indicator_of_notMem (fun h ↦ absurd (h : (1 : ℝ) < a) (not_lt.2 ha.2.le)) _).symm

/-- The Mellin transform of the part on `(0, 1]` converges for `Re z > −2`. -/
theorem mellinConvergent_Ioc {z : ℂ} (hz : -2 < z.re) :
    MellinConvergent ((Ioc 0 1).indicator f) z :=
  mellinConvergent_of_isBigO_rpow (locallyIntegrableOn_indicator measurableSet_Ioc hf.continuousOn)
    (isBigO_indicator_Ioc_top (z.re + 1)) (lt_add_one _) hf.isBigO_indicator_Ioc_zero hz

/-- The Mellin transform of the part on `(0, 1]` is holomorphic on `Re z > −2`. -/
theorem differentiableAt_mellin_Ioc {z : ℂ} (hz : -2 < z.re) :
    DifferentiableAt ℂ (mellin ((Ioc 0 1).indicator f)) z :=
  mellin_differentiableAt_of_isBigO_rpow
    (locallyIntegrableOn_indicator measurableSet_Ioc hf.continuousOn)
    (isBigO_indicator_Ioc_top (z.re + 1)) (lt_add_one _) hf.isBigO_indicator_Ioc_zero hz

/-- The Mellin transform of the remainder on `(1, ∞)` converges for `Re z < 0`. -/
theorem mellinConvergent_Ioi {z : ℂ} (hz : z.re < 0) :
    MellinConvergent ((Ioi 1).indicator fun a ↦ f a - canonTerms b d c₁ cl c₀ a) z :=
  mellinConvergent_of_isBigO_rpow (locallyIntegrableOn_indicator measurableSet_Ioi
    hf.continuousOn_sub) hf.isBigO_indicator_Ioi_top hz (isBigO_indicator_Ioi_zero (z.re - 1))
    (sub_one_lt _)

/-- The Mellin transform of the remainder on `(1, ∞)` is holomorphic on `Re z < 0`. -/
theorem differentiableAt_mellin_Ioi {z : ℂ} (hz : z.re < 0) :
    DifferentiableAt ℂ (mellin ((Ioi 1).indicator fun a ↦ f a - canonTerms b d c₁ cl c₀ a)) z :=
  mellin_differentiableAt_of_isBigO_rpow (locallyIntegrableOn_indicator measurableSet_Ioi
    hf.continuousOn_sub) hf.isBigO_indicator_Ioi_top hz (isBigO_indicator_Ioi_zero (z.re - 1))
    (sub_one_lt _)

/-- **Holomorphy of the canonical continuation** at every `s` with `0 < Re s < 2`, `s ≠ 1, 5/4`.

v3: beyond (cf. l. 4988–4999) -/
theorem differentiableAt_canonCont {s : ℂ} (h0 : 0 < s.re) (h2 : s.re < 2) (h1 : s ≠ 1)
    (h54 : s ≠ 5 / 4) : DifferentiableAt ℂ (canonCont f b d c₁ cl c₀) s := by
  have hM1 : DifferentiableAt ℂ (fun s ↦ mellin ((Ioc 0 1).indicator f) (-s)) s :=
    (hf.differentiableAt_mellin_Ioc (by simp; linarith)).comp s differentiableAt_id.neg
  have hM2 : DifferentiableAt ℂ
      (fun s ↦ mellin ((Ioi 1).indicator fun a ↦ f a - canonTerms b d c₁ cl c₀ a) (-s)) s :=
    (hf.differentiableAt_mellin_Ioi (by simp; linarith)).comp s differentiableAt_id.neg
  have hs0 : s ≠ 0 := by rintro rfl; simp at h0
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hs54 : s - 5 / 4 ≠ 0 := sub_ne_zero.2 h54
  have hs1' : (s - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hs1
  have hs0' : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hP : DifferentiableAt ℂ (canonPoles b d c₁ cl c₀) s := by
    unfold canonPoles
    fun_prop (disch := assumption)
  exact (hM1.add hM2).add hP

/-- **Holomorphy of the canonical continuation on `voroStrip`**.

v3: beyond (cf. l. 4988–4999) -/
theorem differentiableOn_canonCont : DifferentiableOn ℂ (canonCont f b d c₁ cl c₀) voroStrip := by
  intro s hs
  simp only [voroStrip, Set.mem_sdiff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    not_or] at hs
  obtain ⟨⟨h0, h2⟩, hs⟩ := hs
  exact (hf.differentiableAt_canonCont h0 h2 hs.1 hs.2).differentiableWithinAt

/-- **Agreement with the Mellin integral**: for real `5/4 < s < 2`,
`canonCont f b d c₁ cl c₀ s = ∫₀^∞ f(a) a^{−s−1} da` (and the integral converges).

v3: beyond (cf. l. 4988–4999) -/
theorem canonCont_eq_integral {s : ℝ} (hs : 5 / 4 < s) (hs2 : s < 2) :
    IntegrableOn (fun a : ℝ ↦ f a * (a : ℂ) ^ (-(s : ℂ) - 1)) (Ioi 0) ∧
      canonCont f b d c₁ cl c₀ s = ∫ a in Ioi (0 : ℝ), f a * (a : ℂ) ^ (-(s : ℂ) - 1) := by
  set r : ℝ → ℂ := fun a ↦ f a - canonTerms b d c₁ cl c₀ a with hr
  have hz1 : -2 < (-(s : ℂ)).re := by simp; linarith
  have hz2 : (-(s : ℂ)).re < 0 := by simp; linarith
  -- integrability on `(0, 1]` and `(1, ∞)`
  have hI1 : IntegrableOn (fun a : ℝ ↦ f a * (a : ℂ) ^ (-(s : ℂ) - 1)) (Ioc 0 1) := by
    have h := (hf.mellinConvergent_Ioc hz1).mono_set
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
    refine h.congr_fun (fun a ha ↦ ?_) measurableSet_Ioc
    simp only [smul_eq_mul, indicator_of_mem ha]
    ring
  have hIr : IntegrableOn (fun a : ℝ ↦ r a * (a : ℂ) ^ (-(s : ℂ) - 1)) (Ioi 1) := by
    have h := (hf.mellinConvergent_Ioi hz2).mono_set (Ioi_subset_Ioi zero_le_one)
    refine h.congr_fun (fun a ha ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, indicator_of_mem ha, hr]
    ring
  obtain ⟨hIc, hvc⟩ := integral_canonTerms_mul_cpow b d c₁ cl c₀ hs
  have hsplit : EqOn (fun a : ℝ ↦ f a * (a : ℂ) ^ (-(s : ℂ) - 1))
      (fun a : ℝ ↦ r a * (a : ℂ) ^ (-(s : ℂ) - 1) +
        canonTerms b d c₁ cl c₀ a * (a : ℂ) ^ (-(s : ℂ) - 1)) (Ioi 1) := fun a _ ↦ by
    simp only [hr]; ring
  have hI2 : IntegrableOn (fun a : ℝ ↦ f a * (a : ℂ) ^ (-(s : ℂ) - 1)) (Ioi 1) :=
    (hIr.add hIc).congr_fun hsplit.symm measurableSet_Ioi
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  refine ⟨hunion ▸ hI1.union hI2, ?_⟩
  rw [← hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI1 hI2,
    setIntegral_congr_fun measurableSet_Ioi hsplit, integral_add hIr hIc, hvc, canonCont,
    mellin_indicator measurableSet_Ioc Ioc_subset_Ioi_self,
    mellin_indicator measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)]
  have e1 : ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (-(s : ℂ) - 1) * f t =
      ∫ t in Ioc (0 : ℝ) 1, f t * (t : ℂ) ^ (-(s : ℂ) - 1) :=
    setIntegral_congr_fun measurableSet_Ioc fun a _ ↦ mul_comm _ _
  have e2 : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s : ℂ) - 1) * (f t - canonTerms b d c₁ cl c₀ t) =
      ∫ t in Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(s : ℂ) - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by simp only [hr]; ring
  rw [e1, e2]
  ring

/-- The Mellin transform of the part on `(0, 1]`, at `−s`, is continuous at real `s₀ < 2`. -/
theorem tendsto_mellin_Ioc {s₀ : ℝ} (hs₀ : s₀ < 2) :
    Tendsto (fun s : ℝ ↦ mellin ((Ioc 0 1).indicator f) (-(s : ℂ))) (𝓝 s₀)
      (𝓝 (mellin ((Ioc 0 1).indicator f) (-(s₀ : ℂ)))) := by
  have h := (hf.differentiableAt_mellin_Ioc (z := -(s₀ : ℂ)) (by simp; linarith)).continuousAt
  exact h.tendsto.comp (Complex.continuous_ofReal.neg.tendsto s₀)

/-- The Mellin transform of the remainder on `(1, ∞)`, at `−s`, is continuous at real `s₀ > 0`. -/
theorem tendsto_mellin_Ioi {s₀ : ℝ} (hs₀ : 0 < s₀) :
    Tendsto (fun s : ℝ ↦
      mellin ((Ioi 1).indicator fun a ↦ f a - canonTerms b d c₁ cl c₀ a) (-(s : ℂ))) (𝓝 s₀)
      (𝓝 (mellin ((Ioi 1).indicator fun a ↦ f a - canonTerms b d c₁ cl c₀ a) (-(s₀ : ℂ)))) := by
  have h := (hf.differentiableAt_mellin_Ioi (z := -(s₀ : ℂ)) (by simp; linarith)).continuousAt
  exact h.tendsto.comp (Complex.continuous_ofReal.neg.tendsto s₀)

/-- **The coefficient `c₀` at `s = 0`**: `s (F̃(s) − cl/s²) → c₀` as real `s → 0⁺`, where
`F̃ = canonCont f b d c₁ cl c₀`.

v3: beyond (cf. l. 4997–4999) -/
theorem tendsto_mul_canonCont_sub_zero :
    Tendsto (fun s : ℝ ↦ (s : ℂ) * (canonCont f b d c₁ cl c₀ s - cl / (s : ℂ) ^ 2)) (𝓝[>] 0)
      (𝓝 c₀) := by
  set M₁ : ℂ → ℂ := mellin ((Ioc 0 1).indicator f)
  set M₂ : ℂ → ℂ := mellin ((Ioi 1).indicator fun a ↦ f a - canonTerms b d c₁ cl c₀ a)
  have hof : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun s : ℝ ↦ (s : ℂ) * M₁ (-(s : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hof.mul ((hf.tendsto_mellin_Ioc (s₀ := 0) (by norm_num)).mono_left
      nhdsWithin_le_nhds)
  have h2 : Tendsto (fun s : ℝ ↦ (s : ℂ) * M₂ (-(s : ℂ))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_mul_mellin_indicator_Ioi_one (hf.continuousOn_sub.mono fun a (ha : 1 ≤ a) ↦
      show (0 : ℝ) < a from lt_of_lt_of_le one_pos ha) hf.tendsto_sub
  have hP : Tendsto (fun s : ℝ ↦ b / ((s : ℂ) - 5 / 4) + d / ((s : ℂ) - 1) ^ 2 + c₁ / ((s : ℂ) - 1))
      (𝓝[>] 0) (𝓝 (b / ((0 : ℂ) - 5 / 4) + d / ((0 : ℂ) - 1) ^ 2 + c₁ / ((0 : ℂ) - 1))) := by
    have hc : ContinuousAt (fun s : ℝ ↦ b / ((s : ℂ) - 5 / 4) + d / ((s : ℂ) - 1) ^ 2 +
        c₁ / ((s : ℂ) - 1)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h3 := hof.mul hP
  rw [zero_mul] at h3
  have hsum := ((h1.add h2).add h3).add_const c₀
  simp only [add_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
  simp only [canonCont, canonPoles]
  have : (s : ℂ) * (c₀ / s) = c₀ := mul_div_cancel₀ _ hs0
  linear_combination -this

/-- **The coefficient `cl` at `s = 0`**: `s² F̃(s) → cl` as real `s → 0⁺`.

v3: beyond (cf. eq:det-zeta0, l. 4994) -/
theorem tendsto_sq_mul_canonCont_zero :
    Tendsto (fun s : ℝ ↦ (s : ℂ) ^ 2 * canonCont f b d c₁ cl c₀ s) (𝓝[>] 0) (𝓝 cl) := by
  have hof : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (hof.mul hf.tendsto_mul_canonCont_sub_zero).add_const cl
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
  field_simp
  ring

/-- **The coefficient `c₁` at `s = 1`**: `(s − 1)(F̃(s) − d/(s − 1)²) → c₁` as real `s → 1`,
`s ≠ 1`.

v3: beyond (cf. l. 4997–4999) -/
theorem tendsto_mul_canonCont_sub_one :
    Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * (canonCont f b d c₁ cl c₀ s - d / ((s : ℂ) - 1) ^ 2))
      (𝓝[≠] 1) (𝓝 c₁) := by
  set M₁ : ℂ → ℂ := mellin ((Ioc 0 1).indicator f)
  set M₂ : ℂ → ℂ := mellin ((Ioi 1).indicator fun a ↦ f a - canonTerms b d c₁ cl c₀ a)
  have hof : Tendsto (fun s : ℝ ↦ (s : ℂ) - 1) (𝓝[≠] 1) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).sub_const 1).mono_left nhdsWithin_le_nhds
  have hM : Tendsto (fun s : ℝ ↦ M₁ (-(s : ℂ)) + M₂ (-(s : ℂ))) (𝓝[≠] 1)
      (𝓝 (M₁ (-((1 : ℝ) : ℂ)) + M₂ (-((1 : ℝ) : ℂ)))) :=
    ((hf.tendsto_mellin_Ioc (by norm_num)).add (hf.tendsto_mellin_Ioi one_pos)).mono_left
      nhdsWithin_le_nhds
  have hP : Tendsto (fun s : ℝ ↦ b / ((s : ℂ) - 5 / 4) + cl / (s : ℂ) ^ 2 + c₀ / (s : ℂ))
      (𝓝[≠] 1) (𝓝 (b / (((1 : ℝ) : ℂ) - 5 / 4) + cl / ((1 : ℝ) : ℂ) ^ 2 + c₀ / ((1 : ℝ) : ℂ))) := by
    have hc : ContinuousAt (fun s : ℝ ↦ b / ((s : ℂ) - 5 / 4) + cl / (s : ℂ) ^ 2 +
        c₀ / (s : ℂ)) 1 := by
      fun_prop (disch := norm_num)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have h := (hof.mul (hM.add hP)).add_const c₁
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : (s : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show s ≠ 1 from hs)
  simp only [canonCont, canonPoles]
  have : ((s : ℂ) - 1) * (c₁ / ((s : ℂ) - 1)) = c₁ := mul_div_cancel₀ _ hs1
  linear_combination -this

/-- **The coefficient `d` at `s = 1`**: `(s − 1)² F̃(s) → d` as real `s → 1`, `s ≠ 1`.

v3: beyond (cf. l. 4997–4999) -/
theorem tendsto_sq_mul_canonCont_one :
    Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) ^ 2 * canonCont f b d c₁ cl c₀ s) (𝓝[≠] 1) (𝓝 d) := by
  have hof : Tendsto (fun s : ℝ ↦ (s : ℂ) - 1) (𝓝[≠] 1) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).sub_const 1).mono_left nhdsWithin_le_nhds
  have h := (hof.mul hf.tendsto_mul_canonCont_sub_one).add_const d
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : (s : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show s ≠ 1 from hs)
  field_simp
  ring

end CanonExpansion

end K3Atoms.VorosMellin
