import K3Atoms.P1Classes
import K3Atoms.PhaseAlignment
import K3Atoms.Sectoriality
import K3Atoms.WronskianConjugation
import K3Atoms.QuantumPeriods
import K3Atoms.ZetaSign
import K3Atoms.SplittingTaylor
import K3Atoms.StripLemma
import K3Atoms.StripContour
import K3Atoms.SpecialValues
import K3Atoms.Centroid
import K3Atoms.Pentagon
import K3Atoms.MirrorModels
import K3Atoms.Gluing
import K3Atoms.EntryTime
import K3Atoms.HWKB
import K3Atoms.Periods
import K3Atoms.WKBAlgebra
import K3Atoms.GapMonotone
import K3Atoms.RealPeriods
import K3Atoms.GammaValues
import K3Atoms.PainleveLaurent
import K3Atoms.KunnethTables
import K3Atoms.WallSplitting
import K3Atoms.PeriodLink
import K3Atoms.KrzSelection
import K3Atoms.ConjJumps
import K3Atoms.SectorialityLemma
import K3Atoms.ExtExceptional
import K3Atoms.CubicKTheory
import K3Atoms.NaturalSOD
import K3Atoms.NaturalSODModel
import K3Atoms.G3Inequalities
import K3Atoms.LiftUniqueness
import K3Atoms.CYIndec
import K3Atoms.GluedGeometric
import K3Atoms.UniformSplitting
import K3Atoms.DualSlicing
import K3Atoms.HWKBConsequences
import K3Atoms.Mathlib.BetaMellin
import K3Atoms.Mathlib.EllipticLegendre
import K3Atoms.Mathlib.CircleReflect
import K3Atoms.Mathlib.PathTransport
import K3Atoms.Mathlib.BesselI
import K3Atoms.Mathlib.BesselK0
import K3Atoms.Mathlib.BesselK0Integral
import K3Atoms.Mathlib.BesselK0Uniform
import K3Atoms.LegendrePeriods
import K3Atoms.LemniscaticPeriods
import K3Atoms.LegendreComplex
import K3Atoms.LegendreMonodromy
import K3Atoms.ProdResonance
import K3Atoms.BesselK0Input
import K3Atoms.BesselK0Gap
import K3Atoms.BesselK0Estimates
import K3Atoms.RotationSymmetry
import K3Atoms.DetAmbiguity
import K3Atoms.LevinIntegrals
import K3Atoms.LevinGrowth
import K3Atoms.LevinAbel
import K3Atoms.LevinSingleRay
import K3Atoms.LevinSector
import K3Atoms.LevinIndicator
import K3Atoms.LevinCartan
import K3Atoms.LevinProduct
import K3Atoms.LevinNear
import K3Atoms.DetTwoRay
import K3Atoms.QuasiConvergence
import K3Atoms.QcPerturb
import K3Atoms.Reduction
import K3Atoms.TauCeti.GL2PlusAction
import K3Atoms.NaturalTail

/-!
# K3Atoms: Lean support for arXiv:2608.12191 (v3)

M. Raugas, *K3 atoms of the cubic fourfold and the BPS structure of the Painlevé I determinant
line*, arXiv:2608.12191. Each paper-facing declaration ends its docstring with a `v3:` tag giving
the `\label` and line of `main.tex` in the v3 source; `docs/V3-RESULTS-MAP.md` lists them by
section. Mathlib has no derived categories, stability conditions, Bessel `K₀` or zeta
regularisation, so results are proved outright, proved in an abstract model whose fields are the
cited categorical inputs, or proved conditionally on cited classical facts taken as hypotheses
(each module docstring says which).

Stability conditions, sectoriality and gluing:

* `K3Atoms.P1Classes`: K-theory classes on `ℙ¹` and `ℙ¹ × ℙ¹`; binding objects on `ℙ¹`.
* `K3Atoms.PhaseAlignment`, `K3Atoms.Sectoriality`: phase alignment of shifts (an integer
  condition) and the relations between the sectoriality notions of §`sec:conventions`.
* `K3Atoms.SectorialityLemma`: Lemma `lem:sectoriality` in the glued-heart model.
* `K3Atoms.Gluing`: orthogonal gluing, Lemma `lem:orth`, Prop. `prop:entry-criterion`,
  Thm `thm:entry`(1) given the entry dictionary and (3) with linear rates, and the degree-zero
  step of Lemma `lem:serre-rotation`.
* `K3Atoms.ExtExceptional`: the Ext-exceptional shift rule, the gap inequality and the shift
  bookkeeping of Prop. `prop:twisted-path`(b) and Lemma `lem:prod-path`(3).
* `K3Atoms.GluedGeometric`: Lemma `lem:glued-geometric` in a two-block glued-heart model.
* `K3Atoms.UniformSplitting`: the uniform splitting lemma (split sectoriality and a constant
  stable spectrum for equal-phase shifts of a strong exceptional collection).
* `K3Atoms.DualSlicing`: the dual stability condition of Prop. `prop:dual-geometric`.
* `K3Atoms.QuasiConvergence`, `K3Atoms.QcPerturb`: Lemma `lem:qc-perturb` (perturbed gluing paths
  are quasi-convergent and induce `⟨𝒞₁, …, 𝒞ₙ⟩`) on Tau Ceti's stability conditions: the
  quasi-convergence notions of HLJR §2 and their transfer between paths at slicing distance `→ 0`
  (proved), with HLJR's gluing map, Lemma 3.8 and Thm 3.15 as hypotheses (Tau Ceti modules; not
  in the Mathlib-only public export).
* `K3Atoms.Reduction`: Lemma `lem:serre-rotation` and Corollaries `cor:fourfold-reduction`,
  `cor:threefold-reduction` on Tau Ceti's stability conditions: intrinsic stability,
  geometricity and Collins–Polishchuk gluedness, rotations into glued regions (proved), with
  [CP, Thm 3.6], Serre functor values, the twist and the inputs of the Serre rotation lemma as
  hypotheses (Tau Ceti module).
* `K3Atoms.NaturalTail`: Prop. `prop:natural-tail`: exceptional phase rates from
  eq. `eq:simple-asym`, bounded `τ_t`-phases on Tau Ceti, the entry inequalities,
  `Hom^{≤1}`-vanishing and strong gluability for large `t` (part (1)), quasi-convergence via
  `lem:qc-perturb` (part (2)), with the continuity of the `GL2PlusCover` action proved
  (Tau Ceti module).
* `K3Atoms.CYIndec`: Lemma `lem:CY-indec` (a CY category with `HH⁰ = ℂ` is indecomposable).
* `K3Atoms.LiftUniqueness`: uniqueness of lifts through a local homeomorphism (§`subsec:paths`).

Quantum paths on `ℙ¹` and `ℙ¹ × ℙ¹`:

* `K3Atoms.MirrorModels`: critical data, heart shifts, phase gaps and degenerate set of the
  mirror Landau–Ginzburg models.
* `K3Atoms.GapMonotone`, `K3Atoms.EntryTime`: Lemma `lem:gap-monotone` (minimum principle,
  conditional on classical facts about `K₀`, `I₀`), the exact entry time of Prop. `prop:P1-entry`
  and the single wall at resonance (Prop. `prop:prod-entry`, Lemma `lem:prod-path`).
* `K3Atoms.BesselK0Input`: the `K₀` facts of `GapMonotone.K0Input` proved for the actual
  `K₀ = Complex.besselK₀`, `I₀ = Complex.besselI 0`, with the function `F` of the lemma
  continuous on the closed upper half-plane.
* `K3Atoms.BesselK0Gap`: the gap `g` itself for the actual `K₀` (a continuous lift of
  `(1/π) arg ρ` normalised at `0⁺`) and the asymptote `g = (2/π)τ sin ψ + 1/2 + O(1/τ)` (Cauchy's
  theorem on an annular sector), so Lemma `lem:gap-monotone` holds unconditionally
  (`K0Input.gap_monotone_besselK₀'`).
* `K3Atoms.BesselK0Estimates`: the two estimates on `F` printed in the proof of
  Lemma `lem:gap-monotone` and not needed by the Lean proof: `F(w) = −(2i/π)w + O(1/|w|)` uniformly
  on the closed upper half-plane for `|w| ≥ 1` (from the two-term uniform asymptotics
  `Q(z) = √(π/2)(1 − 1/(8z)) + O(1/|z|²)`), and `|F(w)| ≤ 4/log²|w|` near `0`.
* `K3Atoms.ProdResonance`: `γ₁ = g₁`, `γ₂ = g₂` and, at resonance, `γ₁ ≡ γ₂ ≡ g`, eq. `eq:locking`
  and phase-locking, derived from eq. `eq:prodZ` with lifted phases; the single wall at resonance
  without assuming `γ₁ = γ₂ = g`.
* `K3Atoms.KunnethTables`: App. `app:kunneth` and Lemma `lem:ext`.
* `K3Atoms.WallSplitting`, `K3Atoms.SplittingTaylor`: the orders and the `ε³` coefficient of the
  wall splitting of App. `app:eps`.

Cubic fourfolds and threefolds:

* `K3Atoms.Centroid`: Lemma `lem:centroid`, the degenerate set eq. `eq:degenerate`, and the spectra
  of `c₁⋆` on the ambient quantum rings of the cubics.
* `K3Atoms.KrzSelection`: Prop. `prop:krz-selection` in an abstract model, with the exact
  Euler-characteristic computations it uses.
* `K3Atoms.CubicKTheory`: the K-theory tables of §`sec:cubic`.
* `K3Atoms.NaturalSOD`: Prop. `prop:natural-sod` (part (2), the slopes of part (3)), with the
  cited HRR/Serre/asymptotic inputs as hypotheses.
* `K3Atoms.NaturalSODModel`: the hypotheses of `NaturalSOD` are satisfiable (a numerical model
  of the cubic fourfold with the true HRR Euler pairing, and the canonical sectors).
* `K3Atoms.RotationSymmetry`: Lemma `lem:z3-symmetry` (rotation symmetry of `Φ_z`, `Z_z`) as a
  grading argument on `S(z) z^{−μ} z^ρ`, the selection rule of `S(z)` taken as a hypothesis.
* `K3Atoms.G3Inequalities`: the numerical inequalities of Thm `thm:G3`, Steps 1–3.

BPS structure, WKB and the Painlevé I determinant line:

* `K3Atoms.Pentagon`: the pentagon identity eq. `eq:pentagon` on the twisted torus.
* `K3Atoms.WKBAlgebra`: the Poisson form of `Z₂`, Lemma `lem:apparent` and the flow eq. `eq:PIflow`.
* `K3Atoms.HWKB`, `K3Atoms.HWKBConsequences`: results conditional on `(H_WKB)` and cited classical
  facts.
* `K3Atoms.WronskianConjugation`, `K3Atoms.ZetaSign`, `K3Atoms.StripLemma`,
  `K3Atoms.SpecialValues`, `K3Atoms.PainleveLaurent`: the conjugation argument, the sign of the
  zeta-normalised determinant, the arithmetic core of Lemma `lem:det-strip`, the special values at
  `a = b = 0`, and the Painlevé I Laurent expansion at a pole.
* `K3Atoms.DetAmbiguity`: Lemma `lem:det-ambiguity` (`F / G = exp (c₀ + c₁ a)`), same divisor
  modelled as `F = H * G` with `H` zero-free, via Tau Ceti's Hadamard factorization (a Tau Ceti
  module; not in the Mathlib-only public export).
* `K3Atoms.DetTwoRay`: Lemma `lem:det-tworay` and Remark `rem:det-oneray` (the three-arc
  indicator of the two-ray canonical product). Off the two zero rays the indicator is proved
  unconditionally (so `h(0) = −β/√2`), and the whole lemma, completely regular growth and
  `h(π) = β` included, is proved with no cited inputs left (`det_tworay`): Levin's single-ray
  theorem and the product theorem for completely regular growth are proved in the Levin files. A Tau
  Ceti module, like the Levin files it uses: `K3Atoms.LevinGrowth` (growth indicators, `C₀`-sets,
  completely regular growth, regular density, single-ray products, after Levin),
  `K3Atoms.LevinIntegrals` (the Mellin integral
  `∫₀^∞ log |E₁(x e^{iφ})| x^{−ρ−1} dx = π / (ρ sin πρ) · cos ρ(φ − π)`), `K3Atoms.LevinAbel`
  (Abel summation for `log |P|`), `K3Atoms.LevinSingleRay` (Levin's single-ray theorem off
  the zero ray, locally uniformly), `K3Atoms.LevinSector` (Phragmén–Lindelöf in a sector with a
  ρ-trigonometric majorant), `K3Atoms.LevinIndicator` (ρ-trigonometric convexity and continuity
  of indicators; the indicator of the single-ray product on its zero ray) and
  `K3Atoms.LevinCartan` (the Boutroux–Cartan lemma, `C₀`-sets, and the reduction of the
  near-ray statement to one estimate per accuracy), `K3Atoms.LevinProduct` (the product theorem
  for completely regular growth) and `K3Atoms.LevinNear` (the single-ray theorem near the zero
  ray, outside a `C₀`-set).
* `K3Atoms.StripContour`: the contour computations of Lemma `lem:det-strip` (the branch of
  `√Q₀`, the relative periods along edge walks between the turning points, the path from `i√a` to
  the negative axis), feeding the non-vanishing results of `K3Atoms.StripLemma`.
* `K3Atoms.Periods`, `K3Atoms.QuantumPeriods`: the `Z₂` and `Z₄` reductions of the quantum periods
  (eq. `eq:det-Z2red`) as exact identities of forms, integrated over closed paths.
* `K3Atoms.RealPeriods`, `K3Atoms.PeriodLink`: explicit cycles and branches on the real three-root
  locus; the periods `A`, `B` as real integrals, eq. `eq:det-Z2red` in the paper's form, and
  `A = 2∂_b Z₀`, `B = 2∂_a Z₀`, and the total differential `dZ₀ = ½(B da + A db)`.
* `K3Atoms.GammaValues`, `K3Atoms.LegendrePeriods`, `K3Atoms.LemniscaticPeriods`: Beta and Gamma
  values (eq. `eq:det-D0`), Legendre's relation for the periods and eq. `eq:app-symp` (as an
  identity of 2-forms) on the real three-root locus, and the lemniscatic periods at `b = 0`.
* `K3Atoms.LegendreComplex`: Legendre's relation and eq. `eq:app-symp` for complex roots, every
  `(a, b)` with `Δ ≠ 0` (circles around two pairs of roots; Picard–Fuchs system and constancy,
  the constant from the real locus).
* `K3Atoms.LegendreMonodromy`: relabelling invariance (any two admissible labellings: period
  vectors related by `SL₂(ℤ)`; any two pair circles: Legendre combination `0, ±8πi`; the triangle
  relation of the three vanishing cycles) and continuous transport of a period basis along any
  path of distinct roots, with the combination `−8πi` along the path.
* `K3Atoms.ConjJumps`: Conjecture `conj:jumps` **stated** (not proved) with the lateral Borel sums
  of the vendored `QTVendor` library, with sanity lemmas.

General results (candidates for Mathlib):

* `K3Atoms.Mathlib.BetaMellin`: Beta and Mellin integrals, including `∫₀^∞ u^{s−1}/(1+u) du =
  π/sin πs` and its genus-one continuation.
* `K3Atoms.Mathlib.EllipticLegendre`: complete elliptic integrals `K`, `E`, their derivatives and
  Legendre's relation `E K′ + E′ K − K K′ = π/2`.
* `K3Atoms.Mathlib.CircleReflect`: `∮ f(2c − z) dz = −∮ f(z) dz` over `C(c, R)`.
* `K3Atoms.Mathlib.PathTransport`: global continuous sections over `[0, 1]` from local ones under
  a transitive action; continuous `n`-th roots along paths in `ℂ*`.
* `K3Atoms.Mathlib.BesselI`: `Complex.besselI` from the open Mathlib PR #46596 (Weiyi Wang), to be
  deleted once it is merged.
* `K3Atoms.Mathlib.BesselK0`, `K3Atoms.Mathlib.BesselK0Integral`: the modified Bessel function
  `K₀` on the slit plane (ascending series, DLMF 10.31.2), `I₀`, the ODE, the continuation formula,
  the Wronskian, the integral `∫₀^∞ e^{−z cosh t} dt` for `Re z > 0`, positivity, no zeros in
  `Re z > 0`, small- and large-argument behaviour.
* `K3Atoms.Mathlib.BesselK0Uniform`: `K₀` has no zeros in the slit plane, via a Gaussian
  integral representation continued by the identity theorem; holomorphy of parametric integrals.

General results (candidates for Tau Ceti):

* `K3Atoms.TauCeti.GL2PlusAction`: the action of the universal cover of `GL⁺(2, ℝ)`, and of `ℂ`,
  on Tau Ceti's stability conditions is jointly continuous (Bridgeland, Lemma 8.2) (Tau Ceti
  module).
-/
