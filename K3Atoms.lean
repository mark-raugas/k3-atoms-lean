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
import K3Atoms.CentralCharge
import K3Atoms.Centroid
import K3Atoms.Pentagon
import K3Atoms.MirrorModels
import K3Atoms.Gluing
import K3Atoms.EntryTime
import K3Atoms.ZetaReflection
import K3Atoms.HWKB
import K3Atoms.Periods
import K3Atoms.QuantumPeriodsHigher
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
import K3Atoms.SliceBetaPeriods
import K3Atoms.LegendreComplex
import K3Atoms.LegendreMonodromy
import K3Atoms.ProdResonance
import K3Atoms.BesselK0Input
import K3Atoms.BesselK0Gap
import K3Atoms.BesselK0Estimates
import K3Atoms.RotationSymmetry
import K3Atoms.DetAmbiguity
import K3Atoms.DetHadamard
import K3Atoms.DetLG
import K3Atoms.DetLGVolterra
import K3Atoms.DetLGSector
import K3Atoms.DetLGUnique
import K3Atoms.DetLGMain
import K3Atoms.DetLGLiouville
import K3Atoms.DetLGBeta
import K3Atoms.DetLGStrip
import K3Atoms.DetTSystem
import K3Atoms.DetTwoTerm
import K3Atoms.DetCensusCore
import K3Atoms.DetLGExt
import K3Atoms.DetBohrSommerfeld
import K3Atoms.DetStokesJump
import K3Atoms.DetWinding
import K3Atoms.DetCensusWall
import K3Atoms.DetCensusEta
import K3Atoms.DetCensusLocate
import K3Atoms.DetCensusChart
import K3Atoms.DetBetaBound
import K3Atoms.DetCensusBeta
import K3Atoms.DetLeastTerm
import K3Atoms.DetLeastTermPos
import K3Atoms.DetOffSlice
import K3Atoms.LoopPeriodsPrimitive
import K3Atoms.LoopPeriodsBranch
import K3Atoms.LoopPeriods
import K3Atoms.LoopPeriodsRotation
import K3Atoms.LoopPeriodsCircle
import K3Atoms.LoopPeriodsBasis
import K3Atoms.VorosKernel
import K3Atoms.VorosSum
import K3Atoms.VorosMellin
import K3Atoms.VorosDictionary
import K3Atoms.HWKBVoros
import K3Atoms.VorosContinuation
import K3Atoms.HWKBVorosNoCont
import K3Atoms.VorosZetaReg
import K3Atoms.VorosExample
import K3Atoms.VorosExampleShift
import K3Atoms.VorosExampleWKB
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
import K3Atoms.LevinDensity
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
  facts. Only the leading-order form of `(H_WKB)` is used (`WKBLead`: `D = e^{F + w}` on the
  positive axis, `|e^w| = 2`, `F − Z₀ a^{5/4} = O(a^{−η})`), a theorem of classical asymptotics
  in the paper's setting (Olver's complex Liouville–Green theorem, *Asymptotics and Special
  Functions*, Ch. 6 and Ch. 10) taken as a hypothesis; the all-orders `HypWKB` and `WKBData`
  imply it (`HypWKB.toWKBLead`, `WKBData.toWKBLead`).
* `K3Atoms.ZetaReflection`: the reflection `ζ_D(s) = ω^s conj ζ_D(s̄)` (eq. `eq:det-zeta-refl`)
  from the `ι`-invariance of the zero family (Lemma `lem:det-reflection`) and the identity
  theorem; with it the two reflection fields of the determinant data are derived
  (`DetDataCore.ofZeros`, `DetAsympCore.ofZeros`).
* `K3Atoms.DetLG`: Theorem `thm:det-lg` of the journal version (leading-order Liouville–Green
  asymptotics of `D`) from two named inputs: `VolterraLG` (Olver's Liouville–Green theorem for an
  integrable perturbation) and `LiouvilleNormalForm D` (the reduction of `D` to a Wronskian of
  such a pair); `WKBLead.ofLG` builds the leading-order hypothesis, and `det_log2_golden_of_lg`
  is `det_log2_golden_of_lead` with `WKBLead` replaced by these inputs.
* `K3Atoms.DetLGVolterra`: Olver's Liouville–Green theorem, `volterraLG : VolterraLG` (abstract
  Volterra lemma with Neumann-series bound `e^{κV} − 1`, the LG kernel, reflection for `W₂`).
* `K3Atoms.DetLGSector`: the sector hypothesis on the zeros derived from `det_ne_zero`
  (`exists_sector_of_lg`, `det_log2_golden_of_lg_no_sec`).
* `K3Atoms.DetLGUnique`: uniqueness of the recessive solutions (`recessive_unique`,
  `LGPair.eq_of_re_pos`) and the weaker input `RecessiveNormalForm D`.
* `K3Atoms.DetLGMain`: Prop. `prop:det-log2` and Cor. `cor:det-golden` from the Liouville normal
  form alone (`det_log2_golden_of_liouville`, `det_log2_golden_of_recessive'`).
* `K3Atoms.DetLGLiouville`: Steps 1–2 of `thm:det-lg`: the scaling `x = a^{1/2}ξ` with its cpow
  branch identities, and the Liouville transformation as an ODE identity (Schwarzian from
  `g⁴f = 1`).
* `K3Atoms.DetLGBeta`: Step 5: the contour integral as a Beta value, `−C = e^{−3iπ/4}β`.
* `K3Atoms.DetLGStrip`: the remaining geometric input `LiouvilleData D` (strip, trajectory, end
  limits, contour identity, Sibuya's asymptotics along the trajectory), the reduction
  `LiouvilleData.toRecessiveNormalForm`, and `det_log2_golden_of_liouvilleData`.
* `K3Atoms.DetTSystem`: the `A₂` `T`-system `D(a)D(ω⁻²a) = 4e^{iπ/5} + 2e^{iπ/10}D(ω⁻¹a)`
  (Lemma `lem:det-tsystem` of the journal version) and the reflection, both derived from the
  Plücker relation for Sibuya's Cauchy data (`SibuyaCauchy`: adjacent Wronskian, real
  normalisation), with `D(0)` and a constant non-vacuity model (`d ≡ φ`); on the Stokes ray
  `arg a = π/5`: `|d(a)|² = 1 + d(ω⁻¹a)` and `Re(log D − κ₀ − Z_N(γ₋)) = ½ log(1 + d(ω⁻¹a))`
  (`sr_median_re`).
* `K3Atoms.DetTwoTerm`: Theorem `thm:det-twoterm` (i), (ii) and the quantisation condition of
  Cor. `cor:det-bs`(a) from the `T`-system and the sector asymptotics `LGExt` (eq. `eq:lg-ext`),
  with the rotation identities eq. `eq:lg-rot` for principal powers.
* `K3Atoms.DetCensusCore`: the Rouché step of Prop. `prop:det-zeros-eff`
  (`|e^{−z} − 1| ≥ 2|z| + 1 − e^{|z|}`, exactly one simple zero of `1 − e^{−z} + ϱ` in
  `|z| < η`, the margin for `η = 2ε`).
* `K3Atoms.DetLGExt`: the sector input `LGExt` (eq. `eq:lg-ext`) derived from Theorem
  `thm:det-lg`(ii) at order `N` (`LGOrder`, proved for `N = 1` from the Liouville normal form),
  the reflection and continuity of `D`, including eq. `eq:lg-Kreal` by uniqueness of power
  expansions; `twoterm_of_order`, `threeterm_of_order`, `eq_zero_iff_of_order`.
* `K3Atoms.DetBohrSommerfeld`: eqs. `eq:lg-action`, `eq:lg-rezp`; at the zeros, the location
  inequality and the Bohr–Sommerfeld rule of Cor. `cor:det-bs`.
* `K3Atoms.DetStokesJump`: Theorem `thm:det-stokes`(iii) on the Stokes ray as a hypothesis
  (`StokesJump`), Cor. `cor:sr-median`(b) from it and (a), and the jump in the form of
  Conjecture `conj:jumps` with `Ω⟨γ_vis, γ⟩ = 1`.
* `K3Atoms.DetWinding`: criterion (W) of Cor. `cor:det-golden` (`n = 0` from a continuous
  argument, with the certified inputs at `a₁ = 20` as hypotheses and `20^{5/4} > 5V̄`,
  `π − 5V̄·20^{−5/4} > 2.64` proved), and `D(0)`, `D′(0)/D(0)`, `ζ_D(1)` on their lines.
* `K3Atoms.DetCensusWall`: one simple zero per Bohr–Sommerfeld level near the wall (Rouché in
  the coordinate `Z₀(γ₊)` and pulled back along an injective chart), the injectivity of
  `a ↦ κa^{5/4}`, and the disjointness of the discs `U_n` from the mean value step.
* `K3Atoms.DetCensusEta`: the certified constants `ϱ̄`, `η_n` (`η_n` antitone, `η_n < 0.212` for
  `n ≥ 1`, `ϱ̄(ρ₀) < 0.2`) with the enclosure of `β` as a hypothesis.
* `K3Atoms.DetCensusLocate`: every zero of `1 + e^{−w} + ϱ` with `|ϱ| ≤ 0.21` lies near a level
  `c_n` (elementary strip bound replacing the minimum modulus principle).
* `K3Atoms.DetCensusChart`: the chart `Z₀(γ₊)(a) = βe^{3πi/4}a^{5/4}` and the census of zeros:
  one simple zero per level (`wall_level`), all zeros with `|a| ≥ ρ₀` near the wall
  (`wall_census`), and all zeros given the certificate for `|a| < ρ₀` (`census`).
* `K3Atoms.DetBetaBound`: `β = B(3/4,3/2) ≤ 0.959` from the log-convexity of `Γ` and a kernel
  integer check; `K3Atoms.DetCensusBeta`: the census at this `β` (`census_beta`).
* `K3Atoms.DetLeastTerm`: the elementary parts of the least-term ray theorem: the partial
  fractions of the median split, the real part of the remainder, the truncation window
  `Λ + ½ < 2k ≤ Λ + 5/2 + O(Λ⁻¹)` and the bounds `(1/3)/√(2πΛ) ≤ R/e^X ≤ (7/3)/√(2πΛ)`.
* `K3Atoms.DetLeastTermPos`: the ray terms `a_k > 0` for `k ≤ 8` from the exact slice periods.
* `K3Atoms.DetOffSlice`: off the slice: the `T`-system for all `b` (Plücker over `ℂ²`), the LG
  input `LGOffSlice` with `b`-dependent periods and its slice restriction, the first-order
  rotation of the region, and the normalisation algebra (`κ₀` independent of `b`).
* `K3Atoms.LoopPeriods` (with `LoopPeriodsPrimitive`, `LoopPeriodsBranch`): periods of lifted
  loops on `y² = Q` by cut crossings, without the fundamental group: a branch of `y` on the plane
  cut along vertical rays, primitives from rectangle Cauchy (`WedgeStar`), constant jumps `Jᵢ`
  across the cuts, and `exists_int_periodVector`: the periods of a loop crossing the cuts
  transversally lie in the `ℤ`-span of `J₀ − J₁` and `J₁ − J₂`. With `LoopPeriodsRotation`,
  `LoopPeriodsCircle` and `LoopPeriodsBasis`: rotation of the cut direction, the pair circles as
  lifted loops (`pairCycle_period_eq`), and `exists_dir_periodVector`: for a good cut direction
  (`exists_goodDir`) every lifted loop in general position has period vector in the `ℤ`-span of
  the periods of the two pair cycles; `example_liftedLoopIn` is a loop with genuine crossings.
* `K3Atoms.DetHadamard`: the Hadamard factorisation `D(a) = e^{κ₀ + κ₁a} Δ_ζ(a)`
  (eq. `eq:det-kappa`), with `Δ_ζ` Voros's genus-one product over the zeros (eq. `eq:det-zetanorm`)
  and the paper's `κ₀`, `κ₁`; with it the fields `hadamard` and `zetanorm_zero` of the determinant
  data are derived (`DetDataBase.ofZeroData`, `DetAsympBase.ofZeroData`); `…ofZeroFamily` derives
  these, the regularity of `ζ_D` at `0` and its reflection together.
* `K3Atoms.VorosKernel`: the first step of the Mellin dictionary between the expansion of
  `log Δ_ζ` and `ζ_D` (the sentence before eq. `eq:det-zeta0`): the kernel `Log (1 + w) − w`
  of the genus-one factor, its uniform bound in closed sectors, and its Mellin transform along a
  ray, `∫₀^∞ (Log (1 + a/λ) − a/λ) a^{−s−1} da = λ^{−s} π / (s sin πs)` for `1 < s < 2`, with
  a bound uniform in the sector for the sum over the zeros (a Tau Ceti module).
* `K3Atoms.VorosSum`: the second step: for a zero family with `σ₀ < 2` in a closed sector,
  `logCanonProd λ a = ∑ (Log (1 + a/λ_i) − a/λ_i)` is the logarithm of the canonical product on
  `[0, ∞)` vanishing at `0`, `voroLog` the branch of `log Δ_ζ` with value `−ζ_D′(0)` at `0`,
  `logCanonProd = O(a²)` at `0⁺`, and `∫₀^∞ logCanonProd λ a · a^{−s−1} da = ζ(s) π / (s sin πs)`
  for `max σ₀ 1 < s < 2` (non-vacuous: the two-ray model).
* `K3Atoms.VorosMellin`: the third step: for `f = O(a²)` at `0⁺` with a canonical expansion
  `f = b a^{5/4} + d a log a + c₁ a + c_log log a + c₀ + o(1)` at `+∞`, the Mellin transform
  `∫₀^∞ f(a) a^{−s−1} da` continues holomorphically to `{0 < Re s < 2} \ {1, 5/4}` (a
  preconnected domain), and the coefficients are Abelian limits at `s = 0` and `s = 1` (a Tau
  Ceti module).
* `K3Atoms.VorosDictionary`: the Voros–Mellin dictionary (the sentence before eq. `eq:det-zeta0`,
  Prop. `prop:det-log2` step (iii)): if `logCanonProd` has the canonical expansion and `ζ_D`
  continues to `{0 < Re s < 2} \ {1, 5/4}`, then `d = 0`, `ζ_D(1) = −c₁`, `ζ_D(0) = c_log`,
  `ζ_D′(0) = c₀` (`voros_dictionary`); for the pinned branch `voroLog` of `log Δ_ζ` the `a` and
  `a⁰` coefficients vanish and the `log a` coefficient is `ζ_D(0)` (`voros_log_canonical`);
  consistency check on finite families (`ζ(0) = #ι`, e.g. `2` for the two-point model).
* `K3Atoms.HWKBVoros`: the Voros fields of the determinant data derived: Theorem B
  (`tendsto_logCanonProd_of_wkb`: the WKB form `D = e^{F + w}` and the Hadamard factorisation give
  the canonical expansion of `log Δ_ζ`), the constructors `DetAsympBase.ofVoros`,
  `DetAsymp.ofVoros` (`voros_log`, `voros_canonical` from the dictionary, for the pinned branch
  `voroLog`) and `DetAsymp.ofWKBLead` (also `voros_expansion`, under `(H_WKB)` at leading order
  as `WKBLead D`), and `det_log2_golden_of_zeros_lead`: Prop. `prop:det-log2` and
  Cor. `cor:det-golden` from the zero family, its continuation, `D`, Sibuya's `D(0)` and the
  leading-order `(H_WKB)`, with no Voros input (`det_log2_golden_of_zeros`: under `WKBData D`).
* `K3Atoms.VorosContinuation`: Theorem C, the continuation of `ζ_D` as an output (the sentence
  before eq. `eq:det-zeta0`, up to the first pole): if `logCanonProd` has the canonical expansion
  with remainder `O(a^{−η})` and no `a log a` term, then `F̃(s) · s sin(πs)/π`, glued with `ζ` on
  `Re s > σ₀`, is a `ZetaContinuation` with domain containing `{Re s > −η} \ {5/4}`, regular at
  `0` and `1` (`zetaContinuationOfLogCanonProd`); non-vacuity on finite families (`η = 1`).
* `K3Atoms.HWKBVorosNoCont`: Theorem B with a power remainder, and `det_log2_golden_of_lead`:
  Prop. `prop:det-log2` and Cor. `cor:det-golden` from the leading-order `(H_WKB)` alone
  (`WKBLead D`), with the continuation of `ζ_D` constructed from the leading-order remainder, not
  assumed (`det_log2_golden_of_wkb`: under `WKBData D`).
* `K3Atoms.VorosZetaReg`: the second equality of eq. `eq:det-zetanorm` on the positive axis: for
  `a ≥ 0`, `∑ (λ + a)^{−s} = ζ(s) − s a ζ(s + 1) + (holomorphic on Re s > σ₀ − 2)`, so the
  shifted zeta function continues near `0` and Voros's product is
  `Δ_ζ(a) = exp(−∂_s|_{s=0} ∑ (λ + a)^{−s})` (`zetaDet_eq_exp_neg_deriv_regCont`), for any
  continuation of the shifted series (`zetaDet_eq_exp_neg_deriv_of_eqOn`).
* `K3Atoms.VorosExample`, `K3Atoms.VorosExampleShift`, `K3Atoms.VorosExampleWKB`: a genuine
  infinite zero family on the two rays, `λ = (n + 1/2)^{4/5}` and its reflection, with
  `ζ_D(s) = (1 + ω^s)(2^{4s/5} − 1) ζ(4s/5)` (`ζ_D(0) = 0`, one pole at `5/4`); the complex
  Mellin transform of `logCanonProd`; the converse dictionary on this family by Mellin inversion
  and a line shift (`isLittleO_logCanonProd_exZero`:
  `logCanonProd(a) = b a^{5/4} − ζ_D(1) a + ζ_D′(0) + o(a^{−1/2})`); hence Theorems A and C and
  the leading-order `(H_WKB)` hold for `D = e^w Δ_ζ`, and every hypothesis of
  `det_log2_golden_of_lead` except Sibuya's `D(0)`, which fails (`exDet_zero_ne_sibuya`). Tau Ceti
  modules.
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
* `K3Atoms.LevinDensity`: the hypothesis of Lemma `lem:det-tworay` from Bohr–Sommerfeld
  quantization (Route α of Appendix `app:det`): moduli with `c t_k^ρ − k → μ` have regular
  density `c` (`RegularDensity.of_bohrSommerfeld`), and the lemma for two such families
  (`det_tworay_of_bohrSommerfeld`).
* `K3Atoms.StripContour`: the contour computations of Lemma `lem:det-strip` (the branch of
  `√Q₀`, the relative periods along edge walks between the turning points, the path from `i√a` to
  the negative axis), feeding the non-vanishing results of `K3Atoms.StripLemma`.
* `K3Atoms.Periods`, `K3Atoms.QuantumPeriods`: the `Z₂` and `Z₄` reductions of the quantum periods
  (eq. `eq:det-Z2red`) as exact identities of forms, integrated over closed paths.
* `K3Atoms.QuantumPeriodsHigher`: the quantum periods `Z₆, …, Z₁₆` on the symmetric slice
  `b = 0`: the Riccati recursion through `N₁₆`, Griffiths–Dwork certificates
  (`Z6_slice_certificate` … `Z16_slice_certificate`) and the period identities
  `∮ s₂ₖ = r a^{−e} ∮ dz/y` (odd `k`) or `r a^{−e} ∮ z dz/y` (even `k`) with exact rational `r`
  (`Z6_slice_period` … `Z16_slice_period`), giving the constants `K₂ₖ` of the paper exactly.
* `K3Atoms.RealPeriods`, `K3Atoms.PeriodLink`: explicit cycles and branches on the real three-root
  locus; the periods `A`, `B` as real integrals, eq. `eq:det-Z2red` in the paper's form, and
  `A = 2∂_b Z₀`, `B = 2∂_a Z₀`, and the total differential `dZ₀ = ½(B da + A db)`.
* `K3Atoms.GammaValues`, `K3Atoms.LegendrePeriods`, `K3Atoms.LemniscaticPeriods`: Beta and Gamma
  values (eq. `eq:det-D0`), Legendre's relation for the periods and eq. `eq:app-symp` (as an
  identity of 2-forms) on the real three-root locus, and the lemniscatic periods at `b = 0`.
* `K3Atoms.CentralCharge`: one central charge for the categorical and analytic pictures: the `A₂`
  BPS structure of [BrRH, §2] realised by the periods; `Z(γ)` is the classical period, additive on
  the lattice, and `dZ(γ) ∧ dZ(δ) = 2πi ⟨γ, δ⟩ da ∧ db` for every `(a, b)` with `Δ ≠ 0`
  (`central_charge_cubic`); on the slice `Z(γ₊) = β e^{3iπ/4} a^{5/4}`,
  `Z(γ₋) = −β e^{iπ/4} a^{5/4}`, `⟨γ₋, −γ₊⟩ = 1` (`slice_central_charge`).
* `K3Atoms.SliceBetaPeriods`: the cycle `γ₋` on the positive slice `b = 0`, `a > 0`, constructed
  by rotating the lemniscatic cycle `γ_A` (`z = i w`); `A(γ₋) = e^{−iπ/4} B(1/4,1/2) a^{−1/4}`,
  `B(γ₋) = −e^{iπ/4} B(3/4,1/2) a^{1/4}`, `Z₀(γ₋) = −e^{iπ/4} B(3/4,3/2) a^{5/4}`, and the exact
  constants `K₂, …, K₁₆` of `Z₂ₖ(γ₋)(a) = K₂ₖ a^{5/4−5k/2}` (`K2_eq` … `K16_eq`).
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
