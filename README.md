# K3Atoms: Lean 4 formalization for arXiv:2608.12191

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25664022.svg)](https://doi.org/10.5281/zenodo.25664022)

This repository accompanies

> M. Raugas, *K3 atoms of the cubic fourfold and the BPS structure of the Painlevé I determinant
> line*, [arXiv:2608.12191](https://arxiv.org/abs/2608.12191) (v3).

It holds the Lean 4 checks of exact statements of the paper (built on Mathlib and Tau Ceti), in
`K3Atoms/`. The paper's Python numerics (numerical and symbolic checks, with reference outputs)
are not here: they are in the paper's arXiv ancillary files (the "Ancillary files" list on
<https://arxiv.org/abs/2608.12191>), licensed there under the BSD 3-Clause License.

Every theorem is checked by Lean's kernel. There is no `sorry`, and no axiom beyond Lean's
standard three (`propext`, `Classical.choice`, `Quot.sound`).

## What is formalized

Mathlib has no stability conditions, no derived categories of coherent sheaves, no Bessel
function `K₀` and no zeta regularisation. Tau Ceti adds stability conditions on triangulated
categories, Hadamard factorization and canonical products, but no concrete stability condition.
The checks are therefore of three kinds, as described in the paper
(§1, "Formalization"):

* **Proved outright.** Algebraic identities and elementary arguments: the integer-alignment
  criterion, the `ℙ¹` class identities and binding criterion, the critical data, heart shifts,
  phase gaps and degenerate set of the solvable models, the centroid lemma, computations in the
  quantum rings of the cubics (their presentations are taken from the literature) and the
  Chern-character computations, the pentagon identity, the apparent-singularity
  lemma and the Painlevé I flow, the period and determinant identities of the determinant-line
  sections, the Künneth tables (given the cohomology of `O(n)` on `ℙ¹` and the Künneth formula),
  and the orders of the wall splitting (given smoothness of `τ₀`).
* **Proved in an abstract model** whose fields are the cited categorical inputs, taken as
  hypotheses: the relations between the sectoriality notions, orthogonal gluing, the entry
  criterion, the entry theorem (linear-rate form, and given the entry dictionary), the
  selection proposition with gluedness modelled as a glued heart with exact projections, the
  Serre-rotation step, and further lemmas (Calabi–Yau indecomposability, the dual stability
  condition, the glued-geometric lemma, uniform splitting). Each such module also builds a toy
  instance, so the hypotheses are consistent.
* **Conditional** on cited classical facts taken as hypotheses: the hypothesis `(H_WKB)` with the
  cited classical inputs for the determinant-line results. (The monotonicity of the gap, the exact
  entry time and the single wall at resonance are proved for the actual `K₀` and `I₀`
  (`BesselK0*`); `GapMonotone` also keeps the version on abstract inputs.)

The module docstrings say which kind each result is, what is taken as input, and what is not
formalized. `K3Atoms/ConjJumps.lean` **states** the conjecture of the Outlook (it is not proved),
with sanity lemmas.

## Results by paper section

Each paper-facing declaration ends its docstring with a tag such as
`v3: prop:krz-selection, l. 3366`: the `\label` and the line of `main.tex` in the arXiv v3
source. [`docs/V3-RESULTS-MAP.md`](docs/V3-RESULTS-MAP.md) lists every tagged declaration by
section and line, with a caveat column where the Lean statement differs from the printed one
(an input taken as a hypothesis, a weaker form).

| Section of the paper | Main modules (`K3Atoms.*`) |
|---|---|
| §3 Conventions and preliminaries | `Sectoriality`, `PhaseAlignment`, `SectorialityLemma`, `Gluing`, `ExtExceptional`, `P1Classes`, `LiftUniqueness`, `QuasiConvergence` |
| §4 The projective line | `MirrorModels`, `GapMonotone`, `BesselK0*`, `EntryTime`, `P1Classes`, `UniformSplitting` |
| §5 The product at resonance | `KunnethTables`, `EntryTime`, `ExtExceptional`, `UniformSplitting` |
| §6 The perturbed resonance | `WallSplitting`, `SplittingTaylor`, `MirrorModels` |
| §7 The cubic fourfold | `Centroid`, `KrzSelection`, `CubicKTheory`, `NaturalSOD`, `G3Inequalities`, `CYIndec`, `DualSlicing`, `GluedGeometric`, `Gluing`, `QuasiConvergence`, `QcPerturb`, `Reduction`, `NaturalTail` |
| §8 The coupled case: `A₂`, the cubic oscillator, Painlevé I | `Pentagon`, `WKBAlgebra`, `QuantumPeriods` |
| §9 The determinant line at `A₂` | `QuantumPeriods`, `Periods`, `RealPeriods`, `PeriodLink`, `HWKB`, `HWKBConsequences`, `SpecialValues`, `StripLemma`, `ZetaSign`, `WronskianConjugation`, `PainleveLaurent`, `GammaValues`, `DetAmbiguity`, `DetTwoRay`, `DetHadamard`, `ZetaReflection`, the `Levin*` modules, the `Voros*` modules, `HWKBVoros` and `HWKBVorosNoCont` |
| §10 Outlook | `ConjJumps` (a statement) |
| App. A The resonant product in detail | `KunnethTables`, `WallSplitting`, `SplittingTaylor`, `MirrorModels` |
| App. B The determinant–period check | `GammaValues`, `LegendrePeriods`, `LemniscaticPeriods`, `PeriodLink`, `Mathlib.BetaMellin` |

Thirty-seven modules build on [Tau Ceti](https://github.com/TauCetiProject/TauCeti), which
provides stability conditions on triangulated categories with their topology and the action of
the universal cover of `GL⁺(2, ℝ)`, and results on entire functions and canonical products:
`QuasiConvergence`, `QcPerturb`, `Reduction`, `NaturalTail` and `TauCeti.GL2PlusAction` (§§3, 7),
and in §9 `DetAmbiguity`, `DetHadamard`, `DetTwoRay`, the `Levin*` modules other than
`LevinSector`, the `Voros*` modules, the `DetLG*` modules other than `DetLGBeta`, and `HWKB`,
`HWKBConsequences`, `HWKBVoros` and `HWKBVorosNoCont` (through `DetHadamard`). The rest of the
library uses Mathlib only.

`K3Atoms/Mathlib/` holds general results (Beta and Mellin integrals, complete elliptic integrals
and Legendre's relation) written as candidates for Mathlib. The results map also lists the
declarations that go beyond the printed text.

## Building

Install Lean with [elan](https://github.com/leanprover/elan). The toolchain (`lean-toolchain`),
[Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) (`lake-manifest.json`) are pinned; the
Mathlib commit and toolchain are those of the pinned Tau Ceti snapshot, so both projects'
prebuilt caches apply. Then

    lake exe cache get                  # clone the dependencies, download prebuilt Mathlib
    lake cache get --package=TauCeti    # download prebuilt Tau Ceti (rerun if it exits with an error)
    lake build K3Atoms

**Download size.** This is large. Mathlib with its prebuilt files takes about 8 GB in
`.lake/packages`; the Tau Ceti clone about 1.8 GB, and its prebuilt files (all of Tau Ceti,
although K3Atoms imports only a few of its modules) about 3.7 GB more in Lake's cache under
`~/.elan`. Plan for some 15 GB of disk. Without the two cache steps, `lake build` compiles
Mathlib and the imported part of Tau Ceti from source, which takes hours.

## Checking

**Axioms.**

    scripts/check_axioms.sh

builds the library, prints the axioms used by every declaration of `K3Atoms.*`, and ends with
`checked N declarations in K3Atoms.*: OK` (exit status 0), or lists the declarations that use
`sorryAx` or any other axiom (exit status 1).

**Paper references.** The paper is at <https://arxiv.org/abs/2608.12191v3>. Download its TeX
source from <https://arxiv.org/e-print/2608.12191v3> (a gzipped tar archive), extract `main.tex`,
optionally check that its SHA-256 is
`ad511b62b562c3e3c7a4341d9312f3fff015d138153072fb994c818007dff80d`, and run

    python3 scripts/check_v3_refs.py path/to/main.tex

It checks that every `v3:` tag names a label on the stated line (or a nonblank span of lines),
and with `--map docs/V3-RESULTS-MAP.md` regenerates the results map.
(The tags refer to v3 as replaced on 2026-12-27/28, the text announced on arXiv. Earlier
uploads of v3, with `main.tex` SHA-256 `da58b9c9…9582a`, `f8f11a4c…0518` and
`d4de354e…a311`, have other line numbers: among other changes, the replacement proves the WKB
asymptotics that the earlier uploads took as the hypothesis (H_WKB), Theorem `thm:det-lg`.)

The continuous-integration workflow (`.github/workflows/ci.yml`) fetches both caches, builds the
library and runs the axiom check.

**Generated data.** The polynomial data of `K3Atoms/QuantumPeriods.lean` were produced by
`scripts/gen_qp_data.py` (sympy) and filled into `scripts/QuantumPeriods.lean.in` by
`scripts/fill_qp_template.py`; the instructions are at the top of `gen_qp_data.py`. Nothing
computed by sympy is trusted: Lean proves every identity.

## Numerics

The paper's Python scripts for its numerical and symbolic checks, with reference outputs, are in
its arXiv ancillary files (the "Ancillary files" list on <https://arxiv.org/abs/2608.12191>),
licensed there under the BSD 3-Clause License. Nothing in `K3Atoms/` relies on them.

## Vendored files

`K3Atoms/ConjJumps.lean` imports two files from
[quantum-topology](https://github.com/formal-math-library/quantum-topology) (Borel summation and
Stokes constants), under the Apache License 2.0. They are in `vendor/quantum-topology/QTVendor/`
(library `QTVendor`), with that project's `LICENSE` and `NOTICE`; the changes made to them are
listed in `vendor/quantum-topology/VENDORED.md`. The axiom check covers `K3Atoms.*`.

## Changes on `main` since `arxiv-v3`

Not yet released; the next release comes with the published version of the paper.

* Lemma `lem:det-tworay` and Remark `rem:det-oneray` are proved with no cited inputs. Levin's
  single-ray theorem on the zero ray (`LevinSector`, `LevinIndicator`: Phragmén–Lindelöf in a
  sector, ρ-trigonometric convexity and continuity of indicators) and near it (`LevinCartan`,
  `LevinNear`: the Boutroux–Cartan lemma, `C₀`-sets), and the product theorem for completely
  regular growth (`LevinProduct`), are proved, so the hypothesis structure
  `K3Atoms.DetTwoRay.LevinInputs` is removed.
* Renamed, without the `LevinInputs` argument: `LevinInputs.single_ray` → `single_ray`,
  `LevinInputs.det_tworay` → `det_tworay`, `LevinInputs.det_tworay_values` →
  `det_tworay_values`, `LevinInputs.oneray` → `oneray` (all in `K3Atoms.DetTwoRay`).
* The Hadamard factorisation eq:det-kappa, with `Δ_ζ` Voros's product eq:det-zetanorm
  (`DetHadamard`), and the reflection eq:det-zeta-refl of `ζ_D` (`ZetaReflection`) are derived
  from the zero family, together with the regularity of `ζ_D` at `0`. The determinant data are
  split accordingly: `DetDataCore`/`DetAsympCore` extend `DetDataBase`/`DetAsympBase`, the fields
  `zeta_hasDerivAt`, `zeta_refl`, `zeta_refl_one` sit in `DetData`/`DetAsymp`, and the
  constructors `…Base.ofZeroData`, `…Core.ofZeros` (which now takes `ζ'₀ = deriv ζ 0`) and
  `…Base.ofZeroFamily` derive these fields.
* The Voros–Mellin dictionary (`VorosKernel`, `VorosSum`, `VorosMellin`, `VorosDictionary`): a
  canonical large-`a` expansion of `log Δ_ζ` forces regularity of `ζ_D` at `1` and determines
  `ζ_D(0)`, `ζ_D(1)` and `ζ_D'(0)`. It replaces Voros's canonical expansion as an input
  (`HWKBVoros`). The continuation of `ζ_D` past `s = 1` and `s = 0` is an output
  (`VorosContinuation`, `HWKBVorosNoCont`), and the zeta-regularised form of eq:det-zetanorm is
  proved on the positive axis (`VorosZetaReg`).
* (H_WKB) is needed only at leading order (`WKBLead`): `det_log2_golden_of_lead` proves
  eq:det-zeta0, Proposition `prop:det-log2`, eq:det-zeta-real and Corollary `cor:det-golden` from
  the zero family, `D` entire of order `< 2` with those zeros, Sibuya's value `D(0)` and
  `WKBLead`. The all-orders versions are corollaries.
* These hypotheses are consistent (`VorosExample`, `VorosExampleShift`, `VorosExampleWKB`): for
  the zeros `(n + 1/2)^{4/5}` and their reflections, `ζ_D(s) = (1 + ω^s)(2^{4s/5} − 1) ζ(4s/5)`,
  the expansion of `log Δ_ζ` follows by Mellin inversion and a line shift, and `e^w Δ_ζ` with
  `|e^w| = 2` satisfies every hypothesis of `det_log2_golden_of_lead` except Sibuya's `D(0)`
  (`exDet_hypotheses_lead`), which fails for it (`exDet_zero_ne_sibuya`): it gives
  `ζ_D′(0) = −(4/5) log 2`.
* `WKBLead` is derived from the Liouville–Green proof of the journal version (Theorem
  `thm:det-lg`, App. `app:det-lg`). Olver's Liouville–Green theorem for an integrable
  perturbation is proved (`DetLGVolterra`, `volterraLG`), with the uniqueness of the recessive
  solutions (`DetLGUnique`), the scaling and the Liouville transformation (`DetLGLiouville`), the
  Beta value of the constant `−C = e^{−3iπ/4}β` (`DetLGBeta`) and the error estimate (`DetLG`);
  the sector condition on the zeros is derived (`DetLGSector`). `det_log2_golden_of_liouvilleData`
  (`DetLGStrip`) proves the results above from the zero family, the order bound, Sibuya's `D(0)`
  and `LiouvilleData D`: the strip, its trajectory and the limits at its ends, the contour
  identity of Step 5 and Sibuya's asymptotics along the trajectory.
* Corollary `cor:det-golden` is split as in the journal version: `e^{−ζ_D′(0)} = φ` with no zero
  sector (`det_golden_re`), and `ζ_D′(0) = −log φ` given the sign of the imaginary parts
  (`det_golden_of_im`).
* The exact constants `K₂ₖ`, `k ≤ 8` (`QuantumPeriodsHigher`), and the periods of `γ₋` as Beta
  values with `K₂ₖ` as explicit complex numbers (`SliceBetaPeriods`).
* Bohr–Sommerfeld zeros have a regular angular density (`LevinDensity`,
  `det_tworay_of_bohrSommerfeld`).
* A central charge for the `A₂` BPS structure from the periods of the cubic
  (`CentralCharge`: `central_charge_cubic`, `slice_central_charge`).
* Periods of arbitrary loops on `y² = Q` without the fundamental group (`LoopPeriods*`): for a
  good cut direction (`exists_goodDir`), every lifted loop crossing the cuts transversally has
  period vector `(∮dz/y, ∮z dz/y)` in the `ℤ`-span of the periods of two pair cycles
  (`exists_dir_periodVector`); the pair circles are such loops (`pairCycle_period_eq`). Loops
  not in general position with respect to the cuts are not covered.

The line tags still refer to the arXiv v3 source; no anchor moved.

## Citation

Cite the paper, and for the code this repository: version `arxiv-v3` is
[doi:10.5281/zenodo.25664022](https://doi.org/10.5281/zenodo.25664022); all versions are
[doi:10.5281/zenodo.25664021](https://doi.org/10.5281/zenodo.25664021).

    @article{Raugas:2608.12191,
      author        = {Mark Raugas},
      title         = {K3 atoms of the cubic fourfold and the BPS structure of the
                       Painlev\'e I determinant line},
      eprint        = {2608.12191},
      archivePrefix = {arXiv},
      year          = {2026}
    }

    @software{K3AtomsLean,
      author    = {Mark Raugas},
      title     = {K3Atoms: Lean 4 formalization of arXiv:2608.12191},
      version   = {arxiv-v3},
      year      = {2026},
      publisher = {Zenodo},
      doi       = {10.5281/zenodo.25664022},
      url       = {https://github.com/mark-raugas/k3-atoms-lean}
    }

## License

Copyright 2026 Mark Raugas.

This repository is licensed under the Apache License, Version 2.0 (`LICENSE`), the licence of
Mathlib and Tau Ceti, so that results can move into those libraries.

See `NOTICE`. The vendored files keep their own copyright and licence notices.
