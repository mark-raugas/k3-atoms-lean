# K3Atoms: Lean 4 formalization for arXiv:2608.12191v4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25664021.svg)](https://doi.org/10.5281/zenodo.25664021)

This repository accompanies

> M. Raugas, *K3 atoms of the cubic fourfold and the BPS structure of the Painlevé I determinant
> line*, [arXiv:2608.12191](https://arxiv.org/abs/2608.12191) (v4).

Release 4.0.0 is the version for arXiv v4. It holds the Lean 4 checks of the paper's exact
statements, the paper itself, and the scripts and certificates of its numerical and
computer-assisted claims. Release 4.1.0 has the same mathematical content, ported to the Lean
module system, and adds two registrations for the [Palomar registry](https://palomar-registry.org/)
(see "Palomar registrations" below).

| Folder | Contents | Licence |
|---|---|---|
| `K3Atoms/`, `K3Atoms.lean` | the Lean library (on Mathlib and Tau Ceti) | Apache-2.0 (`LICENSE`) |
| `vendor/quantum-topology/` | two vendored Lean files (library `QTVendor`) | Apache-2.0, their own notices |
| `papers/k3-atoms-v4.pdf` | the paper, arXiv:2608.12191v4, typeset with upright Re, Im (the text is that of arXiv v4) | (see arXiv) |
| `numerics/` | the paper's Python scripts, reference outputs, certificates and their checkers (the ancillary files of v4) | BSD 3-Clause (`numerics/LICENSE`) |
| `docs/` | results maps (`V4-RESULTS-MAP.md`, `V3-RESULTS-MAP.md`) and the GitHub Pages site | Apache-2.0 |
| `scripts/` | axiom check, results-map generators, generator of the quantum-period data | Apache-2.0 |
| `palomar/` | two Palomar registrations: Challenge and Solution files, Comparator configurations and `formalization.yaml` | Apache-2.0 |

Every theorem is checked by Lean's kernel. There is no `sorry`, and no axiom beyond Lean's
standard three (`propext`, `Classical.choice`, `Quot.sound`).

## What is formalized

Mathlib and Tau Ceti have no derived categories of coherent sheaves, semiorthogonal
decompositions, concrete stability conditions, zeta regularisation or Borel summation. Tau Ceti
adds stability conditions on triangulated categories with their topology, Hadamard factorization
and canonical products, and Laplace transforms along rays. The checks are therefore of three
kinds, as described in the paper (§1, "Formalization"):

* **Proved outright.** Algebraic identities and elementary arguments: the integer-alignment
  criterion, the `ℙ¹` class identities and binding criterion, the critical data, heart shifts,
  phase gaps and degenerate set of the solvable models, the centroid lemma, computations in the
  quantum rings of the cubics and the Chern-character computations, the pentagon identity, the
  apparent-singularity lemma and the Painlevé I flow, the period and determinant identities, the
  two-ray lemma with the parts of Levin's theory it uses, the monotonicity of the gap for the
  actual `K₀` and `I₀`, and the exact steps of the lemmas listed in the paper.
* **Proved in an abstract model** whose fields are the cited categorical inputs, taken as
  hypotheses: the relations between the sectoriality notions, orthogonal gluing, the entry
  criterion and entry theorem, the selection proposition, and, on Tau Ceti's stability
  conditions, the perturbation, reduction and natural-tail results. Each such module also builds
  a toy instance, so the hypotheses are consistent.
* **Conditional** on cited results taken as hypotheses: the determinant-line results, from the
  leading-order asymptotics, the value `D(0)` and the zero data, with the Liouville–Green steps
  that are formalized and those that are not listed in the paper.

The module docstrings say which kind each result is, what is taken as input, and what is not
formalized. `K3Atoms/ConjJumps.lean` **states** the conjecture of the Outlook (it is not proved),
with sanity lemmas.

## Results map

[`docs/V4-RESULTS-MAP.md`](docs/V4-RESULTS-MAP.md) lists, by section of v4, every label of v4
(and every unlabelled passage) that a Lean declaration is tied to, with the declarations, their
module, the status (*proved outright* or *hypotheses*) and a caveat where the Lean statement
differs from the printed one. The docstrings themselves carry `v3:` tags, such as
`v3: prop:krz-selection, l. 3366`, with the `\label` and the line of `main.tex` in the arXiv v3
source; [`docs/V3-RESULTS-MAP.md`](docs/V3-RESULTS-MAP.md) lists them by the lines of v3. v4
keeps the labels of the results it keeps from v3.

| Section of v4 | Main modules (`K3Atoms.*`) |
|---|---|
| §3 Conventions and preliminaries | `Sectoriality`, `SectorialityLemma`, `PhaseAlignment`, `Gluing`, `ExtExceptional`, `P1Classes`, `QuasiConvergence`, `UniformSplitting`, `LiftUniqueness` |
| §4 The projective line | `MirrorModels`, `P1Duality`, `GapMonotone`, `BesselK0*`, `EntryTime`, `ProdResonance`, `StabilityElementary` |
| §5 The product at resonance | `KunnethTables`, `ExtExceptional`, `ProdResonance`, `EntryTime`, `StabilityElementary` |
| §6 The perturbed resonance | `WallSplitting`, `SplittingTaylor`, `MirrorModels`, `KuzA2Lattice` |
| §7 The cubic fourfold | `Centroid`, `KrzSelection`, `CubicKTheory`, `NaturalSOD`, `NaturalSODModel`, `G3Inequalities`, `CYIndec`, `DualSlicing`, `GluedGeometric`, `QcPerturb`, `Reduction`, `NaturalTail`, `SingleMassScale`, `SimpleEigenvalue`, `CubicFourfoldBeilinson`, `CubicThreefoldTerminality`, `KuzA2Lattice`, `RotationSymmetry`, `StabilityElementary` |
| §8 The coupled case: `A₂`, the cubic oscillator, Painlevé I | `Pentagon`, `WKBAlgebra`, `QuantumPeriods`, `CentralCharge`, `ConjJumps`, `PainleveDictionary` |
| §9 The determinant line at `A₂` | `QuantumPeriods*`, `Periods`, `RealPeriods`, `PeriodLink`, `SliceBetaPeriods`, `HWKB*`, `SpecialValues`, `ZetaSign`, `DetAmbiguity`, `DetTwoRay`, `DetHadamard`, `ZetaReflection`, `DetZetaRes`, `DetTSystem`, `DetWinding`, the `Levin*` and `Voros*` modules, `PainleveDictionary` |
| §10 Outlook | `ConjJumps` (a statement), `DetStokesJump`, `DetThreeState` |
| App. A The resonant product in detail | `KunnethTables`, `WallSplitting`, `SplittingTaylor`, `MirrorModels`, `EntryTime` |
| App. B The determinant–period check | `GammaValues`, `LegendrePeriods`, `LegendreComplex`, `LegendreMonodromy`, `LemniscaticPeriods`, `LoopPeriods*`, `PeriodLink`, `Mathlib.BetaMellin` |
| App. C Liouville–Green asymptotics | the `DetLG*` modules, `DetTwoTerm`, `DetStokesJump`, `DetBorelStep`, `DetLeastTerm*`, `DetPositivityExact`, `DetBetaContiguous`, `DetDiscM`, `DetPhase`, `DetOffSlice`, `DetTwoTermOffSlice`, `DetStokesOffSlice`, `DetEffConst`, `DetTau0`, `DetEvalResidual`, the `DetCensus*` modules, `DetBohrSommerfeld` |

Fifty-seven modules build on [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (stability
conditions on triangulated categories with their topology and the action of the universal cover
of `GL⁺(2, ℝ)`; entire functions and canonical products; Laplace transforms along rays); the rest
of the library uses Mathlib only. `K3Atoms/Mathlib/` holds general results (Bessel functions,
Beta and Mellin integrals, complete elliptic integrals and Legendre's relation, path transport)
written as candidates for Mathlib.

A few modules that v4's modules import (`DetTwoTermOffSlice`, `DetStokesOffSlice`,
`DetThreeState`, `DetThreeStateAtlas`) also support the companion paper on the cubic oscillator,
which is in preparation; their docstrings say so.

## Changes in release 4.1.0

* Every Lean file, including the two vendored files, uses the Lean module system (`module`,
  `public import`, `@[expose] public section`), as the Palomar registry requires. No statement
  changed: a comparison of the declaration signatures with 4.0.0 finds no difference, and three
  proofs were adjusted for the module system.
* Mathlib is required by its Git URL, and Tau Ceti by the commit that the snapshot tag
  `main-2026-12-25` names; both pins are the same commits as in 4.0.0.
* New folder `palomar/` with two registrations (see "Palomar registrations").
* The GitHub Actions workflow is removed; the checks are run locally (see "Checking").

## Changes in release 4.0.0 (since release 3.1.0)

* Anchored to v4. The docstrings name the results of v4 by their labels; the `v3:` tags and the
  v3 results map are unchanged.
* New modules for the checks that v4 adds to those of release 3.1.0:
  `SimpleEigenvalue` (Lemma `lem:simple-asym`), `CubicFourfoldBeilinson`
  (Lemma `lem:Nx-resolution`, Proposition `prop:fourfold-obstruction`), `KuzA2Lattice`
  (Lemma `lem:zero-sector`, Remark `rem:coupled-preview`), `P1Duality` (Remark
  `rem:stokes-rays`), `SingleMassScale` and `CubicThreefoldTerminality` (Lemma
  `lem:single-scale`, Propositions `prop:fourfold-single-scale`, `prop:threefold-terminality`),
  `StabilityElementary` (the elementary steps of the stability-condition arguments),
  `PainleveDictionary` (§`subsec:det-divisor`), `DetLGTail` (Lemma `lem:lg-tail`),
  `DetEvalResidual` (Lemma `lem:ev-residual`), `DetDiscM` (Lemmas `lem:det-disc`, `lem:det-R`(c)),
  `DetPositivityExact` and `DetBetaContiguous` (Lemma `lem:lt-beta`), `DetPhase` (Lemma
  `lem:det-phase`, Proposition `prop:det-borel-b`), `DetZetaRes`, `DetLGOrder`
  (Theorem `thm:det-lg`(ii) at every order), `DetBorelStep` (the Borel–Laplace step of
  Theorem `thm:det-stokes`), `DetEffConst` and `DetTau0` (explicit constants), and the modules
  they import.
* The paper (`papers/`) and its numerics (`numerics/`) are now in the repository.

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

**As a dependency.** Another Lake project can require this one, pinned to a release tag:

    [[require]]
    name = "K3Atoms"
    git = "https://github.com/mark-raugas/k3-atoms-lean"
    rev = "<release tag>"

## Checking

**Axioms.**

    scripts/check_axioms.sh

builds the library, prints the axioms used by every declaration of `K3Atoms.*`, and ends with
`checked N declarations in K3Atoms.*: OK` (exit status 0), or lists the declarations that use
`sorryAx` or any other axiom (exit status 1).

**Paper references.** Download the TeX sources of v3 and v4 from
<https://arxiv.org/e-print/2608.12191v3> and <https://arxiv.org/e-print/2608.12191v4> (gzipped
tar archives) and extract their `main.tex`; their SHA-256 are
`ad511b62b562c3e3c7a4341d9312f3fff015d138153072fb994c818007dff80d` (v3) and
`c72c5951a735a668b86c02cea6dcc38a97d53c8a0e44146d87b007e1ae89c77f` (v4). Then

    python3 scripts/check_v3_refs.py v3/main.tex --map docs/V3-RESULTS-MAP.md
    python3 scripts/v4_results_map.py v4/main.tex --v3 v3/main.tex --map docs/V4-RESULTS-MAP.md

The first checks that every `v3:` tag names a label on the stated line (or a nonblank span of
lines) of v3; both regenerate the results maps.

There is no continuous integration: the build, the axiom check and the Palomar checks are run
locally before each release.

**Generated data.** The polynomial data of `K3Atoms/QuantumPeriods.lean` were produced by
`scripts/gen_qp_data.py` (sympy) and filled into `scripts/QuantumPeriods.lean.in` by
`scripts/fill_qp_template.py`; the instructions are at the top of `gen_qp_data.py`. Nothing
computed by sympy is trusted: Lean proves every identity.

## Palomar registrations

`palomar/` holds two registrations for the [Palomar registry](https://palomar-registry.org/). In
each, `Challenge.lean` states the results with definitions that use Mathlib only (its `sorry`s
are by design: it is the statement file), `Solution.lean` repeats those definitions verbatim and
proves the statements from `K3Atoms`, and `formalization.yaml` describes the registration.

| Folder | Results | Comparator configuration |
|---|---|---|
| `palomar/entry-time/` | Lemma 4.3 of v4: the exact entry time for `ℙ¹`, from the phase gap of `K₀(−w)/K₀(w)` along rays | `palomar/entry-time/comparator.json` |
| `palomar/two-ray/` | Lemma 9.8 of v4 (the two-ray indicator, eq. (9.15)), with Levin's single-ray theorem for `1 < ρ < 2` and his product theorem for completely regular growth | `palomar/two-ray/comparator.json` |

To check a registration, install [Comparator](https://github.com/leanprover/comparator) and its
checkers as its documentation describes, build, and run, for example,

    lake build
    lake comparator --config palomar/two-ray/comparator.json --paranoid

which ends with `Your solution is okay!`.

## Numerics

`numerics/` holds the code for the paper's numerical, symbolic and computer-assisted claims, with
reference outputs, the certificates and their checkers: the ancillary files of arXiv v4. See
`numerics/README.md` for the setup and the folder of each claim. Nothing in `K3Atoms/` relies on
them; where a Lean statement uses a certified value, it takes it as a hypothesis.

## Vendored files

`K3Atoms/ConjJumps.lean` imports two files from
[quantum-topology](https://github.com/formal-math-library/quantum-topology) (Borel summation and
Stokes constants), under the Apache License 2.0. They are in `vendor/quantum-topology/QTVendor/`
(library `QTVendor`), with that project's `LICENSE` and `NOTICE`; the changes made to them are
listed in `vendor/quantum-topology/VENDORED.md`. The axiom check covers `K3Atoms.*`.

## Related papers and repositories

This repository is for arXiv:2608.12191v4 only. The Lean of the follow-on paper, *Atoms of cubic
threefolds and fourfolds under blow-up* (in preparation), will be in its own repository,
[cubic-blowup-atoms-lean](https://github.com/mark-raugas/cubic-blowup-atoms-lean), which depends
on this one as a Lake package pinned to a release tag. The Lean of the companion paper on the
cubic oscillator (in preparation) will also have its own repository.

## Citation

Cite the paper, and for the code this repository.
Release 4.0.0 is [doi:10.5281/zenodo.25771546](https://doi.org/10.5281/zenodo.25771546).
Release 4.1.0 is [doi:10.5281/zenodo.25842383](https://doi.org/10.5281/zenodo.25842383).
All versions are [doi:10.5281/zenodo.25664021](https://doi.org/10.5281/zenodo.25664021).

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
      title     = {K3Atoms: Lean 4 formalization of arXiv:2608.12191v4},
      version   = {4.1.0},
      year      = {2026},
      publisher = {Zenodo},
      doi       = {10.5281/zenodo.25664021},
      url       = {https://github.com/mark-raugas/k3-atoms-lean}
    }

(The `doi` field above is the all-versions DOI; replace it with the version DOI of a release to
cite that release.)

## License

Copyright 2026 Mark Raugas.

The Lean code, scripts and documentation are licensed under the Apache License, Version 2.0
(`LICENSE`), the licence of Mathlib and Tau Ceti, so that results can move into those libraries.
The code in `numerics/` is licensed under the BSD 3-Clause License (`numerics/LICENSE`). The
paper in `papers/` is distributed on arXiv under the arXiv licence.

See `NOTICE`. The vendored files keep their own copyright and licence notices.
