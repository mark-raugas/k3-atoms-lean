---
layout: home
title: Overview
---

This repository holds the Lean 4 formalization for the paper

> Mark Raugas, *K3 atoms of the cubic fourfold and the BPS structure of the Painlevé I
> determinant line*, [arXiv:2608.12191](https://arxiv.org/abs/2608.12191) (v4).

Release 4.0.0 accompanies arXiv v4. Besides the Lean, it contains the paper itself
(`papers/k3-atoms-v4.pdf`, typeset with upright Re, Im; the text is that of arXiv v4) and the scripts and certificates of its numerical and
computer-assisted claims (`numerics/`, BSD 3-Clause), the paper's ancillary files.
Release 4.1.0 has the same content, ported to the Lean module system, with two registrations
for the [Palomar registry](https://palomar-registry.org/) (`palomar/`).

Archived on Zenodo: release 4.0.0 is
[doi:10.5281/zenodo.25771546](https://doi.org/10.5281/zenodo.25771546); release 4.1.0 is
[doi:10.5281/zenodo.25842383](https://doi.org/10.5281/zenodo.25842383); all versions:
[doi:10.5281/zenodo.25664021](https://doi.org/10.5281/zenodo.25664021).

The source code is on [GitHub](https://github.com/mark-raugas/k3-atoms-lean).

## The work

The paper studies the Kuznetsov component of a cubic fourfold, the "K3 atom", through the
stability conditions on its derived category, and it builds an analytic model of the same BPS
structure from the cubic oscillator and the Painlevé I equation. An informal account is in the
blog post [K3 Atoms and the Painlevé I Determinant Line](https://morphism.io/writing/k3-atoms.html).

A second paper, on quantum error-correcting codes built from the protected operators of quiver
gauge theories, is [arXiv:2612.38381](https://arxiv.org/abs/2612.38381). Its blog post is
[Quantum Error Correction in Quiver Gauge Theories](https://morphism.io/writing/quiver-codes.html).
This repository contains the Lean for the first paper only.

## v4 and the papers that follow it

Version 4 of the paper corrects and extends v3, and it lists in
its Formalization paragraph which of its statements are checked here and how. Release 4.0.0
adds the modules for the checks that v4 lists as new since release 3.1.0.

Two papers continue the work, each with its own Lean repository:

- *Atoms of cubic threefolds and fourfolds under blow-up* (in preparation) proves the selection
  rule for the blow-ups of a cubic fourfold at a point and along a line, along a plane when the
  fourfold is very general among the cubics containing one, and for the blow-up of a cubic
  threefold at a point. Its Lean will be in
  [cubic-blowup-atoms-lean](https://github.com/mark-raugas/cubic-blowup-atoms-lean), which
  depends on this repository as a Lake package pinned to a release tag, so it can use every
  result here.
- A companion paper on the cubic oscillator (in preparation) continues the study of the
  cubic oscillator and its determinant line. Its Lean will also have its own repository. A few
  modules here, imported by the v4 modules, already support it.

## What is checked

Every Lean theorem here is checked by Lean's kernel. There is no `sorry`, and no axiom beyond
Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). The code builds on
[Mathlib](https://github.com/leanprover-community/mathlib4) and on
[Tau Ceti](https://github.com/TauCetiProject/TauCeti), a Lean library for research-level
mathematics.

Some of the mathematics the paper uses is not yet in either library. A result is therefore one
of three kinds:

- **Proved outright**, from the libraries alone.
- **Proved in a model**, where results from the literature that the libraries do not contain
  are fields of a named hypothesis structure. Each such module also builds an instance of the
  structure, so the hypotheses are consistent.
- **Conditional** on named classical facts, again stated as hypotheses, never as axioms.

The docstring of each module says which kind each result is and what it takes as input.

## Tied to the paper

The [v4 results map](V4-RESULTS-MAP.html) lists, section by section of v4, the labels of the
paper that Lean declarations are tied to, with the status of each (*proved outright*, or with
*hypotheses*) and a caveat where the Lean statement differs from the printed one.

Each Lean result that formalizes a statement of the paper ends its docstring with a tag such as
`v3: lem:gap-monotone, l. 1378`, giving the `\label` and the line of `main.tex` in the arXiv
v3 source; v4 keeps these labels. The [v3 results map](V3-RESULTS-MAP.html) lists every tagged
declaration by section and line of v3. Scripts check the tags against the arXiv sources and
regenerate both maps.

## Building the Lean

You need [elan](https://github.com/leanprover/elan), the Lean toolchain manager. The repository
pins the Lean version (`lean-toolchain`), Mathlib and Tau Ceti (`lakefile.toml`,
`lake-manifest.json`), so elan installs the right Lean automatically.

```
git clone https://github.com/mark-raugas/k3-atoms-lean
cd k3-atoms-lean
lake exe cache get                  # prebuilt Mathlib
lake cache get --package=TauCeti    # prebuilt Tau Ceti
lake build
```

The two cache commands download prebuilt libraries instead of compiling them, in a few minutes
on a fast connection. If the Tau Ceti command exits with an error after downloading, run it
again. Plan for about 15 GB of disk: about 8 GB for Mathlib, 1.8 GB for the Tau Ceti sources,
and 3.7 GB of prebuilt Tau Ceti files under `~/.elan`. Without the caches, `lake build`
compiles Mathlib and Tau Ceti from source, which takes hours.

To check that no unexpected axioms are used:

```
bash scripts/check_axioms.sh
```

## Numerics

The folder `numerics/` holds the paper's Python scripts for its numerical, symbolic and
computer-assisted claims, with reference outputs, certificates and their checkers; they are also
the ancillary files of arXiv v4. Its README explains the setup and which folder checks which
claim.

## License

The Lean code is licensed under the Apache License 2.0, the licence of Mathlib and Tau Ceti, and
the numerics under the BSD 3-Clause License; the paper is distributed on arXiv under the arXiv
licence. See the `LICENSE` and
`NOTICE` files in the repository.
