---
layout: home
title: Overview
---

This repository holds the Lean 4 formalization for the paper

> Mark Raugas, *K3 atoms of the cubic fourfold and the BPS structure of the Painlevé I
> determinant line*, [arXiv:2608.12191](https://arxiv.org/abs/2608.12191) (v3).

Archived on Zenodo: version `arxiv-v3`,
[doi:10.5281/zenodo.25664022](https://doi.org/10.5281/zenodo.25664022)
(all versions: [doi:10.5281/zenodo.25664021](https://doi.org/10.5281/zenodo.25664021)).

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

## Tied to the paper by line

Each Lean result that formalizes a statement of the paper ends its docstring with a tag such as
`v3: lem:gap-monotone, l. 1378`, giving the `\label` and the line of `main.tex` in the arXiv
v3 source (as replaced on 2026-12-27/28). The [results map](V3-RESULTS-MAP.html) lists every tagged declaration by section and
line, with a caveat where the Lean statement differs from the printed one. A script checks the
tags against the arXiv source.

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

The paper's Python numerics (numerical and symbolic checks, with reference outputs) are not in
this repository. They are in the paper's arXiv ancillary files, in the "Ancillary files" list on
[arXiv:2608.12191](https://arxiv.org/abs/2608.12191), licensed there under the BSD 3-Clause
License.

## License

The repository is licensed under the Apache License 2.0, the licence of Mathlib and Tau Ceti.
See the `LICENSE` and `NOTICE` files in the repository.
