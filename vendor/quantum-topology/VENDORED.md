# Vendored files from quantum-topology

- Source: https://github.com/formal-math-library/quantum-topology
- Commit: `4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf`
- Written for Lean/Mathlib v4.33.1; here built with Lean v4.38.0-rc2 and Mathlib commit
  `3b556f81` (the pins of TauCeti's `main-2026-12-25` snapshot; before 2026-12-26: Lean/Mathlib
  v4.37.1, Mathlib commit `58f6e1ab`), as the `QTVendor` library of this repository
  (`lakefile.toml`, `srcDir = "vendor/quantum-topology"`).
- Licence: Apache License 2.0, copyright 2026 Anthropic PBC. See `LICENSE` and `NOTICE` in this
  directory, copied unchanged from the repository root at that commit. Neither file is listed in
  the upstream `ATTRIBUTION.md` (material adapted from Mathlib).
- Vendored: 2026-12-25.
- Used by: `K3Atoms/ConjJumps.lean` (statement of Conjecture `conj:jumps` of arXiv:2608.12191).

## Files

| Here | Upstream |
|---|---|
| `QTVendor/Analysis/BorelSummation.lean` | `library/Canon/Analysis/BorelSummation.lean` |
| `QTVendor/KnotResurgence/Stokes.lean` | `library/Canon/KnotResurgence/Stokes.lean` |
| `LICENSE` | `LICENSE` |
| `NOTICE` | `NOTICE` |

## Changes (Apache-2.0 §4(b))

The files built on v4.37.1, and again on v4.38.0-rc2 / Mathlib `3b556f81` (2026-12-26), without
any change to their Lean content: no Mathlib name had moved
for these declarations, and no vendored declaration name clashes with a Mathlib declaration
(the build would fail on a clash). No definition was renamed or altered. The complete list of
changes, checked by `diff` against the upstream files at the commit above (item 3, the
conversion to Lean modules, was made on 2026-12-31 for the Palomar registry, whose rules require
every Lean source file to use the module system):

1. `QTVendor/Analysis/BorelSummation.lean`: one line inserted before line 1, the comment
   `-- Vendored from github.com/formal-math-library/quantum-topology @ 4934c65b, library/Canon/Analysis/BorelSummation.lean (Apache-2.0, see ../../LICENSE, ../../NOTICE); MODIFIED by ResearchLean, see VENDORED.md.`
   The rest of the file is byte-identical to upstream, apart from item 3.
2. `QTVendor/KnotResurgence/Stokes.lean`:
   - one line inserted before line 1, the analogous comment naming
     `library/Canon/KnotResurgence/Stokes.lean`;
   - upstream line 4, `import Canon.Analysis.BorelSummation`, now reads
     `import QTVendor.Analysis.BorelSummation` (module path renamed with the directory).
   The rest of the file is byte-identical to upstream, apart from item 3.
3. Both files: converted to Lean modules, following Mathlib's convention. The line `module` and a
   blank line are inserted before the first `import`; every `import` reads `public import`; and
   the line `@[expose] public section`, set off by blank lines, is inserted after the module
   docstring (`/-! … -/`). No declaration, statement, definition body or docstring is changed.

## Notes

- The docstrings refer to upstream declarations that are not vendored (for example
  `PowerSeries.hasLateralLimit_iff_eq_lateralSum`,
  `Resurgence.ExponentialFamily.IsStokesData.hasHalfPlaneJump`,
  `FurtherNotions.FigureEightSeries.exists_isGaloisFamily`). Those results are in the upstream
  repository, not here; nothing in this repository uses them.
- The vendored files contain only definitions (no theorems). The uniqueness of Borel sums and the
  passage from the sector form (`HasUpperLateralBorelSum`) to the limit form (`HasLateralLimit`)
  used by `K3Atoms.ConjJumps` are proved there, in `K3Atoms`, not in the vendored files.
- To update: copy the two files from a newer upstream commit, reapply the changes above (all
  three items), rebuild
  `lake build QTVendor`, and update this file.
