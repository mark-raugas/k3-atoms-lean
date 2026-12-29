# v3 numerics

Scripts for the numerical checks added in v3 of arXiv:2608.12191. They import
`../stokes_cubic.py` (the numba solver), so keep `v3/` inside the directory that
holds it. Run them from this directory with numpy, numba, scipy, sympy and
mpmath installed (tested with numpy 2.4.4, numba 0.64.0, scipy 1.17.1, sympy
1.14.0, mpmath 1.3.0). Every script has a docstring and a `--quick` mode.
Outputs go to `out/`.

| Script | What it does | Runtime (32-core workstation) |
|---|---|---|
| `dcore.py` | complex log D(a) on b = 0, with an error estimate from two independent integration paths. For \|arg A\| > 3π/4 it integrates along the real axis through the classically allowed region (off-axis rays lose all digits for \|a\| ≳ 100). Self-test: D(0) and accuracy up to \|a\| = 300. | 5 s |
| `wkb_periods.py` | the quantum periods Z_{2k}(γ₋), Z_{2k}(γ₂), k ≤ 8, on b = 0, from the Riccati recursion and 30-digit contour integrals; checks Z₂ and Z₄ against the closed forms. Run this first. | 4 s |
| `n1_zeros.py` | zeros of D to \|a\| = 150, argument-principle counts, Maslov constant, Nishitani sectors, WKB residuals along rays, the Stokes constant of the exponentially small term, the two-term transseries, and the growth-side fit | 2.3 min (20 threads) |
| `wall_map_v3.py` | wall map on 10 < \|a\| < 30 (default) or 14 < \|a\| < 22 (`--quick`). | 15 s |
| `n3_tronquee.py` | Painlevé I from the pole data t* = 2^{1/5} a_n, h = 0 (40 digits); the Sibuya-normalised Stokes multipliers C_k at the poles | 3.3 min (1 thread, of which 1.5 min is the sympy Laurent series) |
| `n3_validate.py` | checks the C_k normalisation of n3 against `dcore.py` and the rotation identity | 15 s |
| `figures/` | the three figures of v3: `fig_zeros.py` (zeros of D on b = 0, plotted from `out/n1_zeros.csv`), `fig_p1_gap.py` (the ℙ¹ phase gap g from the Bessel formula, mpmath at 30 digits), `fig_selection.py` (schematic of the ℙ¹×ℙ¹ gap plane; regions from the lemmas). Each has a docstring and a `--check` mode that prints the numbers quoted in the captions. They need matplotlib and a TeX installation (`text.usetex`); keep `figures/` inside `v3/`. | < 1 s, 30 s (36 s with `--check`), 6 s |

Reference outputs: `out/n1_zeros.txt`, `out/wall_map_10to30.txt`,
`out/wall_map_14to22.txt`, `out/n3_tronquee.txt`, `out/n3_validate.txt`,
`out/wkb_periods.txt`; CSV: `out/n1_zeros.csv` (zeros), `out/n1_rays.csv`
(residuals along rays).
