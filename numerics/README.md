# Numerics

This directory holds the Python scripts for the numerical and symbolic checks in

> M. Raugas, *K3 atoms of the cubic fourfold and the BPS structure of the
> Painlevé I determinant line*, arXiv:2608.12191.

Section numbers below refer to the paper. The checks added in v3 are in
`v3/`; see `v3/README.md`. The computer-assisted lemmas added in v4 are checked
in `disc-M/` and `certchain/`.

## Setup

```
python3 -m venv venv
./venv/bin/pip install -r requirements.txt
```

The scripts need numpy, scipy, sympy and numba, and those in `v3/` also need
mpmath and (for the figures) matplotlib and a TeX installation. They were run
with numpy 2.4.4, scipy 1.17.1, sympy 1.14.0 and numba 0.64.0.

The ODE solves in `stokes_cubic.py` are compiled with numba. The integrator
is DOP853 with scipy's Butcher tableau and scipy's step-size control, so it
takes the same steps as `scipy.integrate.solve_ivp(method='DOP853')`.
Independent solves (grid points, Newton seeds) run
in parallel threads. `--threads N` sets the number of threads; the default is
all cores (or the `NUMBA_NUM_THREADS` environment variable).

The first run compiles the code, which takes a few seconds; numba caches the
compiled code in `__pycache__/`, and later runs start at once. Runtimes below
are for a 32-core machine with the cache warm.

## Scripts

| Script | What it checks | Paper | Runtime |
|---|---|---|---|
| `gd_reduce.py` | Griffiths–Dwork reduction of the second WKB form to the basis dx/y, x dx/y, giving the coefficients of eq. (9.2). With `--z4`, it gives the reduction of Z₄. | §9.1, §9.4 | seconds |
| `verify_z2.py` | Two symbolic checks: the identity Z₂ = (1/24){log Δ, Z₀} of eq. (9.3), and that the operator annihilates Δ. A contour-integration check of eq. (9.2) at a generic point (a, b), and the b = 0 landmark values Z₀ = β = B(3/4, 3/2) and A = B(1/4, 1/2). | §9.1 | seconds |
| `stokes_cubic.py` | Sibuya solutions of y'' = (x³ + a x) y and the lateral determinant D(a) = W[y₀, y₂]. With `--quick`, it runs only the validation against the Bessel closed form at a = 0, Sibuya's Wronskian W[y₀, y₁] = 2i e^{-iπ/5}, and independence of the cutoff radius (all to about 1e-12). | §9.4 | 2–6 s |
| `wall_map_multicore.py` | Zero walls of D(a, 0): sector zero counts by the argument principle, the indicator h(θ) and its corner jumps, and Newton-polished zeros, compared with the Levin density law. `--threads N` sets the number of threads (`--procs N` is accepted too); `--fast` runs the annulus 10 < \|a\| < 30 on a 480 × 48 grid. | §9.5 | about 2 s |

`wall_map_multicore.py` and the scripts in `v3/` import `stokes_cubic.py`, so
keep it in this directory.

Not shipped:

- `divisor_check.py` (v2): not shipped in v3, because the claim it checked was
  withdrawn.

## Reference output

| File | Run |
|---|---|
| `wall-out.txt` | Wall map on the annulus 14 < \|a\| < 22: 240 angular points, 16 radial points per line, from an earlier single-process version of `wall_map_multicore.py`. |
| `wall-map-14to22-360x23-16proc.out` | Wall map on the annulus 14 < \|a\| < 22: 360 angular points, 23 radial points per line, 16 processes (earlier scipy version; the numba version reproduces it). Its wall report gives ρ·d_c = 1.1978 on the resonance ray, against ρβ = 1.19814. |

## Computer-assisted proofs and analytic checks (Appendix C)

Each folder has its own README with the claim it certifies, the run, and how to check it.

- `cap/` — certified evaluator of the determinant (`dcert.py`, Arb via python-flint), rigour notes.
- `cap-maslov/` — Krawczyk certificates of the zeros n = 3…79 and the Maslov bound; exact K₂ₖ.
- `cap-effective/` — certified V, the explicit zero localisation for |a| ≥ ρ₀ and the
  small-circle count: certificates and `checker.py` for the census theorem.
- `cap-zeta1/` — certified D(0) and ζ_D(1).
- `cap-trunc/` — certified bound for the truncated quantum period on 20 ≤ a ≤ 200, and the
  certified argument enclosure on [0, 20] used for condition (W).
- `u1-tsystem/` — numerical checks of the A₂ T-system and the two-term formula; reference
  output `argcount.out`.
- `stokes-ray/` — K₂ₖ to k = 80, the large-order check and the Padé–Borel lateral sums on the
  Stokes ray.
- `least-term/` — the least-term remainder on the ray: terminant formula against the evaluator,
  range scan, exact positivity of the coefficients. Reference outputs: `exact_positivity_120.out`
  (`exact_positivity.py`: q_k > 0 for k ≤ 120, and the agreement with `../stokes-ray/k2k.txt`),
  `ray_dcore.out`, `range_scan.out`, `infimum_scan.out`, `nearby.out`.
- `bne0-partial/` — an independent mpmath evaluator for b ≠ 0 and the scans of the region off
  the slice.

- `disc-M/` — Lemma C.29 (the disc in the set M) and the value of A_+ at 0.2; the printed
  η(r) of Lemma C.29(b) come from `disc-M/eta/eta_disc.py`.
- `certchain/` — Lemma C.34 (residual identity of the evaluator) and Lemma C.35 (the
  tails of the trajectory in Lemma C.36).
