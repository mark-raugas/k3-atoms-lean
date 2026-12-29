# cap-zeta1: certified ζ_D(1) and D(0)

The values of ζ_D(1) and D(0) in arXiv:2608.12191 (§9.3 after Proposition 9.11,
and eq. (9.16)). Status: done.

Uses the certified evaluator `../cap/dcert.py` (rigour notes `../cap/RIGOUR.md`):
one second-order a-jet of D at the exact point a = 0, i.e. Arb balls for D(0),
D′(0) and D″(0)/2.

## Files

| File | Content | Runtime (1 core) |
|---|---|---|
| `zeta1_cert.py` | computes the jet, writes `zeta1.json` (every ball as a decimal string printed outward by Arb, checked to contain the ball), then runs the checker; `--check FILE` verifies the claims from the stored balls alone | 31 s (prec 256, η target 10⁻²⁵, R = 146, 22 564 Taylor steps); `--quick` 4 s; `--check` < 1 s |
| `certs/zeta1.json` | the certificate of the run below | — |

```
python3 -m venv venv && ./venv/bin/pip install -r requirements.txt
./venv/bin/python zeta1_cert.py --out OUTDIR          # or --quick
./venv/bin/python zeta1_cert.py --check certs/zeta1.json
```

## Results (prec 256, WKB seed through s₄ at R = 146, η = 3.0×10⁻²⁶)

| Quantity | Certified enclosure |
|---|---|
| D(0) | [3.077683537175253402570291 ± 8.3×10⁻²⁵] + [1.000000000000000000000000 ± 5.3×10⁻²⁵] i; overlaps (1 + ω)·2e^{−iπ/10} = 4cos(π/5)e^{iπ/10} (relative distance ≤ 4.2×10⁻²⁵); \|D(0)\| overlaps 1 + √5 |
| y₀(0), y₀′(0) | overlap Γ(⅕)5^{1/5}/√(5π), Γ(−⅕)5^{−1/5}/√(5π) |
| W[y₀, y₁](0) | overlaps 2i e^{−iπ/5} |
| ζ_D(1) = D′(0)/D(0) | [−0.9426133489452946904370 ± 5.4×10⁻²³] + [−0.6848486854743137807023 ± 2.4×10⁻²³] i |
| e^{−iπ/5} ζ_D(1) | [−1.165134175795113931178 ± 1.6×10⁻²²] + [± 2.6×10⁻²³] i |
| Im ζ_D(1) / Re ζ_D(1) | [0.72654252800536088590 ± 4.6×10⁻²¹], overlaps tan(π/5) |
| D″(0) | [± 3.8×10⁻²²] + [3.9292938800361720141 ± 3.7×10⁻²⁰] i |

What is certified and what is not:

- ζ_D(1) = D′(0)/D(0) is Proposition 9.11 (κ₁ = 0); the script certifies
  the value of D′(0)/D(0).
- That ζ_D(1) lies on e^{iπ/5}ℝ is Lemma 9.7. A ball computation
  can only show consistency: the imaginary part of e^{−iπ/5}ζ_D(1) is a ball of radius
  2.6×10⁻²³ containing 0. Granted the lemma, ζ_D(1) = r e^{iπ/5} with
  r ∈ [−1.165134175795113931178 ± 1.6×10⁻²²].
- Likewise D″(0) ∈ iℝ (the reflection identity at second order) is only shown to
  be consistent.
- **Paper check.** The printed values of ζ_D(1), e^{−iπ/5}ζ_D(1) and the ratio
  0.7265425280… = tan(π/5) (to 20 digits) agree with these enclosures. The ratio
  0.72655 printed in v3 came from a finite difference and was not correctly rounded.

Environment: Python 3.12.3, python-flint 0.9.0 (FLINT 3.6.0), sympy 1.14.0;
AMD Ryzen 9 9950X3D, one core.


## Licence

BSD 3-Clause (SPDX header in each script). python-flint is MIT; the FLINT, GMP and
MPFR it bundles are LGPL-3.0-or-later.
