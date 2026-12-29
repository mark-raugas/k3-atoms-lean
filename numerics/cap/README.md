# cap: certified evaluator of the Painlevé I determinant D

This folder holds the certified ball-arithmetic evaluator of
D(a) = W[y₀, y₂](a) for y″ = (x³ + ax)y (b = 0, ħ = 1). It is used by the
computer-assisted proofs of arXiv:2608.12191.
It replaces an earlier proof of concept (PoC), not included here.

| File | Content |
|---|---|
| `RIGOUR.md` | The exact statements behind every step (Lemmas R1–R10), with proofs, and which of them are Lean-checkable algebra |
| `dcert.py` | The evaluator (importable). Provides `D_jet(a, order)` (Taylor jets D, D′, D″/2, … on a ball), `D_ball`, `y0_origin` and `selftest` |
| `requirements.txt` | python-flint 0.9.0 (bundles FLINT 3.6.0, GMP 6.3.0, MPFR 4.2.2), sympy 1.14.0, mpmath 1.3.0 |

## Rigour split

Every number that enters a statement is an Arb ball. Floating point only
chooses the seed point R, the step sizes, the WKB coordinate points, the
phases, the Newton iterates and the Krawczyk radii. A bad choice can only make
a certification fail. The lemma hypotheses (Re P > 0 on [R, ∞), q < 1/4,
nonvanishing denominators, θ < 1/2, exact step points) are asserted on balls.
A failure raises `CertError`.

## What changed relative to the PoC

The three caveats of the PoC are fixed.

1. **Olver constant.** It is replaced by a self-contained Volterra lemma
   (R2, R2′), so the Olver book is no longer cited.
   - The seed bound η = e^V − 1 with V ≤ (C/c) R^{−k−1/2}/(k+½) is computed
     entirely in Arb.
   - C ≥ sup |x^k r̃| and c ≤ inf |x^{−3/2} P| over x ≥ R and the a-ball come
     from the exactly factored residual F(u, t), with u = a/x² and t = x^{−5}.
     They use centred magnitude bounds on 16 sub-boxes (R3).
   - The interval [0, 1/R] is covered exactly. The PoC built it from rounded
     floats.
2. **Re P > 0 asserted.** Re(x^{−3/2}P) > 0 and |x^{−3/2}P| ≥ c > 0 are
   asserted on balls covering all x ≥ R and all a in the Cauchy disc.
3. **sup |P| in the jet seed.** It is now a ball enclosure of P(R, ·) on the
   Cauchy disc. The PoC used (1 + R^{−5}) for |1 + δ|, which was not proved.

Also changed:

- **Seed through s₄.** With R = 34–38, η = 1.6×10⁻¹⁸ to 8×10⁻¹⁸ for
  |a| ≤ 150 (PoC: s₂, R = 70, η = 2.6×10⁻¹⁴).
- **Jets of any order** (acb_series: D, D′, D″/2, …). The seed's
  a-derivatives are bounded by Cauchy estimates (R4). The Taylor tails are taken
  in the weighted l¹ norm of the jet algebra (R5).
- **Tail bug fixed.** The PoC took the window-5 maximum over the jet
  components rather than their norm, which could be up to 2× too small for
  first-order jets.
- **Adaptive step control.** The tail of each step is kept below η·2⁻²⁴.
  The default Taylor order is N = 80.

## Self-test (`python dcert.py --selftest`, prec 160)

| Test | Result |
|---|---|
| D(0) vs (1 + ω)·2e^{−iπ/10} = 4cos(π/5)e^{iπ/10} | 3.077683537175253 + 1.000000000000000i, relative radius 1.5×10⁻¹⁷, overlaps the exact value |
| y₀(0), y₀′(0) vs Γ(⅕)5^{1/5}/√(5π), Γ(−⅕)5^{−1/5}/√(5π) | contained, relative radii 3.9×10⁻¹⁸ and 5.9×10⁻¹⁸ |
| W[y₀, y₁] = 2ie^{−iπ/5} at a = 0, 2 + 3i, −6.25 | contained, relative radii 2.6×10⁻¹⁷ to 6.5×10⁻¹⁷ |
| reflection D(ω⁻¹ā) = −ω³ conj D(a) at a = 3 + i, −6.25, 10i, −20 + 5i | overlap, relative radii 3×10⁻¹⁷ to 1.1×10⁻¹⁵ |
| y₀(0, a), y₀′(0, a) at a = −149.128, seed radius R = 38 vs 56, at 300 bits | overlap (this test fails on the code before fix F1) |
| jets at a = 0 | ζ_D(1) = D′(0)/D(0) = −0.942613348945 − 0.684848685474i (relative radius 3×10⁻¹⁶); D″(0) = 3.92929388004i |

Runtime: 6 s for the full self-test and 4 s with `--quick`, on one core,
including about 3 s of SymPy set-up. One first-order jet of D costs about
0.3 s (430–600 Taylor steps).

Two further cross-checks were run but are not in the self-test. At three
points (near a₁, at −120.5 + 3i, at 40 + 70i), D and D′ overlap the PoC's
values and the s₂/R = 70 variant of this code.

## Use

```
python3 -m venv venv && ./venv/bin/pip install -r requirements.txt
./venv/bin/python dcert.py --selftest [--quick]
./venv/bin/python dcert.py --eval -6.2067943769 -2.29e-5 --order 2
```

From Python:

```
from flint import ctx, acb
import dcert
ctx.prec = 160
s, info = dcert.D_jet(acb(-6.2), order=1)
D, dD = dcert.cf(s)
```

## Results obtained with it

| Claim | Script | Result | Runtime |
|---|---|---|---|
| Maslov bound (§9.4), 3 ≤ n ≤ 79 | `../cap-maslov/zeros_cert.py`, `maslov_eval.py` | all 77 zeros certified (Krawczyk half-widths 1.8×10⁻¹⁷ to 1.6×10⁻¹⁶); max\|μₙ − ½\| = \|μ₃ − ½\|, with μ₃ − ½ ∈ [−3.59623×10⁻¹¹ ± 3.6×10⁻¹⁷]; \|μₙ − ½\| < 1.07×10⁻¹⁴ for n ≥ 5 and < 6.6×10⁻¹⁶ for n ≥ 10 | 148 CPU-s (10 s wall on 16 processes; 85 s on one) |
| −Im aₙ > 0 | same certificates | certified for n = 3, 4, 5 (−Im a₅ = 2.0×10⁻¹⁶ ± 2.6×10⁻¹⁷); for n ≥ 6 the disc contains the real axis | — |

Environment: Python 3.12.3, python-flint 0.9.0, sympy 1.14.0, AMD Ryzen 9
9950X3D. One process per zero; each process is single-threaded.

## Fixes after testing (2026-12-26)

One fatal bug (F1): J(R) was summed to k = 9, not
K = 80, because python-flint truncates series at `ctx.cap` = 10. The error
is the same factor e^{−ΔJ(a)} on y₀ and y₀′, so the zeros of D, and hence the Maslov bound,
were unaffected, but D *values* at large |a| were off by up to ~10⁻¹⁴
relative. Fixed; also a missing-certificate check (F2), `require` in place
of `assert` (F3) and the truncation wording (F4).

## Scope

- **Zero labels.** The label n of a certified zero (that no zero was missed)
  comes from the census (Theorem C.38; ../cap-effective/).
- **Trusted components.** These are Sibuya's theorem and Arb/FLINT. The exact
  WKB residual that the evaluator derives with SymPy is checked independently
  by ../certchain/residual_identity.py (exact polynomial arithmetic in FLINT;
  Lemma C.34 of the paper), so SymPy is not a trusted component.

## Not yet done / not rigorous

- **T-system check.** The T-system relation is not yet in the
  self-test.
- **Ball parameters.** With a ball parameter of radius r, D(X) still
  overestimates the true variation |D′| r several hundred times (measured
  about 400× near a₁ at r = 10⁻⁷: the dependency effect).
  This is harmless for Krawczyk, but the census (../cap-effective/) uses centred forms.

## Licence

BSD 3-Clause (SPDX header in each script). python-flint is MIT; the FLINT, GMP
and MPFR it bundles are LGPL-3.0-or-later.
