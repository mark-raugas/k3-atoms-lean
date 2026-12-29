# cap-maslov: computer-assisted proof of the Maslov bound

The Maslov bound of arXiv:2608.12191 (§9.4): the resonance zeros aₙ of
D(a) = W[y₀, y₂](a) on b = 0 satisfy |Z(γ₂, ħ)|(|aₙ|) = 2π(n + μₙ), with the
quantum period summed through Z₁₆, and
|μₙ − ½| ≤ 4×10⁻¹¹ for 3 ≤ n ≤ 79. Status: done for 3 ≤ n ≤ 79. All 77 zero discs are
certified with the evaluator `../cap/dcert.py` (rigour notes in
`../cap/RIGOUR.md`), which fixes the caveats of an earlier proof of concept.
The label n of each disc (no zeros missed) comes from
the census (Theorem C.38).

## Files

| Script | What it does | Runtime (1 core) |
|---|---|---|
| `k2k_gamma2.py` | exact K₂ₖ(γ₂), k ≤ 8, as rationals × B(¼,½) or B(¾,½); checks positivity, the rotation identity K₂ₖ(γ₂) = e^{iπ(5/4−5k/2)} K₂ₖ(γ₋), agreement with the 25-digit contour integrals of the v3 numerics, and the threshold r_dec = 8.282… above which the nine terms decrease | < 1 s |
| `maslov_eval.py` | ball evaluation of μₙ − ½ for a ball enclosing aₙ; `--dry-run` uses the double-precision zeros of the v3 numerics, `--certs DIR` the certificates of `zeros_cert.py` | < 1 s |
| `zeros_cert.py` | Krawczyk discs for the aₙ (Newton with certified jets from `../cap/dcert.py`, then one Krawczyk test); writes `zero_n<n>.json` | ≈ 1.3 s per zero (+3 s SymPy set-up per process) |

## Running

```
python3 -m venv venv && ./venv/bin/pip install -r requirements.txt
./venv/bin/python k2k_gamma2.py
./venv/bin/python maslov_eval.py --dry-run --csv ../v3/out/n1_zeros.csv
./venv/bin/python zeros_cert.py --csv ../v3/out/n1_zeros.csv --n 3-79 --threads 16 --out OUTDIR
./venv/bin/python maslov_eval.py --certs OUTDIR
```

`zeros_cert.py --quick --csv ../v3/out/n1_zeros.csv --out OUTDIR` certifies a₃ only (about 4 s). The
seeds are the double-precision zeros in the zero list written by `../v3/n1_zeros.py`
(`out/n1_zeros.csv`, shipped in `../v3/out/`; pass it with `--csv`, paths relative to this folder), so no new floating-point search code is
needed. A wrong seed can only make a test fail. `--threads` is capped at 16.
`out/` is gitignored; write large runs outside the repository.

## Exact constants

The Griffiths–Dwork period identities on b = 0 (machine-checked for every a ≠ 0 and
every closed path; K3Atoms.QuantumPeriodsHigher and QuantumPeriods) give
Z₂ₖ(γ)(a) = r_k a^{−e_k} A(γ) (k odd) or r_k a^{−e_k} B(γ) (k even). At a = −1 the
cycle γ₂ is twice [0, 1] with y = i√(x − x³) (orientation from Z₀(γ₂) = iβ), so
A(γ₂) = −iB(¼,½) and B(γ₂) = −iB(¾,½). Hence K₂ₖ(γ₂) = i c_k with

c_k = (−1)^{e_k+1} r_k B(¼,½) (k odd), (−1)^{e_k+1} r_k B(¾,½) (k even), c₀ = β,

and all c_k > 0, so |Σ_{k≤8} Z₂ₖ(γ₂)|(r) = Σ c_k r^{5/4−5k/2} exactly.

## The truncation after Z₁₆

The paper's rule (v3 numerics) sums up to and including the smallest
available term among Z₀…Z₁₆. The terms decrease strictly for
r > r_dec = 8.282…, and |a₂| = 9.36, so for every n ≥ 2 the rule keeps all
nine terms. v3 calls this "optimal truncation", but at n = 3 the terms are
still decreasing at Z₁₆: the sum is truncated after Z₁₆, the last available
term. Thus μₙ is a finite sum through Z₁₆, and `maslov_eval.py`
certifies r > r_dec for each ball. No remainder estimate enters the
statement.

The deviation at n = 3 (−3.596×10⁻¹¹) is the omitted tail plus
non-perturbative corrections of size e^{−2π(n+½)}, not double precision.
The first omitted term is Z₁₈ ≈ 1×10⁻¹⁰, a non-rigorous ratio
extrapolation. With the certified discs, μₙ − ½ falls rapidly: −4.2×10⁻¹³
(n = 4), −1.07×10⁻¹⁴ (n = 5), −5.4×10⁻¹⁶ (n = 6), and below 6.6×10⁻¹⁶ in
modulus for n ≥ 7, consistent with 0 for most of them. The v3 values
7×10⁻¹³…9×10⁻¹² for n ≥ 10 were the error of the double-precision zeros.

## Results

**Phase 1 dry run** (double zeros, exact K): max |μₙ − ½| = 3.56×10⁻¹¹
(n ≥ 3, at n = 3) and 9.06×10⁻¹² (n ≥ 10). The v3 output was 3.6×10⁻¹¹ and
9.0×10⁻¹².

**Full certified run** (2026-12-26; regenerated after the fix F1 described in
`../cap/README.md`: all numbers unchanged):

| Item | Value |
|---|---|
| zeros certified | all 77 (n = 3…79): in each Krawczyk box X (half-width 1.5×10⁻¹⁶ to 1.3×10⁻¹⁵) there is exactly one zero, simple, lying in K(X) |
| half-widths of the enclosures K(X) | 1.8×10⁻¹⁷ to 1.6×10⁻¹⁶ |
| seed bound η | 1.6×10⁻¹⁸ to 8.2×10⁻¹⁸ (WKB through s₄, R = 34, 36, 38) |
| max over 3 ≤ n ≤ 79 of \|μₙ − ½\| | attained at n = 3: μ₃ − ½ ∈ [−3.59623×10⁻¹¹ ± 3.6×10⁻¹⁷] |
| max over 5 ≤ n ≤ 79 | < 1.067×10⁻¹⁴ (at n = 5) |
| max over 10 ≤ n ≤ 79 | < 6.6×10⁻¹⁶ (at n = 75) |
| sign of Im aₙ | certified negative for n = 3, 4, 5 (Im a₃ = −6.46337×10⁻¹¹, Im a₄ = −1.140×10⁻¹³, Im a₅ = −2.0×10⁻¹⁶ ± 2.6×10⁻¹⁷); not decidable for n ≥ 6 at this precision (Nishitani's theorem covers it) |
| runtime | 148 CPU-s in total (10 s wall on 16 processes; 85 s on one process); per zero 1.1–1.3 s plus about 3 s SymPy set-up per process; 3 jet evaluations of D per zero (2 Newton, 1 Krawczyk), 436–595 Taylor steps each |
| parameters | prec 160 bits, Taylor order N = 80 with adaptive steps, Cauchy radius ρ_a = 4 |
| environment | Python 3.12.3, python-flint 0.9.0 (FLINT 3.6.0), sympy 1.14.0; AMD Ryzen 9 9950X3D |

Earlier phase 2 measurement (PoC evaluator, s₂ seed, R = 70, n = 3, 10, 40,
79): Krawczyk half-widths 4×10⁻¹³ to 2.4×10⁻¹², about 17 s per zero. This is
superseded by the table above.

## Certified statement

For 3 ≤ n ≤ 79, the zero aₙ of D lies in an explicit box of half-width
< 2×10⁻¹⁶, and it is simple and the only zero in a box of half-width
≤ 1.4×10⁻¹⁵ around it. Put
μₙ := (Σ_{k=0}^{8} |Z₂ₖ(γ₂)|(|aₙ|))/2π − n; for these n this is the quantum
period truncated after Z₁₆, the last available term. Then |μₙ − ½| ≤ 4×10⁻¹¹. More
precisely, μ₃ − ½ ∈ [−3.5963, −3.5962]×10⁻¹¹, |μₙ − ½| < 1.1×10⁻¹⁴ for
n ≥ 5, and |μₙ − ½| < 7×10⁻¹⁶ for 10 ≤ n ≤ 79.

The computation does not claim the remainder of the infinite series, nor the
value ½ itself (the Maslov index). It also does not claim that the n-th disc
holds the n-th zero of the family: that labelling is the census (Theorem C.38).

## Licence

BSD 3-Clause (SPDX header in each script). python-flint is MIT; the FLINT, GMP and
MPFR it bundles are LGPL-3.0-or-later.
