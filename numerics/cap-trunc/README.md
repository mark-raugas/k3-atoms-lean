# cap-trunc: computer-assisted bound for the truncated quantum period on 20 ≤ a ≤ 200

The bound of arXiv:2608.12191 (§9.4,
paragraph "Higher orders", and the places that quote it). Status: done.

## Certified statement

Let L be the WKB-normalised logarithm of D (Appendix C, after
Theorem C.1). Let Z(γ₋, ħ)|_lt be the quantum period truncated at its least
available term, as defined in the paper: of Z₀, …, Z₁₆ keep the terms up to the
first one that is smaller than its successor. Then

  sup_{20 ≤ a ≤ 200} |L(a) − Z(γ₋,ħ)(a)|_lt − log 2 − iπ/10| ≤ **3.2×10⁻¹⁵** (certified: 3.151×10⁻¹⁵).

| Item | Value |
|---|---|
| ε (max over the 2880 subintervals of the certified bound) | **3.151×10⁻¹⁵**, attained on [20, 20.0625] |
| E(20) = L(20) − Z\|_lt(20) − log 2 − iπ/10 | [2.53 ± 0.09] − [1.75 ± 0.08] i, ×10⁻¹⁵; \|E(20)\| = 3.07×10⁻¹⁵ |
| first omitted term \|Z₁₈(γ₋)(20)\| (NOT rigorous: ratio extrapolation of c_k, as in cap-maslov) | ≈ 3.15×10⁻¹⁵, so the deviation at a = 20 is the omitted tail |
| max of the bound over [a₀, 200] | 1.90×10⁻¹⁵ (a₀ = 20.5), 1.21×10⁻¹⁵ (21), 1.05×10⁻¹⁵ (a₀ ≥ 22; the precision floor of prec 160, reached near a = 200) |
| largest Taylor remainder \|B₂₀\| r²⁰ | 2.1×10⁻¹⁸ (r = 1/32); no subinterval needed halving |
| branch (route A) | θ(20) = Im L(20) ∈ [−28.36 ± 0.007]; δ ∈ [± 0.0045] ⊂ (−π, π), so δ = 0 |
| condition (W) of Corollary 9.12 at a₁ = 20 | \|θ(20) − Im Z₀(γ₋)(20) − π/10\| ≤ 0.00995 < π − 5V̄·20^{−5/4} = 2.641 (V̄ = 4.23408 of Lemma C.36): a certified proof of n = 0 by route (W) |
| branch (route B, no tracking) | Lemma C.36: ρ̄(20) = 0.010343, so \|E(20)\| ≤ 0.0182 for the L branch, and E(20) = Log w(20) |

## Method

Every number that enters the bound is an Arb ball. The evaluator is
`../cap/dcert.py` (rigour notes `../cap/RIGOUR.md`, Lemmas R1–R9). The constants are
the exact K₂ₖ(γ₋), k ≤ 8, from `../cap-maslov/k2k_gamma2.py` (Griffiths–Dwork;
K3Atoms.QuantumPeriodsHigher, SliceBetaPeriods).

0. **Truncation rule.** |Z₂ₖ(γ₋)(a)| = |K₂ₖ| a^{5/4−5k/2}, and |K₂ₖ(γ₋)| = c_k of
   k2k_gamma2 (checked). The ratio of consecutive terms falls with a, and it is
   certified < 1 at a = 20 for k = 0…7 (largest: 0.11035, k = 7 → 8). So on [20, 200]
   the rule keeps all nine terms, and Z|_lt is the fixed sum through Z₁₆.
1. **Taylor models.** w(a) := D(a) e^{−Z|_lt(a) − log 2 − iπ/10} is holomorphic on
   Re a > 0. On a subinterval I = [m − r, m + r] we take:
   - the a-jet of w at the exact point m to order n − 1 = 19 (tight balls);
   - the jet over the ball X = I to order n = 20, whose top coefficient B_n contains
     w⁽ⁿ⁾(a)/n! for every a ∈ X.

   Taylor's formula with integral remainder, for real h, puts the remainder in
   hⁿ B_n, because B_n is a convex box. So w(I) − 1 ⊂ P(H) + B_n Hⁿ with H = [−r, r].
   If |w − 1| < ½ on I, then E := Log w is continuous on I and is bounded by
   sup |Log(1 + P(H) + B_n Hⁿ)|.
   - The subintervals have width 1/16 and dyadic endpoints, so they cover [20, 200]
     exactly. A subinterval is halved automatically if its remainder exceeds 10⁻¹⁷;
     this never happened.
   - The plain ball evaluation D(X) cannot be used here. Its overestimate grows like
     e^{150 r} (measured: a relative factor of 10¹⁶ at r = ¼), the dependency effect of
     ball arithmetic. The Taylor model needs X only in the top coefficient, which is
     multiplied by rⁿ.
2. **Branch.** L is the continuous logarithm of D on [0, ∞) that agrees with
   eq. (C.3) at large a. Two independent arguments identify E = L − Z|_lt − κ₀
   with Log w at a = 20, and hence, by continuity and |w − 1| < ½, on all of
   [20, 200].
   - **Route A (tracking).** L(0) = log(2φ) + iπ/10 (Corollary 9.12(ii),
     n = 0). We track arg D on [0, 20] with Taylor models of D on 80 pieces of width
     ¼. On each piece, D(J) lies in a disc about D(m) that excludes 0
     (radius ≤ 0.9|D(m)|). By RIGOUR R9 the arg increments are principal arguments
     of ratios, and their sum is θ(20) = Im L(20). Then
     δ = θ(20) − Im Z|_lt(20) − π/10 − Arg w(20) ∈ 2πℤ is certified to lie in
     (−π, π), so δ = 0. The same θ(20) certifies condition (W) of
     Corollary 9.12 at a₁ = 20, which is a proof of n = 0 that is independent of
     the census.
   - **Route B (no tracking).** Lemma C.36 (V ≤ V̄ = 4.23408,
     K̄₂ = 0.32788) gives L(20) = Z₀(20) + κ₀ + Log(1 + ϱ) with |ϱ| ≤ ϱ̄(20) = 0.01034
     (20^{5/4} > 5V̄, so 20 ∈ Ω_V). So |E(20)| ≤ −log(1 − ϱ̄) + |Z|_lt − Z₀|(20) ≤ 0.0182,
     and E(20) − Log w(20) ∈ 2πiℤ must vanish.

What is **not** claimed:
- The bound says nothing about the coefficient of log a or of a in an expansion.
  κ_log = 0 is Theorem C.1, not this computation.
- Theorem C.1(ii), with its unevaluated C_N, does not imply this bound,
  and this bound does not imply the theorem. The two are complementary.
- The branch relies on Lemma C.36 (route B, itself computer-assisted)
  or on Corollary 9.12(ii) (route A). Without either, the statement holds
  for the continuous logarithm of D on [0, ∞) with imaginary part π/10 at a = 0.

## Files

| File | Content |
|---|---|
| `trunc_cert.py` | computes the Taylor models (branch on [0, 20], cover of [20, 200]) in worker processes and writes `trunc.json.gz`. Every ball is stored as a decimal string printed outward by Arb, checked to contain the ball. The checker then runs |
| `trunc_check.py` | checker. It re-derives every bound from the stored balls alone: the rule, the exact cover, eps per subinterval, the branch sum and δ. With `--recheck K` it recomputes K random subintervals and one branch piece with the evaluator, and requires each recomputed ball to lie inside the stored one |
| `certs/trunc.json.gz` | the certificate of the run below |
| `out/` | output of the full run: `trunc.json.gz` (identical to `certs/trunc.json.gz`) and the checkpoint `partial.jsonl` |

```
python3 -m venv venv && ./venv/bin/pip install -r requirements.txt
./venv/bin/python trunc_cert.py --quick --out OUTDIR          # ~20 s
./venv/bin/python trunc_cert.py --out OUTDIR --procs 2        # full run
./venv/bin/python trunc_check.py certs/trunc.json.gz [--recheck 8]
```

## Runtime (prec 160, n = 20; AMD Ryzen 9 9950X3D)

| Run | Time |
|---|---|
| full certificate (80 branch pieces + 2880 cover pieces, 2 processes, each single-threaded) | 84 min wall, 10 111 CPU-s (≈ 3.5 s per piece: two jets, orders 19 and 20); branch part 112 s wall |
| `--quick` | ≈ 20 s |
| `trunc_check.py` (no recheck) | ≈ 5 s; `--recheck 6` ≈ 26 s |

The run writes a checkpoint (`OUTDIR/partial.jsonl`, one line per finished grid job)
and resumes from it if it is interrupted. The certificate is 0.47 MB gzipped.
Environment: Python 3.12.3, python-flint 0.9.0 (FLINT 3.6.0), sympy 1.14.0.


## Licence

BSD 3-Clause (SPDX header in each script). python-flint is MIT; the FLINT, GMP and
MPFR it bundles are LGPL-3.0-or-later.
