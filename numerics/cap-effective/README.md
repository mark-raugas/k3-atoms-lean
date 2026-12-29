# cap-effective: effective constants for the determinant asymptotics

This folder makes Theorem C.1(i) of arXiv:2608.12191 effective.
It certifies the Liouville–Green constant V of eq. `lg-V`. From V it gives an
explicit zero-free radius, explicit phase bounds, and an explicit
localisation of **every** zero of D with |a| ≥ ρ₀ = 4.50055…, through the
A₂ T-system and Rouché's theorem. A certified winding number on a circle just
outside |a| = ρ₀ and Krawczyk tests for a₀, …, a₇₉ then complete the
**census of all zeros of D on the symmetric slice, for every n**. Here b = 0
and ħ = 1 throughout.

| File | Content | Runtime (1 core) |
|---|---|---|
| `vcert.py` | certifies V ≤ 4.234078 (Arb ball arithmetic); writes `cert_V.json` | 2.4 s |
| `rouche.py` | R_zf, phase table, R₀ = ρ₀, discs for k ≤ 80 (Arb); writes `cert_R0.json` | < 1 s |
| `winding.py` | winding number of D around a 720-gon inscribed in \|a\| = 4.501, using `../cap/dcert.py` only; writes `cert_W.json` | 702 CPU-s (353 s wall on 2 processes) |
| `../cap-maslov/zeros_cert.py --n 0-79 --threads 2 --out ../cap-effective/zeros` | Krawczyk boxes for a₀, …, a₇₉ (house script, unchanged); writes `zeros/zero_n<n>.json` | 96 CPU-s (48 s wall on 2 processes) |
| `checker.py` | re-verifies all certificates and the census consistency without importing the generators; `--full` also recomputes every winding edge and every Krawczyk test with dcert | 2.4 s; `--full` 771 CPU-s (388 s wall on 2 processes) |
| `tsystem_check.py` | consistency checks against `../cap/dcert.py`: T-system, Lemma Z1 at 24 points, wall zeros k ≤ 6 inside their discs | 33 s |
| `cert_V.json`, `cert_R0.json`, `cert_W.json`, `zeros/` | certificates (vertices and step hints as exact hex doubles) | — |

```
../cap/venv/bin/python -I vcert.py          # or any venv with ../cap/requirements.txt
../cap/venv/bin/python -I rouche.py
../cap/venv/bin/python -I winding.py --procs 2
(cd ../cap-maslov && ../cap/venv/bin/python -I zeros_cert.py --n 0-79 --threads 2 --out ../cap-effective/zeros)
../cap/venv/bin/python -I checker.py [--full]   # prints ALL CHECKS PASSED
../cap/venv/bin/python -I tsystem_check.py  # prints all checks passed: True
```

Environment: Python 3.12.3, python-flint 0.9.0 (FLINT 3.6.0), sympy 1.14.0,
AMD Ryzen 9 9950X3D. Every process is single-threaded; at most 2 run at once.

## Results

| Quantity | Value | Status |
|---|---|---|
| V (trajectory through ξ* = 0.53i, c = Im Φ(ξ*)) | V ≤ 4.234078 (Arb sum 4.2340760…; quadrature ≈ 4.23) | certified |
| ∫_{ℓ_c} ψ dζ | 0.46362 − 0.46352i ± 1.1×10⁻⁴ (each part), which contains 2K₂ = 2e^{−iπ/4}B(¼,½)/16 = 0.463519(1 − i) | certified (checks branch, orientation and Lemma C.2(c), k = 0) |
| R_zf: \|ϱ\| < 1 on \|arg a\| ≤ 2π/5 | 2.3713 (Z1, two-term); 2.9427 (Z1, ½-bound); 6.5320 (the paper's bound 2(e^{V/\|u\|} − 1)) | certified |
| phase: \|arg D − arg(2e^{iπ/10}e^{Z₀(γ₋)})\| ≤ arcsin ε(\|a\|) | ≤ 0.1820 at \|a\| ≥ ρ₀, 0.0338 at \|a\| ≥ 10, 0.01035 at \|a\| ≥ 20, 6.50×10⁻⁴ at \|a\| ≥ 148.37 | certified |
| R₀ (localisation of all zeros) | **ρ₀ = (2π/β)^{4/5} = 4.500551991…**, with ε(ρ₀) = 0.180909 | certified |
| the same with the ½-bound / with the paper's bound | ρ₁ = 7.83592 / ρ₄ = 16.30954 | certified |
| w-disc radius δ_k, a-disc radius r_k | k = 1: 0.2117, 0.1165; k = 6: 0.02114, 0.00834; k = 79: 1.294×10⁻³, 3.09×10⁻⁴ | certified |
| T-system D(a)D(ω⁻²a) = 4e^{iπ/5} + 2e^{iπ/10}D(ω⁻¹a) | residual ball contains 0 at 6 points (radii 5×10⁻¹⁶ to 9×10⁻¹⁰) | numerical check (the identity itself is proved, Z2) |
| wall zeros k = 1…6 (Newton) | inside their discs: \|z − b_k\|/r_k = 0.16 … 0.36; k = 6 gives −6.21603 + 19.13098i, the paper's wall zero | numerical check |
| winding number of D around the 720-gon P, 4.500957 ≤ \|a\| ≤ 4.501 on P | **2** (ball 2.0 ± 0.044); min \|D\| on P ≥ 3.7×10⁻³; Taylor remainder ≤ 5.0 per edge (where \|D\| ~ 10⁴) | certified (dcert + Arb only) |
| a₀ (Krawczyk) | −2.5069568761107874 − 0.0178290083854868i, box half-width 4.2×10⁻¹⁷, simple, unique in a box of half-width 3.6×10⁻¹⁶ | certified |
| ι a₀ = ω⁻¹ā₀ (Lemma 9.7) | −0.757736 + 2.389767i; ι a₀ ≠ a₀; both in \|a\| < ρ₀ | certified |
| a₁, …, a₇₉ (Krawczyk, the cap-maslov run reproduced) | each Krawczyk box lies in its Rouché disc D(−\|b_n\|, r_n); discs pairwise disjoint and outside P; \|β\|aₙ\|^{5/4} − (2n+1)π\| < δₙ | certified |

**The census (closed).** Write P for the polygon and ρₙ for the circles
βρₙ^{5/4} = 2π(n+1). Then:

1. P lies in 4.500957 ≤ |a| ≤ 4.501. By the Proposition there are no zeros
   with ρ₀ ≤ |a| ≤ 6 (the first discs start at |b₁| − r₁ = 6.11). So the
   winding number 2 counts the zeros in |a| < ρ₀.
2. These are a₀ and ι a₀. Both are simple (Krawczyk plus reflection), they
   are distinct, and they lie inside.
3. Outside |a| < ρ₀ every zero is simple. There is exactly one in each disc
   D(b_k, r_k) (the wall) and one in each disc D(−|b_k|, r_k) (the resonance
   ray), for k ≥ 1.
4. For 1 ≤ n ≤ 79 the resonance-ray zero is the Krawczyk zero aₙ of
   cap-maslov, so the labels are consistent. For n ≥ 80 the disc defines aₙ.

Hence the zero set of D(·, 0) is {aₙ} ∪ {ι aₙ}, n ≥ 0, every zero is simple,
and |a| < ρₙ holds exactly 2(n+1) zeros **for every n ≥ 0**. Two
consequences:

- The labelling caveat of v3 ("does not show that the square
  labelled n holds the (n+1)th zero") is removed (§9.4).
- The 10⁴–2×10⁵-arc winding number on ρ₇₈ is no longer needed for
  the census. It remains useful only as an independent cross-check.

A by-product for the Maslov bound: |β|aₙ|^{5/4} − (2n+1)π| < δₙ, i.e.
|μₙ⁽⁰⁾ − ½| < δₙ/2π for **all** n ≥ 1, with the leading period only (0.034 at
n = 1, 2.1×10⁻⁴ at n = 79). This is weaker than the Krawczyk values for
n ≤ 79, but it covers every n.

**Trust base.** The census rests on the following:

- Arb/FLINT, as in `../cap/RIGOUR.md` (the exact WKB residual is Lemma C.34, checked by
  `../certchain/residual_identity.py`);
- Sibuya's normalisation;
- dcert, for the winding number and the Krawczyk tests;
- the analytic chain of the Proposition: Theorem C.1 Steps 1–7,
  Lemma C.2(c) at k = 0 (confirmed by the certified enclosure of
  ∫ψ dζ), Lemma 9.10, Lemma 9.7, and the
  Plücker relation;
- the certified V (`cert_V.json`).

The winding number uses no asymptotic input.

**Winding method (`winding.py`).** For each edge S = [p, q] of P (exact
doubles), we take a point jet of D of order 6 at the midpoint c and a ball
jet of order 7 on a box B ⊃ S. Then D(a) = Σ_{k≤6} d_k(c)(a − c)^k + R with
|R| ≤ sup_B|d₇|·|a − c|⁷. Horner's rule on S − c gives a convex box E ⊃ D(S).
If 0 ∉ E, the argument of D varies by less than π along S, and the
increment is the principal Arg(D(q)/D(p)). Any edge that fails would be
split; none did. Ball parameters overestimate the jets 10²–10⁴-fold at
radius 0.02 and much more at larger radii, so the order-6 point jets carry
the accuracy and the ball enters only through h⁷ ≈ 10⁻¹². A 720-gon
(edges ≈ 0.039) suffices. Arc increments are at most 0.10 rad, with radius
≤ 2×10⁻³ each. Each edge takes 0.98 s on average (two jets).

## Lemmas E1–E6 (certification of V)

Here ψ = (4ff″ − 5f′²)/(16f³) = −(21ξ⁴ + 6ξ² + 5)/(16ξ³(ξ² + 1)³), with
f = ξ³ + ξ. Along ℓ_c, t = Re ζ and dξ/dt = g(ξ) := f_Σ(ξ)^{−1/2}, because
dζ = √f_Σ dξ. So V = ∫|ψ(ξ(t))| dt. We take the trajectory through the
exact double ξ* = is, s = 0.53 (nearest double). The start value is
g(ξ*) = e^{−iπ/4}/√(s(1 − s²)). V(c) does not depend on a; s was chosen by a
scan (V ≈ 4.26, 4.237, 4.234, 4.240, 4.25, 4.32 at s = 0.50, 0.52, 0.53,
0.54, 0.55, 0.58).

- **E1 (a priori enclosure).** Let ξ(t_j) ∈ B = D(m, ρ). Let B̃ = D(m, ρ + r)
  be free of turning points, and let M ≥ sup_{B̃}|g| with M|Δ| ≤ r. Then
  ξ(t) ∈ B̃ for t between t_j and t_j + Δ. *Proof:* starting from z ∈ B, the
  solution needs time ≥ r/M to leave D(z, r) ⊂ B̃. Here M = (inf_{B̃}|f|)^{−1/2}.
- **E2 (flow map).** Let Ψ be the time-Δ flow. Then
  Ψ′(z) = exp∫₀^Δ g′(ξ(s; z)) ds (variational equation), so
  |Ψ(z) − Ψ(m)| ≤ ρ·exp(sup_{B̃} Re(Δg′)), with g′ = −½f′g³ on the tracked
  branch. This is a disc estimate, so complex rectangles do not wrap.
- **E2′ (centre).** Ψ(m) = Σ_{k≤8} c_k(m)Δ^k + R with
  |R| ≤ |Δ|⁹ sup_{z∈B̃}|c₉(z)|. The c_k(z) are the Taylor coefficients of
  ξ(·; z). They are computed by Picard iteration on truncated series in Arb.
  With a ball constant term they enclose c_k(z′) for all z′ ∈ B̃, since the
  equation is autonomous. The next disc is D(m′, ρ′) with m′ a double and
  ρ′ = ρ·e^{sup Re(Δg′)} + |R| + |Σc_kΔ^k − m′|. D(m′, ρ′) ⊂ B̃ is asserted.
- **E3 (branch).** If Re(f(B̃)e^{−iφ}) > 0, then
  b(z) = 1/(√(f(z)e^{−iφ})·e^{iφ/2}) (principal root) is a continuous branch
  of g on B̃. The tracked branch is σb, where σ = ±1 is fixed because the
  enclosure of the tracked value at m overlaps σb(B̃) and not −σb(B̃). The new
  tracked value is σb(m′).
- **E4 (tails).** At the last disc B_N ⊂ U = {|ξ| > R₁, |arg χ| < π/4}, put
  χ = ξ at S₀ and χ = e^{−4πi/5}ξ at S₂. Let w = G(ξ) = (2/5)χ^{5/2}(1 + κ),
  with |κ| = (5/2)|ξ|^{−2}. Then G′² = f + 1/(4ξ), so
  dw/dt = σ√(1 + e) with e = 1/(4ξf), |e| ≤ η₀ := R₁^{−4}/(4(1 − R₁^{−2})).
  The checks give σ = +1 at S₀ (forward) and σ = −1 at S₂ (backward), as in
  eq. (C.9). Write s = |t − t_N| and W₀ = inf Re w(B_N). While ξ ∈ U:
  - Re w ≥ W₀ + (1 − η₀)s;
  - |Im w| ≤ |Im w(B_N)| + I_η with
    I_η = K_η W₀^{−3/5}/(0.6(1 − η₀)), where we use
    |η| ≤ |ξ|^{−4}/(4(1 − R₁^{−2})) and |ξ|^{5/2} ≥ 2.5|w|/(1 + 2.5R₁^{−2}).

  The checks (T1) 2.5W₀/(1 + 2.5R₁^{−2}) > R₁^{5/2} and
  (T2) (2/5)(atan((|Im w| + I_η)/W₀) + asin(2.5R₁^{−2})) < π/4 then keep ξ in
  U for all s ≥ 0, by a continuity argument. Re w → ∞ and Im w stays bounded,
  so ξ → ∞ along the centre direction of S₀, resp. S₂. With
  |ψ| ≤ (21 + 6q + 5q²)/(16(1 − q)³)|ξ|^{−5}, q = R₁^{−2}, the tail of V is at
  most K_ψ((1 + 2.5q)/2.5)²/((1 − η₀)W₀). It is ≈ 5.2×10⁻⁵ per end at R₁ ≈ 40.
- **E5 (identification).** The certified curve is a trajectory of f dξ²
  (dζ = dt is real). It joins S₀ to S₂ and avoids the turning points (every B̃
  excludes them). So it lies in a strip domain joining S₀ and S₂: half-plane
  domains join adjacent sectors. By Lemma 9.10 that strip is Σ.
  At the S₀ end √f_Σ ≈ +ξ^{3/2}, which is the branch of Theorem C.1.
  Hence it is ℓ_c with c = Im Φ(ξ*) ∈ (0, h).
- **E6 (integrals over a step).** Let P_ψ be the Taylor polynomial (order 8)
  of t ↦ ψ(ξ(t; m)). Then on the step
  |ψ(ξ(t))| ≤ |P_ψ(t)| + |Δ|⁹ sup_{B̃}|d₉| + sup_{B̃}|ψ′|·ρ·max(1, e^{sup Re(Δg′)}).
  Here d₉ is the 9th coefficient of ψ(ξ(·; z)) for z ∈ B̃. |P_ψ| is bounded on
  8 sub-intervals by Horner's rule on a t-ball. ∫ψ dζ is enclosed in the same
  way, with the exact integral of P_ψ.

Steps: Δ ≈ 0.002·dist(m, {0, ±i})/|g(m)| (2860 + 3042 steps). The final
radii are ρ = 3.2×10⁻¹³ (S₀) and 1.1×10⁻¹¹ (S₂). Precision 128 bits; 256 bits gives the same bound to 12 digits.
κ = 0.001 changes V by less than 2×10⁻³.

## Lemmas Z1–Z4 (zeros)

- **Z1 (sharper Step 7).** The Wronskian of Step 7 is constant. Let
  Re ζ → +∞ along ℓ_c: then ε₀ and ε₀′/u → 0, and
  1 + ϱ = lim(1 + ε₂ + ε₂′/(2u)). Write
  ε₂(ζ) = ∫_{−∞}^ζ (2u)^{−1}(1 − e^{−2u(ζ−τ)})ψ(1 + ε₂)dτ and
  ε₂′ = ∫_{−∞}^ζ e^{−2u(ζ−τ)}ψ(1 + ε₂)dτ. The exponentials cancel, so
  **ϱ = (2u)^{−1}∫_{ℓ_c}ψ(1 + ε₂)dτ**. With |ε₂| ≤ e^{V₋/|u|} − 1 and
  dV₋ = |ψ|dτ:
  - |ϱ| ≤ ½(e^{V/|u|} − 1);
  - ∫ψ dτ = 2uZ₂(γ₋)(a) (Lemma C.2(c), k = 0), so
    |ϱ − Z₂(γ₋)(a)| ≤ ½(e^{V/|u|} − 1 − V/|u|), where
    Z₂(γ₋)(a) = K₂a^{−5/4} and K₂ = e^{−iπ/4}B(¼,½)/16 (from Z₂ = A/16a).

  Both bounds extend to the closed sector |arg a| ≤ 2π/5 by continuity of
  1 + ϱ = De^{−Z₀(γ₋)}/(2e^{iπ/10}). Hence |ϱ(a)| ≤ ε(|a|), with
  ε(r) = |K₂|r^{−5/4} + ½(e^{Vr^{−5/4}} − 1 − Vr^{−5/4}).
- **Z2 (T-system).** The Plücker relation for y₀, …, y₃ gives
  W₀₂W₁₃ = W₀₁W₂₃ + W₀₃W₁₂. Here W[y_k, y_{k+2}](a) = ω^{−k}D(ω^{−2k}a) and
  W[y_k, y_{k+1}] = ω^{−k}c with c = 2ie^{−iπ/5}. Also y₃ = y₋₂, so
  W₀₃ = −ω^{−3}D(ω^{−1}a). Hence
  D(a)D(ω^{−2}a) = ω^{−1}c² − ω^{−3}c D(ω^{−1}a) = 4e^{iπ/5} + 2e^{iπ/10}D(ω^{−1}a).
  Equivalently, T(a)T(ω^{−2}a) = 1 + T(ω^{−1}a) with T = D/(2e^{iπ/10}).
  At a = 0 this is 4cos²(π/5) = 1 + 2cos(π/5).
- **Z3 (the wall sector).** Let 2π/5 ≤ arg a ≤ 4π/5. Then ω^{−1}a and
  ω^{−2}a lie in the closed sector of Z1, and Z₀(γ₋)(ω^{−1}a) = Z₀(γ₊)(a) =: W,
  Z₀(γ₋)(ω^{−2}a) = −Z₀(γ₋)(a). So
  T(a) = e^{Z₀(γ₋)(a)}(1 + e^W(1 + ϱ₁))/(1 + ϱ₂), with ϱ_j = ϱ(ω^{−j}a).
  If |ϱ₂| < 1, the zeros of D there are the zeros of F = 1 + e^W(1 + ϱ₁),
  i.e. the solutions of |1 + e^{−W}| = |ϱ₁| ≤ ε(|a|). The map a ↦ W is
  injective on the sector, with image arg W ∈ [5π/4, 7π/4].
- **Z4 (Rouché).**
  - |e^z − 1| ≥ 2|z| + 1 − e^{|z|}.
  - Let 0 < δ < π. On Ω = {|Im z| ≤ π, |z| ≥ δ}, the function 1 − e^z has no
    zero; it is ≥ 1 in modulus on Im z = ±π, tends to 1 as Re z → −∞ and to
    ∞ as Re z → +∞. By the minimum modulus principle,
    |1 − e^z| ≥ min(m(δ), 1) on Ω, where m(δ) = min_{|z|=δ}|1 − e^z|.
  - Put z = W − W_k with W_k = −(2k+1)πi. Then 1 + e^{−W} = 1 − e^{−z}, so a
    zero has |z| < δ whenever ε < 2δ + 1 − e^δ. Also |e^{−W}(1 + e^W) − e^{−W}F|
    = |ϱ₁| < |1 − e^{−z}| on |z| = δ, so Rouché gives exactly one zero (a
    simple zero) in |z| < δ.
  - Take δ = 2ε: then 2δ + 1 − e^δ > ε for ε ≤ 0.3.
  - ε(ρ₀) = 0.1809, so every zero with |a| ≥ ρ₀ in the sector has |z| < 0.362
    for some k ≥ 1 (k = 0 would give |W| < π + 0.4 < 2π = |W|_{|a|=ρ₀}).
    Then |a| ≥ r_k′ := (((2k+1)π − 1)/β)^{4/5}, and the zero lies in
    |z| < δ_k := 2ε(r_k′).
  - These w-discs lie inside the image sector, since δ_k < 1 < (2k+1)π/√2,
    and they stay at distance ≥ π − 1 from the circles |W| = 2π(n+1).
  - The a-image of |z| < δ_k lies in D(b_k, r_k), with
    r_k = (4/5)δ_k(((2k+1)π + δ_k)/β)^{4/5}/((2k+1)π − δ_k), because
    |da/dW| = (4/5)|a|/|W|.
  - |arg a| ≤ 2π/5 has no zeros at |a| ≥ ρ₀ (ε < 1). The sectors
    [4π/5, 6π/5] and [−4π/5, 0] follow by ι(a) = ω^{−1}ā
    (Lemma 9.7), which is an isometry fixing |a|.

## Not done / caveats

- ∫ψ dζ = 2K₂ is taken from Lemma C.2(c) with the slice formula
  Z₂ = A/16a. The certified enclosure confirms it to 1.1×10⁻⁴. The pure ½-bound
  of Z1 (R₀ = ρ₁ = 7.84) does not use it.
- `checker.py --full` recomputes the winding increments with the same
  `winding.edge` routine and dcert. It is a reproduction, not an independent
  implementation. The Krawczyk re-test in `--full` is a fresh test on the
  stored boxes X (c = centre of X), independent of the Newton history.
- Disjointness of the a-discs is checked for k ≤ 79. For all k it follows
  from disjointness of the W-discs, since δ_k < 1 < 2π − 1 and
  a ↦ W = Z₀(γ₊)(a) is injective on the sector.
- The two-term localisation (BS condition e^{Z₀(γ₊) + Z₂(γ₊)} = −1, discs of
  relative size O(|a|^{−5/2})) follows from the second bound of Z1 in the
  same way. It is not coded.
- The external inputs are those of `../cap/RIGOUR.md` (Sibuya, Arb/FLINT),
  plus Lemma 9.10 (E5) and Theorem C.1 Steps 1–7.

## Licence

BSD 3-Clause (SPDX header in each script).
