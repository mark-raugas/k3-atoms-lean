# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
k2k_gamma2.py -- exact quantum-period constants K_{2k}(gamma_2), k <= 8, of
y'' = (x^3 + a x) y on the symmetric slice b = 0, for the oscillatory cycle
gamma_2 (turning points 0, 1 at a = -1), in Arb ball arithmetic.
==============================================================================
Convention (paper, subsec:det-numerics, and the v3 numerics):
    Z_{2k}(gamma_2)(a = -r) = K_{2k}(gamma_2) r^{5/4 - 5k/2},   r > 0,
orientation and branch fixed by Z_0(gamma_2) = i beta, beta = B(3/4, 3/2).

Derivation.  The Griffiths--Dwork certificates on b = 0 (machine-checked:
K3Atoms.QuantumPeriodsHigher, Z6..Z16_slice_period; k = 1, 2 are
QuantumPeriods.Z2/Z4_symmetric_slice) hold for every a != 0 and every closed
path:
    Z_{2k}(gamma)(a) = r_k a^{-e_k} A(gamma)   (k odd),
                       r_k a^{-e_k} B(gamma)   (k even),
    A = oint dx/y, B = oint x dx/y,
    e_k = (10k - 6)/4 (k odd), (10k - 4)/4 (k even)  -- integers.
Apply them at a = -1 to gamma_2.  On (0, 1), Q = x^3 - x < 0; the cycle is
twice the segment with y = i sqrt(x - x^3) (this branch gives
oint y dx = 2 i int_0^1 sqrt(x - x^3) dx = i B(3/4, 3/2) = i beta), so
    A(gamma_2) = -2i int_0^1 dx / sqrt(x - x^3)   = -i B(1/4, 1/2),
    B(gamma_2) = -2i int_0^1 x dx / sqrt(x - x^3) = -i B(3/4, 1/2)
(substitute t = x^2).  Hence, with (-1)^{-e} = (-1)^e,
    K_{2k}(gamma_2) = i c_k,
    c_k = (-1)^{e_k + 1} r_k B(1/4, 1/2)   (k odd),
          (-1)^{e_k + 1} r_k B(3/4, 1/2)   (k even),   c_0 = beta.
All nine c_k are positive rationals times a Beta value (checked below), so the
terms of Z(gamma_2) on a = -r all have phase i and
    |sum_{k<=8} Z_{2k}(gamma_2)|(r) = sum_{k<=8} c_k r^{5/4 - 5k/2}   exactly.
Equivalently (checked below, exactly): K_{2k}(gamma_2) = e^{i pi (5/4 - 5k/2)}
K_{2k}(gamma_-), i.e. the gamma_2 series on a = -r is the gamma_- series
continued to arg a = pi through the upper half-plane, with
K_{2k}(gamma_-) = r_k e^{-i pi/4} B(1/4,1/2) (k odd), -r_k e^{i pi/4} B(3/4,1/2)
(k even), K_0(gamma_-) = beta e^{5 i pi/4}.

Checks printed: (i) positivity of c_k; (ii) the rotation identity, exactly
(the phase factors are compared as balls of radius 0 up to the Beta values);
(iii) agreement with the independent 25-digit contour integrals of the v3
numerics (the file out/wkb_periods.txt of ../v3, if present at the default path);
(iv) the threshold r_dec = max_k (c_{k+1}/c_k)^{2/5}: for r > r_dec the nine
terms decrease strictly, so the paper's rule (sum to the smallest available
term) keeps all of them (truncation through Z_16).

Usage:  python k2k_gamma2.py [--prec BITS]
Runtime: < 1 s.
"""
import os
import sys
from fractions import Fraction

from flint import arb, acb, ctx, fmpq

HERE = os.path.dirname(os.path.abspath(__file__))
# Reference constants of the v3 numerics (contour integration, 25 digits).
REF = os.path.join(HERE, '..', '..', '202607', 'src', 'v3', 'out',
                   'wkb_periods.txt')

# r_k of the Griffiths--Dwork certificates (K3Atoms.QuantumPeriodsHigher;
# k = 1, 2 from QuantumPeriods), and e_k.
R_K = {
    1: Fraction(1, 16),
    2: Fraction(-1617, 5120),
    3: Fraction(-435149, 229376),
    4: Fraction(2822232963, 20971520),
    5: Fraction(5489151127005, 1476395008),
    6: Fraction(-6803075635196649, 8589934592),
    7: Fraction(-14224761286783365675, 274877906944),
    8: Fraction(511262934291594761018976387, 22869841857740800),
}
KMAX = 8


def e_k(k):
    return (10*k - 6)//4 if k % 2 else (10*k - 4)//4


def beta_type(k):
    """'14' for B(1/4,1/2) (odd k), '34' for B(3/4,1/2) (even k >= 2 and k = 0)."""
    return '14' if k % 2 else '34'


def rational_c(k):
    """c_k / B(., 1/2) as an exact rational (c_0 = beta = (2/5) B(3/4, 1/2))."""
    if k == 0:
        return Fraction(2, 5)
    return (-1)**(e_k(k) + 1)*R_K[k]


def betas():
    """B(1/4,1/2), B(3/4,1/2) as arb balls at the current precision."""
    def B(p, q):
        return (arb(p).gamma()*arb(q).gamma()/(arb(p) + arb(q)).gamma())
    return {'14': B(fmpq(1, 4), fmpq(1, 2)), '34': B(fmpq(3, 4), fmpq(1, 2))}


def c_balls():
    """{k: c_k as arb}, K_{2k}(gamma_2) = i c_k."""
    bb = betas()
    out = {}
    for k in range(KMAX + 1):
        q = rational_c(k)
        out[k] = arb(fmpq(q.numerator, q.denominator))*bb[beta_type(k)]
    return out


def K_gamma_minus(k):
    """K_{2k}(gamma_-) as acb (exact formula from the GD certificates)."""
    bb = betas()
    pi = arb.pi()
    if k == 0:
        beta = arb(fmpq(2, 5))*bb['34']
        return beta*acb(0, 5*pi/4).exp()
    r = arb(fmpq(R_K[k].numerator, R_K[k].denominator))
    if k % 2:
        return r*bb['14']*acb(0, -pi/4).exp()
    return -r*bb['34']*acb(0, pi/4).exp()


def load_ref(path=REF):
    out = {}
    if not os.path.exists(path):
        return out
    for line in open(path):
        if line.startswith('#') or not line.strip():
            continue
        cyc, k, re, im = line.split()
        out[(cyc, int(k)//2)] = (re, im)
    return out


def main():
    prec = 256
    if '--prec' in sys.argv:
        prec = int(sys.argv[sys.argv.index('--prec') + 1])
    ctx.prec = prec
    c = c_balls()
    pi = arb.pi()
    print("# K_{2k}(gamma_2) = i c_k,  Z_{2k}(gamma_2)(-r) = K_{2k} r^{5/4-5k/2}")
    print(f"{'k':>2} {'e_k':>3}  {'c_k / B(.,1/2) (exact)':>44}  {'type':>8}  c_k")
    ok_pos = True
    for k in range(KMAX + 1):
        q = rational_c(k)
        ok_pos &= bool(c[k] > 0)
        print(f"{k:>2} {e_k(k) if k else 0:>3}  {str(q):>44}  "
              f"B({'1/4' if beta_type(k) == '14' else '3/4'},1/2)  {c[k].str(25)}")
    print(f"(i) all c_k > 0: {ok_pos}")
    # (ii) rotation identity K(gamma_2) = e^{i pi (5/4 - 5k/2)} K(gamma_-)
    worst = arb(0)
    ok_rot = True
    for k in range(KMAX + 1):
        lhs = acb(0, c[k])
        rhs = acb(0, pi*(arb(fmpq(5, 4)) - arb(fmpq(5*k, 2)))).exp()*K_gamma_minus(k)
        d = abs(lhs - rhs)
        ok_rot &= bool(d < arb(2)**(-prec + 40)*abs(lhs))
        worst = max(worst, d/abs(lhs), key=lambda z: float(z.mid() + z.rad()))
    print(f"(ii) K(gamma_2) = e^(i pi(5/4-5k/2)) K(gamma_-) for k <= 8: {ok_rot}"
          f" (max rel. diff {worst.str(3)})")
    # (iii) independent contour integrals
    ref = load_ref()
    if ref:
        worst2 = 0.0
        for k in range(KMAX + 1):
            re, im = ref[('2', k)]
            refv = acb(arb(re), arb(im))
            rel = abs(refv - acb(0, c[k]))/abs(c[k])
            worst2 = max(worst2, float(rel.mid()))
            rel_m = abs(acb(arb(ref[('m', k)][0]), arb(ref[('m', k)][1]))
                        - K_gamma_minus(k))/abs(K_gamma_minus(k))
            worst2 = max(worst2, float(rel_m.mid()))
        print(f"(iii) vs 25-digit contour integrals (gamma_2 and gamma_-): "
              f"max rel. diff {worst2:.1e}")
    else:
        print("(iii) reference file wkb_periods.txt not found: skipped")
    # (iv) monotonicity threshold
    rdec = max([((c[k + 1]/c[k]).log()*arb(fmpq(2, 5))).exp()
               for k in range(KMAX)], key=lambda z: float(z.mid() + z.rad()))
    rdec_k = max(range(KMAX), key=lambda k: float((c[k + 1]/c[k]).mid()))
    print(f"(iv) terms strictly decreasing in k for r > r_dec = {rdec.str(10)}"
          f" (attained at k = {rdec_k} -> {rdec_k + 1}); |a_2| = 9.36 > r_dec,"
          f" so the paper's rule (sum to the smallest available term)"
          f" keeps all nine terms for n >= 2")
    return ok_pos and ok_rot


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
