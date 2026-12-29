# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
maslov_eval.py -- ball-arithmetic evaluation of the Maslov constants
    mu_n = |Z^{[16]}(gamma_2, hbar = 1)|(|a_n|) / (2 pi) - n
for a BALL enclosing the resonance zero a_n of D(a) = W[y_0, y_2](a) on b = 0.
==============================================================================
Z^{[16]} is the quantum period of the oscillatory cycle summed through Z_16,
    |Z^{[16]}(gamma_2)|(r) = sum_{k=0}^{8} c_k r^{5/4 - 5k/2},
with the exact c_k of k2k_gamma2.py (all terms have phase i, so the modulus is
the sum of the c_k terms).  "Optimal truncation" in the paper (v3, l. 5003-5009)
is the rule of the v3 numerics: sum up to and including the smallest of the
available terms Z_0..Z_16.  For r > r_dec = 8.282... the nine terms decrease
strictly (k2k_gamma2.py (iv)), so for every n >= 2 the rule keeps all nine:
the truncation is through Z_16, a fixed finite sum.  This script certifies
r_lower > r_dec for each ball, so the identification is part of the
certificate.  No remainder estimate enters mu_n as defined: the statement
|mu_n - 1/2| <= 4e-11 is a statement about a finite sum and is provable as such.

What is NOT certified (printed for information only, marked "est."): the size
of the first omitted term Z_18, extrapolated from the ratios c_{k+1}/c_k
(second differences); it shows that at n = 3, 4 the deviation mu_n - 1/2 is the
truncation remainder (and the non-perturbative e^{-2 pi (n + 1/2)} corrections),
not the precision of the computation.

Usage:
  python maslov_eval.py --dry-run [--csv FILE]
      non-rigorous dry run: the double-precision zeros of the v3 numerics
      (out/n1_zeros.csv of ../v3, written by ../v3/n1_zeros.py, Re a_n to 1e-12;
      pass it with --csv) taken as exact points.
  python maslov_eval.py --certs DIR
      certified: reads the JSON zero certificates written by zeros_cert.py.
Runtime: < 1 s.
"""
import csv
import glob
import json
import os
import sys

from flint import arb, acb, ctx, fmpq

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import k2k_gamma2 as kg   # noqa: E402

CSV = os.path.join(HERE, '..', '..', '202607', 'src', 'v3', 'out',
                   'n1_zeros.csv')
BOUND = arb('4e-11')


def setup(prec=256):
    ctx.prec = prec
    c = kg.c_balls()
    rdec = max([((c[k + 1]/c[k]).log()*arb(fmpq(2, 5))).exp()
                for k in range(kg.KMAX)], key=lambda z: float(z.mid() + z.rad()))
    return c, rdec


def terms(c, r):
    return [c[k]*(r.log()*(arb(fmpq(5, 4)) - arb(fmpq(5*k, 2)))).exp()
            for k in range(kg.KMAX + 1)]


def mu_ball(n, a, c, rdec):
    """mu_n - 1/2 as an arb ball for the acb ball a (enclosing a_n).
    Returns (mu - 1/2, |a| ball, last term, rule_ok)."""
    r = abs(a)
    rule_ok = bool(r > rdec)        # certified: all nine terms decrease strictly
    t = terms(c, r)
    Z = sum(t, arb(0))
    mu = Z/(2*arb.pi()) - n
    return mu - arb(fmpq(1, 2)), r, t[-1], rule_ok


def next_term_estimate(c, r):
    """NOT rigorous: Z_18 from the ratio sequence c_{k+1}/c_k (second differences)."""
    rat = [float((c[k + 1]/c[k]).mid()) for k in range(kg.KMAX)]
    d1 = rat[-1] - rat[-2]
    d2 = d1 - (rat[-2] - rat[-3])
    nxt = rat[-1] + d1 + d2
    rr = float(r.mid())
    return float(c[kg.KMAX].mid())*nxt*rr**(1.25 - 2.5*(kg.KMAX + 1))


def dry_run(path):
    c, rdec = setup()
    rows = list(csv.DictReader(open(path)))
    print("# DRY RUN (non-rigorous): double-precision zeros of the v3 numerics "
          "taken as exact points;\n# exact K_2k(gamma_2), ball arithmetic for the sum")
    print(f"{'n':>3} {'|a_n|':>16} {'mu_n-1/2 (exact K)':>19} {'v3 (mpmath K)':>13}"
          f" {'last term':>9} {'Z_18 est.':>9}")
    worst3, worst10 = 0.0, 0.0
    for row in rows:
        n = int(row['n'])
        a = acb(arb(row['Re_a_res']), arb(row['Im_a_res']))
        a = acb(a.real.mid(), a.imag.mid())
        d, r, last, ok = mu_ball(n, a, c, rdec)
        if n < 2:
            # the rule truncates before Z_16 here (not in the range of the Maslov bound)
            t = terms(c, r)
            j = next(j for j in range(1, len(t)) if t[j] > t[j-1])
            d = sum(t[:j], arb(0))/(2*arb.pi()) - n - arb(fmpq(1, 2))
            last = t[j-1]
        dv = float(d.mid())
        if n >= 3:
            worst3 = max(worst3, abs(dv))
        if n >= 10:
            worst10 = max(worst10, abs(dv))
        if n < 12 or n % 10 == 0 or n == len(rows) - 1:
            est = next_term_estimate(c, r)
            print(f"{n:>3} {r.str(15, radius=False):>16} {dv:>+19.3e} "
                  f"{float(row['mu_minus_half']):>+13.3e} {float(last.mid()):>9.1e}"
                  f" {est:>9.1e}" + ("" if ok or n < 2 else "  RULE?"))
    print(f"max |mu_n - 1/2|: n >= 3: {worst3:.2e};  n >= 10: {worst10:.2e}"
          f"   (paper: <= 4e-11; v3 output: 3.6e-11, 9.0e-12)")


def certified(dirname):
    c, rdec = setup()
    files = sorted(glob.glob(os.path.join(dirname, 'zero_n*.json')),
                   key=lambda f: int(os.path.basename(f)[6:-5]))
    print("# CERTIFIED: |mu_n - 1/2| from Krawczyk discs (zeros_cert.py) and exact K_2k")
    print(f"{'n':>3} {'|a_n| ball':>34} {'mu_n - 1/2':>30} {'<= 4e-11':>8}")
    allok = True
    have = {int(os.path.basename(f)[6:-5]) for f in files}
    missing = sorted(set(range(3, 80)) - have)
    if missing:
        print(f"missing certificates for n = {missing}")
        allok = False
    sup = {3: (arb(0), None), 5: (arb(0), None), 10: (arb(0), None)}
    worst = None
    maxhw = 0.0
    for f in files:
        z = json.load(open(f))
        if not z.get('certified'):
            print(f"{z['n']:>3}  not certified")
            allok = False
            continue
        n = z['n']
        # the Krawczyk enclosure K(X) (decimal balls printed outward by Arb)
        a = acb(arb(z['K_re']), arb(z['K_im']))
        d, r, last, ok = mu_ball(n, a, c, rdec)
        good = ok and bool(abs(d) < BOUND)
        allok &= good if n >= 3 else True
        up = abs(d).upper()                 # rigorous upper bound of |mu_n - 1/2|
        for n0 in sup:
            if n >= n0 and up > sup[n0][0]:
                sup[n0] = (up, n)
        if n >= 3 and (worst is None or up > abs(worst[1]).upper()):
            worst = (n, d)
        maxhw = max(maxhw, float(z['K_halfwidth']))
        print(f"{n:>3} {r.str(16, radius=True, more=True):>34}"
              f" {d.str(4, radius=True, more=True):>30} {str(good):>8}")
    for n0, (up, n) in sup.items():
        print(f"max_{{n >= {n0}}} |mu_n - 1/2| <= {up.str(10, radius=False)}  (rigorous upper bound; at n = {n})")
    if worst is not None:
        print(f"worst n = {worst[0]}: mu_n - 1/2 in {worst[1].str(8, radius=True)}")
    print(f"largest Krawczyk half-width: {maxhw:.2e}")
    print(f"all certified n >= 3 satisfy |mu_n - 1/2| < 4e-11: {allok}")
    return allok


if __name__ == "__main__":
    if '--certs' in sys.argv:
        sys.exit(0 if certified(sys.argv[sys.argv.index('--certs') + 1]) else 1)
    path = CSV
    if '--csv' in sys.argv:
        path = sys.argv[sys.argv.index('--csv') + 1]
    dry_run(path)
