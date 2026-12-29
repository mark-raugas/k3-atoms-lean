# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
tsystem_check.py -- consistency checks of the effective constants against the
certified evaluator ../cap/dcert.py (ball arithmetic; each check is a ball
statement at a point, not a proof over a region).

 (1) T-system   D(a) D(w^{-2} a) = 4 e^{i pi/5} + 2 e^{i pi/10} D(w^{-1} a)
     (c_1 = 4 e^{i pi/5}, c_2 = 2 e^{i pi/10}): the residual ball contains 0.
 (2) Lemma Z1 at sample points of |arg a| <= 2 pi/5:
     varrho = D e^{-Z_0(gamma_-)} / (2 e^{i pi/10}) - 1 satisfies
     |varrho| <= (1/2)(e^{Vy} - 1) and |varrho - K_2 a^{-5/4}| <= (1/2)(e^{Vy} - 1 - Vy).
 (3) Wall zeros: Newton (floating choice of iterates, ball values) from the
     Bohr--Sommerfeld points b_k = ((2k+1) pi/beta)^{4/5} e^{3 i pi/5};
     |zero - b_k| is compared with the certified disc radius of cert_R0.json.

Usage: python tsystem_check.py [--cert cert_V.json] [--disc cert_R0.json] [--prec 128]
At most one process; single-threaded.
"""
import cmath
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'cap'))

from flint import acb, arb, ctx  # noqa: E402
import dcert  # noqa: E402


def Z0m(a, beta):
    """Z_0(gamma_-)(a) = e^{-3 i pi/4} beta a^{5/4} (principal power)."""
    return acb(0, -3*arb.pi()/4).exp()*beta*acb(a)**arb(1.25)


def main(argv):
    def opt(n, d):
        return type(d)(argv[argv.index(n) + 1]) if n in argv else d
    ctx.prec = opt('--prec', 128)
    cv = json.load(open(opt('--cert', os.path.join(HERE, 'cert_V.json'))))
    cd = json.load(open(opt('--disc', os.path.join(HERE, 'cert_R0.json'))))
    V = arb(cv['V_upper_decimal'])
    beta = (arb(3)/4).gamma()*(arb(3)/2).gamma()/(arb(9)/4).gamma()
    K2 = acb(0, -arb.pi()/4).exp()*(arb(1)/4).gamma()*(arb(1)/2).gamma()/(arb(3)/4).gamma()/16
    w = dcert.omega()
    t0 = time.time()
    ok = True

    print("(1) T-system")
    c1 = 4*acb(0, arb.pi()/5).exp()
    c2 = 2*acb(0, arb.pi()/10).exp()
    for a in [acb(0), acb(2, 3), acb(-6.25), acb(0, 10),
              acb(15)*acb(0, 0.6*arb.pi()).exp(), acb(40)*acb(0, 2).exp()]:
        Da = dcert.D_ball(a)[0]
        D1 = dcert.D_ball(a*w**-1)[0]
        D2 = dcert.D_ball(a*w**-2)[0]
        res = Da*D2 - c1 - c2*D1
        good = res.contains(acb(0))
        ok &= good
        print("  a = %-28s |residual| <= %.2e  contains 0: %s"
              % (complex(a.mid()), float(abs(res).upper().mid()), good))

    print("(2) Lemma Z1: |varrho| and |varrho - K_2 a^{-5/4}| against the bounds")
    for r in [2.4, 3.0, 4.5, 10.0, 30.0, 100.0]:
        for th in [0.0, 0.2, 0.4, -0.4]:            # multiples of pi
            a = acb(r)*acb(0, th*arb.pi()).exp()
            Da = dcert.D_ball(a)[0]
            rho_ = Da*(-Z0m(a, beta)).exp()/(2*acb(0, arb.pi()/10).exp()) - 1
            y = arb(r)**arb(-1.25)
            x = V*y
            b1 = ((x.exp() - 1)/2)
            b2 = ((x.exp() - 1 - x)/2)
            d2 = rho_ - K2*acb(a)**arb(-1.25)
            g1 = abs(rho_).upper() <= b1.lower()
            g2 = abs(d2).upper() <= b2.lower()
            ok &= g1 and g2
            print("  |a|=%6.1f arg=%5.2f pi: |varrho|=%.3e <= %.3e (%s); |varrho-K2 a^-5/4|=%.3e <= %.3e (%s)"
                  % (r, th, float(abs(rho_).mid()), float(b1.mid()), g1,
                     float(abs(d2).mid()), float(b2.mid()), g2))

    print("(3) wall zeros vs certified discs")
    for row in cd['discs'][:6]:
        k = row['k']
        bk = ((2*k + 1)*math.pi/float(beta.mid()))**0.8*cmath.exp(0.6j*math.pi)
        z = bk
        for _ in range(12):
            s, _info = dcert.D_jet(acb(z.real, z.imag), order=1)
            D, dD = dcert.cf(s)
            z = z - complex(D.mid())/complex(dD.mid())
        Dz = dcert.D_ball(acb(z.real, z.imag))[0]
        dist = abs(z - bk)
        good = dist < row['r_a']
        ok &= good
        print("  k=%d zero ~ %s  |D| <= %.1e  |zero - b_k| = %.3e < r_a = %.3e: %s"
              % (k, "%.10f%+.10fi" % (z.real, z.imag), float(abs(Dz).upper().mid()),
                 dist, row['r_a'], good))
    print("all checks passed:", ok, " runtime %.1f s" % (time.time() - t0))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
