# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
disc_cert.py -- certified disc lemma for the set M (lem:det-disc).  Ball arithmetic (python-flint Arb) throughout.

Notation (a = 1, s = varsigma): Z_+ = Z_0(gamma_+)(1, s) = sum z_n s^n,
Z_-(s) = conj Z_+(conj s), P = Z_+ conj(Z_-), so arg P = A_+ - A_-;
h = A_+ - A_- - 3pi/2 (harmonic where Z_+- != 0, odd under s -> -conj s, zero on iR);
u = Im eps1 and Re g (harmonic, odd, zero on iR); Lam = Z_+'/Z_+ - Z_-'/Z_- (L in the paper), so
d_x h = Im Lam, d_x u = Im eps1', d_x Re g = Re g'.

Checks on the circle |s| = rho (theta-intervals, adaptive bisection):
  C1  Z_+/z_0 avoids (-inf, 0]                      (winding 0: Z_+, Z_- have no zero in the disc)
  C2  Im P < 0                                      (|h| < pi/2 on the disc: disc in M)
  C3  Re P < 0 on the right arc |theta| <= pi/2 - phi0, Im Lam < 0 on the end boxes
                                                    (h < 0 on the open right half-disc)
  C4  Im eps1 < 0 on the right arc, Im eps1' < 0 on the end boxes
  C5  Re g > 0 on the right arc, Re g' > 0 on the end boxes
with the quotient ranges of Im eps1 / Re s and Re g / Re s on the right arc (and of the
x-derivatives on the end boxes), the range of |Z_+| on the circle, and the bound
eta = max |arg(Z_+/z_0)| = max |A_+ - 3pi/4| on the circle.  By the maximum principle these
hold on the whole closed disc.  lem:det-disc uses C1 and C2; C3-C5 are further checks that the
lemma does not use.
End boxes: x in [0, rho sin phi0], |y| in [rho cos phi0, rho]; they contain the horizontal
segments from iR to the arc points with |theta| > pi/2 - phi0.

Usage:  python -I disc_cert.py [--rho 0.3522] [--tol 0.01] [--sharp] [--out disc_cert.json]
(--tol t: refine until the quotient enclosures have relative width <= t;
 --sharp: also certify that Re Z_+(1, s) changes sign on the real segment [0.3522, 0.3523].)
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from flint import acb, arb, ctx  # noqa: E402
import series_z as sz  # noqa: E402


TOL = 0.0   # relative width demanded of the quotient enclosures (0: signs only)


def fl(x):
    return float(x.mid())


class Range:
    """Running [lo, hi] of arb enclosures."""
    def __init__(self):
        self.lo = None
        self.hi = None

    def add(self, a):
        lo, hi = fl(a.lower()), fl(a.upper())
        # record outward-rounded double bounds
        lo = float(a.lower().mid()) - 1e-15 * (1 + abs(lo))
        hi = float(a.upper().mid()) + 1e-15 * (1 + abs(hi))
        self.lo = lo if self.lo is None else min(self.lo, lo)
        self.hi = hi if self.hi is None else max(self.hi, hi)


def arc_ball(rho, ta, tb):
    tm = (ta + tb) / 2
    c = rho * acb(0, tm).exp()
    r = rho * (tb - ta) / 2 * arb('1.0000001')
    return c, r


def certify_circle(S, z0, rho, phi0, maxdepth=60):
    pi = arb.pi()
    half = pi / 2
    stats = dict(balls=0, mind=0.0)
    R = dict(qeps=Range(), qg=Range(), absZ=Range(), eta=Range())

    def ok(ta, tb, kind):
        c, r = arc_ball(rho, ta, tb)
        if not (r < arb('0.002')):
            return False
        q = sz.quantities(S, c, r)
        w = q['Zp'] / z0
        c1 = w.real > 0 or w.imag > 0 or w.imag < 0
        c2 = q['P'].imag < 0
        if not (c1 and c2):
            return False
        # the kind is inherited from the initial piece (no ball comparisons at the cuts)
        right = kind == 'right'
        left = kind == 'left'
        if right:
            x = c.real + arb(0, r.upper())
            if not (x > 0):
                return False
            if not (q['P'].real < 0 and q['eps'].imag < 0 and q['g'].real > 0):
                return False
            qe = q['eps'].imag / x
            qg = q['g'].real / x
            if TOL and not (qe.rad() <= TOL * abs(qe.mid()) and qg.rad() <= TOL * abs(qg.mid())):
                return False
            R['qeps'].add(qe)
            R['qg'].add(qg)
        elif left:
            # by the symmetry s -> -conj s the left arc mirrors the right one;
            # checked anyway as a consistency test
            if not (q['P'].real > 0 and q['eps'].imag > 0 and q['g'].real < 0):
                return False
        R['absZ'].add(abs(q['Zp']))
        R['eta'].add(abs(w.arg()))
        return True

    # split points: the arc ends of the right/left arcs
    cuts = [-half, -half + phi0, half - phi0, half, half + phi0, 3 * half - phi0, 3 * half]
    stack = []
    kinds = ['end', 'right', 'end', 'end', 'left', 'end']
    for i in range(len(cuts) - 1):
        stack.append((cuts[i], cuts[i + 1], 0, kinds[i]))
    stats['kinds'] = {}
    done = 0
    while stack:
        ta, tb, dep, kind = stack.pop()
        stats['balls'] += 1
        if ok(ta, tb, kind):
            done += 1
            stats['kinds'][kind] = stats['kinds'].get(kind, 0) + 1
            continue
        if dep >= maxdepth:
            raise AssertionError("circle check failed near theta = %r" % fl((ta + tb) / 2))
        tm = (ta + tb) / 2
        stack.append((ta, tm, dep + 1, kind))
        stack.append((tm, tb, dep + 1, kind))
        stats['mind'] = max(stats['mind'], dep + 1)
    stats['accepted'] = done
    return stats, R


def certify_end_boxes(S, rho, phi0, maxdepth=30):
    """Boxes x in [0, rho sin phi0], y in +-[rho cos phi0, rho], adaptive quadrisection."""
    x1 = rho * arb(phi0).sin()
    y0 = rho * arb(phi0).cos()
    out = dict(dLam=Range(), deps=Range(), dg=Range(), n=0, mind=0)
    for sgn in (1, -1):
        stack = [(arb(0), x1, y0, rho, 0)]
        while stack:
            xa, xb, ya, yb, dep = stack.pop()
            c = acb((xa + xb) / 2, sgn * (ya + yb) / 2)
            r = ((xb - xa) ** 2 + (yb - ya) ** 2).sqrt() / 2 * arb('1.0000001')
            q = sz.quantities(S, c, r)
            de, dg = q['deps'].imag, q['dg'].real
            tight = (not TOL) or (de.rad() <= TOL * abs(de.mid()) and dg.rad() <= TOL * abs(dg.mid()))
            if q['Lam'].imag < 0 and de < 0 and dg > 0 and tight:
                out['dLam'].add(q['Lam'].imag)
                out['deps'].add(q['deps'].imag)
                out['dg'].add(q['dg'].real)
                out['n'] += 1
                continue
            if dep >= maxdepth:
                raise AssertionError("end box failed at %r" % (fl(c.real), fl(c.imag)))
            xm = (xa + xb) / 2
            ym = (ya + yb) / 2
            for (a, b) in ((xa, xm), (xm, xb)):
                for (cc, d) in ((ya, ym), (ym, yb)):
                    stack.append((a, b, cc, d, dep + 1))
            out['mind'] = max(out['mind'], dep + 1)
    return out


def main():
    rho = arb(sys.argv[sys.argv.index('--rho') + 1]) if '--rho' in sys.argv else arb('0.3522')
    out = sys.argv[sys.argv.index('--out') + 1] if '--out' in sys.argv else 'disc_cert.json'
    global TOL
    TOL = float(sys.argv[sys.argv.index('--tol') + 1]) if '--tol' in sys.argv else 0.0
    phi0 = arb('0.02')
    t0 = time.time()
    z, M, S = sz.build(700)
    z0 = z[0]
    stats, R = certify_circle(S, z0, rho, phi0)
    E = certify_end_boxes(S, rho, phi0)
    # quotient ranges: include the end-box derivative ranges (segments from iR)
    qeps = (min(R['qeps'].lo, E['deps'].lo), max(R['qeps'].hi, E['deps'].hi))
    qg = (min(R['qg'].lo, E['dg'].lo), max(R['qg'].hi, E['dg'].hi))
    # sharpness: Re Z_+ changes sign on [0.3522, 0.3523] (real s), with Im Z_+ > 0, so a
    # point with Z_+/Z_- = Z_+/conj(Z_+) = -1 lies in (0.3522, 0.3523) and is not in M
    sharp = None
    if '--sharp' in sys.argv:
        lo = S['Zp'].enclose(acb(arb('0.3522')), arb(0))
        hi = S['Zp'].enclose(acb(arb('0.3523')), arb(0))
        assert lo.real < 0 and lo.imag > 0 and hi.real > 0 and hi.imag > 0
        # Im Z_+ > 0 on the whole segment: one ball of radius 5e-5 about the midpoint
        mid = S['Zp'].enclose(acb(arb('0.35225')), arb('0.00005'))
        assert mid.imag > 0
        sharp = dict(ReZp_03522=str(lo.real), ReZp_03523=str(hi.real), ImZp_segment=str(mid.imag))
    res = dict(
        sharpness=sharp,
        rho=str(rho), phi0=str(phi0), N=700, tol=TOL, M_tail=str(M),
        circle=stats, end_boxes=E['n'],
        Im_eps1_over_Re_s=qeps, Re_g_over_Re_s=qg,
        absZp_on_circle=(R['absZ'].lo, R['absZ'].hi),
        eta_max_abs_Aplus_minus_3pi4=R['eta'].hi,
        dLam_end=(E['dLam'].lo, E['dLam'].hi),
        seconds=round(time.time() - t0, 1),
    )
    print(json.dumps(res, indent=1))
    with open(os.path.join(HERE, out), 'w') as f:
        json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
