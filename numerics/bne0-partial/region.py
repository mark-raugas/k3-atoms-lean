# SPDX-License-Identifier: BSD-3-Clause
r"""region.py -- the near-slice region R_M in the chart beta = b a^{-3/2} (a = 1).
Along rays beta = r e^{i phi} from 0, continue the roots (0, -i, i) and the periods
Z_- (around r0, r-) and Z_+ (around r0, r+) from their slice values
BETA e^{-+3i pi/4}.  Report, per direction: the first r where Z_+/Z_- becomes real
(collinearity locus = boundary of the two-state component M), and A_+(beta) = arg Z_+
(continuous, A_+(0) = 3 pi/4), hence alpha_pm(beta) = (4/5)(3pi/2 or -pi/2 - A_+).
Non-rigorous (mpmath, dps 15)."""
import mpmath as mp
from cubic import roots, loop_periods
mp.mp.dps = 15
BETA = mp.beta(0.75, 1.5)
out = []
import sys
for jphi in [int(x) for x in sys.argv[1:]] or range(24):
    phi = 2*mp.pi*jphi/24
    r = [mp.mpc(0), mp.mpc(0, -1), mp.mpc(0, 1)]
    refm = BETA*mp.exp(-3j*mp.pi/4); refp = BETA*mp.exp(3j*mp.pi/4)
    argp = 3*mp.pi/4
    rad = 0; wall = None; rows = []
    dr = mp.mpf('0.01')
    while rad < 1.2:
        rad += dr
        beta = rad*mp.exp(1j*phi)
        new = roots(1, beta)
        nr = []
        for rr in r:
            j = min(range(len(new)), key=lambda i: abs(new[i]-rr)); nr.append(new.pop(j))
        r = nr
        disc = abs(4 + 27*beta**2)
        if disc < 0.05:
            wall = ('disc', float(rad)); break
        try:
            Zm = loop_periods(1, beta, r[0], r[1], r[2], kmax=0, N=300, ref=refm)[0]
            Zp = loop_periods(1, beta, r[0], r[2], r[1], kmax=0, N=300, ref=refp)[0]
        except ValueError:
            wall = ('loopfail(near disc)', float(rad)); break
        refm, refp = Zm, Zp
        a_new = mp.arg(Zp)
        argp = argp + ((a_new - argp + mp.pi) % (2*mp.pi) - mp.pi)
        rows.append((float(rad), float(argp)))
        if mp.im(Zp*mp.conj(Zm)) >= 0:
            wall = ('ms', float(rad)); break
    # A_+ at a few radii
    sel = {round(x[0], 2): x[1] for x in rows}
    out.append((float(phi), wall, [(rr, sel.get(rr)) for rr in (0.05, 0.1, 0.2, 0.3)]))
    print(f"phi={float(phi/mp.pi):5.3f}pi  wall={wall}  A+ at r=.05,.1,.2,.3:",
          [None if v is None else round(v/float(mp.pi), 4) for _, v in out[-1][2]], flush=True)
