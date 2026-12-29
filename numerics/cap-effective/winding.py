# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
winding.py -- certified winding number of D(a) (b = 0, hbar = 1) around a
polygon P inscribed in |a| = 4.501, with the certified evaluator ../cap/dcert.py
only (trust base: dcert + Arb; no asymptotic input).

Per edge S = [p, q] (p, q exact doubles):
  c  = a double near (p + q)/2,  B = box(c, h) with S in B;
  point jet  d_0..d_6 of D at c          (dcert.D_jet(c, order=6));
  ball  jet  d_7 on B                    (dcert.D_jet(B, order=7)), M = sup |d_7|;
  for a in S:  D(a) = sum_{k<=6} d_k (a - c)^k + R,  |R| <= M |a - c|^7
     (Cauchy--Taylor remainder along the segment [c, a] in B);
  E = Horner(d, S - c) + disc(M h^7) is a convex box containing D(S).
  If 0 is not in E, the continuous argument of D on S varies by less than pi,
  so its increment is the principal Arg(D(q)/D(p)), with D(p), D(q) enclosed
  by the same Taylor form.  An edge that fails is split at its midpoint.
The sum of the increments is 2 pi times the number of zeros inside P
(argument principle; P is star-shaped about 0 with increasing vertex angles,
hence a Jordan curve).  P lies in the annulus d_min <= |a| <= max |p_j|,
with d_min (distance from 0 to the edge lines) asserted > rho_0.

Usage: python winding.py [--N 720] [--R 4.501] [--procs 2] [--out cert_W.json]
At most 2 processes (spawn), each single-threaded.
"""
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
CAP = os.path.join(HERE, '..', 'cap')
K = 6
MAXPROC = 2


def hexc(z):
    return [float(z.real.mid()).hex(), float(z.imag.mid()).hex()]


def edge(args):
    """certify the edge [p, q] (pairs of doubles); returns a list of records
    (one per sub-edge after splitting)."""
    (pr, pi_), (qr, qi), prec, depth = args
    sys.path.insert(0, CAP)
    from flint import acb, arb, ctx
    import dcert
    ctx.prec = prec
    p, q = acb(pr, pi_), acb(qr, qi)
    mid = (p + q)/2
    c = acb(float(mid.real.mid()), float(mid.imag.mid()))
    h = max(abs(p - c).upper(), abs(q - c).upper())*arb('1.0000001')
    h = h.upper()
    B = acb(arb(c.real.mid(), h), arb(c.imag.mid(), h))
    t0 = time.time()
    sp, _ = dcert.D_jet(c, order=K)
    d = dcert.cf(sp)
    sb, _ = dcert.D_jet(B, order=K + 1)
    M = abs(dcert.cf(sb)[K + 1]).upper()
    rem = (M*h**(K + 1)).upper()

    def horner(t):
        v = acb(0)
        for ck in reversed(d):
            v = v*t + ck
        return v + acb(arb(0, rem), arb(0, rem))
    tS = (mid - c) + (q - p)/2*arb(0, 1)          # S - c
    E = horner(tS)
    ok = not E.overlaps(acb(0))
    if ok:
        Dp, Dq = horner(p - c), horner(q - c)
        inc = (Dq/Dp).arg()
        ok = inc.rad() < arb('0.1') and abs(inc).upper() < arb(3)
    if not ok:
        dcert.require(depth < 8, "edge splitting too deep")
        m = acb(float(mid.real.mid()), float(mid.imag.mid()))
        return (edge(((pr, pi_), (float(m.real.mid()), float(m.imag.mid())), prec, depth + 1)) +
                edge(((float(m.real.mid()), float(m.imag.mid())), (qr, qi), prec, depth + 1)))
    return [{'p': hexc(p), 'q': hexc(q), 'c': hexc(c), 'h': float(h.mid()),
             'rem': float(rem.mid()), 'absD_min': float(abs(E).lower().mid()),
             'inc_mid': inc.mid().str(40, radius=False), 'inc_rad': float(inc.rad()),
             'sec': round(time.time() - t0, 2)}]


def main(argv):
    def opt(n, d):
        return type(d)(argv[argv.index(n) + 1]) if n in argv else d
    N = opt('--N', 720)
    Rr = opt('--R', 4.501)
    procs = min(opt('--procs', 2), MAXPROC)
    prec = opt('--prec', 128)
    out = opt('--out', os.path.join(HERE, 'cert_W.json'))
    sys.path.insert(0, CAP)
    from flint import acb, arb, ctx
    ctx.prec = prec
    verts = []
    for j in range(N):
        z = arb(Rr)*acb(0, 2*arb.pi()*j/N).exp()
        verts.append((float(z.real.mid()), float(z.imag.mid())))
    jobs = [(verts[j], verts[(j + 1) % N], prec, 0) for j in range(N)]
    t0 = time.time()
    if procs > 1:
        import multiprocessing as mp
        with mp.get_context('spawn').Pool(procs) as pool:
            res = pool.map(edge, jobs, chunksize=8)
    else:
        res = [edge(j) for j in jobs]
    recs = [r for rr in res for r in rr]
    # geometry: closed polygon, inner distance, outer radius
    total = arb(0)
    dmin = None
    rmax = arb(0)
    for i, r in enumerate(recs):
        p = acb(float.fromhex(r['p'][0]), float.fromhex(r['p'][1]))
        q = acb(float.fromhex(r['q'][0]), float.fromhex(r['q'][1]))
        nxt = recs[(i + 1) % len(recs)]['p']
        assert r['q'] == nxt, "polygon not closed"
        dl = (abs((p.conjugate()*q).imag)/abs(q - p)).lower()
        dmin = dl if dmin is None or dl < dmin else dmin
        rmax = max(rmax, abs(p).upper())
        total += arb(r['inc_mid'], r['inc_rad'])
    wind = total/(2*arb.pi())
    n = int(round(float(wind.mid())))
    certified = bool(abs(wind - n) < arb('0.25'))
    rho0 = (2*arb.pi()/((arb(3)/4).gamma()*(arb(3)/2).gamma()/(arb(9)/4).gamma()))**arb(0.8)
    inner_ok = bool(dmin > rho0)
    cpu = sum(r['sec'] for r in recs)
    res = {'N_initial': N, 'R': Rr, 'prec': prec, 'K': K, 'edges': len(recs),
           'winding': n, 'certified': certified and inner_ok,
           'sum_increments': total.str(20), 'winding_ball': wind.str(15),
           'd_min': dmin.str(12), 'r_max': rmax.str(12), 'rho0': rho0.str(12),
           'min_absD_on_P': min(r['absD_min'] for r in recs),
           'cpu_s': round(cpu, 1), 'wall_s': round(time.time() - t0, 1),
           'procs': procs, 'records': recs}
    with open(out, 'w') as fh:
        json.dump(res, fh, separators=(',', ':'))
    print("edges %d, winding number %d (ball %s), certified %s"
          % (len(recs), n, wind.str(10), res['certified']))
    print("polygon in %s <= |a| <= %s; rho_0 = %s" % (dmin.str(10), rmax.str(10), rho0.str(10)))
    print("CPU %.0f s, wall %.0f s on %d processes" % (cpu, time.time() - t0, procs))


if __name__ == '__main__':
    main(sys.argv[1:])
