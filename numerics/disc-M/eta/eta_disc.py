# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
eta_disc.py -- independent recertification of lem:det-disc, and the eta(r) of lem:det-disc(b).

Uses eta_series.py (closed-form z_n, mean-value enclosures), not ../series_z.py.

  python -I eta_disc.py circle  --rho 0.3522 [--phi0 0.02]   C1-C4 on |s| = rho
  python -I eta_disc.py sharp                                 Re Z+ sign change on [0.3522, 0.3523]
  python -I eta_disc.py eta     --rho R --target ETA          max |A+ - 3pi/4| on |s| = R <= ETA
  python -I eta_disc.py ratios  --rho R --tc LO HI --tg LO HI  c = -Im eps1/Re s, d = Re g/Re s in [LO, HI]
  python -I eta_disc.py small                                 U, V, m_e, m_g at r = 0.1 and the 5.91 bound
  python -I eta_disc.py misc                                  constants, A+(0.2), numerical radius

At most 16 worker processes (--jobs).  Results are printed as JSON.
"""
import argparse
import json
import math
import sys
import time
from multiprocessing import Pool

import os

from flint import acb, arb, ctx

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))   # -I drops the script dir
import eta_series as rs  # noqa: E402

ctx.prec = 448
SER = None
Z0 = None


def init():
    global SER, Z0
    ctx.prec = 448
    z, M, SER = rs.build(700)
    Z0 = z[0]


def A(x):
    """Exact decimal radius: arb('0.3522'), not the double nearest to it."""
    return arb(repr(x)) if isinstance(x, float) else arb(x)


def pt(rho, phi):
    return acb(A(rho) * arb(phi).cos(), A(rho) * arb(phi).sin())


def avoids_negreal(x):
    return x.real.lower() > 0 or x.imag.lower() > 0 or x.imag.upper() < 0


# --------------------------------------------------------------------------------------------
# circle: arcs [phi_a, phi_b]; centre at the midpoint, radius rho*(phi_b - phi_a)/2 (>= half chord)

def arc_check(args):
    rho, pa, pb, kind, depth = args
    pm = (pa + pb) / 2
    c = pt(rho, pm)
    r = A(rho) * (arb(pb) - arb(pa)) / 2
    Q = rs.quantities(SER, c, r)
    ok = avoids_negreal(Q['Zp'] / Z0) and Q['P'].imag.upper() < 0
    absZ = (float(abs(Q["Zp"]).lower().mid()), float(abs(Q["Zp"]).upper().mid()))
    ok3 = True
    if kind == 'right':
        ok3 = (Q['P'].real.upper() < 0 and Q['eps'].imag.upper() < 0 and Q['g'].real.lower() > 0)
    if ok and ok3:
        return [('ok', pa, pb, kind, depth, absZ)]
    if depth >= 14:
        return [('FAIL', pa, pb, kind, depth, absZ)]
    return arc_check((rho, pa, pm, kind, depth + 1)) + arc_check((rho, pm, pb, kind, depth + 1))


def box_check(args):
    x0, x1, y0, y1, depth = args
    c = acb((x0 + x1) / 2, (y0 + y1) / 2)
    half = max(x1 - x0, y1 - y0) / 2 * math.sqrt(2) * (1 + 1e-12)
    Q = rs.quantities(SER, c, arb(half))
    sgn = 1 if y0 > 0 else -1
    ok = (Q['Lam'].imag.upper() < 0 and Q['deps'].imag.upper() < 0 and Q['dg'].real.lower() > 0)
    if ok:
        return [('ok', x0, x1, y0, y1, depth)]
    if depth >= 16:
        return [('FAIL', x0, x1, y0, y1, depth)]
    xm, ym = (x0 + x1) / 2, (y0 + y1) / 2
    out = []
    for a, b in ((x0, xm), (xm, x1)):
        for c_, d in ((y0, ym), (ym, y1)):
            out += box_check((a, b, c_, d, depth + 1))
    return out


def circle(rho, phi0, jobs, K=512):
    # pieces: right arc |phi| <= pi/2 - phi0; end arcs; left arc
    hp = math.pi / 2
    pieces = []
    edges = [(-hp + phi0, hp - phi0, 'right'), (hp - phi0, hp + phi0, 'end'),
             (hp + phi0, 3 * hp - phi0, 'left'), (3 * hp - phi0, 3 * hp + phi0, 'end')]
    for a, b, kind in edges:
        n = max(2, int(K * (b - a) / (2 * math.pi)))
        for k in range(n):
            pieces.append((rho, a + (b - a) * k / n, a + (b - a) * (k + 1) / n, kind, 0))
    # NB: floats for the arc ends; the arcs abut exactly (same float), so the circle is covered.
    with Pool(jobs, initializer=init) as P:
        res = sum(P.map(arc_check, pieces, chunksize=4), [])
        # end boxes: 0 <= x <= rho sin phi0, rho cos phi0 <= |y| <= rho (slightly enlarged)
        x1 = rho * math.sin(phi0) * 1.0001
        y0 = rho * math.cos(phi0) * 0.9999
        nb = 16
        boxes = []
        for sgn in (1, -1):
            for i in range(4):
                for j in range(nb):
                    ya = y0 + (rho * 1.0001 - y0) * j / nb
                    yb = y0 + (rho * 1.0001 - y0) * (j + 1) / nb
                    if sgn < 0:
                        ya, yb = -yb, -ya
                    boxes.append((x1 * i / 4, x1 * (i + 1) / 4, ya, yb, 0))
        bres = sum(P.map(box_check, boxes, chunksize=2), [])
    fails = [x for x in res if x[0] != 'ok']
    bfails = [x for x in bres if x[0] != 'ok']
    kinds = {}
    for x in res:
        kinds[x[3]] = kinds.get(x[3], 0) + 1
    return dict(rho=rho, phi0=phi0, arcs=len(res), kinds=kinds, arc_fails=len(fails),
                boxes=len(bres), box_fails=len(bfails),
                min_absZp_lower=min(x[5][0] for x in res),
                fail_examples=[list(map(str, f)) for f in (fails + bfails)[:5]])


# --------------------------------------------------------------------------------------------

def eta_piece(args):
    """Upper bound of |Arg(Z+/z0)| on an arc, bisected only while it exceeds the target."""
    rho, pa, pb, depth, target = args
    c = pt(rho, (pa + pb) / 2)
    r = A(rho) * (arb(pb) - arb(pa)) / 2
    Zp, _ = SER['Zp'].enc(c, r)
    u = Zp / Z0
    if not avoids_negreal(u):
        up = float('inf')
    else:
        a = u.arg()
        up = float(max(abs(a.upper().mid()), abs(a.lower().mid())))
    if up > target and depth < 16:
        pm = (pa + pb) / 2
        return (eta_piece((rho, pa, pm, depth + 1, target))
                + eta_piece((rho, pm, pb, depth + 1, target)))
    Zc, _ = SER['Zp'].enc(c, 0)
    return [(up, float(abs((Zc / Z0).arg().mid())))]


def eta(rho, jobs, target, K=1024):
    pieces = [(rho, 2 * math.pi * k / K, 2 * math.pi * (k + 1) / K, 0, target) for k in range(K)]
    with Pool(jobs, initializer=init) as P:
        res = sum(P.map(eta_piece, pieces, chunksize=4), [])
    up = max(x[0] for x in res)
    return dict(rho=rho, target=target, certified=up <= target, eta_upper=up,
                eta_sampled=max(x[1] for x in res), pieces=len(res))


# --------------------------------------------------------------------------------------------
# ratios on the right half-disc of radius R: arc pieces (quotients) and end boxes (derivatives)

def ratio_arc(args):
    """Enclosures of c = -Im eps1/Re s and d = Re g/Re s on an arc piece of |s| = R, bisected
    only while they leave the claimed intervals tc, tg."""
    R, pa, pb, depth, tc, tg = args
    c = pt(R, (pa + pb) / 2)
    r = A(R) * (arb(pb) - arb(pa)) / 2
    Q = rs.quantities(SER, c, r)
    D = arb(c.real.mid(), (r + c.real.rad()).upper())   # Re s over the disc
    good = D.lower() > 0
    if good:
        cc = -Q['eps'].imag / D
        cg = Q['g'].real / D
        lo1, hi1 = float(cc.lower().mid()), float(cc.upper().mid())
        lo2, hi2 = float(cg.lower().mid()), float(cg.upper().mid())
        good = lo1 >= tc[0] and hi1 <= tc[1] and lo2 >= tg[0] and hi2 <= tg[1]
    if not good and depth < 16:
        pm = (pa + pb) / 2
        return (ratio_arc((R, pa, pm, depth + 1, tc, tg))
                + ratio_arc((R, pm, pb, depth + 1, tc, tg)))
    if not good:
        return [('FAIL', pa, pb)]
    Qc = rs.quantities(SER, c, 0)
    Dc = c.real
    return [('ok', lo1, hi1, lo2, hi2, float((-Qc['eps'].imag / Dc).mid()),
             float((Qc['g'].real / Dc).mid()))]


def ratio_box(args):
    """Ranges of -Im eps1' and Re g' on a box near +-iR (segments from iR to the arc)."""
    x0, x1, y0, y1, depth, tc, tg = args
    c = acb((x0 + x1) / 2, (y0 + y1) / 2)
    half = max(x1 - x0, y1 - y0) / 2 * math.sqrt(2) * (1 + 1e-12)
    Q = rs.quantities(SER, c, arb(half))
    cc = -Q['deps'].imag
    cg = Q['dg'].real
    lo1, hi1 = float(cc.lower().mid()), float(cc.upper().mid())
    lo2, hi2 = float(cg.lower().mid()), float(cg.upper().mid())
    good = lo1 >= tc[0] and hi1 <= tc[1] and lo2 >= tg[0] and hi2 <= tg[1]
    if not good and depth < 7:
        xm, ym = (x0 + x1) / 2, (y0 + y1) / 2
        out = []
        for a, b in ((x0, xm), (xm, x1)):
            for c_, d in ((y0, ym), (ym, y1)):
                out += ratio_box((a, b, c_, d, depth + 1, tc, tg))
        return out
    if not good:
        return [('FAIL', x0, x1, y0, y1)]
    Qc = rs.quantities(SER, c, 0)
    return [('ok', lo1, hi1, lo2, hi2, float((-Qc['deps'].imag).mid()), float(Qc['dg'].real.mid()))]


def ratios(R, jobs, tc, tg, phi0=0.02, K=1024):
    hp = math.pi / 2
    a, b = -hp + phi0, hp - phi0
    pieces = [(R, a + (b - a) * k / K, a + (b - a) * (k + 1) / K, 0, tc, tg) for k in range(K)]
    x1 = R * math.sin(phi0) * 1.0001
    y0 = R * math.cos(phi0) * 0.9999
    y1 = R * 1.0001
    # near-square cells: side about (y1 - y0)/2
    ny = 2
    nx = max(4, math.ceil(x1 / ((y1 - y0) / ny)))
    boxes = []
    for sgn in (1, -1):
        for i in range(nx):
            for j in range(ny):
                ya = y0 + (y1 - y0) * j / ny
                yb = y0 + (y1 - y0) * (j + 1) / ny
                if sgn < 0:
                    ya, yb = -yb, -ya
                boxes.append((x1 * i / nx, x1 * (i + 1) / nx, ya, yb, 0, tc, tg))
    with Pool(jobs, initializer=init) as P:
        res = sum(P.map(ratio_arc, pieces, chunksize=8), [])
        bres = sum(P.map(ratio_box, boxes, chunksize=2), [])
    allr = res + bres
    fails = [x for x in allr if x[0] != 'ok']
    oks = [x for x in allr if x[0] == 'ok']
    return dict(R=R, claimed_c=tc, claimed_cprime=tg, fails=len(fails),
                certified=not fails,
                enclosed_c=[min(x[1] for x in oks), max(x[2] for x in oks)],
                enclosed_cprime=[min(x[3] for x in oks), max(x[4] for x in oks)],
                sampled_c=[min(x[5] for x in oks), max(x[5] for x in oks)],
                sampled_cprime=[min(x[6] for x in oks), max(x[6] for x in oks)],
                pieces=len(res), boxes=len(bres))


# --------------------------------------------------------------------------------------------

def small():
    init()
    from flint import acb_poly
    K = 400
    z, M, ser = rs.build(K + 2)
    r = arb('0.1')
    z0 = z[0]
    # U, V
    absr = [abs(z[n] / z0) for n in range(K)]
    U = sum((absr[n] * r ** n for n in range(1, K)), arb(0))
    # tail of U: |z_n/z0| r^n <= (M/|z0|) t^n /n^2 for n >= K
    t = r / rs.RC
    tailU = (M / abs(z0) * t ** K / (1 - t)).upper()
    U = U + arb(0, tailU)
    V = U - absr[1] * r
    bound = V + U ** 2 / (2 * (1 - U))
    # m_e, m_g from products of truncated series; truncation tails bounded crudely below
    zp = acb_poly(z[:K])
    c2 = acb_poly([arb((m + 1) * (6 * m + 1)) / 8 * z[m + 1] for m in range(K)])
    c2b = acb_poly([(arb((m + 1) * (6 * m + 1)) / 8 * z[m + 1]).conjugate() for m in range(K)])
    e = -(zp * c2)
    g = zp * c2b
    me = sum((n * abs(e[n]) * r ** (n - 1) for n in range(2, K)), arb(0))
    mg = sum((n * abs(g[n]) * r ** (n - 1) for n in range(2, K)), arb(0))
    # Coefficients n >= K of the true products, and the missing cross terms of the truncation
    # for n < K, are absent above only for n >= K: truncating both factors at K leaves e[n],
    # n < K, exact.  Tail n >= K: |z_k| <= W rc^-k, |c_m| <= (3/4) M1 rc^-(m+1), so
    # |e_n| <= (n+1)(3/4) W M1 rc^-(n+1) and sum_{n>=K} n|e_n| r^(n-1) <= C sum n(n+1) t^n.
    w = [z[n] * rs.RC ** n for n in range(4)]
    M1 = max(abs(w[1]).upper(), (4 * abs(w[2])).upper())
    W = max(abs(w[0]).upper(), M1)
    C = arb(3) / 4 * W * M1 / (rs.RC * r)
    q = t * (arb(K + 2) / K)
    tail_e = (C * K * (K + 1) * t ** K / (1 - q)).upper()
    me = me + arb(0, tail_e)
    mg = mg + arb(0, tail_e)
    # Taylor data
    g14 = arb(1) / 4
    G = g14.gamma()
    cp = G ** 4 / (64 * arb.pi()) + 21 * arb.pi() ** 3 / (5 * G ** 4)
    cm = G ** 4 / (64 * arb.pi()) - 21 * arb.pi() ** 3 / (5 * G ** 4)
    k = absr[1]
    # monotonicity of m(r)/r on (0, 0.1]: coefficients >= 0, so automatic
    return dict(U=str(U), V=str(V), bound_A_linear=str(bound), bound_over_r2=str(bound / r ** 2),
                m_e=str(me), m_e_over_r=str(me / r), m_g=str(mg), m_g_over_r=str(mg / r),
                eps0=str(e[0]), deps0=str(e[1]), c_plus=str(cp), g1=str(g[1]), c_minus=str(cm),
                k=str(k), tail_e=tail_e)


def misc():
    init()
    out = {}
    # A+(0.2)/pi, against the value of A_+(0.2) quoted after Lemma C.29: 0.588994531275, Z0 = -0.296947473909 + 1.03428325508 i
    Zc, _ = SER['Zp'].enc(acb('0.2'), 0)
    out['Zp(0.2)'] = str(Zc)
    out['A+(0.2)/pi'] = str(Zc.arg() / arb.pi())
    Ap = Zc.arg() / arb.pi()
    out['window_at_0.2_over_pi'] = [str(-(arb(1) / 2 + Ap) * 4 / 5), str((arb(3) / 2 - Ap) * 4 / 5)]
    # numerical radius of the first real point with Re Z+ = 0
    lo, hi = 0.3522, 0.3523
    for _ in range(40):
        m = (lo + hi) / 2
        Z, _ = SER['Zp'].enc(acb(m), 0)
        if Z.real.mid() < 0:
            lo = m
        else:
            hi = m
    out['s_star'] = lo
    # symmetry checks at a random point
    s = acb('0.21', '0.13')
    sb = -s.conjugate()
    q = rs.quantities(SER, s, 0)
    qb = rs.quantities(SER, sb, 0)
    out['sym_eps'] = str(qb['eps'] - q['eps'].conjugate())
    out['sym_g'] = str(qb['g'] + q['g'].conjugate())
    # eps1, g at 0: pi/10, c_-
    P = {k: SER[k].p for k in SER}
    out['eps(0)'] = str(-(P['Zp'][0] * P['Qp'][0])); out['pi/10'] = str(arb.pi() / 10)
    out['deps(0)'] = str(-(P['Zp'][1] * P['Qp'][0] + P['Zp'][0] * P['Qp'][1]))
    out['dg(0)'] = str(P['Zp'][1] * P['Qm'][0] + P['Zp'][0] * P['Qm'][1])
    # where is |Z+| smallest on the circle, and the nearest zero of Z+ outside
    best = (9, 0)
    for k in range(3600):
        ph = 2 * math.pi * k / 3600
        Z, _ = SER['Zp'].enc(pt(0.3522, ph), 0)
        a = abs(Z).mid()
        if a < best[0]:
            best = (float(a), ph / math.pi)
    out['min|Z+| on circle (sampled), arg/pi'] = best
    return out


def sharp():
    init()
    out = {}
    for x in ('0.3522', '0.3523'):
        Z, _ = SER['Zp'].enc(acb(x), 0)
        out['ReZp_' + x] = str(Z.real)
    # Im Z+ > 0 on the segment, by 64 discs
    lo = 1e9
    for k in range(64):
        c = 0.3522 + 0.0001 * (k + 0.5) / 64
        Z, _ = SER['Zp'].enc(acb(c), arb(0.0001 / 128 * 1.0000001))
        lo = min(lo, Z.imag.lower().mid())
    out['min_ImZp_segment_lower'] = float(lo)
    return out


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('task')
    ap.add_argument('--rho', type=float, default=0.3522)
    ap.add_argument('--phi0', type=float, default=0.02)
    ap.add_argument('--jobs', type=int, default=16)
    ap.add_argument('--target', type=float, default=float('inf'))
    ap.add_argument('--tc', type=float, nargs=2, default=(-1e300, 1e300))
    ap.add_argument('--tg', type=float, nargs=2, default=(-1e300, 1e300))
    a = ap.parse_args()
    assert a.jobs <= 16
    t0 = time.time()
    if a.task == 'circle':
        out = circle(a.rho, a.phi0, a.jobs)
    elif a.task == 'eta':
        out = eta(a.rho, a.jobs, a.target)
    elif a.task == 'ratios':
        out = ratios(a.rho, a.jobs, tuple(a.tc), tuple(a.tg))
    elif a.task == 'small':
        out = small()
    elif a.task == 'misc':
        out = misc()
    elif a.task == 'sharp':
        out = sharp()
    else:
        sys.exit('unknown task')
    out['seconds'] = round(time.time() - t0, 1)
    print(json.dumps(out, indent=1, default=str))
