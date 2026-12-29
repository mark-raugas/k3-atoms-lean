# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
checker.py -- independent re-verification of cert_V.json (vcert.py) and
cert_R0.json (rouche.py).  It does not import either script: it reads the
stored hints (step centres m_j, steps Delta_j, radii r_j, phases phi_j,
signs sigma_j), re-checks every hypothesis of Lemmas E1-E6 in Arb, re-sums
the bound for V, re-checks the tails (E4), and recomputes the zero-free and
Rouche statements (Z1-Z4) from the re-verified V.  Exit status 0 iff all pass.

Usage: python checker.py [--full] [cert_V.json cert_R0.json cert_W.json zeros/]
  default: re-verifies V (E1-E6), Z1-Z4, and the census certificates
           (winding polygon and increments, Krawczyk boxes, consistency);
  --full:  also recomputes every winding edge and every Krawczyk test with
           ../cap/dcert.py (2 processes, about 6.5 min).
"""
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))

from flint import acb, acb_series, arb, ctx

P = 8        # Taylor order (E2'); must match nothing in the generator: any P works
NS = 8       # sub-intervals for the |psi| integral


def need(c, msg):
    if not c:
        raise SystemExit("CHECK FAILED: " + msg)


def ex(shex):
    """exact arb from the hex string of a double."""
    return arb(float.fromhex(shex))


def box(m, R):
    R = arb(R).upper()
    return acb(arb(m.real.mid(), R), arb(m.imag.mid(), R))


def f(z):
    return z*(z*z + 1)


def psi(z):
    z2 = z*z
    return -(21*z2*z2 + 6*z2 + 5)/(16*z*z2*(z2 + 1)**3)


def br(F, phi):
    Fe = F*acb(0, -phi).exp()
    need(Fe.real > 0, "branch half-plane")
    return 1/(Fe.sqrt()*acb(0, phi/2).exp())


def coeffs(z, sg, phi, L):
    old = ctx.cap
    ctx.cap = max(old, L + 2)
    try:
        e, h = acb(0, -phi).exp(), sg*acb(0, -phi/2).exp()
        x = acb_series([z], prec=L)
        for _ in range(L):
            F = f(x)*e
            need(F.coeffs()[0].real > 0, "series branch")
            x = z + (h*F.rsqrt()).integral()
        c = x.coeffs()
        return c + [acb(0)]*(L - len(c))
    finally:
        ctx.cap = old


def check_end(steps, final, m0, g0, end):
    m, rho, gc = m0, arb(0), g0
    V = arb(0)
    for j, st in enumerate(steps):
        need(acb(ex(st['m'][0]), ex(st['m'][1])) == m or j == 0 and
             acb(ex(st['m'][0]), ex(st['m'][1])).overlaps(m), "centre %d" % j)
        D, r, phi, sg = ex(st['D']), ex(st['r']), ex(st['phi']), st['s']
        Bt = box(m, rho + r)
        F = f(Bt)
        need(abs(F).lower() > 0, "turning point")
        need((1/abs(F).lower().sqrt())*abs(D) <= r, "E1 at step %d" % j)
        gB = sg*br(F, phi)
        need(gB.overlaps(gc) and not (-gB).overlaps(gc), "E3 at step %d" % j)
        lam = (D*(-(3*Bt*Bt + 1)*gB**3/2)).real.upper().exp().upper()
        cm = coeffs(m, sg, phi, P + 2)
        cB = coeffs(Bt, sg, phi, P + 2)
        rem = abs(D)**(P + 1)*abs(cB[P + 1]).upper()
        mb = acb(0)
        for c in reversed(cm[:P + 1]):
            mb = mb*D + c
        nxt = steps[j + 1]['m'] if j + 1 < len(steps) else final['m']
        m1 = acb(ex(nxt[0]), ex(nxt[1]))
        rho1 = (lam*rho + rem + abs(mb - m1).upper()).upper()
        need(abs(m1 - m).upper() + rho1 <= (rho + r).lower(), "containment %d" % j)
        gc1 = sg*br(f(m1), phi)
        old = ctx.cap
        ctx.cap = max(old, P + 4)
        pm = psi(acb_series(cm, prec=P + 2)).coeffs()
        pB = psi(acb_series(cB, prec=P + 2)).coeffs()
        dps = psi(acb_series([Bt, 1], prec=2)).coeffs()[1]
        ctx.cap = old
        pm = pm + [acb(0)]*(P + 2 - len(pm))
        unif = abs(D)**(P + 1)*abs(pB[P + 1]).upper() + abs(dps).upper()*rho*(lam if lam > 1 else arb(1))
        h = D/NS
        for i in range(NS):
            tb = arb((i + arb(1)/2)*h.mid(), abs(h.mid())/2*arb(1.0000001))
            val = acb(0)
            for c in reversed(pm[:P + 1]):
                val = val*tb + c
            V += abs(h)*abs(val).upper()
        V += abs(D)*unif
        m, rho, gc = m1, rho1, gc1
    # tail (E4)
    B = box(m, rho)
    R1 = (abs(B).lower()*arb('0.999')).lower()
    need(R1 > 4, "R1")
    rot = acb(1) if end == 0 else acb(0, -4*arb.pi()/5).exp()
    chi = B*rot
    need(abs(chi.arg()).upper() < arb.pi()/4, "tail sector")
    c = acb(1) if end == 0 else acb(0, 2*arb.pi()/5).exp()
    w = arb(2)/5*chi**arb(2.5) + c*chi**arb(0.5)
    cm_ = m*rot
    Gp = rot*(cm_**arb(1.5) + c*cm_**arb(-0.5)/2)    # dG/dxi = e^{-4 pi i/5}(...) at S_2
    want = 1 if end == 0 else -1
    need(abs(Gp*gc - want).upper() < arb('0.5'), "tail orientation")
    q = 1/(R1*R1)
    eta0 = (q*q/(4*(1 - q))).upper()
    need(eta0 < arb('0.01'), "eta0")
    W0 = w.real.lower()
    need(W0 > 0 and arb(5)/2*W0/(1 + arb(5)/2*q) > R1**arb(2.5), "T1")
    Keta = (arb(2)/5*(1 + arb(5)/2*q))**arb(1.6)/(4*(1 - q))
    Ieta = Keta*W0**arb(-0.6)/(arb('0.6')*(1 - eta0))
    need(arb(2)/5*(((abs(w.imag).upper() + Ieta)/W0).atan() + (arb(5)/2*q).asin())
         < arb.pi()/4, "T2")
    Kpsi = (21 + 6*q + 5*q*q)/(16*(1 - q)**3)
    V += Kpsi*((1 + arb(5)/2*q)/(arb(5)/2))**2/((1 - eta0)*W0)
    return V.upper(), len(steps)


def main(argv):
    full = '--full' in argv
    argv = [a for a in argv if not a.startswith('--')]
    pv = argv[0] if argv else os.path.join(HERE, 'cert_V.json')
    pr = argv[1] if len(argv) > 1 else os.path.join(HERE, 'cert_R0.json')
    pw = argv[2] if len(argv) > 2 else os.path.join(HERE, 'cert_W.json')
    pz = argv[3] if len(argv) > 3 else os.path.join(HERE, 'zeros')
    t0 = time.time()
    cv = json.load(open(pv))
    ctx.prec = int(cv['prec'])
    s = ex(cv['s'])
    need(0 < s < 1, "s")
    m0 = acb(0, s)
    g0 = acb(0, -arb.pi()/4).exp()/(s*(1 - s*s)).sqrt()
    Vt = arb(0)
    for end in (0, 2):
        e = cv['end%d' % end]
        Vi, n = check_end(e['steps'], e['final'], m0, g0, end)
        print("end S_%d: %d steps verified, contribution <= %s" % (end, n, Vi.str(10, radius=False)))
        Vt += Vi
    Vt = Vt.upper()
    Vdec = arb(cv['V_upper_decimal'])
    need(Vt <= Vdec, "V decimal bound")
    print("V <= %s <= %s  (verified)" % (Vt.str(12, radius=False), cv['V_upper_decimal']))

    # ------------------------------------------------ Z1-Z4 from the verified V
    cr = json.load(open(pr))
    ctx.prec = 128
    V = Vdec
    beta = (arb(3)/4).gamma()*(arb(3)/2).gamma()/(arb(9)/4).gamma()
    K2 = (arb(1)/4).gamma()*(arb(1)/2).gamma()/(arb(3)/4).gamma()/16

    def eps(r):
        y = (arb(r).lower()**arb(-1.25)).upper()
        return (K2*y + ((V*y).exp() - 1 - V*y)/2).upper()
    rzf = cr['R_zf']['two-term (Z1)']
    need(eps(arb(rzf)) < 1, "R_zf")
    r0 = (2*arb.pi()/beta)**arb(0.8)
    e0 = eps(r0)
    need(e0 < arb('0.3') and 4*e0 + 1 - (2*e0).exp() > e0, "R_0 = rho_0")
    for row in cr['discs']:
        k = row['k']
        wk = (2*k + 1)*arb.pi()
        ek = eps(((wk - 1)/beta)**arb(0.8))
        dk = 2*ek
        need(dk < 1 and 2*dk + 1 - dk.exp() > ek, "Z4 k=%d" % k)
        ra = arb(4)/5*dk*((wk + dk)/beta)**arb(0.8)/(wk - dk)
        need(ra.upper() <= arb(row['r_a'])*arb('1.000001'), "r_a k=%d" % k)
    print("R_zf = %s, R_0 = rho_0 = %s (eps = %s), %d discs: verified"
          % (rzf, r0.str(8), e0.str(5), len(cr['discs'])))
    census(pw, pz, cr, beta, r0, eps, full)
    print("ALL CHECKS PASSED  (%.1f s)" % (time.time() - t0))


# ---------------------------------------------------------------- census

def iota(z):
    """iota(a) = w^{-1} conj(a), on balls (an enclosure of the image box)."""
    return acb(0, -2*arb.pi()/5).exp()*z.conjugate()


def census(pw, pz, cr, beta, r0, eps, full):
    """(W) the winding certificate: closed star polygon, inner distance > rho_0,
    sum of the certified increments = 2 pi * 2;  (K) the Krawczyk boxes of a_n,
    n = 0..79 (re-tested from scratch with --full);  (C) consistency with the
    Rouche discs: a_0, iota a_0 inside the polygon and distinct; a_n in
    D(-|b_n|, r_n) for 1 <= n <= 79; discs pairwise disjoint and outside the
    polygon; |beta |a_n|^{5/4} - (2n+1) pi| < delta_n."""
    cw = json.load(open(pw))
    recs = cw['records']
    ctx.prec = 128
    tot = arb(0)
    dmin, rmax = None, arb(0)
    angs = []
    for i, r in enumerate(recs):
        p = acb(ex(r['p'][0]), ex(r['p'][1]))
        q = acb(ex(r['q'][0]), ex(r['q'][1]))
        need(r['q'] == recs[(i + 1) % len(recs)]['p'], "polygon not closed")
        dl = (abs((p.conjugate()*q).imag)/abs(q - p)).lower()
        need((p.conjugate()*q).imag > 0, "edge %d not counter-clockwise" % i)
        dmin = dl if dmin is None or dl < dmin else dmin
        rmax = rmax if abs(p).upper() < rmax else abs(p).upper()
        angs.append(float(p.arg().mid()))
        tot += arb(r['inc_mid'], r['inc_rad'])
    # star-shaped about 0 with monotone angle: the turning angles sum to 2 pi
    turn = sum((angs[(i + 1) % len(angs)] - angs[i]) % (2*math.pi) for i in range(len(angs)))
    need(abs(turn - 2*math.pi) < 1e-9, "polygon winds once around 0")
    wind = tot/(2*arb.pi())
    need(abs(wind - 2) < arb('0.25'), "winding number 2")
    need(dmin > r0, "polygon encloses |a| <= rho_0")
    print("winding: %d edges, sum of increments / 2 pi = %s -> 2; polygon in [%s, %s]"
          % (len(recs), wind.str(8), dmin.str(8), rmax.str(8)))
    if full:
        sys.path.insert(0, HERE)
        import winding
        import multiprocessing as mp
        fh = float.fromhex
        jobs = [((fh(r['p'][0]), fh(r['p'][1])), (fh(r['q'][0]), fh(r['q'][1])), cw['prec'], 99)
                for r in recs]
        with mp.get_context('spawn').Pool(2) as pool:
            res = pool.map(_recheck_edge, jobs, chunksize=8)
        tot2 = sum((arb(m, r) for m, r in res), arb(0))
        need(abs(tot2/(2*arb.pi()) - 2) < arb('0.25'), "recomputed winding")
        print("winding re-computed from scratch with dcert: %s" % (tot2/(2*arb.pi())).str(8))
    # Krawczyk boxes
    Kb = {}
    for n in range(80):
        z = json.load(open(os.path.join(pz, 'zero_n%d.json' % n)))
        need(z['certified'] and z['evaluator'] == 'cap/dcert.py', "zero %d" % n)
        Kb[n] = (acb(arb(z['K_re']), arb(z['K_im'])), z)
    if full:
        sys.path.insert(0, os.path.join(HERE, '..', 'cap'))
        import multiprocessing as mp
        jobs = [(n, Kb[n][1]['X_centre_re'], Kb[n][1]['X_centre_im'], Kb[n][1]['X_halfwidth'])
                for n in range(80)]
        with mp.get_context('spawn').Pool(2) as pool:
            res = pool.map(_recheck_krawczyk, jobs, chunksize=4)
        need(all(res), "Krawczyk re-test")
        print("Krawczyk re-tested from scratch for n = 0..79")
    a0 = Kb[0][0]
    ia0 = iota(a0)
    need(abs(a0).upper() < r0 and abs(ia0).upper() < r0, "a_0, iota a_0 in |a| < rho_0")
    need(not a0.overlaps(ia0), "a_0 != iota a_0")
    pi = arb.pi()
    discs = {row['k']: row for row in cr['discs']}
    prev = None
    for n in range(1, 80):
        bn = ((2*n + 1)*pi/beta)**arb(0.8)
        rn = arb(discs[n]['r_a'])
        need(rn <= arb(discs[1]['r_a']), "r_n <= r_1")
        need(abs(Kb[n][0] + bn).upper() < rn, "a_%d in its Rouche disc" % n)
        dn = arb(discs[n]['delta_k'])*arb('1.000001')
        need(abs(beta*abs(Kb[n][0])**arb(1.25) - (2*n + 1)*pi).upper() < dn, "BS bound n=%d" % n)
        if prev is not None:
            need((bn - prev[0]).lower() > (rn + prev[1]).upper(), "discs %d, %d disjoint" % (n - 1, n))
        else:
            need((bn - rn).lower() > rmax, "first disc outside the polygon")
        # a wall disc and a resonance disc: centres at angles differing by 2 pi/5,
        # distance >= max modulus * sin(2 pi/5) >= |b_1| sin(2 pi/5) > 2 r_1 >= r_k + r_j
        if n == 1:
            need((bn*(2*arb.pi()/5).sin()).lower() > 2*rn, "wall/resonance discs disjoint")
        prev = (bn, rn)
    print("census: a_0 = %s, iota a_0 = %s (both in |a| < rho_0, distinct);"
          % (a0.str(6), ia0.str(6)))
    print("        a_1..a_79 (Krawczyk) lie in the Rouche discs D(-|b_n|, r_n); discs disjoint;"
          " |beta|a_n|^(5/4) - (2n+1)pi| < delta_n")


def _recheck_edge(args):
    sys.path.insert(0, HERE)
    import winding
    r = winding.edge(args[:3] + (0,))
    from flint import arb
    t = sum((arb(x['inc_mid'], x['inc_rad']) for x in r), arb(0))
    return t.mid().str(40, radius=False), float(t.rad())*1.0000001 + 1e-30


def _recheck_krawczyk(args):
    """fresh Krawczyk test on the stored box X: c = centre, Y = 1/mid D'(c)."""
    n, cre, cim, hw = args
    sys.path.insert(0, os.path.join(HERE, '..', 'cap'))
    import dcert
    ctx.prec = 160
    c = acb(arb(cre).mid(), arb(cim).mid())
    X = acb(arb(c.real.mid(), hw), arb(c.imag.mid(), hw))
    s, _ = dcert.D_jet(c, order=1)
    Dv, Dd = dcert.cf(s)
    Y = 1/acb(Dd.real.mid(), Dd.imag.mid())
    DX = dcert.cf(dcert.D_jet(X, order=1)[0])[1]
    Kx = c - Y*Dv + (1 - Y*DX)*(X - c)
    return bool(abs(Kx.real - c.real) < hw) and bool(abs(Kx.imag - c.imag) < hw)


if __name__ == '__main__':
    main(sys.argv[1:])
