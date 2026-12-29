# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
tail_cert.py -- the |xi| >= 40 tails of the trajectory l_c of
lem:det-lg-eff, certified in ball arithmetic: Lemma lem:lg-tail, with every constant printed.

Input: ../cap-effective/cert_V.json (the certificate of V).  The step chain
is replayed with the hypothesis checks E1-E3 of ../cap-effective/checker.py
(its helpers are imported; the tail estimate is coded here afresh from the
lemma), giving the last disc B_N = D(m_N, rho_N) and the tracked value g_N of
g = f^{-1/2} at m_N.  On B_N the lemma's hypotheses are checked and its bound
is evaluated:

  end k = 0 (S_0, forward in t) and k = 2 (S_2, backward in t);
  chi = xi (k = 0), chi = e^{-4 pi i/5} xi (k = 2);
  G_k = (2/5) chi^{5/2} + c_k chi^{1/2},  c_0 = 1, c_2 = e^{2 pi i/5};
  R_1 = 0.999 inf_{B_N} |xi|,  q = R_1^{-2};
  eta_0 = q^2 / (4 (1 - q)),
  K_eta = ((2/5)(1 + 5q/2))^{8/5} / (4 (1 - q)),
  K_psi = (21 + 6 q + 5 q^2) / (16 (1 - q)^3);
  W_0 <= inf_{B_N} Re G_k,  I_0 >= sup_{B_N} |Im G_k|,
  I_eta = K_eta W_0^{-3/5} / ((3/5)(1 - eta_0));
  (O)  |sigma_k G_k'(m_N) g_N - 1| < 1/2,   sigma_0 = 1, sigma_2 = -1;
  (T1) (5/2) W_0 / (1 + 5q/2) > R_1^{5/2};
  (T2) (2/5) (arctan((I_0 + I_eta)/W_0) + arcsin(5q/2)) < pi/4;
  tail = K_psi ((1 + 5q/2) / (5/2))^2 / ((1 - eta_0) W_0)   (< 5.2e-5 asserted).

Usage:  python -I tail_cert.py [path/to/cert_V.json]
Exit status 0 iff every check passes.  Runtime about 3 s (the replay).
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CE = os.path.join(HERE, '..', 'cap-effective')
sys.path.insert(0, CE)
import checker as C                         # noqa: E402  (helpers only)
from flint import acb, arb, ctx             # noqa: E402

BOUND = arb('5.2e-5')


def replay(steps, final, m0, g0):
    """E1-E3 and the containment of every step, as in checker.check_end; returns
    the last disc and the tracked branch value at its centre."""
    m, rho, gc = m0, arb(0), g0
    P = C.P
    for j, st in enumerate(steps):
        D, r, phi, sg = C.ex(st['D']), C.ex(st['r']), C.ex(st['phi']), st['s']
        Bt = C.box(m, rho + r)
        F = C.f(Bt)
        C.need(abs(F).lower() > 0, "turning point")
        C.need((1/abs(F).lower().sqrt())*abs(D) <= r, "E1 at step %d" % j)
        gB = sg*C.br(F, phi)
        C.need(gB.overlaps(gc) and not (-gB).overlaps(gc), "E3 at step %d" % j)
        lam = (D*(-(3*Bt*Bt + 1)*gB**3/2)).real.upper().exp().upper()
        cm = C.coeffs(m, sg, phi, P + 2)
        cB = C.coeffs(Bt, sg, phi, P + 2)
        rem = abs(D)**(P + 1)*abs(cB[P + 1]).upper()
        mb = acb(0)
        for c in reversed(cm[:P + 1]):
            mb = mb*D + c
        nxt = steps[j + 1]['m'] if j + 1 < len(steps) else final['m']
        m1 = acb(C.ex(nxt[0]), C.ex(nxt[1]))
        rho1 = (lam*rho + rem + abs(mb - m1).upper()).upper()
        C.need(abs(m1 - m).upper() + rho1 <= (rho + r).lower(), "containment %d" % j)
        m, rho, gc = m1, rho1, sg*C.br(C.f(m1), phi)
    return m, rho, gc


def tail(m, rho, gc, k):
    B = C.box(m, rho)
    # R_1 slightly below inf |xi| on B_N: (T1) needs room, as |G_k| < (2/5)|xi|^{5/2}(1 + 5q/2)
    R1 = (abs(B).lower()*arb('0.999')).lower()
    C.need(R1 > 4, "R_1 > 4")
    rot = acb(1) if k == 0 else acb(0, -4*arb.pi()/5).exp()
    ck = acb(1) if k == 0 else acb(0, 2*arb.pi()/5).exp()
    chi = B*rot
    C.need(abs(chi.arg()).upper() < arb.pi()/4, "B_N in U_k: |arg chi| < pi/4")
    w = arb(2)/5*chi**arb(2.5) + ck*chi**arb(0.5)      # principal powers, Re chi > 0
    cmid = m*rot
    Gp = rot*(cmid**arb(1.5) + ck*cmid**arb(-0.5)/2)  # G_k'(m_N)
    sig = 1 if k == 0 else -1
    orient = abs(sig*Gp*gc - 1).upper()
    C.need(orient < arb('0.5'), "(O) orientation")
    q = 1/(R1*R1)
    eta0 = (q*q/(4*(1 - q))).upper()
    C.need(eta0 < 1, "eta_0 < 1")
    Keta = ((arb(2)/5*(1 + arb(5)/2*q))**arb('1.6')/(4*(1 - q))).upper()
    Kpsi = ((21 + 6*q + 5*q*q)/(16*(1 - q)**3)).upper()
    W0 = w.real.lower()
    I0 = abs(w.imag).upper()
    C.need(W0 > 0, "W_0 > 0")
    Ieta = (Keta*W0**arb('-0.6')/(arb('0.6')*(1 - eta0))).upper()
    T1l = (arb(5)/2*W0/(1 + arb(5)/2*q)).lower()
    T1r = (R1**arb('2.5')).upper()
    C.need(T1l > T1r, "(T1)")
    T2 = (arb(2)/5*(((I0 + Ieta)/W0).atan() + (arb(5)/2*q).asin())).upper()
    C.need(T2 < arb.pi()/4, "(T2)")
    Vt = (Kpsi*((1 + arb(5)/2*q)/(arb(5)/2))**2/((1 - eta0)*W0)).upper()
    C.need(Vt < BOUND, "tail < 5.2e-5")
    return {'R1': R1, 'q': q, 'eta0': eta0, 'Keta': Keta, 'Kpsi': Kpsi, 'W0': W0,
            'I0': I0, 'Ieta': Ieta, 'orient': orient, 'T1': (T1l, T1r), 'T2': T2,
            'tail': Vt, 'rhoN': rho, 'mN': m}


def s(x, n=10):
    return x.str(n, radius=False)


def main(argv):
    path = argv[0] if argv else os.path.join(CE, 'cert_V.json')
    cv = json.load(open(path))
    ctx.prec = int(cv['prec'])
    sv = C.ex(cv['s'])
    m0 = acb(0, sv)
    g0 = acb(0, -arb.pi()/4).exp()/(sv*(1 - sv*sv)).sqrt()
    for k in (0, 2):
        e = cv['end%d' % k]
        m, rho, gc = replay(e['steps'], e['final'], m0, g0)
        d = tail(m, rho, gc, k)
        print("end S_%d: %d steps replayed; B_N = D(%s, %s)" %
              (k, len(e['steps']), d['mN'].str(8, radius=False), s(d['rhoN'], 3)))
        print("  R_1 = %s, q = %s, eta_0 <= %s, K_eta <= %s, K_psi <= %s" %
              (s(d['R1']), s(d['q']), s(d['eta0'], 4), s(d['Keta'], 6), s(d['Kpsi'], 8)))
        print("  W_0 >= %s, I_0 <= %s, I_eta <= %s, |sigma G' g - 1| <= %s" %
              (s(d['W0']), s(d['I0'], 6), s(d['Ieta'], 4), s(d['orient'], 3)))
        print("  (T1) %s > %s;  (T2) %s < pi/4;  tail <= %s < 5.2e-5" %
              (s(d['T1'][0], 8), s(d['T1'][1], 8), s(d['T2'], 4), s(d['tail'], 6)))
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main(sys.argv[1:])
