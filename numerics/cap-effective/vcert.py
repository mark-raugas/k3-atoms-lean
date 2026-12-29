# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
vcert.py -- certified upper bound for the Liouville--Green constant V of
Theorem thm:det-lg(i) (eq. lg-V), with python-flint (Arb in FLINT).

    V = int_{-oo}^{oo} |psi(t + ic)| dt,   psi = (4 f f'' - 5 f'^2)/(16 f^3)
      = -(21 xi^4 + 6 xi^2 + 5) / (16 xi^3 (xi^2 + 1)^3),   f = xi^3 + xi,

along the trajectory l_c = Phi^{-1}({Im zeta = c}) of the strip Sigma.
We do not need c: the trajectory is the one through the exact point
xi* = i s (0 < s < 1), and c := Im Phi(i s).  Parametrised by t = Re zeta it
solves the ODE

    dxi/dt = g(xi),   g = f_Sigma^{-1/2}   (branch with g(i s) = e^{-i pi/4}/sqrt(s(1-s^2))),

see LEMMAS below.  Floating point only chooses s, the step sizes and the
rotation phases; every inequality is asserted on Arb balls (CertError).

LEMMAS (proofs in README.md of this folder)
  E1 (a priori enclosure).  If xi(t_j) lies in the closed disc B = D(m, rho),
     Bt = D(m, rho + r) contains no zero of f, and M >= sup_Bt |g| with
     M |Delta| <= r, then xi(t) in Bt for t between t_j and t_j + Delta.
  E2 (one step).  With Psi the time-Delta flow map,
       |xi(t_j + Delta) - (m + Delta g(m))|
         <= rho * exp(sup_Bt Re(Delta g')) + Delta^2/2 * sup_Bt |g g'|,
     since Psi'(z) = exp(int_0^Delta g'(xi(s; z)) ds) and the second-order
     Taylor remainder of s -> xi(s; m) is bounded by Delta^2/2 sup |xi''|,
     xi'' = g g' = -f'/(2 f^2).  Here g' = -f' g^3 / 2 on the tracked branch.
  E3 (branch).  On Bt the function 1/(sqrt(f e^{-i phi}) e^{i phi/2}) is a
     continuous branch of g whenever Re(f(Bt) e^{-i phi}) > 0 (principal
     sqrt); the tracked branch is sigma times it, sigma = +-1 fixed by the
     overlap with the tracked value at m (the two signs are disjoint).
  E4 (tails).  At a final disc B_N in {|xi| > R1, |arg chi| < pi/4},
     chi = xi (S_0 end) or chi = e^{-4 pi i/5} xi (S_2 end), put
     w = G(xi) = (2/5) chi^{5/2} (1 + kappa), |kappa| = (5/2)|xi|^{-2}.
     Then dw/dt = sigma sqrt(1 + e), e = 1/(4 xi f), and if the
     inequalities (T1)-(T3) of tail_bound() hold, the trajectory stays in
     that region for all later (S_0) / earlier (S_2) t, tends to infinity
     in the centre direction of S_0 / S_2, and
        int |psi| dt <= K_psi ((1 + 5/(2 R1^2)) / (5/2))^2 / ((1 - eta0) W0).
  E5 (identification).  A trajectory joining S_0 to S_2 without meeting a
     turning point lies in the unique strip domain of Lemma lem:det-strip
     joining S_0 to S_2, i.e. in Sigma; the tracked branch is the one of
     Theorem thm:det-lg (positive on (0, oo), approx +xi^{3/2} at S_0).

Output: a JSON certificate (steps as exact hex strings of doubles) that
checker.py re-verifies independently, and the enclosures
    V <= V_up,    int_{l_c} psi dzeta in J  (a check of 2 K_2, K_2 = e^{-i pi/4} B(1/4,1/2)/16).

Usage:  python vcert.py [--s 0.53] [--kappa 0.002] [--prec 128] [--out cert_V.json]
"""
import cmath
import json
import math
import sys
import time

from flint import acb, acb_series, arb, ctx


class CertError(AssertionError):
    pass


def require(c, msg):
    if not c:
        raise CertError(msg)


# ---------------------------------------------------------------- helpers

def dstr(x):
    """exact string of a double (C99 hex float; float.fromhex inverts it)."""
    return float(x).hex()


def disc(m, rad):
    """acb box containing the closed disc D(m, rad); m exact acb, rad arb >= 0."""
    R = arb(rad).upper()
    return acb(arb(m.real.mid(), R), arb(m.imag.mid(), R))


def up(x):
    u = abs(x).upper() if isinstance(x, acb) else x.upper()
    require(u.is_finite(), "non-finite")
    return u


def lo(x):
    return (abs(x) if isinstance(x, acb) else x).lower()


def fpoly(z):
    return z*(z*z + 1)


def fprime(z):
    return 3*z*z + 1


def psi(z):
    z2 = z*z
    return -(21*z2*z2 + 6*z2 + 5)/(16*z*z2*(z2 + 1)**3)


def gbranch(F, phi):
    """continuous branch 1/(sqrt(F e^{-i phi}) e^{i phi/2}) on a ball F (E3)."""
    e = acb(0, -arb(phi)).exp()
    Fe = F*e
    require(Fe.real > 0, "rotated f not in the right half-plane")
    return 1/(Fe.sqrt()*acb(0, arb(phi)/2).exp())


def dist_tp(z):
    return min(abs(z), abs(z - 1j), abs(z + 1j))


# ---------------------------------------------------------------- one step

PORDER = 8          # Taylor order of the centre propagation (E2')
NSUB = 8            # sub-intervals per step for the |psi| integral (E6)


def taylor(z, sigma, phi, L):
    """Taylor coefficients c_0..c_{L-1} of the solution xi(t; z) of xi' = g(xi),
    xi(0) = z, on the branch sigma * e^{-i phi/2} (f e^{-i phi})^{-1/2}
    (Picard iteration on truncated series; exact in the coefficients).
    z may be a ball: then each c_k encloses c_k(z') for all z' in z."""
    old = ctx.cap
    ctx.cap = max(old, L + 2)
    try:
        e = acb(0, -arb(phi)).exp()
        h = acb(0, -arb(phi)/2).exp()*sigma
        x = acb_series([z], prec=L)
        for _ in range(L):
            F = x*(x*x + 1)*e
            require(F.coeffs()[0].real > 0, "rotated f not in the right half-plane (series)")
            x = z + (h*F.rsqrt()).integral()
        c = x.coeffs()
        return c + [acb(0)]*(L - len(c))
    finally:
        ctx.cap = old


def step(m, rho, gc, Delta, rfac=1.35):
    """certify one step from disc D(m, rho), tracked value gc = g(m) (acb).
    Returns (m1, rho1, gc1, Vinc (arb), Jinc (acb), data dict) or raises."""
    D = arb(Delta)                      # exact (float -> dyadic)
    gabs = float(abs(gc).mid())
    rf = rfac*gabs*abs(Delta)
    r = arb(rf)                         # exact
    Bt = disc(m, rho + r)
    F = fpoly(Bt)
    require(lo(F) > 0, "turning point in Bt")
    M = 1/lo(F).sqrt()                  # sup |g| on Bt (upper, as 1/sqrt(inf |f|))
    require(M*abs(D) <= r, "E1 fails")
    phi = cmath.phase(complex(F.mid()))
    gb = gbranch(F, phi)
    if gb.overlaps(gc) and not (-gb).overlaps(gc):
        sigma = 1
    elif (-gb).overlaps(gc) and not gb.overlaps(gc):
        sigma = -1
    else:
        raise CertError("branch not determined")
    gB = sigma*gb
    # E2: contraction of the flow map, |Psi'| <= exp(sup Re(Delta g'))
    gprime = -fprime(Bt)*gB**3/2
    lam = (D*gprime).real.upper().exp().upper()
    # E2': Taylor polynomial of order PORDER at the exact centre, remainder
    # |Delta|^{p+1} sup_{z in Bt} |c_{p+1}(z)|
    cm = taylor(m, sigma, phi, PORDER + 2)
    cB = taylor(Bt, sigma, phi, PORDER + 2)
    rem = (abs(D)**(PORDER + 1)*up(cB[PORDER + 1])).upper()
    m1b = acb(0)
    for c in reversed(cm[:PORDER + 1]):
        m1b = m1b*D + c
    m1 = acb(float(m1b.real.mid()), float(m1b.imag.mid()))   # exact double centre
    rho1 = (lam*rho + rem + abs(m1b - m1).upper()).upper()
    require(abs(m1 - m).upper() + rho1 <= (rho + r).lower(), "new disc outside Bt")
    # branch at the new centre (same continuous branch on Bt)
    gc1 = sigma*gbranch(fpoly(m1), phi)
    # E6: integrals over the step.  psi(xi(t)) = Ppsi(t) + |t|^{p+1} dB
    #     + sup_Bt|psi'| * rho * max(1, lam), Ppsi the Taylor polynomial of
    #     t -> psi(xi(t; m)), dB = sup_Bt |coefficient p+1 of psi(xi(t; z))|.
    old = ctx.cap
    ctx.cap = max(old, PORDER + 4)
    try:
        pm = psi(acb_series(cm, prec=PORDER + 2)).coeffs()
        pB = psi(acb_series(cB, prec=PORDER + 2)).coeffs()
        dpsi = psi(acb_series([Bt, 1], prec=2)).coeffs()[1]
    finally:
        ctx.cap = old
    pm = pm + [acb(0)]*(PORDER + 2 - len(pm))
    dB = up(pB[PORDER + 1])
    pert = (up(dpsi)*rho*(lam if lam > 1 else arb(1))).upper()
    unif = (abs(D)**(PORDER + 1)*dB + pert).upper()    # uniform extra on the step
    # complex integral: exact integral of Ppsi plus |Delta| * unif
    Jinc = acb(0)
    for k in range(PORDER + 1):
        Jinc += pm[k]*D**(k + 1)/(k + 1)
    Jinc += acb(arb(0, abs(D)*unif), arb(0, abs(D)*unif))
    # |psi| integral: NSUB pieces, sup |Ppsi| on each piece (Horner on a t-ball)
    Vinc = arb(0)
    h = D/NSUB
    for j in range(NSUB):
        tb = arb((j + arb(1)/2)*h.mid(), abs(h.mid())/2)
        tb = arb(tb.mid(), tb.rad()*arb(1.0000001))
        val = acb(0)
        for c in reversed(pm[:PORDER + 1]):
            val = val*tb + c
        Vinc += abs(h)*up(val)
    Vinc = (Vinc + abs(D)*unif).upper()
    data = {'D': dstr(Delta), 'r': dstr(rf), 'phi': dstr(phi), 's': sigma}
    return m1, rho1, gc1, Vinc, Jinc, data


# ---------------------------------------------------------------- tails (E4)

def tail_bound(m, rho, gc, end):
    """tail beyond the disc D(m, rho) at the S_0 (end=0) or S_2 (end=2) end.
    Returns (Vtail arb, Jtail_radius arb, info) or raises CertError."""
    B = disc(m, rho)
    absB = abs(B)
    R1 = (absB.lower()*arb('0.999')).lower()
    require(R1 > 4, "R1 too small")
    rot = acb(1) if end == 0 else acb(0, -4*arb.pi()/5).exp()
    chi = B*rot
    require(abs(chi.arg()).upper() < arb.pi()/4, "B_N not in the tail sector")
    # w = G(xi) via chi (principal powers of chi, |arg chi| < pi/4)
    if end == 0:
        w = arb(2)/5*chi**arb(2.5) + chi**arb(0.5)
    else:
        w = arb(2)/5*chi**arb(2.5) + acb(0, 2*arb.pi()/5).exp()*chi**arb(0.5)
    # sign sigma of dw/dt = G'(xi) g(xi), evaluated at the centre
    cm = m*rot
    if end == 0:
        Gp = cm**arb(1.5) + cm**arb(-0.5)/2
    else:
        # dG/dxi = e^{-4 pi i/5} d/dchi [(2/5) chi^{5/2} + e^{2 pi i/5} chi^{1/2}]
        Gp = acb(0, -4*arb.pi()/5).exp()*(cm**arb(1.5) + acb(0, 2*arb.pi()/5).exp()*cm**arb(-0.5)/2)
    sg = Gp*gc
    want = 1 if end == 0 else -1
    require(abs(sg - want).upper() < arb('0.5'), "orientation at the tail")
    q = 1/(R1*R1)
    e0 = (q*q/(4*(1 - q))).upper()               # |e| <= 1/(4|xi|^4 (1 - |xi|^-2))
    eta0 = e0
    require(eta0 < arb('0.01'), "eta0")
    W0 = w.real.lower()
    require(W0 > 0, "Re w <= 0")
    # (T1) stays outside |xi| <= R1
    require(arb(5)/2*W0/(1 + arb(5)/2*q) > R1**arb(2.5), "T1")
    # (T2) stays in |arg chi| < pi/4
    Keta = ((arb(2)/5*(1 + arb(5)/2*q))**arb(1.6)/(4*(1 - q))).upper()
    Ieta = (Keta*W0**arb(-0.6)/(arb('0.6')*(1 - eta0))).upper()
    imw = abs(w.imag).upper()
    argbound = arb(2)/5*(((imw + Ieta)/W0).atan() + (arb(5)/2*q).asin())
    require(argbound < arb.pi()/4, "T2")
    # (T3) the tail integral
    Kpsi = ((21 + 6*q + 5*q*q)/(16*(1 - q)**3)).upper()
    Vt = (Kpsi*((1 + arb(5)/2*q)/(arb(5)/2))**2/((1 - eta0)*W0)).upper()
    info = {'R1': str(R1.mid()), 'W0': str(W0.mid()), 'eta0': str(eta0.mid()),
            'argbound': str(argbound.upper().mid()), 'Vtail': str(Vt.mid())}
    return Vt, info


# ---------------------------------------------------------------- driver

def run(s=0.53, kappa=0.002, Rtail=40.0, prec=128, verbose=True):
    ctx.prec = prec
    s_ex = arb(s)
    require(0 < s < 1, "s")
    m0 = acb(0, s_ex)
    g0 = acb(0, -arb.pi()/4).exp()/(s_ex*(1 - s_ex*s_ex)).sqrt()
    out = {'s': dstr(s), 'prec': prec, 'kappa': kappa, 'Rtail': Rtail}
    Vsum = arb(0)
    Jsum = acb(0)
    nsteps = 0
    for end, direction in ((0, 1), (2, -1)):
        m, rho, gc = m0, arb(0), g0
        steps = []
        while True:
            mc = complex(m.mid())
            gabs = float(abs(gc).mid())
            Delta = direction*kappa*dist_tp(mc)/gabs
            Delta = float.fromhex(Delta.hex())     # exact dyadic
            for _ in range(30):
                try:
                    m1, rho1, gc1, Vi, Ji, d = step(m, rho, gc, Delta)
                    break
                except CertError as err:
                    last = err
                    Delta /= 2
            else:
                raise CertError("step size underflow at xi = %s after %d steps: %s"
                                % (mc, len(steps), last))
            Vsum += Vi
            Jsum += Ji if direction > 0 else -Ji     # l_c oriented by increasing t
            d['m'] = [dstr(float(m.real.mid())), dstr(float(m.imag.mid()))]
            steps.append(d)
            m, rho, gc = m1, rho1, gc1
            if abs(mc) > Rtail:
                try:
                    Vt, ti = tail_bound(m, rho, gc, end)
                    break
                except CertError:
                    if abs(mc) > 50*Rtail:
                        raise
        nsteps += len(steps)
        Vsum += Vt
        Jsum += acb(arb(0, Vt), arb(0, Vt))
        out['end%d' % end] = {'steps': steps,
                              'final': {'m': [dstr(float(m.real.mid())), dstr(float(m.imag.mid()))],
                                        'rho': str(rho.mid())},
                              'tail': ti}
        if verbose:
            print("end S_%d: %d steps, final |xi| = %.2f, rho = %.3e, tail %s"
                  % (end, len(steps), abs(complex(m.mid())), float(rho.mid()), ti['Vtail'][:10]))
    out['V_upper'] = str(Vsum.upper().mid())
    Vu = Vsum.upper()
    vdec = '%.6f' % (math.ceil(float(Vu.mid())*1e6 + 1)/1e6)   # rounded up
    require(arb(vdec) >= Vu, "decimal V bound")
    out['V_upper_decimal'] = vdec
    out['J'] = [str(Jsum.real.mid()), str(Jsum.real.rad()), str(Jsum.imag.mid()), str(Jsum.imag.rad())]
    out['nsteps'] = nsteps
    return Vsum.upper(), Jsum, out


def main(argv):
    def opt(n, d):
        return type(d)(argv[argv.index(n) + 1]) if n in argv else d
    s = opt('--s', 0.53)
    kappa = opt('--kappa', 0.002)
    prec = opt('--prec', 128)
    path = opt('--out', 'cert_V.json')
    t0 = time.time()
    V, J, out = run(s, kappa, prec=prec)
    out['runtime_s'] = round(time.time() - t0, 1)
    print("V <=", V.str(12, radius=False))
    print("int psi dzeta in", J.str(8))
    K2x2 = 2*acb(0, -arb.pi()/4).exp()*(arb(1)/4).gamma()*(arb(1)/2).gamma()/(arb(3)/4).gamma()/16
    print("2 K_2 =", K2x2.str(12), " contained:", J.contains(K2x2))
    out['J_contains_2K2'] = bool(J.contains(K2x2))
    with open(path, 'w') as fh:
        json.dump(out, fh, separators=(',', ':'))
    print("runtime %.1f s, %d steps, certificate %s" % (out['runtime_s'], out['nsteps'], path))


if __name__ == '__main__':
    main(sys.argv[1:])
