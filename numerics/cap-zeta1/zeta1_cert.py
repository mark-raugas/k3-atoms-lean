# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
zeta1_cert.py -- certified value of zeta_D(1) = D'(0)/D(0)
and of D(0) against Sibuya's closed form, for
D(a) = W[y_0, y_2](a), y'' = (x^3 + a x) y on b = 0, hbar = 1.
==============================================================================
Uses the certified evaluator ../cap/dcert.py (rigour notes ../cap/RIGOUR.md):
one second-order a-jet of D at the exact point a = 0, i.e. balls for D(0),
D'(0) and D''(0)/2.  Every number below is an Arb ball.

Certified (each a ball computation; `require` fails loudly otherwise):
  (a) D(0) overlaps the exact value (1 + w) 2 e^{-i pi/10} = 4 cos(pi/5) e^{i pi/10},
      w = e^{2 pi i/5} (the two closed forms are also compared as balls);
  (b) y_0(0), y_0'(0) overlap Gamma(1/5) 5^{1/5}/sqrt(5 pi), Gamma(-1/5) 5^{-1/5}/sqrt(5 pi);
  (c) W[y_0, y_1](0) overlaps 2 i e^{-i pi/5};
  (d) zeta_D(1) = D'(0)/D(0) as a ball; x := e^{-i pi/5} zeta_D(1): Im x is a
      ball containing 0 (consistent with Lemma det-reflection, which proves
      Im x = 0; a ball computation can only show consistency), and Re x is
      a ball, so zeta_D(1) = Re(x) e^{i pi/5} with certified digits;
  (e) the values printed in the paper (-0.94261 - 0.68485 i, -1.16513) are
      checked to be correctly rounded, and the ratio Im/Re against tan(pi/5).

The certificate (JSON) stores every ball as a decimal string printed outward
by Arb (checked to contain the computed ball), plus prec, R, N, eta.

Usage:
  python zeta1_cert.py --out DIR [--prec BITS] [--eta ETA]   compute, write DIR/zeta1.json
  python zeta1_cert.py --check FILE                          verify (a), (d), (e) from the
                                                             stored balls only
  python zeta1_cert.py --quick --out DIR                     prec 160, eta 1e-17 (about 4 s)
Runtime (1 core): default (prec 256, eta 1e-25, R = 146) about 31 s;
--quick about 5 s; --check < 1 s.
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'cap'))

from flint import acb, acb_series, arb, ctx, fmpq   # noqa: E402

PAPER = {'re': '-0.94261', 'im': '-0.68485', 'modulus': '1.16513',
         'ratio': '0.72655'}


def ball_str(x, digits=40):
    """decimal ball string of an arb x, checked to contain x."""
    s = x.str(digits, radius=True)
    if not arb(s).contains(x):
        raise AssertionError("printed decimal ball does not contain the ball")
    return s


def cball(z):
    return {'re': ball_str(z.real), 'im': ball_str(z.imag)}


def parse(d):
    return acb(arb(d['re']), arb(d['im']))


def exact_D0():
    w = acb(0, 2*arb.pi()/5).exp()
    e1 = (1 + w)*2*acb(0, -arb.pi()/10).exp()
    e2 = 4*(arb.pi()/5).cos()*acb(0, arb.pi()/10).exp()
    return e1, e2


def rounds_to(x, s):
    """x (arb) rounds to the decimal string s: |x - s| < 1/2 ulp(s), certified."""
    nd = len(s.split('.')[1])
    half = arb(fmpq(1, 2*10**nd))
    return bool(abs(x - arb(s)) < half)


def compute(prec, eta):
    import dcert
    ctx.prec = prec
    t0 = time.time()
    R = dcert.choose_R(4.0, eta_target=eta)
    s, info = dcert.D_jet(acb(0), order=2, R=R)
    D0, D1, D2h = dcert.cf(s)
    t1 = time.time() - t0
    y, yp, _ = dcert.y0_origin(acb_series([acb(0)], prec=1), R=R)
    y0, y0p = dcert.cf(y)[0], dcert.cf(yp)[0]
    W01 = dcert.W01_ball(acb(0), R=R)
    return {
        'claim': 'N24 zeta_D(1) = D\'(0)/D(0); N23 D(0) vs Sibuya closed form',
        'evaluator': 'cap/dcert.py', 'prec': prec, 'eta_target': eta,
        'R': list(info['R']), 'N': info['N'], 'wkb_order': info['wkb_order'],
        'rho_a': info['rho_a'], 'eta_seed': info['eta'],
        'taylor_steps': info['steps'],
        'D0': cball(D0), 'dD0': cball(D1), 'd2D0_half': cball(D2h),
        'y0_0': cball(y0), 'y0p_0': cball(y0p), 'W01_0': cball(W01),
        'seconds_jet': t1, 'seconds_total': time.time() - t0,
    }


def check(cert, verbose=True):
    """Verify the claims from the stored balls only (no evaluator needed)."""
    ctx.prec = max(int(cert['prec']), 128) + 64
    def say(*a):
        if verbose:
            print(*a)
    ok = True
    D0, D1, D2h = parse(cert['D0']), parse(cert['dD0']), parse(cert['d2D0_half'])
    e1, e2 = exact_D0()
    good = e1.overlaps(e2) and D0.overlaps(e1)
    ok &= good
    rel = float(abs(D0 - e1).upper()/abs(e1).lower())
    say(f"(a) D(0) = {D0.str(25)}")
    say(f"    (1+w) 2 e^(-i pi/10) = {e1.str(25)}; overlap: {good}; "
        f"|D(0) - exact|/|D(0)| <= {rel:.1e}; |D(0)| = {abs(D0).str(20)} (1 + sqrt 5 = "
        f"{(1 + arb(5).sqrt()).str(20)})")
    g = (arb(5)*arb.pi()).sqrt()
    cy = arb(fmpq(1, 5)).gamma()*arb(5)**fmpq(1, 5)/g
    cyp = arb(fmpq(-1, 5)).gamma()*arb(5)**fmpq(-1, 5)/g
    good = parse(cert['y0_0']).overlaps(acb(cy)) and parse(cert['y0p_0']).overlaps(acb(cyp))
    ok &= good
    say(f"(b) y0(0), y0'(0) overlap the Gamma closed forms: {good}")
    Wex = 2*acb(0, 1)*acb(0, -arb.pi()/5).exp()
    good = parse(cert['W01_0']).overlaps(Wex)
    ok &= good
    say(f"(c) W[y0,y1](0) overlaps 2i e^(-i pi/5): {good}")
    z1 = D1/D0
    x = z1*acb(0, -arb.pi()/5).exp()
    line = x.imag.contains(0)
    ok &= line
    say(f"(d) zeta_D(1) = D'(0)/D(0) = {z1.str(22)}")
    say(f"    e^(-i pi/5) zeta_D(1) = {x.str(22)}; Im contains 0 (consistent with "
        f"the reflection lemma): {line}")
    say(f"    so zeta_D(1) = r e^(i pi/5), r in {x.real.str(22)}")
    ok &= bool(x.real < 0)
    say(f"    D''(0) = {(2*D2h).str(20)}")
    r_ok = rounds_to(z1.real, PAPER['re'])
    i_ok = rounds_to(z1.imag, PAPER['im'])
    m_ok = rounds_to(-x.real, PAPER['modulus'])
    ratio = z1.imag/z1.real
    tan5 = (arb.pi()/5).tan()
    q_ok = rounds_to(ratio, PAPER['ratio'])
    say(f"(e) paper: Re {PAPER['re']} correctly rounded: {r_ok}; Im {PAPER['im']}: {i_ok};"
        f" modulus {PAPER['modulus']}: {m_ok}")
    say(f"    ratio Im/Re = {ratio.str(20)}, tan(pi/5) = {tan5.str(20)}, overlap: "
        f"{ratio.overlaps(tan5)}; paper's {PAPER['ratio']} correctly rounded: {q_ok}")
    ok &= r_ok and i_ok and m_ok and bool(ratio.overlaps(tan5))
    say(f"certificate {'VERIFIED' if ok else 'FAILED'} (prec {cert['prec']}, R {cert['R']},"
        f" eta {cert['eta_seed']:.1e})")
    return ok


def main(argv):
    def opt(name, default):
        return argv[argv.index(name) + 1] if name in argv else default
    if '--check' in argv:
        cert = json.load(open(opt('--check', None)))
        return 0 if check(cert) else 1
    if '--quick' in argv:
        prec, eta = 160, 1e-17
    else:
        prec, eta = int(opt('--prec', '256')), float(opt('--eta', '1e-25'))
    outdir = opt('--out', os.path.join(HERE, 'out'))
    cert = compute(prec, eta)
    os.makedirs(outdir, exist_ok=True)
    path = os.path.join(outdir, 'zeta1.json')
    with open(path, 'w') as f:
        json.dump(cert, f, indent=1)
    print(f"wrote {os.path.basename(path)}: {cert['seconds_total']:.0f} s "
          f"(jet {cert['seconds_jet']:.0f} s), {cert['taylor_steps']} Taylor steps")
    return 0 if check(cert) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
