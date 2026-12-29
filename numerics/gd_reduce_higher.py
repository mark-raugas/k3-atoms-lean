# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
gd_reduce_higher.py -- exact higher quantum periods Z_{2k}, k <= 8, of
y'' = (x^3 + a x) y on the symmetric slice b = 0, by Griffiths--Dwork reduction.
================================================================================
Riccati/WKB recursion (paper, subsec:det-qp), Q = x^3 + a x (b = 0), y^2 = Q,
s_0 = y, s_n = N_n / y^(3n-1), N_0 = 1, and for n >= 1
    2 N_n = -(N_{n-1}' Q - ((3n-4)/2) N_{n-1} Q') - sum_{i=1}^{n-1} N_i N_{n-i}.
Weights x : 2, a : 4 (y : 3): N_n is weighted homogeneous of weight 4n and even
in x.  Griffiths--Dwork certificate for Z_{2k} on b = 0:
    a^e N_{2k} = r X^eps Q^(3k-1) + P' Q - ((6k-3)/2) P Q'
with eps = 0, e = (10k-6)/4 for k odd and eps = 1, e = (10k-4)/4 for k even,
r rational and P in Q[a][x] (even in x).  Integrating over a cycle gamma:
    Z_{2k}(gamma) = r a^(-e) A(gamma)   (k odd),   r a^(-e) B(gamma)   (k even),
A = oint dx/y, B = oint x dx/y.  With A(gamma_-)(1) = e^{-i pi/4} B(1/4,1/2),
B(gamma_-)(1) = -e^{i pi/4} B(3/4,1/2) (Z_0(gamma_-) = beta e^{5 i pi/4}):
    K_{2k} = r e^{-i pi/4} B(1/4,1/2)  (k odd),   -r e^{i pi/4} B(3/4,1/2)  (k even).

The script (i) runs the recursion with symbolic a, (ii) solves for (r, P) at
a = 1 and restores the a-powers by weight, (iii) re-verifies every certificate
with symbolic a, (iv) cross-checks K_{2k} against an independent mpmath contour
integration on an ellipse around the turning points 0, -i of gamma_- (and against
v3/out/wkb_periods.txt if present), and (v) with --lean FILE writes the Lean
definitions used in K3Atoms/QuantumPeriodsHigher.lean.  Nothing here is trusted
by Lean: every identity is re-proved there.

Usage:  python3 gd_reduce_higher.py [--kmax K] [--no-contour] [--lean FILE]
Runtime: a few seconds (sympy + 30-digit contour integration).
"""
import os
import sys
from fractions import Fraction

import mpmath as mp
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
x, a = sp.symbols('x a')
Q = x**3 + a*x
Qp = sp.diff(Q, x)


def gd_op(e, R):
    """d(R / y^e) = gd_op(e, R) / y^(e+2)."""
    return sp.expand(sp.diff(R, x)*Q - sp.Rational(e, 2)*R*Qp)


def wkb_slice(nmax):
    """N_0, ..., N_nmax on b = 0 (symbolic a)."""
    N = {0: sp.Integer(1)}
    for n in range(1, nmax + 1):
        acc = -gd_op(3*n - 4, N[n-1]) - sum(N[i]*N[n-i] for i in range(1, n))
        N[n] = sp.expand(acc/2)
    return N


def certificate(k, N2k):
    """(r, eps, e, P) with a^e N_{2k} = r X^eps Q^(3k-1) + gd_op(6k-3, P)."""
    eps = 1 if k % 2 == 0 else 0
    e = (10*k - 6)//4 if k % 2 else (10*k - 4)//4
    p, ee = 3*k - 1, 6*k - 3
    deg = 9*k - 4
    ms = [m for m in range(0, deg + 1) if m % 2 == 0]
    cs = sp.symbols('c0:%d' % len(ms))
    r = sp.Symbol('r')
    P1 = sum(c*x**m for c, m in zip(cs, ms))
    expr = sp.expand(N2k.subs(a, 1) - r*x**eps*Q.subs(a, 1)**p
                     - (sp.diff(P1, x)*Q.subs(a, 1) - sp.Rational(ee, 2)*P1*Qp.subs(a, 1)))
    eqs = sp.Poly(expr, x).coeffs()
    sol = sp.solve(eqs, list(cs) + [r], dict=True)
    assert len(sol) == 1, "no unique solution"
    sol = sol[0]
    # restore a-powers by weight: x^m a^j in P with 2m + 4j = 8k - 4 + 4e
    P = 0
    for c, m in zip(cs, ms):
        j = (8*k - 4 + 4*e - 2*m)
        assert j % 4 == 0 and j >= 0
        P += sol[c]*a**(j//4)*x**m
    rr = sol[r]
    chk = sp.expand(a**e*N2k - rr*x**eps*Q**p - gd_op(ee, P))
    assert chk == 0, (k, "certificate fails with symbolic a")
    return rr, eps, e, sp.expand(P)


def contour_K(N, kmax, npts=2400):
    """K_{2k} = Z_{2k}(gamma_-)(a = 1) by the trapezoid rule on an ellipse around [0, -i]."""
    mp.mp.dps = 30
    f = {k: sp.lambdify(x, N[2*k].subs(a, 1), 'mpmath') for k in range(1, kmax + 1)}
    z1, z2 = mp.mpc(0), mp.mpc(0, -1)
    c, half = (z1 + z2)/2, (z2 - z1)/2
    u = half/abs(half)
    A_, B_ = abs(half) + mp.mpf('0.3'), mp.mpf('0.35')
    res = {k: mp.mpc(0) for k in range(0, kmax + 1)}
    yprev = None
    y0 = None
    for j in range(npts):
        t = 2*mp.pi*j/npts
        z = c + u*(A_*mp.cos(t) + 1j*B_*mp.sin(t))
        dz = u*(-A_*mp.sin(t) + 1j*B_*mp.cos(t))*2*mp.pi/npts
        y = mp.sqrt(z**3 + z)
        if yprev is not None and abs(y - yprev) > abs(y + yprev):
            y = -y
        if y0 is None:
            y0 = y
        yprev = y
        res[0] += y*dz
        for k in range(1, kmax + 1):
            res[k] += f[k](z)/y**(6*k - 1)*dz
    assert abs(y0 - yprev) < abs(y0 + yprev)
    beta = mp.beta(mp.mpf(3)/4, mp.mpf(3)/2)
    sgn = res[0]/(beta*mp.exp(5j*mp.pi/4))
    assert abs(sgn - 1) < 1e-20 or abs(sgn + 1) < 1e-20, sgn
    sgn = 1 if sgn.real > 0 else -1
    return {k: sgn*v for k, v in res.items()}


def exact_K(k, r):
    mp.mp.dps = 30
    rq = mp.mpf(r.p)/mp.mpf(r.q)
    if k % 2:
        return rq*mp.exp(-1j*mp.pi/4)*mp.beta(mp.mpf(1)/4, mp.mpf(1)/2)
    return -rq*mp.exp(1j*mp.pi/4)*mp.beta(mp.mpf(3)/4, mp.mpf(1)/2)


def stored_K():
    path = os.path.join(HERE, 'v3', 'out', 'wkb_periods.txt')
    out = {}
    if not os.path.exists(path):
        return out
    for line in open(path):
        if line.startswith('#') or not line.strip():
            continue
        cyc, k, re, im = line.split()
        if cyc == 'm':
            out[int(k)//2] = mp.mpc(mp.mpf(re), mp.mpf(im))
    return out


# ---------------------------------------------------------------- Lean output
def lean_rat(q):
    q = Fraction(int(q.p), int(q.q))
    if q.denominator == 1:
        return str(q.numerator)
    return '%d/%d' % (q.numerator, q.denominator)


def lean_poly(Pexpr, width=100):
    """C (c * a ^ j) * X ^ m + ... (descending m), wrapped at `width`."""
    P = sp.Poly(Pexpr, x, a)
    terms = sorted(P.terms(), key=lambda t: -t[0][0])
    lines = []
    for i, ((m, j), c) in enumerate(terms):
        coeff = lean_rat(sp.Rational(c))
        if j == 1:
            coeff += ' * a'
        elif j > 1:
            coeff += ' * a ^ %d' % j
        mon = '' if m == 0 else (' * X' if m == 1 else ' * X ^ %d' % m)
        lead = '        ' if i == 0 else '    + '
        s = lead + 'C (' + coeff + ')' + mon
        if len(s) > width:   # split a long rational over two lines
            num, _, rest = coeff.partition('/')
            s = lead + 'C (' + num + '\n' + '          / ' + rest + ')' + mon
        lines.append(s)
    return '\n'.join(lines)


def sub(n):
    return str(n).translate(str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉'))


def lean_defs(N, certs, nmax):
    out = []
    for n in range(1, nmax + 1):
        sn = sub(n)
        out.append('/-- `N%s` on `b = 0`: `s%s = N%s / y^%d`. -/' % (sn, sn, sn, 3*n - 1))
        out.append('noncomputable def NS%d (a : K) : K[X] :=' % n)
        out.append(lean_poly(N[n]))
        out.append('')
    for k, (r, eps, e, P) in certs.items():
        out.append('/-- Primitive `P%s` of the `Z%s` certificate on `b = 0`: '
                   '`a^%d s%s dx = r%s dx/y + d(P%s/y^%d)`. -/'
                   % (sub(2*k), sub(2*k), e, sub(2*k), ' x' if eps else '', sub(2*k), 6*k - 3))
        out.append('noncomputable def PS%d (a : K) : K[X] :=' % (2*k))
        out.append(lean_poly(P))
        out.append('')
    return '\n'.join(out)


def main():
    kmax = 8
    if '--kmax' in sys.argv:
        kmax = int(sys.argv[sys.argv.index('--kmax') + 1])
    N = wkb_slice(2*kmax)
    # consistency with QuantumPeriods.lean at b = 0
    assert sp.expand(N[2] - (-sp.Rational(21, 32)*x**4 - sp.Rational(3, 16)*a*x**2
                             - sp.Rational(5, 32)*a**2)) == 0
    certs = {}
    for k in range(1, kmax + 1):
        certs[k] = certificate(k, N[2*k])
        r, eps, e, P = certs[k]
        print('k=%d: a^%d N_%d = (%s)%s Q^%d + gdOp_%d(P),  deg P = %d, %d terms'
              % (k, e, 2*k, r, ' x' if eps else '', 3*k - 1, 6*k - 3,
                 sp.Poly(P, x).degree(), len(sp.Poly(P, x).terms())), flush=True)
    assert certs[1][0] == sp.Rational(1, 16) and certs[1][2] == 1
    assert certs[2][0] == sp.Rational(-1617, 5120) and certs[2][2] == 4
    print()
    print('Exact K_{2k} = Z_{2k}(gamma_-)(a=1):')
    for k in range(1, kmax + 1):
        r = certs[k][0]
        form = ('(%s) e^{-i pi/4} B(1/4,1/2)' if k % 2 else '(%s) e^{i pi/4} B(3/4,1/2)')
        form = form % (r if k % 2 else -r)
        print('  K_%-2d = %-48s = %s' % (2*k, form, mp.nstr(exact_K(k, r), 20)))
    if '--no-contour' not in sys.argv:
        print()
        Kc = contour_K(N, kmax)
        Ks = stored_K()
        worst = 0
        for k in range(1, kmax + 1):
            ex = exact_K(k, certs[k][0])
            rel = abs(Kc[k] - ex)/abs(ex)
            worst = max(worst, rel)
            line = '  k=%d  contour rel. diff %.1e' % (k, float(rel))
            if k in Ks:
                rs = abs(Ks[k] - ex)/abs(ex)
                worst = max(worst, rs)
                line += '   wkb_periods.txt rel. diff %.1e' % float(rs)
            print(line)
        assert worst < 1e-15, worst
        print('cross-check OK (worst relative difference %.1e)' % float(worst))
    if '--lean' in sys.argv:
        path = sys.argv[sys.argv.index('--lean') + 1]
        with open(path, 'w') as fh:
            fh.write(lean_defs(N, {k: certs[k] for k in range(3, kmax + 1)}, 2*kmax) + '\n')
        print('Lean definitions written to', path)


if __name__ == '__main__':
    main()
