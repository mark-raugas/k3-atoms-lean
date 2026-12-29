r"""
n3_tronquee.py -- the zeros of D on b = 0 are poles of tronquee Painleve I
solutions: high-precision check for Section 9.7 (v3).
==========================================================================
Painleve I:  q'' = 6 q^2 + t.  Laurent series at a pole t*:
    q = (t-t*)^{-2} - (t*/10)(t-t*)^2 - (1/6)(t-t*)^3 + h (t-t*)^4 + ...
Pole/oscillator dictionary (9.19):  a = 2^{-1/5} t*,  b = -28 2^{-4/5} h,
for y'' = (x^3 + a x + b) y.

Stokes data (all at mp.dps = 40):
  * the five subdominant lines l_k (sector S_k, central ray arg x = 2 pi k/5)
    are obtained by Taylor-series integration of the linear ODE inward
    along the central ray from |x| = R (WKB seed; the dominant admixture
    of the seed is suppressed by ~exp(-(4/5) R^{5/2}) < 1e-60);
  * Sibuya normalisation is restored from the lines alone, using that in
    Sibuya's normalisation the adjacent Wronskians are parameter-
    independent:  W[y_k, y_{k+1}] = omega^{-k} 2i e^{-i pi/5}  for all (a,b)
    (checked: W[y0,y1] = 2i e^{-i pi/5}, W[y1,y2] = 2 e^{-i pi/10} at
    (0,0) and along the real a-axis, ../stokes_cubic.py);
  * the Stokes multipliers are
        C_k(a,b) = W[y_k, y_{k+2}] / W[y_{k+1}, y_{k+2}],
    i.e. y_k = C_k y_{k+1} + (const) y_{k+2}  (Sibuya; Nishitani's C_k with
    Y_k = y_k, C_k(a,b) = C_0(omega^{-2k} a, omega^{-3k} b)).
    C_0(a, 0) = D(a)/W[y_1,y_2], so the zeros a_n of D are zeros of C_0.
  * the cross-ratios X1 = W01 W23/(W02 W13), X2 = W12 W34/(W13 W24) are
    normalisation-free.
Painleve I is integrated by Taylor series in the complex t-plane (order 44,
step 0.12 x the estimated radius of convergence), stopping when the nearest
singularity is within 0.25; the pole datum (t*, h) is then found by
matching (q, q') to the 44-term Laurent series (mpmath.findroot).

Seeds:  (t*, h) = (2^{1/5} a, 0) for
  * the resonance zeros a_0, a_1, a_2 of D (polished here to 38 digits);
  * the reflected zero omega^{-1} conj(a_1) (arg a = 3pi/5);
  * contrast: the real seed Re a_1 used in v2 (a near-tronquee solution).
Along each solution, J poles on each side are followed in the directions
+-1 (for the complex seed: +-e^{i arg t*}).

Usage:  python n3_tronquee.py [--quick]     (--quick: 2 seeds, J = 2)
Output: out/n3_tronquee.txt
Requires numpy, sympy, mpmath.
"""
import os
import sys
import time
import sympy as sp
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
mp.mp.dps = 40
NSER = 44
OMEGA = mp.exp(2j*mp.pi/5)
KA = mp.mpf(2)**(-mp.mpf(1)/5)
KB = -28*mp.mpf(2)**(-mp.mpf(4)/5)


# ----------------------------------------------------------------------
# oscillator side
# ----------------------------------------------------------------------
def line_at_origin(k, a, b, R=None):
    """(y(0), y'(0)) of the subdominant solution in S_k (arbitrary scale),
    Taylor integration of y'' = (x^3 + a x + b) y along x = s e^{2 pi i k/5}."""
    e = mp.exp(2j*mp.pi*k/5)
    if R is None:
        rts = mp.polyroots([1, 0, a, b], maxsteps=200, extraprec=60)
        R = max(mp.mpf(8), 2.5*max(abs(r) for r in rts))
    # P(s) = e^2 (x^3 + a x + b), x = e s ; write in s
    xR = e*R
    Q = xR**3 + a*xR + b
    sq = mp.sqrt(Q)
    if mp.re(sq*e) < 0:          # decaying outward along the ray
        sq = -sq
    Qp = 3*xR**2 + a
    y = mp.mpc(1)
    yp = (-sq - Qp/(4*Q))*e      # dy/ds = e dy/dx
    s = mp.mpf(R)
    eps = mp.mpf(10)**(-mp.mp.dps - 5)
    while s > 0:
        x0 = e*s
        # P(s0 + h) = e^2 [ (x0 + e h)^3 + a (x0 + e h) + b ]
        p0 = e**2*(x0**3 + a*x0 + b)
        p1 = e**2*(3*x0**2*e + a*e)
        p2 = e**2*(3*x0*e**2)
        p3 = e**2*(e**3)
        P = [p0, p1, p2, p3]
        hstep = min(s, mp.mpf('0.6')/(1 + abs(p0)**0.5))
        hstep = -hstep            # inward
        c = [y, yp]
        n = 0
        while True:
            acc = 0
            for j in range(0, min(3, n) + 1):
                acc += P[j]*c[n - j]
            c.append(acc/((n + 1)*(n + 2)))
            n += 1
            if n > 12 and abs(c[-1]*hstep**(n + 1)) < eps*abs(c[0]) \
                    and abs(c[-2]*hstep**n) < eps*abs(c[0]):
                break
            if n > 400:
                raise RuntimeError("Taylor series did not converge")
        y = sum(cj*hstep**j for j, cj in enumerate(c))
        yp = sum(j*cj*hstep**(j - 1) for j, cj in enumerate(c) if j > 0)
        s = s + hstep
        if s < eps:
            s = mp.mpf(0)
            break
        nrm = abs(y) + abs(yp)
        y, yp = y/nrm, yp/nrm
    return y, yp/e                # dy/dx at x = 0


def stokes_data(a, b):
    """Sibuya-normalised multipliers C_0..C_4 and cross-ratios X1, X2."""
    L = [line_at_origin(k, a, b) for k in range(5)]

    def W(i, j):
        (yi, ypi), (yj, ypj) = L[i % 5], L[j % 5]
        return yi*ypj - ypi*yj
    w = [OMEGA**(-k)*2j*mp.exp(-1j*mp.pi/5) for k in range(5)]
    p = [w[k]/W(k, k + 1) for k in range(5)]
    lam2 = [p[j]*p[(j+2) % 5]*p[(j+4) % 5]/(p[(j+1) % 5]*p[(j+3) % 5])
            for j in range(5)]
    C = []
    for k in range(5):
        lk2 = p[k]*p[(k+1) % 5]/lam2[(k+1) % 5]     # lambda_k lambda_{k+2}
        C.append(lk2*W(k, k + 2)/w[(k+1) % 5])
    X1 = W(0, 1)*W(2, 3)/(W(0, 2)*W(1, 3))
    X2 = W(1, 2)*W(3, 4)/(W(1, 3)*W(2, 4))
    return C, X1, X2


def polish_zero(a0):
    """Zero of C_0(a, 0) = D(a)/W[y1,y2] near a0 (secant, mp precision)."""
    f = lambda a: stokes_data(a, mp.mpf(0))[0][0]
    return mp.findroot(f, mp.mpc(a0), tol=mp.mpf(10)**(-36), maxsteps=50)


# ----------------------------------------------------------------------
# Painleve I side
# ----------------------------------------------------------------------
def laurent():
    D, ts, h = sp.symbols('D ts h')
    cs = {-2: sp.Integer(1), 2: -ts/10, 3: -sp.Rational(1, 6), 4: h}
    q = D**-2 + sum(c*D**k for k, c in cs.items() if k > 0)
    for k in range(5, NSER + 1):
        ck = sp.Symbol('ck')
        eq = sp.expand(sp.diff(q + ck*D**k, D, 2) - 6*(q + ck*D**k)**2 - (ts + D))
        sol = sp.solve(eq.coeff(D, k - 2), ck)[0]
        q = q + sp.expand(sol)*D**k
    H = sp.expand(sp.diff(q, D)**2/2 - 2*q**3 - (ts + D)*q)
    assert sp.simplify(H.coeff(D, 0) + 14*h) == 0
    return (sp.lambdify((D, ts, h), q, 'mpmath'),
            sp.lambdify((D, ts, h), sp.diff(q, D), 'mpmath'))


QF, QPF = laurent()


def pi_taylor(t0, q0, qp0, N=44):
    c = [q0, qp0]
    for n in range(0, N - 1):
        acc = 6*sum(c[i]*c[n - i] for i in range(n + 1))
        if n == 0:
            acc += t0
        if n == 1:
            acc += 1
        c.append(acc/((n + 1)*(n + 2)))
    return c


def next_pole(ts0, h0, u, d0=mp.mpf('0.3')):
    """From the pole (ts0, h0), integrate along t = ts0 + s u (|u| = 1)
    until a singularity is within 0.25, then solve for its datum."""
    t = ts0 + d0*u
    q, qp = QF(d0*u, ts0, h0), QPF(d0*u, ts0, h0)
    for _ in range(2000):
        c = pi_taylor(t, q, qp)
        N = len(c) - 1
        rho = min(abs(c[N])**(-mp.mpf(1)/N), abs(c[N-1])**(-mp.mpf(1)/(N-1)))
        if rho < mp.mpf('0.25'):
            break
        tau = mp.mpf('0.12')*rho*u      # 0.12^44 ~ 3e-41 truncation
        q = sum(cj*tau**j for j, cj in enumerate(c))
        qp = sum(j*cj*tau**(j - 1) for j, cj in enumerate(c) if j > 0)
        t = t + tau
    else:
        raise RuntimeError("no pole found")
    guess = t + 2*q/qp
    F = lambda s, hh: [QF(t - s, s, hh) - q, QPF(t - s, s, hh) - qp]
    s_new, h_new = mp.findroot(F, (guess, mp.mpf(0)), tol=mp.mpf(10)**(-34))
    res = max(abs(v) for v in F(s_new, h_new))/abs(q)
    return s_new, h_new, res


def follow(ts0, J, u):
    rows = [(0, ts0, mp.mpf(0), mp.mpf(0))]
    for sgn in (-1, 1):
        s0, h0 = ts0, mp.mpf(0)
        for j in range(1, J + 1):
            s0, h0, res = next_pole(s0, h0, sgn*u)
            rows.append((sgn*j, s0, h0, res))
    rows.sort(key=lambda r: r[0])
    return rows


def fmt(z, n=10):
    return mp.nstr(z, n, min_fixed=-4, max_fixed=4)


def main():
    quick = "--quick" in sys.argv
    J = 2 if quick else 3
    t0 = time.time()
    rep = []

    def say(s=""):
        print(s, flush=True)
        rep.append(s)

    say(f"# n3_tronquee.py  mp.dps = {mp.mp.dps}, Laurent order {NSER}, J = {J}")
    # validation at (0,0): C_0 = 1 + omega (Sibuya Thm 23.1), D(0)
    C, X1, X2 = stokes_data(mp.mpf(0), mp.mpf(0))
    say(f"check (a,b)=(0,0): C_0 = {fmt(C[0], 25)}  vs 1+omega = {fmt(1 + OMEGA, 25)}")
    say(f"                    |C_k| = " + " ".join(fmt(abs(c), 12) for c in C))
    # seeds
    a1 = polish_zero(mp.mpc('-6.2067943769', '-2.2907e-5'))
    seeds = [("a_1 (resonance, n=1)", a1)]
    if not quick:
        a0 = polish_zero(mp.mpc('-2.5069568761', '-1.78e-2'))
        a2 = polish_zero(mp.mpc('-9.3577303600', '-3.75e-8'))
        seeds = [("a_0 (resonance, n=0)", a0), seeds[0],
                 ("a_2 (resonance, n=2)", a2),
                 ("omega^-1 conj(a_1) (reflected, arg 3pi/5)",
                  polish_zero(OMEGA**(-1)*mp.conj(a1)))]
    seeds.append(("Re a_1 (v2 real seed, contrast)", mp.re(a1) + 0j))
    say("")
    for name, a in seeds:
        say(f"=== seed {name}: a = {fmt(a, 30)}")
        Cs, _, _ = stokes_data(a, mp.mpf(0))
        say(f"    |C_0(a, 0)| at the seed = {mp.nstr(abs(Cs[0]), 3)}")
        ts0 = a/KA
        u = mp.mpf(1) if abs(mp.im(ts0)) < 1e-3 else ts0/abs(ts0)
        rows = follow(ts0, J, u)
        say(f"{'j':>3} {'t*_j':>34} {'h_j':>34} {'fit res':>8}")
        data = []
        for j, s0, h0, res in rows:
            say(f"{j:>3} {fmt(s0, 15):>34} {fmt(h0, 15):>34} {mp.nstr(res, 2):>8}")
        say(f"{'j':>3} {'a_j':>26} {'b_j':>26} {'|C_0|':>9} {'C_1':>24} "
            f"{'C_2':>24} {'C_3':>24} {'C_4':>24}")
        for j, s0, h0, res in rows:
            aj, bj = KA*s0, KB*h0
            C, X1, X2 = stokes_data(aj, bj)
            data.append((C, X1, X2))
            say(f"{j:>3} {fmt(aj, 10):>26} {fmt(bj, 10):>26} {mp.nstr(abs(C[0]), 2):>9} "
                + " ".join(f"{fmt(c, 9):>24}" for c in C[1:]))
        # spread of the invariants along the solution
        ref = data[[r[0] for r in rows].index(0)]
        spread = [max(abs(d[0][k] - ref[0][k]) for d in data) for k in range(5)]
        sx = max(abs(d[2] - ref[2]) for d in data)
        say(f"    X2 = {fmt(ref[2], 15)}   (X1 = W01 W23/(W02 W13) is infinite"
            f" when W02 = 0; here |X1| = {mp.nstr(abs(ref[1]), 3)})")
        say("    max spread along the solution: |dC_k| = "
            + " ".join(mp.nstr(x, 2) for x in spread) + f";  |dX| = {mp.nstr(sx, 2)}")
        say(f"    max |C_0| over the poles = {mp.nstr(max(abs(d[0][0]) for d in data), 3)}")
        # poles on the same solution as the seed (j = 0): the 40-digit path can
        # leave the solution when it crosses a long pole-free stretch (the
        # perturbation grows along the tronquee family; C_0 stays 0)
        same = [d for d in data if abs(d[0][1] - ref[0][1]) < 1e-6]
        spread_s = [max(abs(d[0][k] - ref[0][k]) for d in same) for k in range(5)]
        say(f"    poles on the seed's solution: {len(same)} of {len(data)}; spread there "
            "|dC_k| = " + " ".join(mp.nstr(x, 2) for x in spread_s)
            + f"; max|C_0| = {mp.nstr(max(abs(d[0][0]) for d in same), 2)}")
        say("    C_1 + C_4 - omega^-2 = "
            + mp.nstr(abs(ref[0][1] + ref[0][4] - OMEGA**(-2)), 2)
            + ",  |C_2 - omega^-2| = " + mp.nstr(abs(ref[0][2] - OMEGA**(-2)), 2)
            + ",  |C_3 - omega^-2| = " + mp.nstr(abs(ref[0][3] - OMEGA**(-2)), 2))
        say("")
    say(f"# total time {time.time() - t0:.1f} s")
    with open(os.path.join(HERE, 'out', 'n3_tronquee' + ('_quick' if quick else '')
                           + '.txt'), 'w') as f:
        f.write("\n".join(rep) + "\n")


if __name__ == "__main__":
    main()
