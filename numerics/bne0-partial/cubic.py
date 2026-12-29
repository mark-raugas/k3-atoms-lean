# SPDX-License-Identifier: BSD-3-Clause
r"""cubic.py -- non-rigorous mpmath tools for the cubic oscillator off the slice.

  hbar^2 y'' = (x^3 + a x + b) y,   D(a,b;hbar) = W[y_0, y_2] = D(hbar^{-4/5} a, hbar^{-6/5} b; 1)

* y0_origin(A, B): (y_0(0), y_0'(0)) for y'' = (x^3 + A x + B) y, Sibuya-normalised
  (y_0 ~ x^{-3/4} exp(-2/5 x^{5/2} - A x^{1/2})), by a WKB seed at x = R through s_K
  (Riccati polynomials P_k, s_k = P_k f^{-(3k-1)/2}) with the normalisation integral
  int_R^oo (p + 3/(4x) + E') dx done by quadrature, then Taylor integration of the ODE
  along [0, R].  No error control beyond comparing two precisions/seeds.
* D(A, B) = y_0(0;A,B) w^{-2} y_0'(0; wA, w^{-1}B) - y_0'(0;A,B) y_0(0; wA, w^{-1}B),
  w = e^{2 pi i/5}   (y_2(x;A,B) = y_0(w^{-2}x; w^{-4}A, w^{-6}B)).
* W01(A, B): the adjacent Wronskian (should be 2 i e^{-i pi/5} for all (A, B)).
* Riccati polynomials P_k(x) for f = x^3 + a x + b, and periods
  Z_{2k}(gamma) = oint P_{2k} f^{1/2} / f^{3k} dx over an ellipse around two roots,
  with the branch of f^{1/2} continued along the loop (trapezoid rule, periodic).
"""
import mpmath as mp

W5 = mp.exp(2j*mp.pi/5)


# ---------------------------------------------------------------- polynomials
def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def pmul(p, q):
    r = [mp.mpc(0)]*(len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i+j] += x*y
    return r


def pder(p):
    return [i*p[i] for i in range(1, len(p))] or [mp.mpc(0)]


def pscale(p, c):
    return [c*x for x in p]


def peval(p, x):
    s = mp.mpc(0)
    for c in reversed(p):
        s = s*x + c
    return s


def riccati_polys(a, b, kmax):
    """P_0..P_kmax with s_k = P_k f^{-(3k-1)/2} for s_0 = +sqrt f, f = x^3+ax+b."""
    f = [mp.mpc(b), mp.mpc(a), mp.mpc(0), mp.mpc(1)]
    fp = pder(f)
    P = {0: [mp.mpc(1)], 1: pscale(fp, mp.mpf(-1)/4)}
    for k in range(2, kmax+1):
        acc = padd(pmul(pder(P[k-1]), f), pscale(pmul(P[k-1], fp), -mp.mpf(3*k-4)/2))
        for j in range(1, k):
            acc = padd(acc, pmul(P[j], P[k-j]))
        P[k] = pscale(acc, mp.mpf(-1)/2)
    return f, P


# ---------------------------------------------------------------- y_0 at 0
def y0_origin(A, B, K=8, R=None, order=40):
    A = mp.mpc(A); B = mp.mpc(B)
    if R is None:
        R = max(mp.mpf(14), 4*abs(A)**0.5, 4*abs(B)**(mp.mpf(1)/3))
    f, P = riccati_polys(A, B, K)

    def p_dec(x):          # decaying branch: s_k -> (-1)^{k+1} s_k
        fx = peval(f, x); sq = mp.sqrt(fx)
        s = mp.mpc(0)
        for k in range(K+1):
            s += (-1)**(k+1)*peval(P[k], x)*sq/fx**((3*k)/mp.mpf(2))
        return s

    def Eprime(x):
        return x**mp.mpf(1.5) + A/2*x**mp.mpf(-0.5)

    def integrand(x):    # p + 3/(4x) + E', with the cancellations done by hand
        fx = peval(f, x); sq = mp.sqrt(fx)
        g = x**mp.mpf(1.5) + A/2*x**mp.mpf(-0.5)
        s = -(B - A**2/(4*x))/(sq + g) + (2*A*x + 3*B)/(4*x*fx)
        for k in range(2, K+1):
            s += (-1)**(k+1)*peval(P[k], x)*sq/fx**((3*k)/mp.mpf(2))
        return s

    J = mp.quad(integrand, [R, 2*R, 4*R, 16*R, mp.inf])
    E = mp.mpf(2)/5*R**mp.mpf(2.5) + A*R**mp.mpf(0.5)
    logy = -mp.mpf(3)/4*mp.log(R) - E - J
    y = mp.exp(logy)
    yp = p_dec(R)*y
    # Taylor integration of y'' = (x^3 + A x + B) y from R down to 0
    x = mp.mpf(R)
    while x > 0:
        Qc = x**3 + A*x + B
        h = min(x, mp.mpf(1)/(1 + abs(Qc)**0.5) * 3, mp.mpf('0.25'))
        q0, q1, q2, q3 = Qc, 3*x**2 + A, 3*x, mp.mpf(1)
        a_ = [y, yp]
        for n in range(order):
            t = q0*a_[n]
            if n >= 1: t += q1*a_[n-1]
            if n >= 2: t += q2*a_[n-2]
            if n >= 3: t += q3*a_[n-3]
            a_.append(t/((n+2)*(n+1)))
        hh = -h
        y = sum(a_[n]*hh**n for n in range(len(a_)))
        yp = sum(n*a_[n]*hh**(n-1) for n in range(1, len(a_)))
        x = x - h
    return y, yp


def D(A, B, **kw):
    y, yp = y0_origin(A, B, **kw)
    z, zp = y0_origin(W5*A, B/W5, **kw)
    return y*W5**-2*zp - yp*z


def W01(A, B, **kw):
    y, yp = y0_origin(A, B, **kw)
    z, zp = y0_origin(W5**-2*A, W5**-3*B, **kw)
    return y*W5**-1*zp - yp*z


def Dhb(a, b, hb, **kw):
    return D(hb**(-mp.mpf(4)/5)*a, hb**(-mp.mpf(6)/5)*b, **kw)


# ---------------------------------------------------------------- periods
def roots(a, b):
    return list(mp.polyroots([1, 0, a, b], maxsteps=200, extraprec=60))


def loop_periods(a, b, r1, r2, r3, kmax=3, N=1200, ref=None):
    """Z_{2k}, k=0..kmax, over an ellipse around r1, r2 (not r3).  The branch of
    sqrt f is continued along the loop; the overall sign is fixed so that Z_0 is
    closest to `ref` (if given).  Returns list [Z_0, Z_2, ...]."""
    f, P = riccati_polys(a, b, 2*kmax)
    m = (r1 + r2)/2; L = abs(r2 - r1)/2; e = (r2 - r1)/abs(r2 - r1)
    d3 = (r3 - m)/e
    ae = L*1.35
    be = L*0.6
    it = 0
    while (d3.real/ae)**2 + (d3.imag/be)**2 < 1.6:
        be *= 0.8; ae = max(L*1.12, ae*0.97); it += 1
        if it > 60:
            raise ValueError('third root too close to the pair: no ellipse')
    pts = [m + e*(ae*mp.cos(2*mp.pi*j/N) + 1j*be*mp.sin(2*mp.pi*j/N)) for j in range(N)]
    dpts = [e*(-ae*mp.sin(2*mp.pi*j/N) + 1j*be*mp.cos(2*mp.pi*j/N))*2*mp.pi/N for j in range(N)]
    sq_prev = None
    Z = [mp.mpc(0)]*(kmax+1)
    for x, dx in zip(pts, dpts):
        fx = peval(f, x); sq = mp.sqrt(fx)
        if sq_prev is not None and abs(sq - sq_prev) > abs(sq + sq_prev):
            sq = -sq
        sq_prev = sq
        for k in range(kmax+1):
            Z[k] += peval(P[2*k], x)*sq/fx**(3*k)*dx
    # closure check of the branch
    fx = peval(f, pts[0]); sq0 = mp.sqrt(fx)
    if ref is not None and abs(Z[0] + ref) < abs(Z[0] - ref):
        Z = [-z for z in Z]
    return Z


def track(a0, b0, a1, b1, pair0, steps=60, kmax=3, ref0=None):
    """Continue the root labels from (a0,b0) to (a1,b1) along a straight path;
    pair0 = (r1, r2, r3) at (a0,b0); returns roots at the end and periods with
    the sign continued from ref0."""
    r = list(pair0)
    ref = ref0
    Z = None
    for s in range(1, steps+1):
        t = mp.mpf(s)/steps
        a = a0 + t*(a1 - a0); b = b0 + t*(b1 - b0)
        new = roots(a, b)
        nr = []
        for rr in r:
            j = min(range(len(new)), key=lambda i: abs(new[i] - rr))
            nr.append(new.pop(j))
        r = nr
        Z = loop_periods(a, b, r[0], r[1], r[2], kmax=kmax, N=400 if s < steps else 1600, ref=ref)
        ref = Z[0]
    return r, Z
