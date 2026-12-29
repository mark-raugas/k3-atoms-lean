r"""
wkb_periods.py -- quantum periods Z_{2k} of y'' = (x^3 + a x) y on b = 0
=========================================================================
Riccati recursion  s_0 = Y (Y^2 = Q = x^3 + a x),  s_1 = -Q'/4Q,
  s_k = -( s_{k-1}' + sum_{j=1}^{k-1} s_j s_{k-j} ) / (2 Y),
done symbolically with a formal Y (Y' = Q'/2Y); s_{2k} = N_k(x)/Y^{6k-1}.
The periods Z_{2k}(gamma) = oint_gamma s_{2k} dx are computed by the
trapezoid rule on an ellipse around the two turning points of the cycle
(spectrally accurate), at 30 digits with mpmath, at a = 1 for gamma_-
(turning points 0, -i) and at a = -1 for the oscillatory cycle gamma_2
(turning points 0, 1).  By weighted homogeneity
  Z_{2k}(gamma)(a) = K_{2k} a^{5/4 - 5k/2}
(principal branch on the slit plane for gamma_-; a = -r, r > 0, for
gamma_2).  Branch/orientation are fixed by Z_0(gamma_-) = beta e^{5 i pi/4}
and Z_0(gamma_2) = i beta, beta = B(3/4, 3/2) (the paper's conventions).

Checks printed: K_2(gamma_-) against the closed form A(gamma)/16a, and
K_4 against -(1617/5120) a^{-4} B(gamma) (2457 coefficient, b = 0).

Usage:  python wkb_periods.py [--quick]     (--quick: through Z_6)
Output: out/wkb_periods.txt (the constants K_{2k}, 25 digits).
"""
import os
import sys
import sympy as sp
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
mp.mp.dps = 30


def recursion(kmax):
    x, a, Y = sp.symbols('x a Y')
    Q = x**3 + a*x
    Qp = sp.diff(Q, x)

    def D(f):
        return sp.diff(f, x) + sp.diff(f, Y)*Qp/(2*Y)

    def reduce_(f):
        # write f = N(x)/Y^m with Y^2 -> Q
        f = sp.together(sp.expand(f))
        num, den = sp.fraction(f)
        num = sp.expand(num)
        P = sp.Poly(num, Y)
        out = 0
        for (k,), c in P.terms():
            out += c*Q**(k//2)*Y**(k % 2)
        return sp.expand(out)/den

    s = [Y, -Qp/(4*Y**2)]
    for k in range(2, kmax + 1):
        acc = D(s[k-1])
        for j in range(1, k):
            acc += s[j]*s[k-j]
        sk = sp.cancel(reduce_(-acc/(2*Y)))
        s.append(sk)
    funcs = {}
    for k in range(0, kmax + 1, 2):
        m = 6*(k//2) - 1
        N = sp.factor(sp.cancel(s[k]*Y**m)) if k > 0 else Y
        if k > 0:
            N = sp.expand(sp.cancel(reduce_(N)))
            assert not N.has(Y), (k, N)
        funcs[k] = (sp.lambdify((x, a), N, 'mpmath'), m)
    return funcs


def contour_periods(funcs, a, z1, z2, target0, npts=1200):
    """oint s_{2k} dx on an ellipse around the segment [z1, z2]."""
    c = (z1 + z2)/2
    half = (z2 - z1)/2
    u = half/abs(half)
    A = abs(half) + mp.mpf('0.3')
    B = mp.mpf('0.35')
    res = {k: mp.mpc(0) for k in funcs}
    yprev = None
    pts = []
    for j in range(npts):
        t = 2*mp.pi*j/npts
        xz = c + u*(A*mp.cos(t) + 1j*B*mp.sin(t))
        dx = u*(-A*mp.sin(t) + 1j*B*mp.cos(t))*2*mp.pi/npts
        y = mp.sqrt(xz**3 + a*xz)
        if yprev is not None and abs(y - yprev) > abs(y + yprev):
            y = -y
        yprev = y
        pts.append((xz, dx, y))
    assert abs(pts[0][2] - yprev) < abs(pts[0][2] + yprev)   # single-valued
    for xz, dx, y in pts:
        for k, (N, m) in funcs.items():
            val = y if k == 0 else N(xz, a)/y**m
            res[k] += val*dx
    sgn = res[0]/target0
    assert abs(abs(sgn) - 1) < 1e-20 and abs(sgn.imag) < 1e-20, sgn
    sgn = 1 if sgn.real > 0 else -1
    return {k: sgn*v for k, v in res.items()}


def constants(kmax=10):
    funcs = recursion(kmax)
    beta = mp.beta(mp.mpf(3)/4, mp.mpf(3)/2)
    Km = contour_periods(funcs, mp.mpf(1), mp.mpc(0), mp.mpc(0, -1),
                         beta*mp.exp(5j*mp.pi/4))
    K2 = contour_periods(funcs, mp.mpf(-1), mp.mpc(0), mp.mpc(1),
                         1j*beta)
    return Km, K2, beta


def load(path=os.path.join(HERE, 'out', 'wkb_periods.txt')):
    """Read the constants as {('m'|'2', k): complex}."""
    out = {}
    for line in open(path):
        if line.startswith('#') or not line.strip():
            continue
        cyc, k, re, im = line.split()
        out[(cyc, int(k))] = complex(float(re), float(im))
    return out


if __name__ == "__main__":
    kmax = 6 if "--quick" in sys.argv else 16
    Km, K2, beta = constants(kmax)
    # closed-form checks at b = 0, a = 1, gamma_-:
    # Z_2 = A/(16 a), A = 2 dZ_0/db; Z_4 = -(1617/5120) a^{-4} B, B = 2 dZ_0/da
    # with Z_0 = K_0 a^{5/4}: B = 2 (5/4) K_0
    Bm = 2*mp.mpf(5)/4*Km[0]
    print("Z_4(gamma_-) at a=1:", mp.nstr(Km[4], 20),
          " closed form -(1617/5120) B =", mp.nstr(-mp.mpf(1617)/5120*Bm, 20))
    print("Re Z_2(gamma_-) =", mp.nstr(Km[2].real, 15),
          " vs B(1/4,1/2)/(16 sqrt2) =",
          mp.nstr(mp.beta(0.25, 0.5)/(16*mp.sqrt(2)), 15))
    os.makedirs(os.path.join(HERE, 'out'), exist_ok=True)
    with open(os.path.join(HERE, 'out', 'wkb_periods.txt'), 'w') as f:
        f.write("# K_{2k}: Z_{2k}(gamma)(a) = K_{2k} a^{5/4-5k/2}; cycle m = gamma_- "
                "(a=1 normalisation), 2 = gamma_2 (a = -r: K r^{5/4-5k/2})\n")
        for cyc, K in (('m', Km), ('2', K2)):
            for k in sorted(K):
                f.write(f"{cyc} {k} {mp.nstr(K[k].real, 25)} {mp.nstr(K[k].imag, 25)}\n")
                print(cyc, k, mp.nstr(K[k], 18))
