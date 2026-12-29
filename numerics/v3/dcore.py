r"""
dcore.py -- shared core for the v3 numerics: log D(a) on the slice b = 0
=========================================================================
D(a) = W[y_0, y_2](a) for y'' = (x^3 + a x) y (hbar = 1), Sibuya
normalisation, computed with the numba solver of ../stokes_cubic.py
(stripped DOP853 integration, Voros corrections s_2, s_4, s_6 in the seed,
so the Sibuya normalisation is accurate to ~1e-12).

What is new here (relative to stokes_cubic.lateral_D):
  * complex log D, not only log|D|;
  * a path choice that stays accurate to |a| ~ 300 in every direction:
    for |arg A| > 3pi/4 the Sibuya factor is integrated along the REAL
    axis through the classically allowed region (plain ODE, turning
    points are harmless there), since off-axis rays lose ~exp(c|A|^{5/4})
    digits for large |A|; otherwise the stripped ray of the v2 solver;
  * an error estimate: every value is computed twice, with two different
    admissible rays and cutoff radii (the exact result is independent of
    both), and the difference is returned.

Usage:  python dcore.py [--quick] [--threads N]
        (self-test: D(0) = 4 cos(pi/5) e^{i pi/10}, ray/radius
        independence and timing at |a| up to 300)
Requires numpy, numba, sympy, scipy (through ../stokes_cubic.py).
"""
import os
import sys
import time
import numpy as np
import numba as nb
from numba import prange

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import stokes_cubic as sc          # noqa: E402

W5 = np.exp(2j*np.pi/5)
BETA = 0.9585121877884739          # B(3/4, 3/2)
B14 = 5.244115108584238            # B(1/4, 1/2)
KAPPA0 = np.log(2.0) + 1j*np.pi/10

@nb.njit(nogil=True, cache=True)
def _sibuya0_real(A, R, xs_off):
    """y_0(0, A) for A near the negative real axis: stripped integration
    along the real axis from R to x_s = |sqrt(-A)| + xs_off (beyond the
    turning point), then PLAIN integration y'' = (x^3 + A x) y along the
    real axis from x_s to 0, through the classically allowed region.
    (Turning points are not singular for the plain ODE; off-axis rays
    lose ~exp(c |A|^{5/4}) digits there.)  Seed/normalisation as in
    stokes_cubic._sibuya0 with phi = 0.  Returns (Y0, Y0p, chi, ok)."""
    eph = 1.0 + 0j
    Aeff = A
    eph15 = 1.0 + 0j
    s2R = sc._sk(2, eph, R, Aeff)
    s4R = sc._sk(4, eph, R, Aeff)
    s6R = sc._sk(6, eph, R, Aeff)
    sqR = np.sqrt(R)*np.sqrt(R**2 + Aeff)
    Podd = sqR + s2R + s4R + s6R
    E = 0.4*R**2.5 + A*np.sqrt(R)
    Lr, Mr = sc._LM_tail_ray(R, Aeff, eph)
    chi0 = -E + Lr + Mr
    u0 = Podd**(-0.5)
    h = 1e-6*R
    tp = R + h
    tm = R - h
    Pp = (np.sqrt(tp)*np.sqrt(tp**2 + Aeff) + sc._sk(2, eph, tp, Aeff)
          + sc._sk(4, eph, tp, Aeff) + sc._sk(6, eph, tp, Aeff))
    Pm = (np.sqrt(tm)*np.sqrt(tm**2 + Aeff) + sc._sk(2, eph, tm, Aeff)
          + sc._sk(4, eph, tm, Aeff) + sc._sk(6, eph, tm, Aeff))
    dPodd = (Pp - Pm)/(2*h)
    Peven = -0.5*dPodd/Podd
    up0 = u0*(-(s2R + s4R + s6R) + Peven)
    xs = abs(np.sqrt(-A)) + xs_off
    p = np.array([eph, A, Aeff, eph15])
    y1, ok1 = sc._dop853(sc._K_STRIP0, p, R, np.array([u0, up0, 0j]), xs,
                         1e-12, 1e-13)
    sqd = np.sqrt(xs)*np.sqrt(xs**2 + Aeff)
    Y_d = y1[0]
    Yp_d = y1[1] - sqd*y1[0]
    p2 = np.array([eph, A, 0j, 0j])
    chi = chi0 + y1[2]
    nseg = 16                      # renormalise to avoid overflow
    yy = np.array([Y_d, Yp_d])
    ok2 = True
    for k in range(nseg):
        x0 = xs*(1.0 - k/nseg)
        x1 = xs*(1.0 - (k + 1)/nseg)
        yy, okk = sc._dop853(sc._K_PLAIN, p2, x0, yy, x1, 1e-12, 1e-13)
        ok2 = ok2 and okk
        nrm = abs(yy[0]) + abs(yy[1])
        yy = yy/nrm
        chi += np.log(nrm)
    return yy[0], yy[1], chi, ok1 and ok2


REAL_PATH_ANGLE = 0.75*np.pi     # use the real-axis path when |arg A| > this


@nb.njit(nogil=True, cache=True)
def _sib(A, R, variant):
    """y_0(0, A) by one of two independent paths (variant 0 or 1).
    |arg A| > 3 pi/4 (and |A| > 0.5): real-axis path, x_s offset 3 or 2.5.
    Otherwise: stripped ray, phi = 0 (variant 0) or phi = -sgn(arg A) pi/12
    (variant 1).  (Rays at +-pi/8 and the v2 auto-dodge are NOT used: for
    |A| >~ 100 near arg A = +-3pi/4 they lose all digits.)"""
    if abs(A) > 0.5 and abs(np.angle(A)) > REAL_PATH_ANGLE:
        return _sibuya0_real(A, R, 3.0 - 0.5*variant)
    if variant == 0:
        phi = 1e-300               # explicit central ray (no auto-dodge)
    else:
        phi = -np.pi/12 if np.angle(A) >= 0 else np.pi/12
    return sc._sibuya0(A, R, 1e-12, 1e-13, phi)


@nb.njit(nogil=True, cache=True)
def _logD_one(a, Rfac):
    Ra = (22.0 + 1.6*np.sqrt(abs(a)))*Rfac
    A2 = a*W5**(-4)
    Rb = (22.0 + 1.6*np.sqrt(abs(A2)))*Rfac
    variant = 0 if Rfac == 1.0 else 1
    Ya, Yap, ca, oka = _sib(a, Ra, variant)
    Yb, Ybp, cb, okb = _sib(A2, Rb, variant)
    t1 = Ya*(Ybp*W5**(-2))
    t2 = Yap*Yb
    Wh = t1 - t2
    health = abs(Wh)/(abs(t1) + abs(t2))
    return np.log(Wh) + ca + cb, health, oka and okb


@nb.njit(nogil=True, cache=True)
def _logD_err(a):
    l1, h1, ok1 = _logD_one(a, 1.0)
    l2, h2, ok2 = _logD_one(a, 1.25)
    d = l1 - l2
    d = complex(d.real, d.imag - 2*np.pi*np.round(d.imag/(2*np.pi)))
    return l1, abs(d), min(h1, h2), ok1 and ok2


@nb.njit(parallel=True, cache=True)
def logD_batch(avals):
    """(log D, error estimate, health, ok) over an array of a, threaded."""
    n = avals.shape[0]
    lg = np.empty(n, np.complex128)
    er = np.empty(n)
    hl = np.empty(n)
    ok = np.empty(n, np.bool_)
    for i in prange(n):
        lg[i], er[i], hl[i], ok[i] = _logD_err(avals[i])
    return lg, er, hl, ok


@nb.njit(nogil=True, cache=True)
def _logD_fast(a):
    l1, h1, ok1 = _logD_one(a, 1.0)
    return l1, h1


@nb.njit(parallel=True, cache=True)
def logD_fast_batch(avals):
    """log D and health (single evaluation, no error estimate), threaded."""
    n = avals.shape[0]
    lg = np.empty(n, np.complex128)
    hl = np.empty(n)
    for i in prange(n):
        lg[i], hl[i] = _logD_fast(avals[i])
    return lg, hl


@nb.njit(nogil=True, cache=True)
def _newton(a):
    """Newton on f(a) = D(a)/D(a_ref), a_ref = a_start + 0.05 (f is O(1)
    and smooth through the zero; central-difference derivative)."""
    L0 = _logD_fast(a + 0.05)[0]
    da = 1.0 + 0j
    for _ in range(40):
        hh = 1e-7*(1.0 + abs(a))
        f0 = np.exp(_logD_fast(a)[0] - L0)
        fp = (np.exp(_logD_fast(a + hh)[0] - L0)
              - np.exp(_logD_fast(a - hh)[0] - L0))/(2*hh)
        da = f0/fp
        a = a - da
        if abs(da) < 1e-13*(1.0 + abs(a)):
            break
    return a, abs(da)


@nb.njit(parallel=True, cache=True)
def newton_batch(seeds):
    n = seeds.shape[0]
    out = np.empty(n, np.complex128)
    err = np.empty(n)
    for i in prange(n):
        out[i], err[i] = _newton(seeds[i])
    return out, err


def set_threads(argv, default=24):
    n = default
    if "--threads" in argv:
        n = int(argv[argv.index("--threads") + 1])
    n = min(n, 28, nb.config.NUMBA_NUM_THREADS)
    nb.set_num_threads(n)
    return n


if __name__ == "__main__":
    nth = set_threads(sys.argv)
    print(f"# dcore self-test, {nth} threads")
    D0 = 4*np.cos(np.pi/5)*np.exp(1j*np.pi/10)
    lg, er, hl, ok = logD_batch(np.array([0j]))
    print(f"D(0): {np.exp(lg[0]):.14f} vs {D0:.14f}  |diff| = "
          f"{abs(np.exp(lg[0]) - D0):.2e}  (err est {er[0]:.1e})")
    rs = [10, 30, 100] if "--quick" in sys.argv else [10, 30, 100, 200, 300]
    for r in rs:
        pts = r*np.exp(1j*np.linspace(-np.pi, np.pi, 48, endpoint=False))
        t0 = time.time()
        lg, er, hl, ok = logD_batch(pts.astype(np.complex128))
        dt = time.time() - t0
        print(f"|a| = {r:4d}: 48 pts in {dt:6.2f} s; max err est {er.max():.1e}, "
              f"median {np.median(er):.1e}; min health {hl.min():.1e}; "
              f"all ok {ok.all()}")
