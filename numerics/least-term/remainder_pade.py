# SPDX-License-Identifier: BSD-3-Clause
r"""remainder_pade.py -- reference values of R_{N*}(v) on the Stokes ray from Pade--Borel,
compared with the terminant formulae of DRAFT.tex (thm:lt-ray).

 ref  : -(C_med - phi_N), C_med = Re of the Laplace transform of the [L/L] Pade approximant
        of c (in s^2) along arg s = theta;  two Pade orders give an accuracy estimate.
 T0   : -(1/2pi) V_M(x)                                 (pole terminant only)
 TR   : -(1/2pi) sum_{r<R} e_r v^{-r} V_{M-r}(x)          (Boyd re-expansion, R terms)
 lead : e^{-x}/sqrt(2 pi x) [rho - 1/6 + (P_1(rho) + (pi/10)(rho - 7/6))/x],  rho = M - x,
        P_1 = rho^3/6 - rho^2/4 - rho/12 + 11/135  (laplace_coeffs.py); error O(x^{-5/2})
Usage: python remainder_pade.py
"""
import sys
import mpmath as mp
from common import load, V, nstar

beta, c, e, _ = load(dps=60)
KMAX = max(c)


def pade_coeffs(n, L):
    mp.mp.dps = 400
    a = [mp.mpf(c[k+1])/mp.factorial(2*k) for k in range(n)]
    p, q = mp.pade(a, L, L)
    mp.mp.dps = 60
    return p, q


def lap(p, q, v, th):
    ee = mp.exp(mp.mpc(0, th))
    def f(r):
        z = (r*ee)**2
        return mp.exp(-v*r*ee)*mp.polyval(p[::-1], z)/mp.polyval(q[::-1], z)*ee
    return mp.quad(f, mp.linspace(0, 60/v, 61))


PQ = [pade_coeffs(79, 39), pade_coeffs(71, 35)]
mp.mp.dps = 40
print(" v      x      N  rho     ref/e^-x        +-          T0/e^-x       T2/e^-x       T4/e^-x"
      "       lead/e^-x    (ref-T4)/e^-x  (ref-lead)/e^-x  x^-5/2")
vs = [float(sys.argv[1])] if len(sys.argv) > 1 else [4, 5, 6, 8, 10, 12, 14, 16, 20, 25, 30, 35, 40]
for v in vs:
    v = mp.mpf(v)
    x = beta*v
    N = nstar(c, v)
    M = 2*N - 2
    rho = M - x
    phi = sum(c[k]*v**(1-2*k) for k in range(1, N))
    refs = [-(lap(p, q, v, mp.mpf('0.3')).real - phi) for p, q in PQ]
    ref, err = refs[0], abs(refs[0]-refs[1])
    T = [-(1/(2*mp.pi))*sum(e[r]*v**(-r)*V(M-r, x) for r in range(R)) for R in (1, 3, 5)]
    P1 = rho**3/6 - rho**2/4 - rho/12 + mp.mpf(11)/135
    lead = mp.exp(-x)*(rho - mp.mpf(1)/6 + (P1 + mp.pi/10*(rho - mp.mpf(7)/6))/x)/mp.sqrt(2*mp.pi*x)
    s = mp.exp(x)
    print("%5.1f %6.2f %3d %5.2f  %13.6e %9.1e  %13.6e %13.6e %13.6e  %13.6e  %10.2e  %10.2e  %8.1e" % (
        v, x, N, rho, ref*s, err*s, T[0]*s, T[1]*s, T[2]*s, lead*s, (ref-T[2])*s, (ref-lead)*s, x**-2.5))
