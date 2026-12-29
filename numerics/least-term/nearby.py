# SPDX-License-Identifier: BSD-3-Clause
r"""nearby.py -- rays near arg a = pi/5: v = |v| e^{i phi}, phi = (5/4)(arg a - pi/5), x = beta|v|.
Checks cor:lt-berry:  E_N := log D - kappa_0 - sum_{k<N} Z_{2k} = -i (C_+(v) - phi_N(v))
  ~ e^X * (1/2) erfc(-phi sqrt(x/2)) + O(e^{-x} x^{-1/2}),
  refined: e^X {(1/2) erfc(-i w) - i (2 pi M)^{-1/2} e^{w^2} (1/6 - 2 w^2/3)} + O(e^{-x}/x),
  w = (M - beta v)/sqrt(2M), M = 2N - 2;
and the complex form of thm:lt-ray(ii):  E_N = (1/2) log(1+e^X) - (i/2pi) sum_r e_r v^{-r} V_{M-r}(beta v),
V_p(z) = (1/2)(int_{0}^{oo e^{i th}} + int_0^{oo e^{-i th}}) e^{-z t} t^p 2/(1-t^2) dt.
C_+ from the Pade--Borel reference; e^X = e^{-beta v} E(v), E(v) from Pade--Borel of the minor.
Usage: python nearby.py [x]
"""
import sys
import mpmath as mp
from common import load, nstar

beta, c, e, _ = load(dps=60)
mp.mp.dps = 400
a_c = [mp.mpf(c[k+1])/mp.factorial(2*k) for k in range(79)]
pc, qc = mp.pade(a_c, 39, 39)
# minor m(sigma) = sum e_j sigma^{j-1}/(j-1)!, Pade in sigma (singularities at +-i beta)
_, _, e60, _ = (None, None, load(dps=60, J=60)[2], None)
mp.mp.dps = 400
a_m = [mp.mpf(e60[j+1])/mp.factorial(j) for j in range(60)]
pm, qm = mp.pade(a_m, 30, 29)
mp.mp.dps = 30


def rat(p, q, z):
    return mp.polyval(p[::-1], z)/mp.polyval(q[::-1], z)


def lap(fun, v, th, top):
    ee = mp.exp(mp.mpc(0, th))
    return mp.quad(lambda r: mp.exp(-v*r*ee)*fun(r*ee)*ee, mp.linspace(0, top, 41))


def Vc(p, z, th=mp.mpf('0.3')):
    f = lambda t: t**p*2/(1-t**2)
    top = 80/abs(z)
    return (lap(f, z, th, 80) + lap(f, z, -th, 80))/2


x0 = mp.mpf(sys.argv[1]) if len(sys.argv) > 1 else mp.mpf(20)
print("x = %s;  columns: phi*sqrt(x), E_N/e^X, refined/e^X, e^x|E_N - erfc form|, e^x|E_N - refined|, e^x|E_N - (ii)|" % x0)
for j in (-3, -2, -1, -0.5, 0, 0.5, 1, 2, 3):
    phi = mp.mpf(j)/mp.sqrt(x0)
    v = x0/beta*mp.exp(mp.mpc(0, phi))
    N = nstar(c, abs(v))
    M = 2*N - 2
    phiN = sum(c[k]*v**(1-2*k) for k in range(1, N))
    Cp = lap(lambda s: rat(pc, qc, s**2), v, mp.mpf('0.3'), 60/abs(v))
    EN = -1j*(Cp - phiN)
    Ev = 1 + lap(lambda s: rat(pm, qm, s), v, -phi, 60/abs(v))   # E(v) = 1 + Laplace of minor
    eX = mp.exp(-beta*v)*Ev
    erf_form = eX*mp.erfc(-phi*mp.sqrt(x0/2))/2
    w = (M - beta*v)/mp.sqrt(2*M)
    ref_form = eX*(mp.erfc(-1j*w)/2 - 1j*mp.exp(w**2)*(mp.mpf(1)/6 - 2*w**2/3)/mp.sqrt(2*mp.pi*M))
    ii_form = mp.log(1+eX)/2 - (1j/(2*mp.pi))*sum(e[r]*v**(-r)*Vc(M-r, beta*v) for r in range(4))
    print("%5.2f  %s  %s  %.1e  %.1e  %.1e   (|e^X| e^x = %.2f)" % (j, mp.nstr(EN/eX, 8), mp.nstr(ref_form/eX, 8),
          abs(EN-erf_form)*mp.exp(x0), abs(EN-ref_form)*mp.exp(x0), abs(EN-ii_form)*mp.exp(x0), abs(eX)*mp.exp(x0)))
