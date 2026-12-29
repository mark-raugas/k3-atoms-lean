# SPDX-License-Identifier: BSD-3-Clause
r"""lateral_check.py -- numerical check of the lateral Borel sums on the Stokes ray.

On arg a = pi/5 (u = e^{i pi/4} v, v > 0), with G = log D - Z_0(gamma_-) - kappa_0:
  (A) exact identity (reflection + T-system):  Re G = (1/2) log(1 + d(omega^{-1} a));
  (B) G        = S_{+}  (Pade--Borel, Laplace along arg s = +phi),
      G - log(1 + d(omega^{-1}a)) = S_{-}  (Laplace along arg s = -phi);
  (C) log d(omega^{-1}a) = -beta v + Borel sum of sum (-1)^{k+1} c_k v^{1-2k}.
log D from the double-precision evaluator dcore.py of the v3 numerics (about 1e-11).
Usage: NUMBA_NUM_THREADS=2 python lateral_check.py
"""
import os, sys
import numpy as np
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
# dcore.py: ../v3 (numerics/v3), else a fallback path
for _d in (os.path.join(HERE, '..', 'v3'), os.path.join(HERE, '..', '..', '..', '202607', 'src', 'v3')):
    if os.path.exists(os.path.join(_d, 'dcore.py')):
        sys.path.insert(0, _d); break
import dcore

mp.mp.dps = 60
rows = [l.split() for l in open(os.path.join(HERE, 'k2k.txt'))]
K = {int(r[0]): mp.mpc(mp.mpf(r[1]), mp.mpf(r[2])) for r in rows}
KMAX = max(K)
beta = mp.beta(mp.mpf(3)/4, mp.mpf(3)/2)
c = {k: (K[k]*mp.exp(mp.mpc(0, mp.pi*(1-2*k)/4))*mp.mpc(0, 1)).real for k in range(1, KMAX+1)}
N = 61
mp.mp.dps = 300
a_c = [c[k+1]/mp.factorial(2*k) for k in range(N)]            # c(s) = sum a_k s^{2k}
a_p = [(-1)**k*c[k+1]/mp.factorial(2*k) for k in range(N)]    # b_perp(sigma), alternating
L = (N-1)//2
pc, qc = mp.pade(a_c, L, L)
pp, qp = mp.pade(a_p, L, L)
mp.mp.dps = 30
def rat(p, q, z): return mp.polyval(p[::-1], z)/mp.polyval(q[::-1], z)
def lap(p, q, v, phi):
    e = mp.exp(mp.mpc(0, phi))
    f = lambda r: mp.exp(-v*r*e)*rat(p, q, (r*e)**2)*e
    return mp.quad(f, mp.linspace(0, 40/v, 41))
w = np.exp(2j*np.pi/5)
print("  v     Re G - (1/2)log(1+d1)   |G - S_+|     |G - log(1+d1) - S_-|   |log d1 - X_Borel|   e^{-beta v}")
for v in (3.0, 4.0, 6.0, 8.0, 10.0):
    u = v*np.exp(1j*np.pi/4)
    a = u**0.8
    vals, errs, _h, _ok = dcore.logD_batch(np.array([a, a/w]))
    lam = np.exp(-0.75j*np.pi)*float(beta)
    G = vals[0] - dcore.KAPPA0 - lam*u
    G = complex(G.real, (G.imag + np.pi) % (2*np.pi) - np.pi)
    d1 = np.exp(vals[1] - dcore.KAPPA0)
    A = G.real - 0.5*np.log(1 + d1.real)
    Sp = -1j*complex(lap(pc, qc, mp.mpf(v), 0.35))
    Sm = -1j*complex(lap(pc, qc, mp.mpf(v), -0.35))
    XB = -float(beta)*v + float(lap(pp, qp, mp.mpf(v), 0.0).real)
    print("%5.1f   %10.2e   %18.2e   %18.2e   %18.2e   %12.2e   (im d1 %.1e, err %.1e)" %
          (v, A, abs(G - Sp), abs(G - np.log(1 + d1.real) - Sm), abs(np.log(d1.real) - XB),
           np.exp(-float(beta)*v), d1.imag, max(errs)))
