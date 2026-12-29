# SPDX-License-Identifier: BSD-3-Clause
r"""ray_dcore.py -- measured least-term remainder on arg a = pi/5 from the double-precision
evaluator ../v3/dcore.py (about 1e-11), against the leading formula of thm:lt-ray.

Columns: |a|, v, x = beta v, N (paper's rule, Z_0..Z_16, i.e. N <= 9), N* (no cap),
  meas = Im E / e^X with E = log D - kappa_0 - sum_{k<N} Z_{2k}, e^X = d(omega^{-1} a) (real),
  terminant = -(1/2pi) sum_{r<5} e_r v^{-r} V_{M-r}(x) / e^X (thm:lt-ray (i), Boyd form),
  lead = [rho - 1/6 + (P_1(rho) - pi/10)/x]/sqrt(2 pi x)  (thm:lt-ray (ii), relative to e^X);  Re E/e^X - (1/2)log(1+e^X)/e^X  (exact identity, check).
Usage: NUMBA_NUM_THREADS=2 python ray_dcore.py
"""
import os, sys
import numpy as np
import mpmath as mp
from common import load, nstar, V, HERE
from common import DCORE_DIR
sys.path.insert(0, DCORE_DIR)
import dcore  # noqa: E402

beta, c, e, K = load(dps=30)
w5 = np.exp(2j*np.pi/5)
b = float(beta)
print("  |a|     v      x    N  N*   Im E/e^X (meas)   terminant(R=5)  lead(N)      Re-check     e^X")
for A in list(np.arange(3.0, 9.01, 0.5)) + [10, 12, 15, 20]:
    a = A*np.exp(1j*np.pi/5)
    v = A**1.25
    u = v*np.exp(1j*np.pi/4)
    vals, errs, _h, _ok = dcore.logD_batch(np.array([a, a/w5]))
    N = nstar(c, mp.mpf(v), cap=8)
    Ns = nstar(c, mp.mpf(v))
    Zs = sum(complex(K[k])*u**(1-2*k) for k in range(0, N))
    E = vals[0] - dcore.KAPPA0 - Zs
    E = complex(E.real, (E.imag + np.pi) % (2*np.pi) - np.pi)
    eX = np.exp(vals[1] - dcore.KAPPA0).real
    x = b*v
    rho = 2*N - 2 - x
    Ev = eX*np.exp(x)
    P1 = rho**3/6 - rho**2/4 - rho/12 + 11/135
    lead = (rho - 1/6 + (P1 - np.pi/10)/x)/np.sqrt(2*np.pi*x)
    vm, xm = mp.mpf(v), beta*mp.mpf(v)
    term = float(-(1/(2*mp.pi))*sum(e[r]*vm**(-r)*V(2*N-2-r, xm) for r in range(5)))/eX
    rc = E.real/eX - 0.5*np.log1p(eX)/eX
    print("%5.2f %6.2f %6.2f  %2d  %2d   %14.6e   %14.6e   %11.5e   %9.1e   %9.2e  (err %.0e)" % (
        A, v, x, N, Ns, E.imag/eX, term, lead, rc, eX, max(errs)))
