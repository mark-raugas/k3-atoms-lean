# SPDX-License-Identifier: BSD-3-Clause
r"""infimum_scan.py -- local refinement of the minimum of Im E/e^X on arg a = pi/5 just below
the switch Z_14 -> Z_16 of the least-term rule (|a| = 8.2820), evaluator dcore.py vs eq:lt-relative.
Usage: NUMBA_NUM_THREADS=2 python infimum_scan.py
"""
import os, sys
import numpy as np
import mpmath as mp
from common import load, nstar, HERE
from common import DCORE_DIR
sys.path.insert(0, DCORE_DIR)
import dcore  # noqa: E402

beta, c, e, K = load(dps=30)
b = float(beta)
w5 = np.exp(2j*np.pi/5)
# switch point: |Z_14| = |Z_16|, i.e. c_7 v^{-13} = c_8 v^{-15}
vs = mp.sqrt(c[8]/c[7]); As_sw = float(vs**mp.mpf(0.8))
print("switch N=8 -> 9 at |a| = %.6f" % As_sw)
As = As_sw - np.array([0.02, 0.01, 0.005, 0.002, 0.001, 0.0005, 0.0001, 1e-5])
a = As*np.exp(1j*np.pi/5)
vals, errs, _h, _ok = dcore.logD_batch(np.concatenate([a, a/w5]))
n = len(As)
for i, A in enumerate(As):
    v = A**1.25; u = v*np.exp(1j*np.pi/4)
    N = nstar(c, mp.mpf(v), cap=8)
    Zs = sum(complex(K[k])*u**(1-2*k) for k in range(0, N))
    E = vals[i] - dcore.KAPPA0 - Zs
    E = complex(E.real, (E.imag + np.pi) % (2*np.pi) - np.pi)
    eX = np.exp(vals[n+i] - dcore.KAPPA0).real
    x = b*v; rho = 2*N - 2 - x
    P1 = rho**3/6 - rho**2/4 - rho/12 + 11/135
    lead = (rho - 1/6 + (P1 - np.pi/10)/x)/np.sqrt(2*np.pi*x)
    print("%.6f  N=%d  rho=%.4f  meas %.5f  formula %.5f  (err/e^X %.0e)" % (A, N, rho, E.imag/eX, lead, errs[i]/eX))
