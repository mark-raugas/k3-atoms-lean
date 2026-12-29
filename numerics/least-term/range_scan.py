# SPDX-License-Identifier: BSD-3-Clause
r"""range_scan.py -- range of Im E/e^X on arg a = pi/5, 3 <= |a| <= 9 (step 0.025), with the
paper's least-term rule (cap Z_16), from the evaluator dcore.py, against eq:lt-relative.
Usage: NUMBA_NUM_THREADS=2 python range_scan.py > range_scan.out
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
As = np.arange(3.0, 9.0001, 0.025)
a = As*np.exp(1j*np.pi/5)
vals, errs, _h, _ok = dcore.logD_batch(np.concatenate([a, a/w5]))
n = len(As)
meas, lead = [], []
for i, A in enumerate(As):
    v = A**1.25
    u = v*np.exp(1j*np.pi/4)
    N = nstar(c, mp.mpf(v), cap=8)
    Zs = sum(complex(K[k])*u**(1-2*k) for k in range(0, N))
    E = vals[i] - dcore.KAPPA0 - Zs
    E = complex(E.real, (E.imag + np.pi) % (2*np.pi) - np.pi)
    eX = np.exp(vals[n+i] - dcore.KAPPA0).real
    x = b*v
    rho = 2*N - 2 - x
    P1 = rho**3/6 - rho**2/4 - rho/12 + 11/135
    meas.append(E.imag/eX)
    lead.append((rho - 1/6 + (P1 - np.pi/10)/x)/np.sqrt(2*np.pi*x))
    print("%6.3f  %2d  %6.3f  %.6f  %.6f" % (A, N, rho, meas[-1], lead[-1]))
meas, lead = np.array(meas), np.array(lead)
print("# measured: min %.4f at |a|=%.3f, max %.4f at |a|=%.3f" % (meas.min(), As[meas.argmin()], meas.max(), As[meas.argmax()]))
print("# formula : min %.4f, max %.4f;  max |meas-formula| = %.2e;  max err/e^X = %.1e" % (
    lead.min(), lead.max(), abs(meas-lead).max(), (errs[:n]/np.exp(-b*As**1.25)).max()))
