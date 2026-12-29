# SPDX-License-Identifier: BSD-3-Clause
r"""common.py -- shared data for the least-term analysis on the Stokes ray arg a = pi/5.

Conventions (DRAFT.tex of ../stokes-ray, Theorem thm:det-stokes):
  on arg a = pi/5, u = e^{i pi/4} v, v = |a|^{5/4} > 0, x = beta v;
  Z_{2k}(gamma_-)(a) = -i c_k v^{1-2k}  (c_k > 0, k >= 1; c_0 = beta);
  c(s) = sum_{k>=1} c_k s^{2k-2}/(2k-2)!  (Borel transform, real, even);
  C_med(v) = PV-Laplace of c = Re C_+(v);
  R_N(v) := Im[log D - kappa_0 - sum_{k<N} Z_{2k}(gamma_-)] = -(C_med - sum_{k=1}^{N-1} c_k v^{1-2k}).
  e_j: 1 + sum_j e_j w^{-j} = exp(sum_k (-1)^{k+1} c_k w^{1-2k}).
"""
import os
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
# k2k.txt: ../stokes-ray (numerics/stokes-ray), else a fallback path
K2K = next(p for p in (os.path.join(HERE, '..', 'stokes-ray', 'k2k.txt'),
                       os.path.join(HERE, '..', '..', 'stokes-ray', 'scripts', 'k2k.txt'))
           if os.path.exists(p))
# dcore.py: ../v3 (numerics/v3), else a fallback path
DCORE_DIR = next((d for d in (os.path.join(HERE, '..', 'v3'),
                              os.path.join(HERE, '..', '..', '..', '202607', 'src', 'v3'))
                  if os.path.exists(os.path.join(d, 'dcore.py'))), None)


def load(dps=60, J=40):
    mp.mp.dps = dps
    rows = [l.split() for l in open(K2K)]
    K = {int(r[0]): mp.mpc(mp.mpf(r[1]), mp.mpf(r[2])) for r in rows}
    kmax = max(K)
    beta = mp.beta(mp.mpf(3)/4, mp.mpf(3)/2)
    c = {k: (K[k]*mp.exp(mp.mpc(0, mp.pi*(1-2*k)/4))*mp.mpc(0, 1)).real
         for k in range(1, kmax+1)}
    ser = [mp.mpf(0)]*(J+1)
    for k in range(1, kmax+1):
        if 2*k-1 <= J:
            ser[2*k-1] = (-1)**(k+1)*c[k]
    e = [mp.mpf(1)] + [mp.mpf(0)]*J
    for n in range(1, J+1):
        e[n] = sum(m*ser[m]*e[n-m] for m in range(1, n+1))/n
    return beta, c, e, K


def V(p, x):
    r"""V_p(x) = PV int_0^oo e^{-x t} t^p 2/(1-t^2) dt  (p >= 0 integer, x > 0)."""
    s1 = mp.exp(-x)*mp.ei(x) - sum(mp.factorial(n)/x**(n+1) for n in range(p))
    s2 = (-1)**p*(mp.exp(x)*mp.e1(x) - sum((-1)**n*mp.factorial(n)/x**(n+1) for n in range(p)))
    return s1 + s2


def nstar(c, v, cap=None):
    """Least-term rule: k* = first k >= 1 with c_k v^{1-2k} < c_{k+1} v^{-1-2k}; N = k*+1."""
    k = 1
    kmax = max(c) - 1
    while k < kmax and c[k]*v**(1-2*k) >= c[k+1]*v**(-1-2*k):
        if cap is not None and k >= cap:
            break
        k += 1
    return k + 1
