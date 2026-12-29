# SPDX-License-Identifier: BSD-3-Clause
r"""k2k_series.py -- K_{2k}(gamma_-) for y'' = u^2 (xi^3+xi) y, k <= KMAX.

Riccati recursion s_k = p_k / f^{(3k-1)/2}, f = xi^3 + xi, p_k in Q[xi] (exact),
  p_1 = -f'/4,  p_k = -1/2 [ p_{k-1}' f - (3k-4)/2 p_{k-1} f' + sum_{j=1}^{k-1} p_j p_{k-j} ].
Period over gamma_- (cycle around {0,-i}; xi = -i t, sqrt f = e^{-i pi/4} sqrt(t(1-t^2)),
factor 2 for the two sides; Step 5 of thm:det-lg), divergent endpoint integrals by
analytic continuation of the Beta function (justified for closed cycles; checked
against the exact Griffiths--Dwork values of cap-maslov for k <= 8):
  K_{2k} = 2 (-i) e^{i pi (6k-1)/4} sum_n p_{2k,n} (-i)^n (1/2) B((2n-6k+3)/4, (3-6k)/2).
Writes K_{2k} (re, im) to k2k.txt at 60 digits.  Single process.
"""
import sys
from fractions import Fraction as Fr
import mpmath as mp

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
mp.mp.dps = int(sys.argv[2]) if len(sys.argv) > 2 else 600

def padd(a, b):
    n = max(len(a), len(b)); r = [Fr(0)]*n
    for i, x in enumerate(a): r[i] += x
    for i, x in enumerate(b): r[i] += x
    return r
def pmul(a, b):
    r = [Fr(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i+j] += x*y
    return r
def pder(a):
    return [i*a[i] for i in range(1, len(a))] or [Fr(0)]
def pscale(a, c): return [c*x for x in a]

f = [Fr(0), Fr(1), Fr(0), Fr(1)]
fp = [Fr(1), Fr(0), Fr(3)]
p = {1: pscale(fp, Fr(-1, 4))}
for k in range(2, 2*KMAX+1):
    acc = padd(pmul(pder(p[k-1]), f), pscale(pmul(p[k-1], fp), -Fr(3*k-4, 2)))
    for j in range(1, k):
        if j < k-j:
            acc = padd(acc, pscale(pmul(p[j], p[k-j]), 2))
        elif j == k-j:
            acc = padd(acc, pmul(p[j], p[j]))
    p[k] = pscale(acc, Fr(-1, 2))

def beta_c(a, b):
    return mp.gamma(a)*mp.gamma(b)/mp.gamma(a+b)

out = []
beta = beta_c(mp.mpf(3)/4, mp.mpf(3)/2)
out.append((0, beta*mp.exp(mp.mpc(0, 5*mp.pi/4))))
for k in range(1, KMAX+1):
    pk = p[2*k]
    S = mp.mpc(0)
    for n, c in enumerate(pk):
        if c:
            S += mp.mpf(c.numerator)/c.denominator*(mp.mpc(0, -1)**n) * \
                 beta_c(mp.mpf(2*n-6*k+3)/4, mp.mpf(3-6*k)/2)/2
    K = 2*mp.mpc(0, -1)*mp.exp(mp.mpc(0, mp.pi*(6*k-1)/4))*S
    out.append((k, K))
with open('k2k.txt', 'w') as fh:
    for k, K in out:
        fh.write(f"{k} {mp.nstr(K.real, 60)} {mp.nstr(K.imag, 60)}\n")
for k, K in out[:10]:
    print(k, mp.nstr(K, 25))
