# SPDX-License-Identifier: BSD-3-Clause
r"""exact_positivity.py -- exact sign of a_k = (-1)^k 2 Re S_k, k <= KMAX (Fractions only).

Same closed formula as ../../stokes-ray/scripts/k2k_series.py (Riccati recursion, exact
p_k in Q[xi]; period over gamma_- by continued Beta functions):
  K_{2k} = 2(-i) e^{i pi(6k-1)/4} S_k,  S_k = sum_n p_{2k,n} (-i)^n (1/2) B(alpha_n, beta_k),
  alpha_n = (2n-6k+3)/4,  beta_k = (3-6k)/2,
and, with K_{2k} = -i a_k e^{-i pi(1-2k)/4} (lem:sr-input(c)),  a_k = 2(-1)^k Re S_k.
alpha_n, alpha_n + beta_k are odd multiples of 1/4 and beta_k is a half-integer, so no Gamma
pole occurs, and Gamma(x0 + m) = Gamma(x0) * (rational) reduces every B(alpha_n, beta_k) to
a rational multiple of
  G1 = Gamma(1/4) Gamma(1/2)/Gamma(3/4) = B(1/4,1/2)   (alpha_n = 1/4 mod 1),
  G3 = Gamma(3/4) Gamma(1/2)/Gamma(1/4) = B(3/4,1/2)/4 (alpha_n = 3/4 mod 1), both > 0.
Checks, exactly: Im S_k = 0 (the odd-n part cancels); a single base per k (G1 for k odd,
G3 for k even); the rational coefficient q_k of a_k = q_k G is > 0.  Also compares q_k G with
k2k.txt.  Usage: python exact_positivity.py KMAX
"""
import sys, time, os
from fractions import Fraction as Fr

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 80
t0 = time.time()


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
                if y:
                    r[i+j] += x*y
    return r


def pder(a):
    return [i*a[i] for i in range(1, len(a))] or [Fr(0)]


f = [Fr(0), Fr(1), Fr(0), Fr(1)]
fp = [Fr(1), Fr(0), Fr(3)]
p = {1: [Fr(-1, 4)*x for x in fp]}
for k in range(2, 2*KMAX+1):
    acc = padd(pmul(pder(p[k-1]), f), [-Fr(3*k-4, 2)*x for x in pmul(p[k-1], fp)])
    for j in range(1, k//2 + 1):
        acc = padd(acc, pmul(p[j], p[k-j]) if 2*j == k else [2*x for x in pmul(p[j], p[k-j])])
    p[k] = [Fr(-1, 2)*x for x in acc]


def gamma_red(x):
    """x = odd/4 or half-integer: return (x0, q) with Gamma(x) = q Gamma(x0), x0 in (0,1]."""
    x0 = x - (x.numerator // x.denominator)
    if x0 == 0:
        x0 = Fr(1)
    m = x - x0
    q = Fr(1)
    if m >= 0:
        for j in range(int(m)):
            q *= x0 + j
    else:
        for j in range(int(m), 0):
            q /= x0 + j
    return x0, q


rows = []
for k in range(1, KMAX+1):
    re = {}; im = {}
    bk = Fr(3-6*k, 2)
    for n, c in enumerate(p[2*k]):
        if not c:
            continue
        an = Fr(2*n-6*k+3, 4)
        a0, qa = gamma_red(an)
        b0, qb = gamma_red(bk)
        g0, qg = gamma_red(an+bk)
        assert b0 == Fr(1, 2)
        base = {(Fr(1, 4), Fr(3, 4)): 'G1', (Fr(3, 4), Fr(1, 4)): 'G3'}[(a0, g0)]
        val = c*qa*qb/qg/2            # times base
        ph = n % 4                    # (-i)^n: 1, -i, -1, i
        if ph == 0: re[base] = re.get(base, 0) + val
        elif ph == 2: re[base] = re.get(base, 0) - val
        elif ph == 1: im[base] = im.get(base, 0) - val
        else: im[base] = im.get(base, 0) + val
    assert all(v == 0 for v in im.values()), ("Im S != 0", k)
    nz = {b: v for b, v in re.items() if v != 0}
    assert len(nz) == 1, ("two bases", k, nz)
    (b, v), = nz.items()
    q = 2*(-1)**k*v
    rows.append((k, b, q))
    assert b == ('G1' if k % 2 else 'G3')
    assert q > 0, ("a_k not positive", k, q)
print("k <= %d: Im S_k = 0, one base per k, q_k > 0 for all k (exact).  %.0f s" % (KMAX, time.time()-t0))
try:
    import mpmath as mp
    mp.mp.dps = 50
    G1 = mp.beta(mp.mpf(1)/4, mp.mpf(1)/2); G3 = mp.beta(mp.mpf(3)/4, mp.mpf(1)/2)/4
    here = os.path.dirname(os.path.abspath(__file__))
    K = {int(l.split()[0]): mp.mpc(mp.mpf(l.split()[1]), mp.mpf(l.split()[2]))
         for l in open(os.path.join(here, '..', '..', 'stokes-ray', 'scripts', 'k2k.txt'))}
    worst = 0
    for k, b, q in rows:
        if k in K:
            ak = (K[k]*mp.exp(mp.mpc(0, mp.pi*(1-2*k)/4))*1j).real
            val = mp.mpf(q.numerator)/q.denominator*(G1 if b == 'G1' else G3)
            worst = max(worst, abs(val/ak - 1))
    print("max relative difference from k2k.txt: %s" % mp.nstr(worst, 3))
except ImportError:
    pass
for k, b, q in rows[:4]:
    print(k, b, q)
