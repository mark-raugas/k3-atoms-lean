# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
small_s.py -- explicit constants for small varsigma (supplementary to lem:det-disc and
lem:det-R): coefficient majorants of eps1 = -Z_+ Z2_+, g = Z_+ Z2_-, and of
log(Z_+/z_0), with rigorous tails.  Ball arithmetic (python-flint Arb).

For |s| <= r:
  |eps1'(s) - eps1'(0)| <= m_e(r) = sum_{n>=2} n |e_n| r^{n-1},   e_n coefficients of eps1;
  |g'(s) - g'(0)|       <= m_g(r) = sum_{n>=2} n |g_n| r^{n-1};
  |Z_+(s)/z_0 - 1|      <= U(r)   = sum_{n>=1} |z_n/z_0| r^n;
  |A_+(s) - 3pi/4 + k Re s| <= V2(r) + U(r)^2 / (2(1 - U(r))),  k = B(1/4,1/2)/(2 beta),
      V2(r) = sum_{n>=2} |z_n/z_0| r^n   (A_+ - 3pi/4 = Im log(1 + u), u = Z_+/z_0 - 1,
      z_1/z_0 = -i k, and |log(1+u) - u| <= |u|^2/(2(1-|u|)) for |u| < 1).
Tails: |w_n| = |z_n| rc^n is non-increasing in each parity class (recurrence (R) of
series_z.py, q_n < 1), so |z_n| <= A rc^-n with A = max(|w_0|, |w_1|); and
|w_n| <= M_1/n^2 (n >= 1), M_1 = max(|w_1|, 4|w_2|), gives |c_m| <= (3/4)(M_1/rc) rc^-m for
the Z_2 coefficients c_m = (m+1)(6m+1)/8 z_{m+1}.  Hence |e_n|, |g_n| <= (n+1) A B rc^-n,
B = (3/4) M_1/rc, and sum_{n>=N} n(n+1) A B rc^-n r^{n-1} is bounded geometrically.

Usage:  python -I small_s.py [--out small_s.json]
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from flint import acb, arb, acb_poly, ctx  # noqa: E402
import series_z as sz  # noqa: E402

ctx.prec = 256
N = 240


def up(x):
    return float(arb(x).upper().mid()) * (1 + 1e-15) + 1e-300


def main():
    out = sys.argv[sys.argv.index('--out') + 1] if '--out' in sys.argv else 'small_s.json'
    RC = sz.RC
    z = sz.z_coeffs(N + 2)
    w = [z[n] * RC ** n for n in range(N + 2)]
    A = max(abs(w[0]).upper(), abs(w[1]).upper())
    M1 = max(abs(w[1]).upper(), 4 * abs(w[2]).upper())
    B = arb(3) / 4 * M1 / RC
    c2p = [arb((m + 1) * (6 * m + 1)) / 8 * z[m + 1] for m in range(N)]
    c2m = [a.conjugate() for a in c2p]
    Zp = acb_poly(z[:N])
    e = -(Zp * acb_poly(c2p))
    g = Zp * acb_poly(c2m)
    ec = [e[n] for n in range(N)]        # exact coefficients for n < N
    gc = [g[n] for n in range(N)]
    pi = arb.pi()
    beta = abs(z[0])
    k = (arb(1) / 4).gamma() * (arb(1) / 2).gamma() / (arb(3) / 4).gamma() / (2 * beta)
    # checks of the closed forms
    cplus = (arb(1) / 4).gamma() ** 4 / (64 * pi) + 21 * pi ** 3 / (5 * (arb(1) / 4).gamma() ** 4)
    cminus = (arb(1) / 4).gamma() ** 4 / (64 * pi) - 21 * pi ** 3 / (5 * (arb(1) / 4).gamma() ** 4)
    assert abs(ec[0] - pi / 10).upper() < 1e-60
    assert abs(ec[1] - acb(0, -cplus)).upper() < 1e-60
    assert abs(gc[1] - cminus).upper() < 1e-60
    zr = z[1] / z[0]
    assert abs(zr - acb(0, -k)).upper() < 1e-60

    def geo(K, p, t):
        q = t * (1 + arb(1) / K) ** p
        assert q.upper() < 1
        return arb(K) ** p * t ** K / (1 - q)

    res = dict(N=N, A=str(A), M1=str(M1), k=up(k), cplus=str(cplus), cminus=str(cminus),
               rows=[])
    for r0 in ('0.05', '0.1', '0.15', '0.2'):
        r = arb(r0)
        t = r / RC
        # tail n >= N of sum n |e_n| r^{n-1} <= (A B / r) sum (n+1)^2 t^n
        tail2 = A * B / r * geo(N + 1, 2, t) / t   # sum_{n>=N}(n+1)^2 t^n = t^-1 sum_{m>=N+1} m^2 t^m
        me = sum(n * abs(ec[n]) * r ** (n - 1) for n in range(2, N)) + tail2
        mg = sum(n * abs(gc[n]) * r ** (n - 1) for n in range(2, N)) + tail2
        tail0 = A / beta * geo(N, 0, t)
        U = sum(abs(z[n] / z[0]) * r ** n for n in range(1, N)) + tail0
        V2 = sum(abs(z[n] / z[0]) * r ** n for n in range(2, N)) + tail0
        assert U < 1
        RA = V2 + U ** 2 / (2 * (1 - U))
        row = dict(r=r0, m_e=up(me), K_e=up(me / r), m_g=up(mg), K_g=up(mg / r),
                   U=up(U), A_rem=up(RA), K_A=up(RA / r ** 2),
                   eta_lin=up(k * r + RA),
                   cplus_minus_me=float((cplus - me).lower().mid()),
                   cminus_minus_mg=float((cminus - mg).lower().mid()))
        res['rows'].append(row)
    print(json.dumps(res, indent=1))
    with open(os.path.join(HERE, out), 'w') as f:
        json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
