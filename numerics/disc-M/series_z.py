# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
series_z.py -- the Taylor coefficients z_n of Z_0(gamma_+)(1, s) = sum_n z_n s^n and the
first quantum periods, with rigorous tail bounds and ball enclosures (python-flint Arb).

Closed form (proof of lem:det-disc):
    z_n = binom(1/2, n) e^{i pi (3/2 - n)/2} B(3/4 - n/2, 3/2 - n).
Shifting n by 2 changes each Gamma factor by a rational function, which gives the exact
two-step recurrence
    z_{n+2} = -(27/4) (n - 5/6)(n - 1/6) / ((n + 1)(n + 2)) * z_n .          (R)
With rc = 2/sqrt(27) and w_n = z_n rc^n this is |w_{n+2}| = q_n |w_n|,
q_n = (n - 5/6)(n - 1/6)/((n + 1)(n + 2)) <= (n/(n + 2))^2 for n >= 1, so
    |w_n| <= M_N / n^2   for n >= N,  M_N = max(N^2 |w_N|, (N+1)^2 |w_{N+1}|).      (T)

Series used (all at a = 1, in the variable s = varsigma):
    Zp  = Z_0(gamma_+)  = sum z_n s^n
    Zm  = Z_0(gamma_-)  = sum conj(z_n) s^n           (Z_-(s) = conj Z_+(conj s))
    Z2p = Z_2(gamma_+)  = sum_m (m+1)(6m+1)/8 z_{m+1} s^m
    Z2m = Z_2(gamma_-)  = sum_m (m+1)(6m+1)/8 conj(z_{m+1}) s^m
and their derivatives.  eps1 = -Zp Z2p and g = Zp Z2m are formed by ball products.

A Series object holds the first N coefficients (acb) and a function tail(s) bounding
sum_{n >= N} |f_n| s^n for 0 <= s < rc.  enclose(c, r) returns an acb ball containing
F(w) for every |w - c| <= r, from
    F(w) = F_N(c) + F_N'(c)(w - c) + R,  |R| <= r^2/2 * sum_{n<N} n(n-1)|f_n| (|c|+r)^{n-2},
plus the tail at |c| + r.
"""
from flint import acb, arb, acb_poly, arb_poly, ctx

ctx.prec = 448   # rectangular-ball wrapping in Horner grows radii by up to 1e43 at N = 700

RC = 2 / arb(27).sqrt()   # radius of convergence 2/sqrt(27)


def binom_half(n):
    r = arb(1)
    for k in range(n):
        r *= (arb(1) / 2 - k) / (k + 1)
    return r


def z_closed(n):
    """z_n from the closed form (Beta continued in its arguments)."""
    p = arb(3) / 4 - arb(n) / 2
    q = arb(3) / 2 - n
    B = p.gamma() * q.gamma() / (p + q).gamma()
    return binom_half(n) * acb(arb(3 - 2 * n) / 4).exp_pi_i() * B


def z_coeffs(N):
    """z_0..z_{N+1} by the recurrence (R) from z_0, z_1; checked against the closed form."""
    z = [z_closed(0), z_closed(1)]
    for n in range(0, N):
        fac = -(arb(27) / 4) * (n - arb(5) / 6) * (n - arb(1) / 6) / ((n + 1) * (n + 2))
        z.append(z[n] * fac)
    for n in (2, 3, 7, 40, 101):
        d = z[n] - z_closed(n)
        assert abs(d).upper() < 1e-25 * abs(z[n]).upper(), ("recurrence check", n)
    return z


def acb_ball(r):
    r = arb(r)
    return acb(arb(0, r.upper()), arb(0, r.upper()))


class Series:
    def __init__(self, coeffs, tail):
        self.c = coeffs
        self.N = len(coeffs)
        self.tail = tail
        self.p = acb_poly(coeffs)
        self.dp = self.p.derivative()
        absc = [abs(a).upper() for a in coeffs]
        self.d2abs = arb_poly(absc).derivative().derivative()

    def enclose(self, c, r):
        c = acb(c)
        r = arb(r)
        s = abs(c).upper() + r.upper()
        assert s < RC.lower(), "outside the disc of convergence"
        val = self.p(c)
        lin = abs(self.dp(c)).upper() * r.upper()
        quad = r.upper() ** 2 / 2 * self.d2abs(arb(s)).upper()
        rad = lin + quad + self.tail(arb(s))
        return val + acb_ball(rad)


def build(N=700):
    z = z_coeffs(N + 2)
    w = [z[n] * RC ** n for n in range(N + 2)]
    M = max(abs(w[N]).upper() * N ** 2, abs(w[N + 1]).upper() * (N + 1) ** 2)
    M = arb(M).upper()

    def t_of(s):
        t = arb(s) / RC
        assert t.upper() < 1
        return t.upper()

    # tails, from |w_n| <= M/n^2 (n >= N) and sum_{n>=K} n^p t^n <= K^p t^K/(1 - t(1+1/K)^p)
    def geo(K, p, t):
        # ratio of consecutive terms ((n+1)/n)^p t: at most t for p <= 0, and at most
        # its value at n = K for p > 0
        q = t if p <= 0 else t * (1 + arb(1) / K) ** p
        assert q.upper() < 1
        return (arb(K) ** p * t ** K / (1 - q)).upper()

    def tail_Z(s):          # sum_{n>=N} |w_n| t^n <= M sum n^-2 t^n <= M N^-2 t^N/(1-t)
        t = t_of(s)
        return (M * geo(N, -2, t))

    def tail_dZ(s):         # sum_{n>=N} n |z_n| s^{n-1} = (1/s) sum n |w_n| t^n <= (M/s) sum n^-1 t^n
        t = t_of(s)
        return (M * geo(N, -1, t) / arb(s)).upper()

    # Z2 coefficients c_m = (m+1)(6m+1)/8 z_{m+1}, m = 0..N-1; tail m >= N:
    # |c_m| s^m = (m+1)(6m+1)/8 |w_{m+1}| t^{m+1}/s <= (3/4)(M/s) t^{m+1}
    def tail_Z2(s):
        t = t_of(s)
        return (arb(3) / 4 * M * geo(N + 1, 0, t) / arb(s)).upper()

    # derivative: m |c_m| s^{m-1} <= (3/4)(M/s^2) m t^{m+1} <= (3/4)(M/s^2) (m+1) t^{m+1}
    def tail_dZ2(s):
        t = t_of(s)
        return (arb(3) / 4 * M * geo(N + 1, 1, t) / arb(s) ** 2).upper()

    zN = z[:N]
    zbar = [a.conjugate() for a in zN]
    c2p = [arb((m + 1) * (6 * m + 1)) / 8 * z[m + 1] for m in range(N)]
    c2m = [a.conjugate() for a in c2p]
    d = lambda cs: [n * cs[n] for n in range(1, len(cs))]
    S = {
        'Zp': Series(zN, tail_Z), 'Zm': Series(zbar, tail_Z),
        'dZp': Series(d(zN), tail_dZ), 'dZm': Series(d(zbar), tail_dZ),
        'Z2p': Series(c2p, tail_Z2), 'Z2m': Series(c2m, tail_Z2),
        'dZ2p': Series(d(c2p), tail_dZ2), 'dZ2m': Series(d(c2m), tail_dZ2),
    }
    return z, M, S


def quantities(S, c, r):
    """Ball enclosures over the disc |w - c| <= r of the quantities of the checks."""
    Zp = S['Zp'].enclose(c, r); Zm = S['Zm'].enclose(c, r)
    dZp = S['dZp'].enclose(c, r); dZm = S['dZm'].enclose(c, r)
    Z2p = S['Z2p'].enclose(c, r); Z2m = S['Z2m'].enclose(c, r)
    dZ2p = S['dZ2p'].enclose(c, r); dZ2m = S['dZ2m'].enclose(c, r)
    return dict(
        Zp=Zp, Zm=Zm,
        P=Zp * Zm.conjugate(),                 # Z_+ conj(Z_-): arg = A_+ - A_-
        Lam=dZp / Zp - dZm / Zm,               # d/ds log(Z_+/Z_-): Im = d_x (A_+ - A_-)
        eps=-(Zp * Z2p), deps=-(dZp * Z2p + Zp * dZ2p),
        g=Zp * Z2m, dg=dZp * Z2m + Zp * dZ2m,
    )
