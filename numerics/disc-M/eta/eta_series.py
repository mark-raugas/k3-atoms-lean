# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
eta_series.py -- independent re-implementation (for lem:det-disc) of the series
Z_0(gamma_+-)(1, s), Z_2(gamma_+-)(1, s) and their enclosures over discs.

Written without reusing ../series_z.py.  Differences from ../series_z.py:
  * z_n are taken from the closed form for EVERY n (acb Gamma), not from the recurrence;
    the recurrence is only used for the tail bound (it is proved in Lean, zn_add_two,
    ratio_le, tail_decay) and is cross-checked numerically here;
  * disc enclosures use the mean-value form with a ball-evaluated derivative,
        F(D) in F_N(c) + B(0, r) * F_N'(Dbox) + tail,
        F'(D) in F_N'(c) + B(0, r) * F_N''(Dbox) + tail',
    where Dbox is the rectangular acb ball containing D and F_N', F_N'' are evaluated on it
    by acb_poly (interval arithmetic), instead of the majorant of |F''|.

Tails: with rc = 2/sqrt(27), w_n = z_n rc^n, |w_n| <= M/n^2 for n >= N (M = M_N); t = s/rc:
  Z0 : sum_{n>=N} |z_n| s^n          <= M t^N / (N^2 (1 - t))
  Z0': sum_{n>=N} n |z_n| s^(n-1)    <= M t^N / (N s (1 - t))
  Z0'': sum n(n-1)|z_n| s^(n-2)      <= M t^N / (s^2 (1 - t))
  Z2 coefficients c_m = (m+1)(6m+1)/8 z_{m+1}, |c_m| s^m <= (3/4) M t^(m+1) / s  (m+1 >= N)
  Z2': sum_{m>=N} m |c_m| s^(m-1)    <= (3/4) M t N t^N / (s^2 (1 - t(1+1/N)))
  Z2'': sum m(m-1)|c_m| s^(m-2)      <= (3/4) M t N^2 t^N / (s^3 (1 - t(1+1/N)^2))
"""
from flint import acb, arb, acb_poly, ctx

ctx.prec = 448
RC = 2 / arb(27).sqrt()


def binom_half(n):
    r = arb(1)
    for k in range(n):
        r *= (arb(1) / 2 - k) / (k + 1)
    return r


def z_closed(n):
    p = arb(3) / 4 - arb(n) / 2
    q = arb(3) / 2 - n
    B = p.gamma() * q.gamma() / (p + q).gamma()
    return binom_half(n) * acb(arb(3 - 2 * n) / 4).exp_pi_i() * B


def ball0(r):
    r = arb(r).upper()
    return acb(arb(0, r), arb(0, r))


def box(c, r):
    c = acb(c)
    r = arb(r).upper()
    return acb(arb(c.real.mid(), r + c.real.rad()), arb(c.imag.mid(), r + c.imag.rad()))


class S:
    """A truncated series F_N = sum_{n<N} a_n w^n with tail bounds for F, F'.

    Enclosure over D = {|w - c| <= r} by a truncated Taylor shift at the point c:
        F_N(c + u) = sum_k b_k u^k,  b_k = F_N^{(k)}(c)/k!,  k <= K computed exactly in balls,
        sum_{k>K} |b_k| r^k <= (r/(R' - |c|))^(K+1) * sum_n |a_n| R'^n,   R' = (|c| + rc)/2,
    using binom(n,k)|c|^(n-k) r^k <= binom(n,k)|c|^(n-k)(R'-|c|)^k (r/(R'-|c|))^(K+1) for k > K
    (r < R' - |c| is asserted).  No Horner on wide balls, so no wrapping.
    """

    K = 48

    def __init__(self, coeffs, tails):
        from flint import arb_poly
        self.p = acb_poly(coeffs)
        self.tails = tails
        n = len(coeffs)
        # b_k-polynomials: d_k(w) = sum_n binom(n,k) a_n w^(n-k)
        self.dk = []
        for k in range(self.K + 2):
            cs = [arb(binom_int(m, k)) * coeffs[m] for m in range(k, n)]
            self.dk.append(acb_poly(cs) if cs else acb_poly([0]))
        self.absp = arb_poly([abs(a).upper() for a in coeffs])
        self.absdp = arb_poly([(m * abs(coeffs[m])).upper() for m in range(1, n)])

    def enc(self, c, r):
        """(F(D), F'(D)) for D = {|w - c| <= r}."""
        c = acb(c)
        r = arb(arb(r).upper())
        ac = abs(c).upper()
        s = ac + r.upper()
        assert s < RC.lower()
        Rp = (ac + RC.lower()) / 2
        q = r / (Rp - ac)
        assert q.upper() < 1
        b = [self.dk[k](c) for k in range(self.K + 2)]
        # F
        F = b[0] + b[1] * ball0(r)
        rad = arb(0)
        for k in range(2, self.K + 1):
            rad += abs(b[k]) * r ** k
        rad += q ** (self.K + 1) * self.absp(Rp)
        F += ball0(rad.upper()) + ball0(self.tails[0](arb(s)))
        # F' = sum_k k b_k u^(k-1).  F_N' has Taylor coefficients b'_j = (j+1) b_{j+1} at c, so
        # by the same lemma applied to F_N', sum_{k>K} k|b_k| r^(k-1) <= q^K sum_m (m+1)|a_{m+1}| R'^m
        dF = b[1]
        rad = arb(0)
        for k in range(2, self.K + 1):
            rad += k * abs(b[k]) * r ** (k - 1)
        rad += q ** self.K * self.absdp(Rp)
        dF += ball0(rad.upper()) + ball0(self.tails[1](arb(s)))
        return F, dF


def binom_int(m, k):
    from math import comb
    return comb(m, k)


def build(N=700):
    z = [z_closed(n) for n in range(N + 2)]
    # recurrence cross-check (R)
    for n in (0, 1, 5, 50, 300, N - 1):
        fac = -(arb(27) / 4) * (n - arb(5) / 6) * (n - arb(1) / 6) / ((n + 1) * (n + 2))
        assert abs(z[n + 2] - fac * z[n]).upper() < 1e-60 * abs(z[n + 2]).upper()
    # symmetry z_n in e^{3 pi i/4} i^{-n} R
    for n in range(0, 40):
        u = z[n] * acb(arb(-3) / 4 + arb(n) / 2).exp_pi_i()
        assert abs(u.imag).upper() < 1e-80 * abs(u).upper() + 1e-300
    w = [z[n] * RC ** n for n in range(N + 2)]
    M = arb(max((abs(w[N]) * N ** 2).upper(), (abs(w[N + 1]) * (N + 1) ** 2).upper())).upper()
    M = arb(M)

    def T(s):
        t = arb(s) / RC
        assert t.upper() < 1
        return arb(t.upper())

    def tz0(s):
        t = T(s); return (M * t ** N / (N ** 2 * (1 - t))).upper()

    def tz1(s):
        t = T(s); return (M * t ** N / (N * arb(s) * (1 - t))).upper()

    def tz2(s):
        t = T(s); return (M * t ** N / (arb(s) ** 2 * (1 - t))).upper()

    def tq0(s):
        t = T(s); return (arb(3) / 4 * M * t ** (N + 1) / (arb(s) * (1 - t))).upper()

    def tq1(s):
        t = T(s); q = t * (1 + arb(1) / N); assert q.upper() < 1
        return (arb(3) / 4 * M * t * N * t ** N / (arb(s) ** 2 * (1 - q))).upper()

    def tq2(s):
        t = T(s); q = t * (1 + arb(1) / N) ** 2; assert q.upper() < 1
        return (arb(3) / 4 * M * t * N ** 2 * t ** N / (arb(s) ** 3 * (1 - q))).upper()

    zN = z[:N]
    zb = [a.conjugate() for a in zN]
    c2 = [arb((m + 1) * (6 * m + 1)) / 8 * z[m + 1] for m in range(N)]
    c2b = [a.conjugate() for a in c2]
    ser = dict(Zp=S(zN, (tz0, tz1, tz2)), Zm=S(zb, (tz0, tz1, tz2)),
               Qp=S(c2, (tq0, tq1, tq2)), Qm=S(c2b, (tq0, tq1, tq2)))
    return z, M, ser


def quantities(ser, c, r):
    Zp, dZp = ser['Zp'].enc(c, r)
    Zm, dZm = ser['Zm'].enc(c, r)
    Qp, dQp = ser['Qp'].enc(c, r)
    Qm, dQm = ser['Qm'].enc(c, r)
    return dict(Zp=Zp, Zm=Zm, P=Zp * Zm.conjugate(), Lam=dZp / Zp - dZm / Zm,
                eps=-(Zp * Qp), deps=-(dZp * Qp + Zp * dQp),
                g=Zp * Qm, dg=dZp * Qm + Zp * dQm)
