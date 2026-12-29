# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
rouche.py -- explicit zero-free radius and explicit localisation of all zeros
of D(a) (b = 0, hbar = 1) with |a| >= rho_0, from the certified constant V
(cert_V.json, made by vcert.py and re-checked by checker.py).

Inputs (proofs in README.md, section "Lemmas Z1-Z4"):
  Z1  |varrho(a)| <= (1/2)(e^{V y} - 1) and
      |varrho(a) - K_2 a^{-5/4}| <= (1/2)(e^{V y} - 1 - V y),  y = |a|^{-5/4},
      on the closed sector |arg a| <= 2 pi/5, a != 0, where
      D = 2 e^{i pi/10} e^{Z_0(gamma_-)} (1 + varrho)  and
      K_2 = e^{-i pi/4} B(1/4, 1/2)/16.  Hence |varrho(a)| <= eps(|a|),
          eps(r) = |K_2| r^{-5/4} + (1/2)(e^{V r^{-5/4}} - 1 - V r^{-5/4}).
  Z2  T-system: T(a) T(w^{-2} a) = 1 + T(w^{-1} a), T = D/(2 e^{i pi/10}).
  Z3  For 2pi/5 <= arg a <= 4pi/5:  zeros of D  <=>  zeros of
          F(a) = 1 + e^{W}(1 + varrho(w^{-1} a)),  W = Z_0(gamma_+)(a) = beta e^{3 i pi/4} a^{5/4},
      provided |varrho(w^{-2} a)| < 1.
  Z4  |1 - e^z| >= 2|z| + 1 - e^{|z|}, and on {|Im z| <= pi, |z| >= delta}
      (0 < delta < pi): |1 - e^z| >= min(m(delta), 1), m(delta) = min_{|z|=delta} |1 - e^z|.

Everything below is Arb; floats only choose bisection points.
Usage:  python rouche.py [--cert cert_V.json] [--kmax 80] [--out cert_R0.json]
"""
import json
import math
import sys
import time

from flint import acb, arb, ctx


class CertError(AssertionError):
    pass


def require(c, msg):
    if not c:
        raise CertError(msg)


def consts():
    beta = (arb(3)/4).gamma()*(arb(3)/2).gamma()/(arb(9)/4).gamma()
    K2 = (arb(1)/4).gamma()*(arb(1)/2).gamma()/(arb(3)/4).gamma()/16
    return beta, K2


def eps(r, V, K2):
    """upper bound for |varrho| at |a| >= r (decreasing in r); r an arb > 0."""
    y = arb(r).lower()**arb(-1.25)
    y = y.upper()
    x = V*y
    return (K2*y + (x.exp() - 1 - x)/2).upper()


def eps_half(r, V):
    y = (arb(r).lower()**arb(-1.25)).upper()
    return (((V*y).exp() - 1)/2).upper()


def eps_paper(r, V):
    y = (arb(r).lower()**arb(-1.25)).upper()
    return (2*((V*y).exp() - 1)).upper()


def rho(n, beta):
    """beta rho_n^{5/4} = 2 pi (n + 1)."""
    return (2*arb.pi()*(n + 1)/beta)**arb(0.8)


def bisect_radius(pred, lo, hi, it=60):
    """smallest r in [lo, hi] (float) with pred(r) True (pred monotone)."""
    for _ in range(it):
        mid = (lo + hi)/2
        if pred(mid):
            hi = mid
        else:
            lo = mid
    return hi


def m_lower(delta, n=720):
    """rigorous lower bound for min_{|z| = delta} |1 - e^z| (n arcs)."""
    best = None
    d = arb(delta)
    for j in range(n):
        th = arb(2*arb.pi()*(j + arb(1)/2)/n, (arb.pi()/n)*arb(1.0000001))
        z = acb(d*th.cos(), d*th.sin())
        v = abs(1 - z.exp()).lower()
        best = v if best is None or v < best else best
    return best


def main(argv):
    def opt(n, d):
        return type(d)(argv[argv.index(n) + 1]) if n in argv else d
    cert = opt('--cert', 'cert_V.json')
    kmax = opt('--kmax', 80)
    out_path = opt('--out', 'cert_R0.json')
    ctx.prec = 128
    t0 = time.time()
    with open(cert) as fh:
        cv = json.load(fh)
    V = arb(cv['V_upper_decimal'])     # a decimal >= the certified bound
    beta, K2 = consts()
    pi = arb.pi()
    res = {'V': cv['V_upper_decimal'], 'beta': beta.str(15), 'absK2': K2.str(15)}
    print("V <=", cv['V_upper_decimal'], " beta =", beta.str(12), " |K_2| =", K2.str(12))

    # ---------------------------------------------------------------- zero-free radius
    def ok_zf(fn):
        return lambda r: fn(arb(r)) < 1
    Rzf = {}
    for name, fn in (('two-term (Z1)', lambda r: eps(r, V, K2)),
                     ('half (Z1, first bound)', lambda r: eps_half(r, V)),
                     ('paper eq. lg-main', lambda r: eps_paper(r, V))):
        rr = bisect_radius(ok_zf(fn), 0.5, 100.0)
        rr = math.ceil(rr*1e4)/1e4
        require(fn(arb(rr)) < 1, "R_zf")
        Rzf[name] = rr
        print("R_zf [%s] = %.4f   (|varrho| < 1 for |a| >= R_zf)" % (name, rr))
    res['R_zf'] = Rzf
    # arg bound table: |arg D - arg leading| <= arcsin(eps)
    argtab = []
    r0lo = float(rho(0, beta).lower().mid())     # rho_0 rounded down
    for r in [Rzf['two-term (Z1)'], 3.0, r0lo, 6.0, 10.0, 20.0, 50.0, 148.37]:
        e = eps(arb(r), V, K2)
        a = e.asin().upper() if e < 1 else None
        argtab.append([r, float(e.mid()), float(a.mid()) if a is not None else None])
        print("  |a| >= %8.4f : |varrho| <= %.4e, |arg(1+varrho)| <= %s"
              % (r, float(e.upper().mid()), "%.4e" % float(a.mid()) if a is not None else "-"))
    res['arg_table'] = argtab

    # ---------------------------------------------------------------- R_0 = rho_0
    r0 = rho(0, beta)
    e0 = eps(r0, V, K2)
    print("rho_0 = %s, eps(rho_0) = %s" % (r0.str(10), e0.str(6)))
    require(e0 < arb('0.3'), "eps(rho_0) < 0.3")
    d0 = 2*e0
    require(2*d0 + 1 - d0.exp() > e0, "Z4 at delta = 2 eps(rho_0)")
    require(d0 < 1, "delta < 1")
    res['rho0'] = r0.str(12)
    res['eps_rho0'] = e0.str(8)
    # paper-bound and half-bound variants: smallest n with eps(rho_n) < 0.3
    for name, fn in (('half', lambda r: eps_half(r, V)), ('paper', lambda r: eps_paper(r, V))):
        n = 0
        while not (fn(rho(n, beta)) < arb('0.3')):
            n += 1
        res['R0_' + name] = [n, rho(n, beta).str(8)]
        print("with the %s bound: R_0 = rho_%d = %s" % (name, n, rho(n, beta).str(8)))
    # m(delta) lower bounds (for the record; the proof uses Z4's elementary bound)
    res['m_lower'] = {str(dl): m_lower(dl).str(8) for dl in (0.25, 0.5, 1.0)}

    # ---------------------------------------------------------------- per-k discs
    table = []
    for k in range(1, kmax + 1):
        wk = (2*k + 1)*pi
        rkp = ((wk - 1)/beta)**arb(0.8)            # lower bound for |a| on the w-disc
        ek = eps(rkp, V, K2)
        dk = (2*ek).upper()
        require(dk < 1, "delta_k < 1")
        require(2*dk + 1 - dk.exp() > ek, "Z4 (k = %d)" % k)
        bk = (wk/beta)**arb(0.8)
        ra = (arb(4)/5*dk*((wk + dk)/beta)**arb(0.8)/(wk - dk)).upper()
        table.append({'k': k, '|b_k|': bk.str(12), 'eps_k': float(ek.upper().mid()),
                      'delta_k': float(dk.mid()), 'r_a': float(ra.mid())})
    res['discs'] = table
    for row in table[:8] + table[-2:]:
        print("k=%3d |b_k|=%s eps_k=%.3e delta_k=%.3e  a-disc radius %.3e"
              % (row['k'], row['|b_k|'][:12], row['eps_k'], row['delta_k'], row['r_a']))
    res['rho78'] = rho(78, beta).str(10)
    res['runtime_s'] = round(time.time() - t0, 2)
    with open(out_path, 'w') as fh:
        json.dump(res, fh, indent=1)
    print("rho_78 =", rho(78, beta).str(10), "; runtime %.2f s" % res['runtime_s'])


if __name__ == '__main__':
    main(sys.argv[1:])
