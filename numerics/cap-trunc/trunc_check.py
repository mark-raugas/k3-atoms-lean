# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
trunc_check.py -- checker for the certificate written by trunc_cert.py
(the truncated quantum period on 20 <= a <= 200).
==============================================================================
From the stored balls alone (no evaluator needed) it
  1. re-certifies the truncation rule (all nine terms decrease on a >= 20);
  2. checks that the subintervals cover [20, 200] exactly (exact rational
     endpoints, contiguous) and re-derives, for each, the enclosure
     w(I) - 1 in P(H) + B_n H^n and eps(I) = sup |Log w| (|w - 1| < 1/2
     required); reports the maximum, where it is attained, and the maximum
     over [a0, 200] for several a0;
  3. checks that the branch pieces cover [0, 20] exactly, that each Taylor
     model of D stays in a disc around D(m) not containing 0, sums the
     argument increments from arg D(0) = pi/10, and certifies
     delta = theta(20) - Im Z_lt(20) - pi/10 - Arg w(20) in (-pi, pi)
     (so delta = 0: the WKB-normalised logarithm equals Z_lt + kappa_0 + Log w);
     also condition (W) of Corollary cor:det-golden at a_1 = 20 with the
     constant Vbar of Lemma lem:det-lg-eff (a proof of n = 0), and route B:
     the branch at a = 20 directly from Lemma lem:det-lg-eff (no tracking);
  4. with --recheck K, recomputes K random cover pieces and one branch piece
     with the evaluator and requires every recomputed ball to lie inside the
     stored decimal ball.
Usage:  python trunc_check.py FILE.json.gz [--recheck K] [--seed S]
Runtime: about 10 s without --recheck; about 4 s per rechecked piece.
"""
import gzip
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import trunc_cert as tc   # noqa: E402
from flint import acb, arb, ctx, fmpq   # noqa: E402


def _piece(o):
    cs = [tc.cparse(p) for p in o['c']]
    B = tc.cparse(o['B'])
    lo, hi = tc.frac(o['lo']), tc.frac(o['hi'])
    return lo, hi, cs, B, arb((hi - lo)/2), int(o['n'])


def check(path, quick=False, recheck=0, seed=1, verbose=True):
    def say(*a):
        if verbose:
            print(*a, flush=True)
    cert = json.load(gzip.open(path, 'rt'))
    ctx.prec = int(cert['prec']) + 32
    ctx.cap = 48
    quick = quick or cert.get('quick', False)
    ok = True
    # 1. rule
    rok, worst = tc.rule_check()
    ok &= rok
    say(f"1. truncation rule on a >= 20: all nine terms decrease: {rok} "
        f"(max ratio |Z_(2k+2)|/|Z_(2k)| at a = 20: {worst.str(5)})")
    # 2. cover
    cov = cert['cover']
    los = [tc.frac(o['lo']) for o in cov]
    his = [tc.frac(o['hi']) for o in cov]
    contiguous = all(his[i] == los[i + 1] for i in range(len(cov) - 1))
    full = los[0] == fmpq(tc.A_LO) and his[-1] == fmpq(tc.A_HI)
    if not quick:
        ok &= contiguous and full
    say(f"2. cover: {len(cov)} subintervals, contiguous: {contiguous}, "
        f"[20, 200] exactly: {full}{' (quick: not required)' if quick else ''}")
    epss = []
    for o in cov:
        lo, hi, cs, B, r, n = _piece(o)
        z, eps = tc.w_interval_bound(cs, B, r, n)
        good = eps is not None and len(cs) == n
        ok &= good
        epss.append((eps if eps is not None else arb('inf'), lo, hi))
    emax = max(epss, key=lambda t: float(t[0].mid()))
    say(f"   eps = max_I sup_I |E| <= {emax[0].str(4, radius=False)}"
        f"  attained on [{float(emax[1]):.4f}, {float(emax[2]):.4f}]")
    prof = []
    for a0 in (20, 20.5, 21, 22, 25, 30, 50, 100, 150):
        sub = [e for e, lo, hi in epss if float(lo) >= a0]
        if sub:
            m = max(sub, key=lambda e: float(e.mid()))
            prof.append(f"[{a0}, 200]: {float(m.mid()):.2e}")
    say("   max eps over " + "; ".join(prof))
    rems = max(float(o['rem']) for o in cov)
    say(f"   largest Taylor remainder |B_n| r^n: {rems:.1e}; orders {sorted({o['n'] for o in cov})};"
        f" widths {sorted({str(tc.frac(o['hi']) - tc.frac(o['lo'])) for o in cov})}")
    # E(20) from the first piece at h = -r
    lo, hi, cs, B, r, n = _piece(cov[0])
    z20 = tc.tm_range(cs, B, r, n, h=-r)
    E20 = (1 + z20).log()
    say(f"   E(20) = Log w(20) = {E20.str(5)}  (|E(20)| in {abs(E20).str(4)})")
    # 3. branch
    br = cert['branch']
    blo = [tc.frac(o['lo']) for o in br]
    bhi = [tc.frac(o['hi']) for o in br]
    bcont = all(bhi[i] == blo[i + 1] for i in range(len(br) - 1))
    bfull = blo[0] == 0 and bhi[-1] == fmpq(tc.A_LO)
    theta = arb.pi()/10
    discs = True
    for o in br:
        lo_, hi_, cs_, B_, r_, n_ = _piece(o)
        d0 = cs_[0]
        zc = [acb(0)] + cs_[1:]
        zI = tc.tm_range(zc, B_, r_, n_)
        discs &= bool(abs(zI) < abs(d0))
        zp = tc.tm_range(zc, B_, r_, n_, h=r_)
        zm = tc.tm_range(zc, B_, r_, n_, h=-r_)
        theta = theta + (1 + zp/d0).arg() - (1 + zm/d0).arg()
    say(f"3. branch: {len(br)} pieces on [0, 20], contiguous: {bcont}, exact: {bfull}, "
        f"all discs exclude 0: {discs}")
    if not quick:
        ok &= bcont and bfull and discs
        Z20 = tc.Zlt_point(acb(tc.A_LO))
        delta = theta - Z20.imag - arb.pi()/10 - (1 + z20).arg()
        dok = bool(abs(delta) < arb.pi())
        ok &= dok
        say(f"   theta(20) = Im L(20) = {theta.str(10)}; Im Z_lt(20) + pi/10 = "
            f"{(Z20.imag + arb.pi()/10).str(10)}")
        say(f"   delta = {delta.str(3)} in (-pi, pi): {dok}  => delta = 0, E = Log w on [20, 200]"
            f" (route A: uses Im L(0) = pi/10, Corollary cor:det-golden)")
        # condition (W) of cor:det-golden at a_1 = 20, with V <= Vbar of
        # Lemma lem:det-lg-eff: |theta(20) - Im Z_0(20) - pi/10| < pi - 5 Vbar 20^{-5/4}
        K, ex, _ = tc.constants()
        Z0 = K[0]*(acb(tc.A_LO).log()*ex[0]).exp()
        d0w = theta - Z0.imag - arb.pi()/10
        Vbar = arb('4.23408')
        thr = arb.pi() - 5*Vbar*arb(tc.A_LO)**arb(fmpq(-5, 4))
        wok = bool(abs(d0w) < thr)
        ok &= wok
        say(f"   (W) at a_1 = 20: theta(20) - Im Z_0(20) - pi/10 = {d0w.str(6)}, "
            f"|.| < pi - 5 Vbar 20^(-5/4) = {thr.str(5)}: {wok}")
    # route B for the branch at a = 20, independent of the tracking on [0, 20]:
    # Lemma lem:det-lg-eff gives L(20) = Z_0(20) + kappa_0 + Log(1 + rho),
    # |rho| <= rhobar(20) (principal Log; 20^{5/4} > 5 Vbar, so 20 is in Omega_V)
    K, ex, _ = tc.constants()
    a20 = arb(tc.A_LO)
    Vbar, K2bar = arb('4.23408'), arb('0.32788')
    t = Vbar*a20**arb(fmpq(-5, 4))
    rhobar = K2bar*a20**arb(fmpq(-5, 4)) + (t.exp() - 1 - t)/2
    inO = bool(a20**arb(fmpq(5, 4)) > 5*Vbar)
    Zd = abs(tc.Zlt_point(acb(a20)) - K[0]*(acb(a20).log()*ex[0]).exp())
    bound = -(1 - rhobar).log() + Zd           # >= |E(20)| (E with the L branch)
    bok = inO and bool(rhobar < 1) and bool(bound + abs((1 + z20).log()) < 2*arb.pi())
    ok &= bok
    say(f"   route B (Lemma lem:det-lg-eff): rhobar(20) = {rhobar.str(5)}, |E(20)| <= "
        f"{bound.upper().str(4, radius=False)}, so E(20) - Log w(20) in 2 pi i Z is 0: {bok}")
    # 4. recheck
    if recheck:
        rng = random.Random(seed)
        picks = rng.sample(range(len(cov)), min(recheck, len(cov)))
        same = True
        for i in picks:
            o = cov[i]
            new = tc.cover_task((o['lo'], o['hi'], o['n'], cert['prec']))
            ctx.prec = int(cert['prec']) + 32
            same &= len(new) == 1 and _contained(new[0], o)
        o = br[rng.randrange(len(br))]
        new = tc.branch_task((o['lo'], o['hi'], o['n'], cert['prec']))
        ctx.prec = int(cert['prec']) + 32
        same &= len(new) == 1 and _contained(new[0], o)
        ok &= same
        say(f"4. recheck of {len(picks)} cover pieces and 1 branch piece with the evaluator: "
            f"recomputed balls inside the stored ones: {same}")
    say(f"certificate {'VERIFIED' if ok else 'FAILED'}: sup over [20, 200] of "
        f"|L - Z(gamma_-)|_lt - log 2 - i pi/10| <= {emax[0].str(3, radius=False)}"
        f"{' (quick run: partial cover)' if quick else ''}")
    return ok


def _contained(new, old):
    pairs = list(zip(new['c'], old['c'])) + [(new['B'], old['B'])]
    for pn, po in pairs:
        for xn, xo in zip(pn, po):
            if not arb(xo).contains(arb(xn)):
                return False
    return len(new['c']) == len(old['c'])


def main(argv):
    def opt(name, default):
        return argv[argv.index(name) + 1] if name in argv else default
    path = argv[0]
    return 0 if check(path, recheck=int(opt('--recheck', '0')),
                      seed=int(opt('--seed', '1'))) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
