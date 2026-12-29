# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
trunc_cert.py -- computer-assisted bound for the truncated quantum period on
the positive symmetric slice (Section 9.4 of the paper):
    sup_{20 <= a <= 200} | L(a) - Z(gamma_-, hbar)(a)|_lt - log 2 - i pi/10 |  <=  eps,
where L is the WKB-normalised logarithm of D(a) = W[y_0, y_2](a)
(y'' = (x^3 + a x) y, b = 0, hbar = 1) and |_lt is the paper's truncation at
the least available term of Z_0, ..., Z_16 (subsec:det-numerics).
==============================================================================
Uses the certified evaluator ../cap/dcert.py (rigour notes ../cap/RIGOUR.md)
and the exact constants K_{2k}(gamma_-), k <= 8, of ../cap-maslov/k2k_gamma2.py
(Griffiths--Dwork, K3Atoms.QuantumPeriodsHigher / SliceBetaPeriods).

Method (every number entering a bound is an Arb ball).
  0. Truncation rule.  |Z_{2k}(gamma_-)(a)| = |K_{2k}| a^{5/4 - 5k/2}; the
     ratio of consecutive terms |K_{2k+2}|/|K_{2k}| a^{-5/2} decreases in a,
     and it is certified < 1 at a = 20 for k = 0..7.  So on [20, 200] all
     nine terms decrease and Z|_lt is the fixed sum through Z_16.
  1. w(a) := D(a) exp(-Z_lt(a) - log 2 - i pi/10), holomorphic on Re a > 0
     (principal powers).  On a subinterval I = [m - r, m + r]:
       - the a-jet of w at the exact point m to order n - 1 (tight balls);
       - the a-jet of w over the ball X = [m - r, m + r] to order n; its
         coefficient B_n contains w^(n)(a)/n! for every a in X;
       - Taylor's formula with integral remainder (h real, |h| <= r):
           w(m + h) = sum_{j<n} w^(j)(m) h^j / j!
                      + h^n int_0^1 n (1-s)^{n-1} w^(n)(m + s h)/n! ds,
         and the integral lies in the convex box B_n.  So
           w(I) - 1 subset  P(H) + B_n H^n,   H = [-r, r],
         P the polynomial with the point-jet coefficients (minus 1 in c_0).
       - If |w - 1| < 1/2 on I, then E := Log w (principal) is continuous on
         I, and eps(I) := sup |Log(1 + (P(H) + B_n H^n))| bounds |E| on I.
     The subintervals cover [20, 200] exactly (dyadic endpoints, width 1/16;
     halved automatically if the remainder exceeds TOL_REM).  The plain ball
     evaluation D(X) is useless here (its overestimate grows like e^{150 r});
     the Taylor model needs X only in the top coefficient, multiplied by r^n.
  2. Branch.  L is continuous on [0, oo), with L(0) = log(2 phi) + i pi/10
     (Corollary cor:det-golden (ii), n = 0).  Its imaginary part on [0, 20]
     is tracked by Taylor models of D on subintervals J = [m - r, m + r] of
     width 1/4: D(J) lies in the disc |z - D(m)| <= rho_J with
     rho_J < |D(m)|, a convex set without 0, so (RIGOUR R9) the change of
     arg D from m to m +- r is Arg(D(m +- r)/D(m)) in (-pi/2, pi/2).
     Summing gives theta(20) = Im L(20).  Then
        delta := theta(20) - Im Z_lt(20) - pi/10 - Arg w(20)
     lies in 2 pi Z and is certified to lie in (-pi, pi), so delta = 0:
     L - Z_lt - kappa_0 = Log w at a = 20, hence (continuity, |w - 1| < 1/2)
     on all of [20, 200].
The certificate (gzipped JSON) stores, per subinterval, the exact endpoints,
n, all point-jet coefficients and B_n as decimal balls printed outward by Arb
(checked to contain the computed balls), and the resulting eps(I).  The
checker trunc_check.py re-derives every bound from these balls alone, checks
the exact cover, the branch and the rule, and can re-run a random sample of
subintervals with the evaluator.

Usage:
  python trunc_cert.py --out DIR [--procs P] [--prec BITS] [--order N]
  python trunc_cert.py --quick --out DIR     (two subintervals at a = 20, two
                                              branch pieces; about 30 s)
  python trunc_check.py DIR/trunc.json.gz [--recheck K]
Processes: at most P (default 2, hard cap 16), each single-threaded.
Runtime: see README.md.
"""
import gzip
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
CAP = os.path.join(HERE, '..', 'cap')
MASLOV = os.path.join(HERE, '..', 'cap-maslov')
MAXPROC = 16
A_LO, A_HI = 20, 200          # the certified range
WIDTH = (1, 16)               # subinterval width on [20, 200]
BR_WIDTH = (1, 4)             # subinterval width on [0, 20] (branch)
ORDER = 20                    # Taylor-model order n
TOL_REM = 1e-17               # max |B_n| r^n accepted before halving
BR_FRAC = 0.9                 # branch: require rho_J <= BR_FRAC |D(m)|
DIGITS = 22


def _paths():
    for p in (CAP, MASLOV):
        if p not in sys.path:
            sys.path.insert(0, p)


def ball_str(x, digits=DIGITS):
    """decimal ball string of an arb x, checked to contain x."""
    from flint import arb
    for d in (digits, digits + 8, digits + 20):
        s = x.str(d, radius=True)
        if arb(s).contains(x):
            return s
    raise AssertionError("printed decimal ball does not contain the ball")


def cstr(z):
    return [ball_str(z.real), ball_str(z.imag)]


def cparse(p):
    from flint import acb, arb
    return acb(arb(p[0]), arb(p[1]))


def frac(s):
    """'p/q' -> fmpq"""
    from flint import fmpq
    p, q = s.split('/')
    return fmpq(int(p), int(q))


def qstr(q):
    return f"{q.p}/{q.q}"


# ---------------------------------------------------------------------------
# Exact data: K_{2k}(gamma_-), exponents, kappa_0, the truncation rule
# ---------------------------------------------------------------------------

def constants():
    _paths()
    import k2k_gamma2 as kg
    from flint import acb, arb, fmpq
    K = [kg.K_gamma_minus(k) for k in range(kg.KMAX + 1)]
    ex = [arb(fmpq(5, 4)) - arb(fmpq(5*k, 2)) for k in range(kg.KMAX + 1)]
    kappa0 = acb(arb(2).log(), arb.pi()/10)
    return K, ex, kappa0


def rule_check(a0=A_LO):
    """certify |K_{2k+2}| a0^{-5/2} < |K_{2k}| for k = 0..7 (then for all a >= a0
    the nine terms decrease strictly, and |_lt is the sum through Z_16).
    Also check |K_{2k}(gamma_-)| = c_k of k2k_gamma2 (same moduli as gamma_2)."""
    _paths()
    import k2k_gamma2 as kg
    from flint import arb, fmpq
    K, _, _ = constants()
    c = kg.c_balls()
    ok = all(abs(K[k]).overlaps(c[k]) for k in range(len(K)))
    rat = []
    for k in range(len(K) - 1):
        q = abs(K[k + 1])/abs(K[k])*arb(a0)**arb(fmpq(-5, 2))
        rat.append(q)
        ok &= bool(q < 1)
    worst = max(rat, key=lambda z: float(z.mid() + z.rad()))
    return ok, worst


def Zlt_point(a):
    """Z_lt(a) for a ball a with Re a > 0 (sum through Z_16)."""
    from flint import acb
    K, ex, _ = constants()
    la = acb(a).log()
    return sum((K[k]*(la*ex[k]).exp() for k in range(len(K))), acb(0))


# ---------------------------------------------------------------------------
# Jets
# ---------------------------------------------------------------------------

def w_jet(X, n, R=None):
    """coefficients [w^(j)(a)/j!, j <= n] valid for every a in the ball X,
    w = D exp(-Z_lt - kappa_0)."""
    _paths()
    import dcert
    from flint import acb_series, ctx
    K, ex, kappa0 = constants()
    L = n + 1
    dcert.require(L <= ctx.cap, "series cap too small")
    s, info = dcert.D_jet(X, order=n, R=R)
    dcert.require(X.real > 0, "need Re a > 0")
    lt = acb_series([X, 1], prec=L).log()
    Zs = acb_series([0], prec=L)
    for k in range(len(K)):
        Zs = Zs + K[k]*(lt*ex[k]).exp()
    w = dcert.cf(s*(-Zs - kappa0).exp())
    dcert.require(len(w) == L, "jet truncated")
    return w, info


def D_jetc(X, n, R=None):
    _paths()
    import dcert
    s, info = dcert.D_jet(X, order=n, R=R)
    c = dcert.cf(s)
    dcert.require(len(c) == n + 1, "jet truncated")
    return c, info


# ---------------------------------------------------------------------------
# Taylor-model evaluation (shared with the checker)
# ---------------------------------------------------------------------------

def poly_eval(cs, h):
    """sum_j cs[j] h^j (Horner) for balls cs[j] and a real ball/number h."""
    from flint import acb
    v = acb(0)
    for cj in reversed(cs):
        v = v*h + cj
    return v


def tm_range(cs, Bn, r, n, h=None):
    """enclosure of f(m + h) - [nothing] for all |h| <= r (h=None) or the given
    real h: P(h) + B_n h^n with the point coefficients cs (length n)."""
    from flint import arb
    if h is None:
        # |h| <= r  =>  h^n in [-r^n, r^n]  (python-flint's ** returns nan on
        # balls containing 0, so the power is formed explicitly)
        H, Hn = arb(0, arb(r).upper()), arb(0, powi(arb(r), n).upper())
    else:
        H, Hn = h, powi(h, n)
    return poly_eval(cs, H) + Bn*Hn


def powi(h, n):
    """h^n by repeated multiplication (ball arithmetic, no exp/log)."""
    v = h*0 + 1
    for _ in range(n):
        v = v*h
    return v


def w_interval_bound(cs, Bn, r, n):
    """(w(I) - 1 enclosure, eps(I) upper bound, or None if |w - 1| < 1/2
    fails).  cs[0] already has 1 subtracted."""
    from flint import arb, fmpq
    z = tm_range(cs, Bn, r, n)
    if not bool(abs(z) < arb(fmpq(1, 2))):
        return z, None
    E = (1 + z).log()
    return z, abs(E).upper()


# ---------------------------------------------------------------------------
# Workers
# ---------------------------------------------------------------------------

_INIT = False


def _init(prec):
    global _INIT
    from flint import ctx
    ctx.prec = prec
    ctx.cap = 48
    if not _INIT:
        _paths()
        import dcert
        dcert.symbolic(4)
        _INIT = True


def cover_task(args):
    """certify one subinterval [lo, hi] of [20, 200] (halving on failure).
    Returns a list of interval records."""
    lo_s, hi_s, n, prec = args
    _init(prec)
    from flint import acb, arb, fmpq
    out = []
    stack = [(frac(lo_s), frac(hi_s))]
    while stack:
        lo, hi = stack.pop()
        t0 = time.time()
        m = (lo + hi)/2
        r = (hi - lo)/2
        wp, ip = w_jet(acb(arb(m)), n - 1)
        cs = list(wp)
        cs[0] = cs[0] - 1
        X = acb(arb(arb(m), arb(r)))
        wx, ix = w_jet(X, n)
        Bn = wx[n]
        rem = (abs(Bn)*powi(arb(r), n)).upper()
        z, eps = w_interval_bound(cs, Bn, arb(r), n)
        if (eps is None or rem > arb(TOL_REM)) and (hi - lo) > fmpq(1, 4096):
            stack.append((m, hi))
            stack.append((lo, m))
            continue
        out.append({
            'lo': qstr(lo), 'hi': qstr(hi), 'n': n,
            'c': [cstr(cj) for cj in cs], 'B': cstr(Bn),
            'rem': float(rem), 'eps': None if eps is None else ball_str(eps, 6),
            'ok': eps is not None,
            'R': [ip['R'][0], ix['R'][0]], 'eta': [ip['eta'], ix['eta']],
            'sec': time.time() - t0,
        })
    return out


def branch_task(args):
    """Taylor model of D on [lo, hi] subset [0, 20] (for the arg increment)."""
    lo_s, hi_s, n, prec = args
    _init(prec)
    from flint import acb, arb, fmpq
    out = []
    stack = [(frac(lo_s), frac(hi_s))]
    while stack:
        lo, hi = stack.pop()
        t0 = time.time()
        m = (lo + hi)/2
        r = (hi - lo)/2
        dp, ip = D_jetc(acb(arb(m)), n - 1)
        X = acb(arb(arb(m), arb(r)))
        dx, ix = D_jetc(X, n)
        Bn = dx[n]
        zc = [acb(0)] + list(dp[1:])
        zI = tm_range(zc, Bn, arb(r), n)
        good = bool(abs(zI) < BR_FRAC*abs(dp[0]))
        if not good and (hi - lo) > fmpq(1, 1024):
            stack.append((m, hi))
            stack.append((lo, m))
            continue
        out.append({
            'lo': qstr(lo), 'hi': qstr(hi), 'n': n,
            'c': [cstr(cj) for cj in dp], 'B': cstr(Bn), 'ok': good,
            'R': [ip['R'][0], ix['R'][0]], 'sec': time.time() - t0,
        })
    return out


def grid(a, b, width):
    from flint import fmpq
    w = fmpq(*width)
    k = int((fmpq(b) - fmpq(a))/w)
    return [(qstr(fmpq(a) + i*w), qstr(fmpq(a) + (i + 1)*w)) for i in range(k)]


def run(outdir, procs, prec, n, quick=False):
    from flint import ctx
    ctx.prec = prec
    cov = grid(A_LO, A_HI, WIDTH)
    br = grid(0, A_LO, BR_WIDTH)
    if quick:
        cov, br = cov[:2], br[:1] + br[-1:]
    # checkpoint: one JSON line per finished grid job, so an interrupted run
    # resumes (records are the same as in a fresh run; only timings differ)
    os.makedirs(outdir, exist_ok=True)
    ckpt = os.path.join(outdir, 'partial-quick.jsonl' if quick else 'partial.jsonl')
    done = {}
    if os.path.exists(ckpt):
        for line in open(ckpt):
            try:
                d = json.loads(line)
            except ValueError:
                continue            # a line cut off by the interruption
            if d.get('prec') == prec and d.get('n') == n:
                done[(d['kind'], d['lo'], d['hi'])] = d['recs']
    bjobs = [(lo, hi, n, prec) for lo, hi in br if ('b', lo, hi) not in done]
    cjobs = [(lo, hi, n, prec) for lo, hi in cov if ('c', lo, hi) not in done]
    print(f"  resuming: {len(done)} grid jobs from the checkpoint" if done else
          "  fresh run", flush=True)
    t0 = time.time()
    res_b = [r for lo, hi in br for r in done.get(('b', lo, hi), [])]
    res_c = [r for lo, hi in cov for r in done.get(('c', lo, hi), [])]
    fck = open(ckpt, 'a')
    def save(kind, job, recs):
        fck.write(json.dumps({'kind': kind, 'lo': job[0], 'hi': job[1],
                              'prec': prec, 'n': n, 'recs': recs}) + '\n')
        fck.flush()
    if procs > 1:
        import multiprocessing as mp
        with mp.get_context('spawn').Pool(procs) as pool:
            for j, o in zip(bjobs, pool.imap(branch_task, bjobs, chunksize=2)):
                res_b.extend(o)
                save('b', j, o)
            print(f"  branch: {len(res_b)} pieces, {time.time() - t0:.0f} s", flush=True)
            for i, (j, o) in enumerate(zip(cjobs, pool.imap(cover_task, cjobs, chunksize=4))):
                res_c.extend(o)
                save('c', j, o)
                if (i + 1) % 200 == 0:
                    print(f"  {i + 1}/{len(cjobs)} cover jobs, {time.time() - t0:.0f} s",
                          flush=True)
    else:
        for j in bjobs:
            o = branch_task(j)
            res_b.extend(o)
            save('b', j, o)
        for j in cjobs:
            o = cover_task(j)
            res_c.extend(o)
            save('c', j, o)
    fck.close()
    key = lambda o: frac(o['lo'])
    res_b.sort(key=key)
    res_c.sort(key=key)
    ok, worst = rule_check()
    cert = {
        'claim': 'N10/N25: sup_{20<=a<=200} |L(a) - Z(gamma_-)|_lt(a) - log 2 - i pi/10|',
        'evaluator': 'cap/dcert.py', 'constants': 'cap-maslov/k2k_gamma2.py',
        'prec': prec, 'order': n, 'tol_rem': TOL_REM, 'br_frac': BR_FRAC,
        'range': [A_LO, A_HI], 'quick': quick,
        'rule': {'ok': ok, 'max_ratio_at_20': ball_str(worst, 8)},
        'branch': res_b, 'cover': res_c,
        'wall_seconds': time.time() - t0, 'procs': procs,
        'cpu_seconds': sum(o['sec'] for o in res_b + res_c),
    }
    os.makedirs(outdir, exist_ok=True)
    path = os.path.join(outdir, 'trunc.json.gz')
    with gzip.open(path, 'wt') as f:
        json.dump(cert, f)
    print(f"wrote {os.path.basename(path)}: {len(res_c)} cover pieces, {len(res_b)} "
          f"branch pieces, wall {cert['wall_seconds']:.0f} s on {procs} processes, "
          f"CPU {cert['cpu_seconds']:.0f} s")
    return path


def main(argv):
    def opt(name, default):
        return argv[argv.index(name) + 1] if name in argv else default
    outdir = opt('--out', os.path.join(HERE, 'out'))
    procs = int(opt('--procs', '2'))
    if procs > MAXPROC:
        sys.exit(f"--procs capped at {MAXPROC}")
    prec = int(opt('--prec', '160'))
    n = int(opt('--order', str(ORDER)))
    path = run(outdir, procs, prec, n, quick='--quick' in argv)
    sys.path.insert(0, HERE)
    import trunc_check
    return 0 if trunc_check.check(path, quick='--quick' in argv) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
