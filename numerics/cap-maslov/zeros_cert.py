# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
zeros_cert.py -- certified isolation (Krawczyk) of the resonance zeros a_n of
D(a) = W[y_0, y_2](a) on b = 0, tight enough for the Maslov bound.
==============================================================================
Uses the certified evaluator ../cap/dcert.py (WKB seed through s_4 at
x = R with a self-contained Volterra bound and the exact rational residual,
Re P > 0 asserted on balls; a-jets with Cauchy bounds for the seed error;
Taylor integration with rigorous window-5 tails in WKB-adapted coordinates;
rigour notes in ../cap/RIGOUR.md).  Every number entering a certificate is
an Arb ball.

Per zero n:
  1. seed m_0: the double-precision zero of the v3 numerics (non-rigorous; a
     bad seed can only make the test fail, never succeed falsely);
  2. Newton steps with the certified jets at the point c (ball D(c), D'(c));
  3. Krawczyk: X = box of half-width r centred at c - D(c)/D'(c) (midpoint),
     with c in X; with Y = 1/mid D'(c),
        K(X) = c - Y D(c) + (1 - Y D'(X)) (X - c).
     For analytic D, D(x) - D(c) = int_0^1 D'(c + t(x - c)) dt (x - c), and the
     integral lies in the convex box D'(X); so K(X) in int X implies exactly
     one zero of D in X, simple, and it lies in K(X).  r is chosen from the
     radius of the Newton step (r = max(4 rad + 4|step|, 1e-16)), and increased
     tenfold on failure.
  4. The certificate (JSON) stores K(X) as decimal balls printed outward by
     Arb (arb_get_str contains the ball), plus prec, R, N, eta, timings.
     R (per factor y_0(., a), y_0(., w a)) is chosen by dcert.choose_R.

Usage:  python zeros_cert.py --n 3,10,40,79 --out DIR [--threads T]
                             [--prec BITS] [--csv FILE]
        python zeros_cert.py --quick --out DIR      (n = 3 only)
        python zeros_cert.py --n 3-79 --threads 16 --out DIR
Then:   python maslov_eval.py --certs DIR
Processes: one per zero, at most T (default 4, hard cap 16).
"""
import csv
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
CAP = os.path.join(HERE, '..', 'cap')
MAXPROC = 16
CSV = os.path.join(HERE, '..', '..', '202607', 'src', 'v3', 'out',
                   'n1_zeros.csv')


def certify_one(args):
    n, seed_re, seed_im, prec, outdir = args
    sys.path.insert(0, CAP)
    from flint import arb, acb, ctx
    import dcert
    ctx.prec = prec
    t0 = time.time()
    m = acb(arb(seed_re).mid(), arb(seed_im).mid())
    nev = 0
    log = []
    for it in range(6):
        t = time.time()
        s, info = dcert.D_jet(m, order=1)
        Dv, Dd = dcert.cf(s)
        nev += 1
        step = Dv/Dd
        sabs = float(abs(step).mid() + abs(step).rad())
        smid, srad = float(abs(step).mid()), float(abs(step).rad())
        log.append({'it': it, 'abs_step': sabs, 'rad_D': float(abs(Dv).rad()),
                    'abs_dD': float(abs(Dd).mid()), 'sec': time.time() - t,
                    'taylor_steps': info['steps'], 'eta': info['eta']})
        # stop at the noise floor of the certified step
        if smid < 1e-17 or smid < 2*srad or it == 5:
            break
        m = acb(m.real.mid(), m.imag.mid()) - acb(step.real.mid(), step.imag.mid())
        m = acb(m.real.mid(), m.imag.mid())
    c = m
    Y = 1/acb(Dd.real.mid(), Dd.imag.mid())
    centre = c - acb(step.real.mid(), step.imag.mid())
    centre = acb(centre.real.mid(), centre.imag.mid())
    r = max(4*srad + 4*sabs, 1e-16)
    ok = False
    tries = []
    for attempt in range(5):
        X = acb(arb(centre.real.mid(), r), arb(centre.imag.mid(), r))
        dcert.require(X.contains(c), "centre c not in X")
        t = time.time()
        sX, _ = dcert.D_jet(X, order=1)
        DXd = dcert.cf(sX)[1]
        nev += 1
        # Krawczyk operator (RIGOUR.md, Lemma R8)
        Kx = c - Y*Dv + (1 - Y*DXd)*(X - c)
        inside = bool(abs(Kx.real - centre.real) < r) and \
            bool(abs(Kx.imag - centre.imag) < r)
        tries.append({'r': r, 'inside': inside, 'sec': time.time() - t,
                      'K_halfwidth': max(float(Kx.real.rad()), float(Kx.imag.rad()))})
        if inside:
            ok = True
            break
        r *= 10
    # the printed decimal balls must contain K(X) (checked, not assumed)
    Kre, Kim = Kx.real.str(30, radius=True), Kx.imag.str(30, radius=True)
    dcert.require(arb(Kre).contains(Kx.real) and arb(Kim).contains(Kx.imag),
                  "printed decimal balls do not contain K(X)")
    out = {
        'n': n, 'certified': ok, 'prec': prec, 'R': list(info['R']),
        'N': info['N'], 'wkb_order': info['wkb_order'],
        'rho_a': info['rho_a'], 'eta_seed': info['eta'],
        'evaluator': 'cap/dcert.py',
        'X_centre_re': centre.real.str(25, radius=False),
        'X_centre_im': centre.imag.str(25, radius=False), 'X_halfwidth': r,
        'K_re': Kre, 'K_im': Kim,
        'K_halfwidth': max(float(Kx.real.rad()), float(Kx.imag.rad())),
        'newton': log, 'krawczyk': tries, 'D_evals': nev,
        'seconds': time.time() - t0,
    }
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, f'zero_n{n}.json'), 'w') as f:
        json.dump(out, f, indent=1)
    return out


def parse_ns(spec):
    ns = []
    for part in spec.split(','):
        if '-' in part:
            lo, hi = part.split('-')
            ns.extend(range(int(lo), int(hi) + 1))
        else:
            ns.append(int(part))
    return ns


def main():
    argv = sys.argv
    def opt(name, default):
        return argv[argv.index(name) + 1] if name in argv else default
    outdir = opt('--out', os.path.join(HERE, 'out'))
    if '--quick' in argv:
        ns = [3]
    else:
        ns = parse_ns(opt('--n', '3,10,40,79'))
    prec = int(opt('--prec', '160'))
    threads = int(opt('--threads', '4'))
    if threads > MAXPROC:
        sys.exit(f"--threads capped at {MAXPROC}")
    rows = {int(r['n']): r for r in csv.DictReader(open(opt('--csv', CSV)))}
    jobs = [(n, rows[n]['Re_a_res'], rows[n]['Im_a_res'], prec, outdir)
            for n in ns]
    t0 = time.time()
    if threads > 1 and len(jobs) > 1:
        import multiprocessing as mp
        # longest jobs first is irrelevant (cost is flat in |a|)
        with mp.get_context('spawn').Pool(min(threads, len(jobs))) as pool:
            res = pool.map(certify_one, jobs, chunksize=1)
        res.sort(key=lambda o: o['n'])
    else:
        res = [certify_one(j) for j in jobs]
    print(f"{'n':>3} {'cert':>5} {'K(X) real part':>40} {'half-width':>10}"
          f" {'D evals':>7} {'sec':>6}")
    for o in res:
        print(f"{o['n']:>3} {str(o['certified']):>5} {o['K_re']:>40}"
              f" {o['K_halfwidth']:>10.1e} {o['D_evals']:>7d} {o['seconds']:>6.0f}")
    cpu = sum(o['seconds'] for o in res)
    print(f"wall time {time.time() - t0:.0f} s, {min(threads, len(jobs))} processes,"
          f" total CPU {cpu:.0f} s, prec {prec}, R {sorted(set(r for o in res for r in o['R']))}")


if __name__ == "__main__":
    main()
