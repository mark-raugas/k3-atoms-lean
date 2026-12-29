r"""
n1_zeros.py -- zeros of D(a) = W[y_0, y_2](a) on b = 0 to |a| = R_max,
the two-family density law, the zero-free sectors, and tests of the WKB
asymptotics (hypothesis of Prop. det-log2) and of the constant term of the
counting function (the input of zeta_D(0) = 0).
==========================================================================
(1) Zeros.  Resonance family: Newton (dcore) from Bohr--Sommerfeld seeds
    |Z(gamma_2, hbar)|(|a|) = 2 pi (n + 1/2), n = 0, 1, ...  Reflected
    family: Newton started at omega^{-1} conj(a_n) and converged
    independently; the reflection identity is then a check.
(2) Independent count.  Argument principle on the circles |a| = rho_n with
    beta rho_n^{5/4}/(2 pi) = n + 1 (midway between consecutive moduli),
    adaptively refined until every phase step is < 0.5 rad; the winding
    number N(rho_n) is compared with the number of Newton zeros inside.
(3) Maslov constant.  mu_n := |Z(gamma_2, hbar)|(|a_n|)/(2 pi) - n, with the
    quantum period summed to optimal truncation (constants from
    wkb_periods.py).  mu = 1/2 exactly is the statement that the mean
    counting function has no constant term.
(4) WKB along rays.  E(a) = log D(a) - sum_{k<=K} Z_{2k}(gamma_-)(a) - kappa_0,
    kappa_0 = log 2 + i pi/10, for K = 2 (through Z_4) and for optimal
    truncation, on rays across the single-cycle sector -pi < arg a < 3pi/5.
    Prediction for K = 2: E ~ Z_6(gamma_-)(a) = K_6 a^{-25/4}.
(5) Growth-side fit on the positive axis: E_opt(a) against {1, log a, a},
    whose log a coefficient is zeta_D(0) if log D has an asymptotic
    expansion (Voros); the a coefficient is kappa_1.

Usage:  python n1_zeros.py [--quick] [--rmax R] [--threads N]
        --quick: R_max = 40, fewer rays.   Default R_max = 150.
Output: out/n1_zeros.txt (report), out/n1_zeros.csv (zeros),
        out/n1_rays.csv (E along rays).
Requires dcore.py, wkb_periods.py (run it first: out/wkb_periods.txt).
"""
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dcore as dc            # noqa: E402
import wkb_periods as wp      # noqa: E402

BETA, W5, KAPPA0 = dc.BETA, dc.W5, dc.KAPPA0
OUT = os.path.join(HERE, 'out')


def series_opt(K, s, power0=1.25):
    """sum_k K_{2k} s^{5/4-5k/2} truncated before the smallest term.
    s complex (principal powers).  Returns (sum, number of terms, last term)."""
    terms = [K[k]*s**(power0 - 2.5*(k//2)) for k in sorted(K)]
    best = len(terms)
    mags = [abs(t) for t in terms]
    for j in range(2, len(terms)):
        if mags[j] > mags[j-1]:
            best = j
            break
    tot = sum(terms[:best])
    return tot, best, mags[best-1]


def series_K(K, s, kmax, power0=1.25):
    return sum(K[k]*s**(power0 - 2.5*(k//2)) for k in sorted(K) if k <= kmax)


def winding(R, nstart):
    """Winding number of D on |a| = R (adaptive), and the max phase step."""
    th = np.linspace(0, 2*np.pi, nstart + 1)
    lg, _ = dc.logD_fast_batch((R*np.exp(1j*th)).astype(np.complex128))
    ph = lg.imag
    for _ in range(12):
        d = np.diff(ph)
        d = (d + np.pi) % (2*np.pi) - np.pi
        bad = np.where(np.abs(d) > 0.5)[0]
        if bad.size == 0:
            break
        mid = 0.5*(th[bad] + th[bad+1])
        lgm, _ = dc.logD_fast_batch((R*np.exp(1j*mid)).astype(np.complex128))
        th = np.concatenate([th, mid])
        ph = np.concatenate([ph, lgm.imag])
        o = np.argsort(th, kind='stable')
        th, ph = th[o], ph[o]
    d = np.diff(ph)
    d = (d + np.pi) % (2*np.pi) - np.pi
    return np.sum(d)/(2*np.pi), np.max(np.abs(d)), th.size


def main():
    nth = dc.set_threads(sys.argv)
    quick = "--quick" in sys.argv
    rmax = 40.0 if quick else 150.0
    if "--rmax" in sys.argv:
        rmax = float(sys.argv[sys.argv.index("--rmax") + 1])
    K = wp.load()
    Km = {k: K[('m', k)] for (c, k) in K if c == 'm'}
    K2 = {k: K[('2', k)] for (c, k) in K if c == '2'}
    rep = []

    def say(s=""):
        print(s, flush=True)
        rep.append(s)

    t0 = time.time()
    say(f"# n1_zeros.py  R_max = {rmax}  threads = {nth}")
    # ---------------- (1) zeros -----------------------------------------
    nmax = int(np.floor(BETA*rmax**1.25/(2*np.pi) - 0.5))
    seeds = []
    for n in range(nmax + 1):
        # invert Bohr--Sommerfeld through Z_2 by bisection
        lo, hi = 0.3, 2*rmax
        for _ in range(100):
            mid = 0.5*(lo + hi)
            f = BETA*mid**1.25 + (dc.B14/16)*mid**-1.25 - 2*np.pi*(n + 0.5)
            lo, hi = (mid, hi) if f < 0 else (lo, mid)
        seeds.append(-0.5*(lo + hi) - 1e-3j)
    seeds = np.array(seeds, dtype=np.complex128)
    seeds[0] = -2.5166 - 0.02j
    zr, er = dc.newton_batch(seeds)
    zf, ef = dc.newton_batch(np.conj(seeds)*W5**(-1))
    say(f"(1) Newton zeros: {len(zr)} per family, n = 0..{nmax}; "
        f"max last Newton step {max(er.max(), ef.max()):.1e}")
    refl = np.abs(zf - W5**(-1)*np.conj(zr))
    say(f"    reflection check |a'_n - omega^-1 conj(a_n)|: max {refl.max():.1e}")
    lgz, ez, hz, okz = dc.logD_batch(np.concatenate([zr, zf]))
    # residual |D| relative to the local scale: |D(a_n)| / |D(a_n + 0.1)|
    lgn, _, _, _ = dc.logD_batch(np.concatenate([zr, zf]) + 0.1)
    say(f"    residual log10|D(a_n)/D(a_n+0.1)|: max "
        f"{np.max((lgz.real - lgn.real)/np.log(10)):.1f}")
    # sorted moduli must match between the families, and be ordered
    mods = np.abs(zr)
    assert np.all(np.diff(mods) > 0)
    # ---------------- (2) argument-principle count ----------------------
    say("\n(2) argument principle on |a| = rho_n, beta rho_n^{5/4}/2pi = n+1")
    say(f"{'n':>4} {'rho_n':>9} {'winding':>10} {'Newton zeros inside':>20} "
        f"{'2(n+1)':>7} {'max step':>9} {'#pts':>7}")
    nlist = list(range(0, nmax)) if quick else \
        sorted(set(list(range(0, 10)) + list(range(10, nmax, 5)) + [nmax - 1]))
    count_ok = True
    rows_count = []
    for n in nlist:
        rho = (2*np.pi*(n + 1)/BETA)**0.8
        w, mx, npts = winding(rho, max(2000, int(60*rho**1.25)))
        inside = int(np.sum(np.abs(zr) < rho) + np.sum(np.abs(zf) < rho))
        ok = abs(w - round(w)) < 1e-6 and round(w) == inside == 2*(n + 1)
        count_ok &= ok
        rows_count.append((n, rho, w, inside))
        say(f"{n:>4} {rho:>9.3f} {w:>10.6f} {inside:>20d} {2*(n+1):>7d} "
            f"{mx:>9.2f} {npts:>7d}" + ("" if ok else "   <-- MISMATCH"))
    say(f"    all counts agree: {count_ok}")
    # ---------------- Nishitani sectors ---------------------------------
    argr = np.angle(zr) % (2*np.pi)        # in [0, 2pi): pi + small
    argf = np.angle(zf) % (2*np.pi)        # 3pi/5 - small
    say("\n    Nishitani Prop. 3.1 (paper's labels: C_0(z,0) = D(z)/W[y1,y2]):"
        " zeros in S1 = [pi, 19pi/15] u S2 = [pi/3, 3pi/5]")
    say(f"    resonance family: arg - pi in [{(argr - np.pi).min():.2e}, "
        f"{(argr - np.pi).max():.2e}]  (all >= 0: {np.all(argr >= np.pi)})")
    say(f"    reflected family: 3pi/5 - arg in [{(3*np.pi/5 - argf).min():.2e}, "
        f"{(3*np.pi/5 - argf).max():.2e}]  (all >= 0: "
        f"{np.all(argf <= 3*np.pi/5)})")
    # ---------------- (3) Maslov constant -------------------------------
    say("\n(3) Maslov constant mu_n = |Z(gamma_2,hbar)|(|a_n|)/2pi - n "
        "(optimal truncation)")
    say(f"{'n':>4} {'Re a_n':>16} {'-Im a_n':>10} {'mu_n - 1/2':>11} "
        f"{'#terms':>6} {'trunc':>8} {'width pred':>10}")
    mus = []
    for n, a in enumerate(zr):
        r = abs(a)
        Zq, nt, last = series_opt(K2, r + 0j)
        mu = (-1j*Zq).real/(2*np.pi) - n
        mus.append(mu)
        # Gamow width: Im a_n ~ -exp(-beta |a|^{5/4}) / (2 dZ/d|a|)
        wid = np.exp(-BETA*r**1.25)/(2*1.25*BETA*r**0.25)
        if n < 12 or n % 10 == 0 or n == nmax:
            say(f"{n:>4} {a.real:>16.10f} {-a.imag:>10.2e} {mu - 0.5:>+11.2e} "
                f"{nt:>6d} {last:>8.1e} {wid:>10.2e}")
    mus = np.array(mus)
    say(f"    max |mu_n - 1/2| for n >= 3: {np.max(np.abs(mus[3:] - 0.5)):.1e};"
        f" for n >= 10: {np.max(np.abs(mus[10:] - 0.5)):.1e}")
    # ---------------- (4) WKB along rays --------------------------------
    say("\n(4) E(a) = log D - sum_k Z_2k(gamma_-) - kappa_0 along rays")
    thetas = [0.0, 0.25, 0.5, -0.5] if quick else \
        [0.0, 0.2, 0.4, 0.5, 0.55, -0.2, -0.4, -0.6, -0.8, -0.9, -0.95]
    rr = np.geomspace(5.0, min(rmax, 40.0) if quick else 200.0, 36)
    rows_rays = []
    say(f"{'theta/pi':>8} {'slope(K=2)':>10} {'E/Z6 at r=10,20,40':>26} "
        f"{'max|E_opt| r>=20':>17} {'max|E_opt| r>=40':>17} {'max err est':>11}")
    for tpi in thetas:
        a = (rr*np.exp(1j*np.pi*tpi)).astype(np.complex128)
        lg, ee, hh, ok = dc.logD_batch(a)
        E2 = []
        Eo = []
        for ai, li in zip(a, lg):
            d = li - series_K(Km, ai, 4) - KAPPA0
            d = complex(d.real, (d.imag + np.pi) % (2*np.pi) - np.pi)
            E2.append(d)
            s, nt, last = series_opt(Km, ai)
            d = li - s - KAPPA0
            d = complex(d.real, (d.imag + np.pi) % (2*np.pi) - np.pi)
            Eo.append(d)
        E2 = np.array(E2)
        Eo = np.array(Eo)
        Z6 = Km[6]*a**(-6.25)
        sel = (rr >= 8) & (rr <= 30) & (np.abs(E2) > 1e-10)
        slope = np.polyfit(np.log(rr[sel]), np.log(np.abs(E2[sel])), 1)[0] \
            if sel.sum() > 3 else np.nan
        rat = [E2[np.argmin(np.abs(rr - r0))]/Z6[np.argmin(np.abs(rr - r0))]
               for r0 in (10, 20, 40)]
        m20 = np.max(np.abs(Eo[rr >= 20])) if np.any(rr >= 20) else np.nan
        m40 = np.max(np.abs(Eo[rr >= 40])) if np.any(rr >= 40) else np.nan
        say(f"{tpi:>8.2f} {slope:>10.3f} "
            + " ".join(f"{abs(x):>8.4f}" for x in rat)
            + f" {m20:>17.1e} {m40:>17.1e} {ee.max():>11.1e}")
        for ri, e2, eo, er_ in zip(rr, E2, Eo, ee):
            rows_rays.append((tpi, ri, e2, eo, er_))
    # ---------------- (4b) the exponentially small term -----------------
    say("\n(4b) Stokes constant of the exponentially small term:"
        "\n     sigma(a) := E_opt(a) / exp(Z(gamma_+, hbar)(a)),"
        " Z_2k(gamma_+)(a) = -i (-1)^k K_2k(gamma_-) a^{5/4-5k/2}"
        "\n     (continuation of gamma_- once around a = 0).  arg a = pi/5 is the"
        " Stokes ray of gamma_+ (Z(gamma_+) < 0 there).")
    Kp = {k: -1j*(-1)**(k//2)*Km[k] for k in Km}
    for tpi in ((0.0, 0.2, 0.5) if quick else (0.0, 0.1, 0.2, 0.3, 0.5, 0.55)):
        rs = np.array([5.0, 7.0, 9.0, 11.0, 13.0, 16.0, 20.0])
        a = (rs*np.exp(1j*np.pi*tpi)).astype(np.complex128)
        lg, ee, hh, ok = dc.logD_batch(a)
        out = []
        for ai, li, ei in zip(a, lg, ee):
            s, nt, last = series_opt(Km, ai)
            d = li - s - KAPPA0
            d = complex(d.real, (d.imag + np.pi) % (2*np.pi) - np.pi)
            sp_, ntp, lastp = series_opt(Kp, ai)
            if abs(np.exp(sp_)) > 1e2*max(ei, 1e-11):
                out.append(f"r={abs(ai):3.0f}: {d/np.exp(sp_):.4f} "
                           f"(trunc/|e^Z+| = {last/abs(np.exp(sp_)):.0e})")
        say(f"    theta = {tpi:.2f} pi: " + ("; ".join(out) if out else "below noise"))

    # ---------------- (4c) two-term transseries across the wall ---------
    say("\n(4c) E_tr(a) = log D - Z(gamma_-,hbar) - kappa_0 - log(1 + exp Z(gamma_+,hbar))"
        " (mod 2 pi i), optimal truncation;\n     valid for pi/5 < arg a < pi (lower half-plane: reflection lemma)")
    say(f"{'theta/pi':>8} {'max|E_tr| r>=15':>16} {'max|E_tr| r>=30':>16} "
        f"{'max|E_tr| r>=60':>16} {'max err est':>11}")
    for tpi in ((0.5, 0.7, 0.9) if quick else
                (0.25, 0.3, 0.5, 0.58, 0.6, 0.62, 0.7, 0.8, 0.9, 0.95, 0.98)):
        rs = np.geomspace(8.0, rmax, 30)
        a = (rs*np.exp(1j*np.pi*tpi)).astype(np.complex128)
        lg, ee, hh, ok = dc.logD_batch(a)
        Et = []
        for ai, li in zip(a, lg):
            zm = series_opt(Km, ai)[0]
            zp = series_opt(Kp, ai)[0]
            l1 = zp + np.log1p(np.exp(-zp)) if zp.real > 0 else np.log1p(np.exp(zp))
            d = li - zm - KAPPA0 - l1
            Et.append(abs(complex(d.real, (d.imag + np.pi) % (2*np.pi) - np.pi)))
        Et = np.array(Et)
        m = [np.max(Et[rs >= r0]) if np.any(rs >= r0) else np.nan for r0 in (15, 30, 60)]
        say(f"{tpi:>8.2f} {m[0]:>16.1e} {m[1]:>16.1e} {m[2]:>16.1e} {ee.max():>11.1e}")

    # ---------------- (5) growth-side fit -------------------------------
    say("\n(5) positive axis: fit E_opt(a) = c0 + c_log log a + c1 a on a in [10, R]")
    for amax in ((40.0,) if quick else (60.0, 120.0, 200.0)):
        aa = np.geomspace(10.0, amax, 60)
        lg, ee, hh, ok = dc.logD_batch(aa.astype(np.complex128))
        Eo = np.array([li - series_opt(Km, ai + 0j)[0] - KAPPA0
                       for ai, li in zip(aa, lg)])
        X = np.column_stack([np.ones_like(aa), np.log(aa), aa])
        for part, nm in ((Eo.real, 'Re'), (Eo.imag, 'Im')):
            c, res, *_ = np.linalg.lstsq(X, part, rcond=None)
            rms = np.sqrt(np.mean((part - X@c)**2))
            say(f"    [10,{amax:g}] {nm}: c0 = {c[0]:+.1e}  c_log = {c[1]:+.1e}  "
                f"c1 = {c[2]:+.1e}  rms {rms:.1e}  (max err est {ee.max():.1e})")
    say(f"\n# total time {time.time() - t0:.1f} s")
    suffix = "_quick" if quick else ""
    with open(os.path.join(OUT, f'n1_zeros{suffix}.txt'), 'w') as f:
        f.write("\n".join(rep) + "\n")
    with open(os.path.join(OUT, f'n1_zeros{suffix}.csv'), 'w') as f:
        f.write("n,Re_a_res,Im_a_res,Re_a_refl,Im_a_refl,mu_minus_half\n")
        for n, (a, b, m) in enumerate(zip(zr, zf, mus)):
            f.write(f"{n},{a.real:.12f},{a.imag:.3e},{b.real:.12f},{b.imag:.12f},"
                    f"{m - 0.5:.3e}\n")
    with open(os.path.join(OUT, f'n1_rays{suffix}.csv'), 'w') as f:
        f.write("theta_over_pi,r,ReE_K2,ImE_K2,ReE_opt,ImE_opt,err_est\n")
        for tpi, ri, e2, eo, er_ in rows_rays:
            f.write(f"{tpi},{ri:.6f},{e2.real:.4e},{e2.imag:.4e},{eo.real:.4e},"
                    f"{eo.imag:.4e},{er_:.2e}\n")


if __name__ == "__main__":
    main()
