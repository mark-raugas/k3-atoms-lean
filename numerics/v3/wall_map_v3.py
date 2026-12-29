r"""
wall_map_v3.py -- zero walls of D(a, 0) on an annulus (v3 of
../wall_map_multicore.py, with the two flaws of the v2 wall report fixed)
==========================================================================
Measures, on R1 < |a| < R2:
  (1) zero counts per angular sector by the argument principle, with the
      boundary sampling refined adaptively until every phase step is
      < 0.5 rad (v2 used a fixed grid; its 10 < |a| < 30 run had unreliable
      sectors);
  (2) the indicator h(theta) = R^{-5/4} log|D(R e^{i theta})| on both circles;
  (3) every zero, located by Newton from the local minima of log|D| on a
      polar grid inside each sector with a nonzero count, the grid being
      refined until the number of distinct zeros found equals the
      argument-principle count (v2 seeded on three rays per sector and
      missed zeros, e.g. |a| ~ 22-27 on theta = pi);
  (4) per-wall statistics: zeros are grouped by circular angular distance
      and the wall angle is the circular mean (v2 used an arithmetic mean,
      so arg = +pi and -pi zeros were treated as different walls); the
      sector grid is rotated by half a sector so that no sector boundary
      runs along a wall.
The evaluations use dcore.py (log D with the v3 path choice).

Usage:  python wall_map_v3.py [--r1 R1] [--r2 R2] [--nsec N] [--threads N]
        default annulus 10 < |a| < 30;  --quick: 14 < |a| < 22.
Output: out/wall_map_<R1>to<R2>.txt
"""
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dcore as dc            # noqa: E402

BETA, RHO = dc.BETA, 1.25


def logd(pts):
    lg, _ = dc.logD_fast_batch(np.asarray(pts, dtype=np.complex128))
    return lg


def refined_path_phase(z):
    """Phase increments along a polyline z (refined until steps < 0.5)."""
    t = np.linspace(0.0, 1.0, len(z))
    zz = np.asarray(z, dtype=np.complex128)
    ph = logd(zz).imag
    for _ in range(14):
        d = (np.diff(ph) + np.pi) % (2*np.pi) - np.pi
        bad = np.where(np.abs(d) > 0.5)[0]
        if bad.size == 0:
            break
        mid = 0.5*(zz[bad] + zz[bad + 1])
        tm = 0.5*(t[bad] + t[bad + 1])
        ph = np.concatenate([ph, logd(mid).imag])
        zz = np.concatenate([zz, mid])
        t = np.concatenate([t, tm])
        o = np.argsort(t, kind='stable')
        t, zz, ph = t[o], zz[o], ph[o]
    d = (np.diff(ph) + np.pi) % (2*np.pi) - np.pi
    return np.sum(d), np.max(np.abs(d))


def sector_count(R1, R2, t0, t1, n):
    """Winding of D around the annular sector {R1<r<R2, t0<theta<t1}."""
    th = np.linspace(t0, t1, n)
    rr = np.linspace(R1, R2, max(16, n//4))
    path = np.concatenate([R2*np.exp(1j*th),
                           rr[::-1]*np.exp(1j*t1),
                           R1*np.exp(1j*th[::-1]),
                           rr*np.exp(1j*t0)])
    tot, mx = refined_path_phase(path)
    return tot/(2*np.pi), mx


def find_zeros(R1, R2, t0, t1, want, nr=24, nt=24):
    zeros = []
    for _ in range(5):
        rr = np.linspace(R1, R2, nr)
        tt = np.linspace(t0, t1, nt)
        G = rr[:, None]*np.exp(1j*tt[None, :])
        L = logd(G.ravel()).real.reshape(G.shape)
        seeds = []
        for i in range(nr):
            for j in range(nt):
                nb = L[max(0, i-1):i+2, max(0, j-1):j+2]
                if L[i, j] <= nb.min():
                    seeds.append(G[i, j])
        if seeds:
            zs, er = dc.newton_batch(np.array(seeds, dtype=np.complex128))
            for z, e in zip(zs, er):
                th = np.angle(z) % (2*np.pi)
                inside = (R1 < abs(z) < R2) and \
                    ((t0 <= th <= t1) or (t0 <= th + 2*np.pi <= t1))
                if inside and e < 1e-8 and not any(abs(z - w) < 1e-6 for w in zeros):
                    zeros.append(z)
        if len(zeros) >= want:
            break
        nr, nt = 2*nr, 2*nt
    return zeros


def run(R1, R2, nsec=24, out=None):
    t_start = time.time()
    rep = []

    def say(s=""):
        print(s, flush=True)
        rep.append(s)

    off = np.pi/nsec                       # half-sector rotation
    bnd = off + 2*np.pi*np.arange(nsec + 1)/nsec
    npt = max(64, int(4*RHO*np.sqrt(2)*BETA*R2**1.25*(2*np.pi/nsec)))
    say(f"# wall_map_v3: annulus [{R1}, {R2}], {nsec} sectors (boundaries "
        f"rotated by pi/{nsec}), >= {npt} pts per arc, adaptive")
    counts = []
    say(f"\n{'sector':>6} {'theta range':>20} {'winding':>10} {'max step':>9}")
    for s in range(nsec):
        w, mx = sector_count(R1, R2, bnd[s], bnd[s+1], npt)
        counts.append(int(round(w)))
        flag = "" if abs(w - round(w)) < 1e-6 else "  <-- non-integer"
        say(f"{s:>6} [{bnd[s]:8.4f},{bnd[s+1]:8.4f}] {w:>10.5f} {mx:>9.2f}{flag}")
    say(f"# total zeros in annulus: {sum(counts)}")
    zeros = []
    for s in range(nsec):
        if counts[s] > 0:
            zs = find_zeros(R1, R2, bnd[s], bnd[s+1], counts[s])
            if len(zs) != counts[s]:
                say(f"# sector {s}: found {len(zs)} zeros, count {counts[s]}  <-- MISMATCH")
            zeros += zs
    say(f"# zeros located: {len(zeros)} (argument principle: {sum(counts)})")
    zeros.sort(key=lambda z: (np.angle(z) % (2*np.pi), abs(z)))
    say(f"\n{'zeros':>10}")
    for z in zeros:
        say(f"   {z.real:+14.9f} {z.imag:+14.3e}i   |a| = {abs(z):9.5f}   "
            f"arg/pi = {np.angle(z)/np.pi:+.8f}")
    # indicator
    th = np.linspace(0, 2*np.pi, 2400, endpoint=False)
    h1 = logd(R1*np.exp(1j*th)).real/R1**1.25
    h2 = logd(R2*np.exp(1j*th)).real/R2**1.25
    say(f"\n# CRG collapse: max|h(R1)-h(R2)| = {np.max(np.abs(h1 - h2)):.4f}")
    A = BETA*np.cos(1.25*th - 0.75*np.pi)
    C = BETA*np.cos(1.25*th - 1.25*np.pi)
    h3 = np.where(th <= 0.6*np.pi, A, np.where(th < np.pi, A + C, C))
    dev = h2 - (np.log(2)/R2**1.25 + h3)
    say(f"# three-arc law + log2/R^(5/4) at R2: max dev {np.max(np.abs(dev)):.1e}, "
        f"rms {np.sqrt(np.mean(dev**2)):.1e}")
    far = (np.abs((th - 0.6*np.pi + np.pi) % (2*np.pi) - np.pi) > 0.05) & \
        (np.abs((th - np.pi + np.pi) % (2*np.pi) - np.pi) > 0.05)
    say(f"#   excluding |theta - wall| < 0.05: max dev {np.max(np.abs(dev[far])):.1e}, "
        f"rms {np.sqrt(np.mean(dev[far]**2)):.1e}")
    # walls
    say(f"\n{'wall report':>12}")
    angs = np.angle(zeros) if zeros else np.array([])
    used = np.zeros(len(zeros), bool)
    pred = BETA/(2*np.pi)*(R2**1.25 - R1**1.25)
    dth = th[1] - th[0]
    for i0 in range(len(zeros)):
        if used[i0]:
            continue
        grp = [j for j in range(len(zeros))
               if abs((angs[j] - angs[i0] + np.pi) % (2*np.pi) - np.pi) < 0.05]
        for j in grp:
            used[j] = True
        tw = np.angle(np.mean(np.exp(1j*angs[grp])))      # circular mean
        spread = np.max(np.abs((angs[grp] - tw + np.pi) % (2*np.pi) - np.pi))
        mods = np.sort(np.abs(np.array(zeros)[grp]))
        dc_ = 2*np.pi/np.mean(np.diff(mods**1.25)) if len(mods) > 1 else np.nan
        # one-sided slopes of h at R2: quadratic fits on 0.06 < |theta - tw| < 0.4,
        # extrapolated to the wall (the corner is smoothed over ~1/(rho beta R^rho))
        k = int(np.round((tw % (2*np.pi))/dth))
        offs = np.arange(int(0.06/dth), int(0.4/dth))
        ip = (k + offs) % th.size
        im = (k - offs) % th.size
        sp = np.polyfit(offs*dth, h2[ip], 2)[1]
        sm = -np.polyfit(offs*dth, h2[im], 2)[1]
        say(f"  theta/pi = {tw/np.pi:+.6f} (spread {spread:.1e}): {len(grp)} zeros "
            f"[predicted (beta/2pi)(R2^5/4-R1^5/4) = {pred:.3f}], "
            f"rho*dc = {RHO*dc_:.5f} [rho*beta = {RHO*BETA:.5f}], "
            f"h' jump = {sp - sm:.4f} [2 pi rho N/(R2^5/4-R1^5/4) = "
            f"{2*np.pi*RHO*len(grp)/(R2**1.25 - R1**1.25):.4f}]")
    say(f"\n# time {time.time() - t_start:.1f} s")
    if out:
        with open(out, 'w') as f:
            f.write("\n".join(rep) + "\n")
            f.write("# CSV zeros\n")
            for z in zeros:
                f.write(f"{z.real:.12f},{z.imag:.4e}\n")
    return zeros, counts


if __name__ == "__main__":
    dc.set_threads(sys.argv)
    if "--quick" in sys.argv:
        R1, R2 = 14.0, 22.0
    else:
        R1, R2 = 10.0, 30.0
    if "--r1" in sys.argv:
        R1 = float(sys.argv[sys.argv.index("--r1") + 1])
    if "--r2" in sys.argv:
        R2 = float(sys.argv[sys.argv.index("--r2") + 1])
    nsec = int(sys.argv[sys.argv.index("--nsec") + 1]) if "--nsec" in sys.argv else 24
    run(R1, R2, nsec, out=os.path.join(HERE, 'out', f'wall_map_{R1:g}to{R2:g}.txt'))
