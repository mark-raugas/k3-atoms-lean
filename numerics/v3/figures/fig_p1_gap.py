r"""
fig_p1_gap.py -- Figure fig:p1-gap of arXiv:2608.12191 v3 (Section 4,
eq:gap, lem:gap-monotone, prop:P1-entry): the exact phase gap of P^1,

    g = (1/pi) arg( K_0(w e^{-i pi}) / K_0(w) ),   w = tau e^{i psi},
    tau = |w| = 2 m t,  psi = arg w = -theta in (0, pi),

continued from tau -> 0+, where g -> 0+ (eq:gap).  Normalisation of
eq:sdef: s = 4 m |sin theta|/pi, so that s t = (2/pi) tau sin psi.  The
horizontal axis is s t, in which the asymptote of lem:gap-monotone,
g = s t + 1/2 + O(1/t), is the same line for every ray, and in which the
crossing of prop:P1-entry reads s t_0 = (1 + eta)/2.  The v2 estimate
t_0 = pi/(8 m |sin theta|) is the crossing of the asymptote, s t = 1/2.

Curves: psi = pi/2 (theta = -pi/2), the ray at which the text quotes
tau_0 = 0.893577 and eta ~ 0.138 (the largest eta), and psi = pi/10 (and
by tau_0(pi - psi) = tau_0(psi) also 9 pi/10) for comparison.

K_0(w e^{-i pi}) = K_0(w) + i pi I_0(w) is evaluated as mpmath's
besselk(0, -w): for 0 < arg w < pi the principal argument of -w is
arg w - pi.

Usage:  python fig_p1_gap.py           writes ../../../../fig-p1-gap.pdf
        python fig_p1_gap.py --check   prints the plotted key values only
Requires mpmath, numpy, matplotlib (tested 3.11.2) and LaTeX (usetex).
"""
import argparse
import os

import mpmath as mp
import numpy as np

mp.mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.normpath(os.path.join(HERE, "..", "..", "..", "..", "fig-p1-gap.pdf"))

PSIS = [(mp.pi / 2, r"\psi=\tfrac{\pi}{2}\ (\theta=-\tfrac{\pi}{2})"),
        (mp.pi / 10, r"\psi=\tfrac{\pi}{10}\ \text{or}\ \tfrac{9\pi}{10}")]
X_MAX = 2.0          # range of s t shown
TAU0_PRINTED = "0.893577"   # prop:P1-entry, theta = -pi/2

C1 = "#257de0"       # reference palette slot 1 (blue)
C2 = "#f47230"       # slot 2 (orange)
C2_LINE = "#d85a1c"
C_GREY = "#6e6e6e"
C_TEXT = "#191919"


def rho(w):
    return mp.besselk(0, -w) / mp.besselk(0, w)


def gap_curve(psi, taus):
    """continuous lift of arg(rho)/pi along tau e^{i psi}, from tau ~ 0."""
    out, prev, lift = [], None, mp.mpf(0)
    for tau in taus:
        ang = mp.arg(rho(tau * mp.expj(psi)))
        if prev is not None:
            d = ang - prev
            if d > mp.pi:
                lift -= 2 * mp.pi
            elif d < -mp.pi:
                lift += 2 * mp.pi
        prev = ang
        out.append((ang + lift) / mp.pi)
    return out


def tau_grid(psi, x_max=X_MAX, n_lin=500):
    """log-spaced near 0 (g -> 0 only like 1/log(1/tau)), then linear."""
    tau_max = mp.pi * x_max / (2 * mp.sin(psi))
    small = [mp.mpf(10) ** k for k in range(-300, -3, 3)]
    lin = [mp.mpf(1e-3) + (tau_max - mp.mpf(1e-3)) * j / n_lin
           for j in range(n_lin + 1)]
    return small + lin


def tau0(psi):
    """unique root of g = 1 on the ray (g strictly increasing)."""
    taus = tau_grid(psi, x_max=1.0, n_lin=400)
    gs = gap_curve(psi, taus)
    k = next(i for i in range(len(gs) - 1) if gs[i] < 1 <= gs[i + 1])
    lo, hi, glo = taus[k], taus[k + 1], gs[k]
    ref = glo * mp.pi - mp.arg(rho(lo * mp.expj(psi)))

    def f(tau):
        v = mp.arg(rho(tau * mp.expj(psi))) + ref
        while v - glo * mp.pi > mp.pi:
            v -= 2 * mp.pi
        while v - glo * mp.pi < -mp.pi:
            v += 2 * mp.pi
        return v / mp.pi - 1

    return mp.findroot(f, (lo, hi), solver="anderson")


def st_of(tau, psi):
    return 2 * tau * mp.sin(psi) / mp.pi


def check():
    for psi, name in PSIS:
        t0 = tau0(psi)
        x0 = st_of(t0, psi)
        eta = 2 * x0 - 1
        print(f"psi/pi = {mp.nstr(psi / mp.pi, 4)}: tau_0 = 2 m t_0 = "
              f"{mp.nstr(t0, 10)}, s t_0 = {mp.nstr(x0, 8)}, "
              f"eta = 2 s t_0 - 1 = {mp.nstr(eta, 6)}")
        t0m = tau0(mp.pi - psi)
        print(f"    tau_0(pi - psi) - tau_0(psi) = {mp.nstr(t0m - t0, 3)}")
        taus = tau_grid(psi)
        gs = gap_curve(psi, taus)
        dg = min(gs[i + 1] - gs[i] for i in range(len(gs) - 1))
        print(f"    g(tau = 1e-300) = {mp.nstr(gs[0], 4)}; "
              f"min step of g on the grid = {mp.nstr(dg, 3)} (> 0: increasing)")
        for x in (0.25, 0.5, 1.0, 1.5, 2.0):
            tau = mp.pi * x / (2 * mp.sin(psi))
            g = gap_curve(psi, tau_grid(psi, x_max=x, n_lin=300))[-1]
            print(f"    s t = {x:4.2f}: g = {mp.nstr(g, 8)}, "
                  f"g - (s t + 1/2) = {mp.nstr(g - x - 0.5, 4)}")
    psi = mp.pi / 2
    tau = mp.mpf(39)
    taus = [mp.mpf(10) ** k for k in range(-300, -3, 3)] + \
        [mp.mpf(1e-3) + (tau - mp.mpf(1e-3)) * j / 1500 for j in range(1501)]
    g = gap_curve(psi, taus)[-1]
    print(f"text check (lem:gap-monotone proof): g - s t at tau = 39, psi = "
          f"pi/2: {mp.nstr(g - st_of(tau, psi), 6)} (text: 0.498)")
    print(f"printed tau_0 (prop:P1-entry): {TAU0_PRINTED}; "
          f"v2 asymptotic crossing s t = 1/2, i.e. tau = pi/4 = "
          f"{mp.nstr(mp.pi / 4, 7)} at psi = pi/2")


def setup_mpl():
    import matplotlib
    matplotlib.use("pdf")
    import matplotlib.pyplot as plt
    plt.rcParams.update({
        "text.usetex": True,
        "text.latex.preamble": r"\usepackage{amsmath,amssymb}",
        "font.family": "serif",
        "font.size": 9,
        "axes.labelsize": 9,
        "xtick.labelsize": 8,
        "ytick.labelsize": 8,
        "legend.fontsize": 8,
        "axes.linewidth": 0.6,
        "xtick.major.width": 0.6,
        "ytick.major.width": 0.6,
        "xtick.major.size": 3,
        "ytick.major.size": 3,
        "axes.edgecolor": "#333333",
        "text.color": C_TEXT,
        "axes.labelcolor": C_TEXT,
    })
    return plt


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[1])
    p.add_argument("--check", action="store_true")
    p.add_argument("--out", default=OUT)
    a = p.parse_args()
    if a.check:
        check()
        return
    plt = setup_mpl()
    fig, ax = plt.subplots(figsize=(4.3, 2.75))
    fig.subplots_adjust(left=0.11, right=0.98, bottom=0.15, top=0.97)

    y_max = 2.6
    ax.axhspan(1, y_max, color="#ececec", lw=0, zorder=0)
    ax.axhline(1, color=C_TEXT, lw=0.6, zorder=1)
    xs = np.linspace(0, X_MAX, 2)
    asym, = ax.plot(xs, xs + 0.5, color=C_GREY, lw=0.9,
                    ls=(0, (5, 2, 1, 2)), zorder=2,
                    label=r"asymptote $g=st+\tfrac12$")
    handles = []

    styles = [dict(color=C1, lw=1.5, ls="-"),
              dict(color=C2_LINE, lw=1.3, ls=(0, (4, 1.8)))]
    crossings = []
    for (psi, name), st in zip(PSIS, styles):  # noqa: B007
        taus = tau_grid(psi)
        gs = np.array([float(g) for g in gap_curve(psi, taus)])
        x = np.array([float(st_of(t, psi)) for t in taus])
        h, = ax.plot(x, gs, zorder=3, label=rf"${name}$", **st)
        handles.append(h)
        t0 = tau0(psi)
        crossings.append((float(st_of(t0, psi)), float(t0), name, st["color"]))

    handles.append(asym)
    # crossings, main axes
    (x1, t1, _, c1), (x2, t2, _, c2) = crossings
    kw = dict(fontsize=8, color=C_TEXT)
    ax.legend(handles=handles, loc="upper left", bbox_to_anchor=(0.0, 0.79),
              frameon=False, handlelength=2.6, borderaxespad=0.3,
              labelspacing=0.3)
    ax.text(0.04, 2.45, rf"$\psi=\tfrac{{\pi}}{{2}}$: $\tau_0=2mt_0={TAU0_PRINTED}$,"
            "\n" rf"$st_0=\tfrac{{1+\eta}}{{2}}={x1:.4f}$, $\eta\approx0.138$",
            ha="left", va="top", **kw)
    ax.text(1.98, 1.06, r"$g>1$: selection region $A_0$", ha="right",
            va="bottom", fontsize=7.5, color="#444444")
    ax.text(1.98, 0.94, r"$g<1$: path in $G$", ha="right", va="top",
            fontsize=7.5, color="#444444")
    bx, by = (0.47, 0.61), (0.93, 1.05)
    ax.add_patch(plt.Rectangle((bx[0], by[0]), bx[1] - bx[0], by[1] - by[0],
                               fill=False, ec=C_TEXT, lw=0.5, zorder=6))

    # inset: the three crossings of g = 1
    ins = ax.inset_axes([1.03, 0.07, 0.92, 0.70], transform=ax.transData)
    ins.axhline(1, color=C_TEXT, lw=0.6, zorder=1)
    xs = np.linspace(bx[0], bx[1], 2)
    ins.plot(xs, xs + 0.5, color=C_GREY, lw=0.9, ls=(0, (5, 2, 1, 2)))
    for (psi, name), st in zip(PSIS, styles):
        taus = [mp.pi * x / (2 * mp.sin(psi)) for x in
                np.linspace(bx[0], bx[1], 60)]
        gs = gap_curve(psi, tau_grid(psi, x_max=bx[0], n_lin=200) + taus)
        gs = np.array([float(g) for g in gs[-60:]])
        ins.plot(np.linspace(bx[0], bx[1], 60), gs, **st)
    ins.plot([0.5], [1], marker="o", ms=4.2, mfc="white", mec=C_GREY,
             mew=0.8, zorder=5)
    ins.plot([x2], [1], marker="s", ms=4, mfc=C2, mec="white", mew=0.5,
             zorder=5)
    ins.plot([x1], [1], marker="o", ms=4.6, mfc=c1, mec="white", mew=0.5,
             zorder=5)
    ikw = dict(fontsize=7, color=C_TEXT)
    ins.annotate(r"$\tfrac12$ ($\eta=0$)", (0.5, 1), (0.49, 1.03), ha="center",
                 va="bottom", arrowprops=dict(arrowstyle="-", lw=0.4,
                 shrinkA=0, shrinkB=2.5), **ikw)
    ins.annotate(rf"${x2:.4f}$", (x2, 1), (0.53, 0.955), ha="left",
                 va="center", arrowprops=dict(arrowstyle="-", lw=0.4,
                 shrinkA=0, shrinkB=2.5), **ikw)
    ins.annotate(rf"${x1:.4f}$", (x1, 1), (0.585, 0.975), ha="center",
                 va="top", arrowprops=dict(arrowstyle="-", lw=0.4,
                 shrinkA=0, shrinkB=2.5), **ikw)
    ins.set_xlim(*bx)
    ins.set_ylim(*by)
    ins.set_xticks([])
    ins.set_yticks([])
    for sp in ins.spines.values():
        sp.set_linewidth(0.5)

    ax.set_xlim(0, X_MAX)
    ax.set_ylim(0, y_max)
    ax.set_xticks([0, 0.5, 1, 1.5, 2])
    ax.set_xticklabels([r"$0$", r"$\tfrac12$", r"$1$", r"$\tfrac32$", r"$2$"])
    ax.set_yticks([0, 0.5, 1, 1.5, 2, 2.5])
    ax.set_yticklabels([r"$0$", r"$\tfrac12$", r"$1$", r"$\tfrac32$", r"$2$",
                        r"$\tfrac52$"])
    ax.set_xlabel(r"$s\,t$")
    ax.set_ylabel(r"$g$", rotation=0, labelpad=6)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    fig.savefig(a.out)
    print("wrote", a.out)
    print(f"crossings: psi=pi/2 s t_0 = {x1:.6f} (tau_0 = {t1:.6f}); "
          f"psi=pi/10 s t_0 = {x2:.6f} (tau_0 = {t2:.6f})")


if __name__ == "__main__":
    main()
