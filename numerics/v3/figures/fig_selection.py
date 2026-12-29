r"""
fig_selection.py -- Figure fig:selection of arXiv:2608.12191 v3 (Section 5:
lem:prod-path, lem:prod-extent, prop:prod-entry).  Schematic, in the plane
of the adjacent-block gaps (gamma_1, gamma_2) of P^1 x P^1, with
gamma_1 = phi(B) - phi(O), gamma_2 = phi(O(1,1)) - phi(B); by
lem:prod-path these are the P^1 gaps g_1, g_2 of the two factors.

Regions, exactly as stated in main.tex:
  * glued region, lem:prod-path(3): g_1, g_2 > 0 and
        g_1 + g_2 > 1                          if g_1, g_2 < 1,
        nothing more                           if g_1, g_2 >= 1,
        {g_a} < g_b  or  {g_a} > 1 - g_b       if g_a >= 1 > g_b,
    ({.} the fractional part).  Its complement in the open quadrant is the
    union of the closed triangles (0,0),(1,0),(0,1) and
    (n,0),(n+1,0),(n+1/2,1/2), (0,n),(0,n+1),(1/2,n+1/2) for n >= 1; the
    polygons are checked against the predicate on a grid in --check.  On the
    diagonal it is g > 1/2 (the statement "for q_1 = q_2 this is g > 1/2").
    Off the diagonal the drawing is lem:prod-path(3), which is not the
    region {g_1 + g_2 > 1}.
  * the region {gamma_1 > 1, gamma_2 > 1} of lem:prod-extent (split
    sectorial; selection region of eq:coarseSOD off H);
  * H = {gamma_1 + gamma_2 = 3, gamma_1, gamma_2 < 2} (proof of
    lem:prod-extent), where neither separation criterion applies;
  * the resonant path gamma_1 = gamma_2 = g(t), g strictly increasing from
    0+ (lem:gap-monotone), geometric for g < 1, glued exactly for g > 1/2
    (lem:prod-path(4)), crossing the single wall g = 1 at t = t_0
    (prop:prod-entry(2)) and meeting H at the single instant g = 3/2
    (prop:prod-entry(3)).
No geometric/non-geometric partition off the diagonal is drawn: the paper
does not state one.

Usage:  python fig_selection.py           writes ../../../../fig-selection.pdf
        python fig_selection.py --check   prints the drawn key values only
Requires numpy, matplotlib (tested 3.11.2) and LaTeX (usetex); --check
also evaluates g(t) at the marked instants via fig_p1_gap.py (mpmath).
"""
import argparse
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.normpath(os.path.join(HERE, "..", "..", "..", "..",
                                    "fig-selection.pdf"))
L = 2.6   # drawn window [0, L]^2

C_GLUED = "#e3e3e3"
C_SEL = "#b3cff0"
C_SEL_EDGE = "#257de0"
C_H = "#d85a1c"
C_PATH = "#191919"
C_TEXT = "#191919"


def frac(x):
    return x - np.floor(x)


def glued(g1, g2):
    """lem:prod-path(3), verbatim."""
    if g1 <= 0 or g2 <= 0:
        return False
    if g1 < 1 and g2 < 1:
        return g1 + g2 > 1
    if g1 >= 1 and g2 >= 1:
        return True
    ga, gb = (g1, g2) if g1 >= 1 else (g2, g1)
    return frac(ga) < gb or frac(ga) > 1 - gb


def excluded_triangles(L=L):
    tris = [[(0, 0), (1, 0), (0, 1)]]
    n = 1
    while n < L:
        tris.append([(n, 0), (n + 1, 0), (n + 0.5, 0.5)])
        tris.append([(0, n), (0, n + 1), (0.5, n + 0.5)])
        n += 1
    return tris


def in_triangle(p, tri):
    (x, y), (a, b, c) = p, tri

    def s(p1, p2, p3):
        return (p1[0] - p3[0]) * (p2[1] - p3[1]) - \
            (p2[0] - p3[0]) * (p1[1] - p3[1])
    d1, d2, d3 = s((x, y), a, b), s((x, y), b, c), s((x, y), c, a)
    neg = (d1 < 0) or (d2 < 0) or (d3 < 0)
    pos = (d1 > 0) or (d2 > 0) or (d3 > 0)
    return not (neg and pos)


def check():
    tris = excluded_triangles()
    rng = np.random.default_rng(1)
    pts = rng.uniform(1e-6, L, size=(200000, 2))
    mism = 0
    for x, y in pts:
        drawn = not any(in_triangle((x, y), t) for t in tris)
        if drawn != glued(x, y):
            mism += 1
    print(f"glued region: {len(tris)} excluded triangles in [0,{L}]^2; "
          f"predicate lem:prod-path(3) vs drawn polygons on 200000 random "
          f"points: {mism} mismatches")
    gs = np.linspace(0.001, L, 26000)
    on = np.array([glued(g, g) for g in gs])
    first = gs[on][0]
    print(f"diagonal: glued for g > {first:.4f} (expected 1/2); all g > 1/2 "
          f"glued: {bool(np.all(on[gs > 0.5]))}; none below: "
          f"{not np.any(on[gs <= 0.5])}")
    print("selection square (lem:prod-extent): gamma_1, gamma_2 > 1; "
          "H: segment (1,2)-(2,1)")
    print("path markers: g = 1/2 (glued from here), g = 1 (wall, t = t_0), "
          "g = 3/2 (on H)")
    sys.path.insert(0, HERE)
    import mpmath as mp
    import fig_p1_gap as gp
    psi = mp.pi / 2
    for gv in (0.5, 1.0, 1.5):
        taus = gp.tau_grid(psi, x_max=1.2, n_lin=600)
        g = gp.gap_curve(psi, taus)
        k = next(i for i in range(len(g) - 1) if g[i] < gv <= g[i + 1])
        lo, hi, glo = taus[k], taus[k + 1], g[k]
        alo = mp.arg(gp.rho(lo * mp.expj(psi)))

        def gloc(tau):  # continuation from lo (the step is < 1 in g)
            d = mp.arg(gp.rho(tau * mp.expj(psi))) - alo
            d -= 2 * mp.pi * mp.nint(d / (2 * mp.pi))
            return glo + d / mp.pi
        for _ in range(80):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if gloc(mid) < gv else (lo, mid)
        print(f"  psi = pi/2: g = {gv}: tau = 2mt = {mp.nstr(lo, 8)}, "
              f"s t = {mp.nstr(gp.st_of(lo, psi), 8)}")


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
    from matplotlib.patches import Polygon, Rectangle

    fig, ax = plt.subplots(figsize=(3.4, 3.3))
    fig.subplots_adjust(left=0.13, right=0.97, bottom=0.12, top=0.98)

    ax.add_patch(Rectangle((0, 0), L, L, fc=C_GLUED, ec="none", zorder=0))
    for t in excluded_triangles():
        ax.add_patch(Polygon(t, closed=True, fc="white", ec="#9a9a9a",
                             lw=0.4, zorder=1))
    ax.add_patch(Rectangle((1, 1), L - 1, L - 1, fc=C_SEL, ec=C_SEL_EDGE,
                           lw=0.7, zorder=2))
    ax.plot([1, 2], [2, 1], color=C_H, lw=1.4, ls=(0, (3.5, 1.6)), zorder=3,
            solid_capstyle="butt")

    # resonant path
    ax.annotate("", (2.45, 2.45), (0, 0), zorder=4,
                arrowprops=dict(arrowstyle="-|>", lw=1.0, color=C_PATH,
                                mutation_scale=9, shrinkA=0, shrinkB=0))
    ax.plot([0.5], [0.5], marker="o", ms=4.2, mfc="white", mec=C_PATH,
            mew=0.8, zorder=5)
    ax.plot([1], [1], marker="o", ms=5, mfc=C_PATH, mec="white", mew=0.5,
            zorder=5)
    ax.plot([1.5], [1.5], marker="D", ms=4.2, mfc="white", mec=C_H,
            mew=1.0, zorder=5)

    kw = dict(fontsize=8, color=C_TEXT)
    ax.text(0.57, 0.43, r"$g=\tfrac12$", ha="left", va="top", **kw)
    ax.text(1.07, 0.93, r"$g=1$: wall, $t=t_0$", ha="left", va="top", **kw)
    ax.text(1.57, 1.45, r"$g=\tfrac32$", ha="left", va="top", **kw)
    ax.text(2.02, 0.98, r"$H$", ha="left", va="top", color=C_H, fontsize=8)
    ax.text(2.33, 2.08, r"$\gamma_1=\gamma_2=g(t)$", ha="right", va="top",
            rotation=45, rotation_mode="anchor", **kw)
    ax.text(1.06, 2.55, r"$\gamma_1,\gamma_2>1$:", ha="left", va="top", **kw)
    ax.text(1.06, 2.41, r"split sectorial;" "\n" r"selection region off $H$",
            ha="left", va="top", fontsize=7, color=C_TEXT)
    ax.text(0.76, 1.22, r"glued", ha="center", va="center", **kw)
    ax.text(0.2, 0.2, r"not" "\n" r"glued", ha="center", va="center",
            fontsize=7, color="#555555", multialignment="center")

    ticks = [0, 0.5, 1, 1.5, 2, 2.5]
    labs = [r"$0$", r"$\tfrac12$", r"$1$", r"$\tfrac32$", r"$2$",
            r"$\tfrac52$"]
    ax.set_xticks(ticks)
    ax.set_xticklabels(labs)
    ax.set_yticks(ticks)
    ax.set_yticklabels(labs)
    ax.set_xlim(0, L)
    ax.set_ylim(0, L)
    ax.set_aspect("equal")
    ax.set_xlabel(r"$\gamma_1$")
    ax.set_ylabel(r"$\gamma_2$", rotation=0, labelpad=6)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    fig.savefig(a.out)
    print("wrote", a.out)


if __name__ == "__main__":
    main()
